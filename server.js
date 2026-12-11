const path = require('path');
const express = require('express');
const http = require('http');
const { Server } = require('socket.io');

/* ============ 常量 ============ */
const COLORS = ['pink', 'blue', 'green', 'brown'];
const COLOR_NAME = { pink: '粉', blue: '蓝', green: '绿', brown: '棕' };
const FUNC = {
  colorChange:  { name: '变色喵',   desc: '指定格子随机变色' },
  shrink:       { name: '变小喵',   desc: '指定格子数字变为1' },
  skip:         { name: '跳过喵',   desc: '目标下回合跳过数字阶段' },
  freeze:       { name: '冰冻喵',   desc: '目标下回合跳过功能阶段' },
  fortune:      { name: '发财喵',   desc: '获得两张数字牌' },
  bankrupt:     { name: '破产喵',   desc: '全体丢弃所有数字牌' },
  veto:         { name: '否决喵',   desc: '使对方功能牌失效，可叠加' },
  greedy:       { name: '贪心喵',   desc: '获得两张功能牌后弃一张手牌' },
  peekDiscard:  { name: '过河拆喵', desc: '查看目标随机三张手牌并弃一张' },
  grabFromPile: { name: '顺手牵喵', desc: '从最近5张公共功能牌中抽一张' },
  demolish:     { name: '拆迁喵',   desc: '使某格子数字牌废弃' },
  excited:      { name: '兴奋喵',   desc: '本回合获得两轮数字阶段' },
};
const FUNC_TARGET = {
  colorChange: 'cell', shrink: 'cell', skip: 'player', freeze: 'player',
  fortune: 'none', bankrupt: 'none', veto: 'none', greedy: 'none',
  peekDiscard: 'player', grabFromPile: 'none', demolish: 'cell', excited: 'none',
};
const ICONS = ['🐱','🐶','🐰','🐻','🦊','🐼','🐯','🦁'];

/* ============ 工具 ============ */
let idSeq = 0;
const uid = (p) => p + (++idSeq);
function shuffle(arr) {
  const a = arr.slice();
  for (let i = a.length - 1; i > 0; i--) {
    const j = Math.floor(Math.random() * (i + 1));
    [a[i], a[j]] = [a[j], a[i]];
  }
  return a;
}
const mkNum  = (n, c) => ({ id: uid('n'), type: 'number', number: n, color: c });
const mkFunc = (f)     => ({ id: uid('f'), type: 'func', funcType: f });

function buildNumberDeck() {
  const d = [];
  for (const c of COLORS)
    for (let n = 1; n <= 6; n++) { d.push(mkNum(n, c)); d.push(mkNum(n, c)); }
  return shuffle(d);
}
function buildFuncDeck() {
  const d = [];
  for (const k of Object.keys(FUNC)) {
    const count = k === 'veto' ? 8 : 4;
    for (let i = 0; i < count; i++) d.push(mkFunc(k));
  }
  return shuffle(d);
}

/* ============ 游戏引擎 ============ */
class GameEngine {
  constructor(playerInfos) {
    this.config = {
      rows: 4, cols: 4,
      colorCellCount: 6, maxPerColor: 2,
      handLimit: 10, responseTimeout: 30000,
    };
    this.players = playerInfos.map((p, i) => ({
      id: p.id, name: p.name, icon: p.icon, seat: i,
      hand: [], skipped: false, frozen: false, excited: false,
    }));
    this.state = 'waiting';
    this.grid = [];
    this.numberDeck = [];
    this.funcDeck = [];
    this.publicFuncStack = [];
    this.currentIndex = 0;
    this.phase = null;
    this.numberPhasesLeft = 0;
    this.turnNumber = 0;
    this.effectStack = [];
    this.responseWindow = null;
    this.pending = null;
    this.log = [];
    this.finalScores = null;
  }

  _log(m) { this.log.push(m); if (this.log.length > 100) this.log.shift(); }
  _getPlayer(id) { return this.players.find(p => p.id === id); }
  _cur() { return this.players[this.currentIndex]; }

  _giveNumber(p, n) {
    for (let i = 0; i < n; i++) {
      if (!this.numberDeck.length) return;
      const c = this.numberDeck.pop();
      if (p.hand.length >= this.config.handLimit) this._log(`${p.name} 手牌已满，数字牌被废弃`);
      else p.hand.push(c);
    }
  }
  _giveFunc(p, n) {
    for (let i = 0; i < n; i++) {
      if (!this.funcDeck.length) return;
      const c = this.funcDeck.pop();
      if (p.hand.length >= this.config.handLimit) this._log(`${p.name} 手牌已满，功能牌被废弃`);
      else p.hand.push(c);
    }
  }

  start() {
    const { rows, cols, colorCellCount, maxPerColor } = this.config;
    const total = rows * cols;
    this.grid = [];
    for (let r = 0; r < rows; r++)
      for (let c = 0; c < cols; c++)
        this.grid.push({ index: r * cols + c, row: r, col: c, color: null, card: null });

    const positions = shuffle([...Array(total).keys()]).slice(0, colorCellCount);
    const pool = [];
    for (const c of COLORS) for (let i = 0; i < maxPerColor; i++) pool.push(c);
    const colors = shuffle(pool).slice(0, positions.length);
    positions.forEach((pos, i) => { this.grid[pos].color = colors[i]; });

    this.numberDeck = buildNumberDeck();
    this.funcDeck = buildFuncDeck();
    for (const p of this.players) { this._giveNumber(p, 3); this._giveFunc(p, 1); }

    this.state = 'playing';
    this.currentIndex = 0;
    this.turnNumber = 0;
    this._log('游戏开始！');
    this._startTurn();
  }

  _startTurn() {
    const p = this._cur();
    this.turnNumber++;
    this.numberPhasesLeft = 0;
    this._log(`—— 第 ${this.turnNumber} 回合：${p.icon}${p.name} ——`);
    this._giveFunc(p, 1);
    if (p.frozen) {
      p.frozen = false;
      this._log(`❄ ${p.name} 被冰冻，跳过功能牌阶段`);
      this._enterNumberPhase();
      return;
    }
    this.phase = 'func';
  }

  _enterNumberPhase() {
    const p = this._cur();
    if (p.skipped) {
      p.skipped = false;
      this._log(`⏭ ${p.name} 被跳过，跳过数字阶段`);
      this._endTurn();
      return;
    }
    this.phase = 'number';
    this.numberPhasesLeft = p.excited ? 2 : 1;
    this._log(`${p.name} 进入数字阶段（${this.numberPhasesLeft} 轮）`);
  }

  _afterNumberAction() {
    this.numberPhasesLeft--;
    if (this._checkGameEnd()) return;
    if (this.numberPhasesLeft > 0) this._log(`还剩 ${this.numberPhasesLeft} 轮数字阶段`);
    else this._endTurn();
  }

  _endTurn() {
    this._cur().excited = false;
    if (this._checkGameEnd()) return;
    this.currentIndex = (this.currentIndex + 1) % this.players.length;
    this._startTurn();
  }

  _checkGameEnd() {
    if (this.grid.every(c => c.card)) { this._endGame(); return true; }
    return false;
  }

  getScores() {
    const scores = {};
    this.players.forEach(p => scores[p.id] = 0);
    for (const cell of this.grid) {
      if (!cell.card || !cell.card.playedBy) continue;
      
      let points = 0;
      if (cell.color === null) {
        points = cell.card.number;
      } else if (cell.card.color === cell.color) {
        points = cell.card.number * 2;
      }
      scores[cell.card.playedBy] = (scores[cell.card.playedBy] || 0) + points;
    }
    return scores;
  }

  _endGame() {
    this.state = 'ended';
    this.phase = 'ended';
    this.finalScores = this.getScores();
    this._log('🏁 游戏结束！');
    for (const p of this.players) this._log(`${p.name}：${this.finalScores[p.id] || 0} 分`);
  }

  handleAction(playerId, action) {
    if (this.state !== 'playing') throw new Error('游戏未进行中');
    if (this.pending) {
      if (action.type === 'chooseDiscard' && this.pending.playerId === playerId)
        return this._actChooseDiscard(playerId, action);
      throw new Error('请等待当前操作完成');
    }
    switch (action.type) {
      case 'playNumber':  return this._actPlayNumber(playerId, action);
      case 'drawNumber':  return this._actDrawNumber(playerId);
      case 'playFunc':    return this._actPlayFunc(playerId, action);
      case 'playVeto':    return this._actPlayVeto(playerId, action);
      case 'passVeto':    return this._actPassVeto(playerId);
      case 'endFunc':     return this._actEndFunc(playerId);
      default: throw new Error('未知操作');
    }
  }

  _actPlayNumber(playerId, action) {
    const p = this._cur();
    if (p.id !== playerId) throw new Error('不是你的回合');
    if (this.phase !== 'number') throw new Error('当前不是数字阶段');
    const idx = p.hand.findIndex(c => c.id === action.cardId);
    if (idx < 0) throw new Error('手牌中没有这张牌');
    const card = p.hand[idx];
    if (card.type !== 'number') throw new Error('这不是数字牌');
    const cell = this.grid[action.cellIndex];
    if (!cell) throw new Error('格子不存在');
    if (cell.card) throw new Error('该格子已有数字牌');
    p.hand.splice(idx, 1);
    cell.card = { number: card.number, originalNumber: card.number, color: card.color, playedBy: playerId };
    this._log(`${p.name} 将 ${card.number}${COLOR_NAME[card.color]} 放入 (${cell.row+1},${cell.col+1})`);
    this._afterNumberAction();
  }

  _actDrawNumber(playerId) {
    const p = this._cur();
    if (p.id !== playerId) throw new Error('不是你的回合');
    if (this.phase !== 'number') throw new Error('当前不是数字阶段');
    this._giveNumber(p, 1);
    this._log(`${p.name} 摸了一张数字牌`);
    this._afterNumberAction();
  }

  _actPlayFunc(playerId, action) {
    const p = this._cur();
    if (p.id !== playerId) throw new Error('不是你的回合');
    if (this.phase !== 'func') throw new Error('当前不是功能牌阶段');
    if (this.responseWindow) throw new Error('正在等待否决响应');
    const idx = p.hand.findIndex(c => c.id === action.cardId);
    if (idx < 0) throw new Error('手牌中没有这张牌');
    const card = p.hand[idx];
    if (card.type !== 'func') throw new Error('这不是功能牌');
    if (card.funcType === 'veto') throw new Error('否决喵只能在响应时使用');
    this._validateTarget(card.funcType, action.target, playerId);
    p.hand.splice(idx, 1);
    this.publicFuncStack.push({ card, playedBy: playerId });
    if (this.publicFuncStack.length > 5) this.publicFuncStack.shift();
    this._log(`${p.name} 打出【${FUNC[card.funcType].name}】`);
    this.effectStack = [{ card, funcType: card.funcType, playerId, target: action.target }];
    this._openResponse();
  }

  _validateTarget(funcType, target, playerId) {
    const t = FUNC_TARGET[funcType];
    if (t === 'none') return;
    if (!target) throw new Error('缺少目标');
    if (t === 'cell') {
      const cell = this.grid[target.cellIndex];
      if (!cell) throw new Error('目标格子不存在');
      if ((funcType === 'shrink' || funcType === 'demolish') && !cell.card)
        throw new Error('该格子没有数字牌');
      
      // 【新增】变色喵和变小喵，不能对己方已放置的卡牌使用
      if ((funcType === 'colorChange' || funcType === 'shrink') && cell.card && cell.card.playedBy === playerId) {
        throw new Error('不能对自己拥有的格子使用该功能牌');
      }
    }
    if (t === 'player') {
      const tp = this._getPlayer(target.playerId);
      if (!tp) throw new Error('目标玩家不存在');
      if (tp.id === playerId) throw new Error('不能对自己使用');
      if (funcType === 'peekDiscard' && tp.hand.length === 0)
        throw new Error('目标玩家没有手牌');
    }
  }

  _openResponse() {
    const top = this.effectStack[this.effectStack.length - 1];
    
    const eligibleResponders = this.players.filter(p => 
      p.id !== top.playerId && 
      p.hand.some(c => c.type === 'func' && c.funcType === 'veto')
    );

    if (eligibleResponders.length === 0) {
      this._resolveEffect();
      return;
    }

    this._log('🛡️ 检测到有人持有否决喵，进入响应阶段');
    this.responseWindow = {
      deadline: Date.now() + this.config.responseTimeout,
      passed: new Set(),
      canRespond: eligibleResponders.map(p => p.id),
    };
    this.phase = 'respond';
  }

  _actPlayVeto(playerId, action) {
    if (!this.responseWindow) throw new Error('当前没有响应窗口');
    if (!this.responseWindow.canRespond.includes(playerId)) throw new Error('你现在不能使用否决喵');
    const p = this._getPlayer(playerId);
    const idx = p.hand.findIndex(c => c.id === action.cardId);
    if (idx < 0) throw new Error('手牌中没有这张牌');
    const card = p.hand[idx];
    if (card.type !== 'func' || card.funcType !== 'veto') throw new Error('这不是否决喵');
    p.hand.splice(idx, 1);
    this.publicFuncStack.push({ card, playedBy: playerId });
    if (this.publicFuncStack.length > 5) this.publicFuncStack.shift();
    this.effectStack.push({ card, funcType: 'veto', playerId });
    this._log(`${p.name} 打出【否决喵】`);
    this._openResponse();
  }

  _actPassVeto(playerId) {
    if (!this.responseWindow) throw new Error('当前没有响应窗口');
    this.responseWindow.passed.add(playerId);
    if (this.responseWindow.canRespond.every(id => this.responseWindow.passed.has(id)))
      this._resolveEffect();
  }

  tick() {
    if (this.responseWindow && Date.now() >= this.responseWindow.deadline) {
      this._resolveEffect();
      return true;
    }
    return false;
  }

  _resolveEffect() {
    const stack = this.effectStack;
    const vetoCount = stack.filter(e => e.funcType === 'veto').length;
    const negated = vetoCount % 2 === 1;
    const original = stack[0];
    this.effectStack = [];
    this.responseWindow = null;
    this.phase = 'func';
    if (negated) { this._log(`🛑【${FUNC[original.funcType].name}】被否决`); return; }
    this._applyEffect(original);
  }

  _applyEffect({ funcType, playerId, target }) {
    const p = this._getPlayer(playerId);
    switch (funcType) {
      case 'colorChange': {
        const cell = this.grid[target.cellIndex];
        const nc = COLORS[Math.floor(Math.random() * COLORS.length)];
        cell.color = nc;
        this._log(`格子 (${cell.row+1},${cell.col+1}) 变为${COLOR_NAME[nc]}色`);
        break;
      }
      case 'shrink': {
        const cell = this.grid[target.cellIndex];
        cell.card.number = 1;
        this._log(`格子 (${cell.row+1},${cell.col+1}) 数字变为 1`);
        break;
      }
      case 'skip': {
        const t = this._getPlayer(target.playerId);
        t.skipped = true;
        this._log(`${t.name} 下回合将跳过数字阶段`);
        break;
      }
      case 'freeze': {
        const t = this._getPlayer(target.playerId);
        t.frozen = true;
        this._log(`${t.name} 下回合将跳过功能牌阶段`);
        break;
      }
      case 'fortune': {
        this._giveNumber(p, 2);
        this._log(`${p.name} 获得两张数字牌`);
        break;
      }
      case 'bankrupt': {
        for (const pl of this.players) pl.hand = pl.hand.filter(c => c.type !== 'number');
        this._log('💸 破产喵：所有玩家丢弃全部数字牌');
        break;
      }
      case 'greedy': {
        this._giveFunc(p, 2);
        this.pending = { type: 'discard', playerId, mode: 'self', options: p.hand.map(c => ({ ...c })) };
        this._log(`${p.name} 获得两张功能牌，需弃一张手牌`);
        break;
      }
      case 'peekDiscard': {
        const t = this._getPlayer(target.playerId);
        if (t && t.hand.length > 0) {
          const peeked = shuffle(t.hand).slice(0, 3);
          this.pending = { type: 'discard', playerId, mode: 'peek', targetPlayerId: t.id, options: peeked.map(c => ({ ...c })) };
          this._log(`${p.name} 查看了 ${t.name} 的 ${peeked.length} 张手牌`);
        } else {
          this._log(`目标玩家没有手牌，过河拆喵无效果`);
        }
        break;
      }
      case 'grabFromPile': {
        if (!this.publicFuncStack.length) { this._log('公共区为空，顺手牵喵无效果'); break; }
        const i = Math.floor(Math.random() * this.publicFuncStack.length);
        const [entry] = this.publicFuncStack.splice(i, 1);
        const stolen = entry.card;
        if (p.hand.length < this.config.handLimit) {
          p.hand.push(stolen);
          this._log(`${p.name} 从公共区抽到【${FUNC[stolen.funcType].name}】`);
        } else this._log(`${p.name} 手牌已满，抽到的牌被废弃`);
        break;
      }
      case 'demolish': {
        const cell = this.grid[target.cellIndex];
        this._log(`💥 拆迁喵：格子 (${cell.row+1},${cell.col+1}) 数字牌被废弃`);
        cell.card = null;
        break;
      }
      case 'excited': {
        p.excited = true;
        this._log(`${p.name} 获得两轮数字阶段`);
        break;
      }
    }
  }

  _actChooseDiscard(playerId, action) {
    const pd = this.pending;
    if (!pd || pd.playerId !== playerId) throw new Error('没有待处理的弃牌');
    
    const p = this._getPlayer(playerId);
    let discardedName = '';

    if (pd.mode === 'self') {
      const i = p.hand.findIndex(c => c.id === action.cardId);
      if (i >= 0) {
        const card = p.hand.splice(i, 1)[0];
        discardedName = card.type === 'number' ? `${card.number}${COLOR_NAME[card.color]}` : FUNC[card.funcType].name;
        this._log(`${p.name} 弃掉了手牌中的【${discardedName}】`);
      } else {
        throw new Error('手牌中没有这张牌');
      }
    } else {
      const t = this._getPlayer(pd.targetPlayerId);
      if (!t) {
        this.pending = null;
        throw new Error('目标玩家已离线');
      }
      
      const i = t.hand.findIndex(c => c.id === action.cardId);
      if (i >= 0) {
        const card = t.hand.splice(i, 1)[0];
        discardedName = card.type === 'number' ? `${card.number}${COLOR_NAME[card.color]}` : FUNC[card.funcType].name;
        this._log(`${p.name} 查看了 ${t.name} 的手牌，并弃掉了【${discardedName}】`);
      } else {
        this.pending = null;
        throw new Error('目标玩家没有这张手牌，可能已被丢弃');
      }
    }
    this.pending = null;
  }

  _actEndFunc(playerId) {
    const p = this._cur();
    if (p.id !== playerId) throw new Error('不是你的回合');
    if (this.phase !== 'func') throw new Error('当前不是功能牌阶段');
    if (this.responseWindow) throw new Error('正在等待否决响应');
    this._log(`${p.name} 结束功能牌阶段`);
    this._enterNumberPhase();
  }

  getViewFor(playerId) {
    const currentScores = this.getScores(); 
    const view = {
      state: this.state, phase: this.phase, turnNumber: this.turnNumber,
      currentPlayer: this._cur() ? this._cur().id : null,
      rows: this.config.rows, cols: this.config.cols,
      grid: this.grid.map(c => ({
        index: c.index, row: c.row, col: c.col, color: c.color,
        card: c.card ? { ...c.card } : null,
      })),
      players: this.players.map(p => ({
        id: p.id, name: p.name, icon: p.icon, seat: p.seat,
        handCount: p.hand.length, skipped: p.skipped, frozen: p.frozen, excited: p.excited,
        hand: p.id === playerId ? p.hand : null,
        score: currentScores[p.id] || 0 
      })),
      numberDeckCount: this.numberDeck.length,
      funcDeckCount: this.funcDeck.length,
      publicFuncStack: this.publicFuncStack.map(e => ({ card: e.card, playedBy: e.playedBy })),
      responseWindow: this.responseWindow ? {
        deadline: this.responseWindow.deadline,
        canRespond: this.responseWindow.canRespond,
        passed: [...this.responseWindow.passed],
        stack: this.effectStack.map(e => ({ funcType: e.funcType, playerId: e.playerId })),
      } : null,
      pending: null,
      log: this.log.slice(-30),
      finalScores: this.finalScores,
    };
    if (this.pending) {
      if (this.pending.playerId === playerId) {
        view.pending = {
          playerId: this.pending.playerId,
          type: this.pending.type, mode: this.pending.mode,
          options: this.pending.options.map(c => ({ ...c })),
          targetPlayerId: this.pending.targetPlayerId,
        };
      } else {
        view.pending = { playerId: this.pending.playerId, type: this.pending.type };
      }
    }
    return view;
  }
}

/* ============ 服务器与房间 ============ */
const app = express();
app.use(express.static(path.join(__dirname, 'public')));
const server = http.createServer(app);
const io = new Server(server);
const rooms = new Map();
let seq = 0;

io.on('connection', (socket) => {
  let joinedRoom = null;
  let myId = null;

  socket.on('join', ({ roomId, name, icon }) => {
    roomId = (roomId || 'main').trim().slice(0, 20);
    name = (name || '玩家').trim().slice(0, 12);
    icon = ICONS.includes(icon) ? icon : ICONS[0];

    let room = rooms.get(roomId);
    const ROOM_TIMEOUT = 2 * 60 * 60 * 1000;
    if (room) {
      const isTimeout = Date.now() - room.createdAt > ROOM_TIMEOUT;
      const isEnded = room.engine && room.engine.state === 'ended';
      if (isTimeout || isEnded) {
        rooms.delete(roomId);
        room = null;
      }
    }

    if (!room) { 
      room = { id: roomId, players: [], engine: null, hostId: null, createdAt: Date.now() }; 
      rooms.set(roomId, room); 
    }
    
    if (room.engine && room.engine.state === 'playing') return socket.emit('err', '游戏已开始，无法中途加入');
    if (room.players.length >= 4) return socket.emit('err', '房间已满（4人上限）');

    const pid = 'u' + (++seq);
    room.players.push({ id: pid, name, icon, socketId: socket.id });
    if (!room.hostId) room.hostId = pid;
    joinedRoom = roomId; myId = pid;
    socket.join(roomId);
    socket.emit('joined', { playerId: pid, roomId, icons: ICONS });
    broadcast(room);
  });

  socket.on('start', () => {
    const room = rooms.get(joinedRoom);
    if (!room || room.hostId !== myId) return;
    if (room.players.length < 2) return socket.emit('err', '至少需要 2 人才能开始');
    if (room.engine && room.engine.state === 'playing') return;
    room.engine = new GameEngine(room.players.map(p => ({ id: p.id, name: p.name, icon: p.icon })));
    room.engine.start();
    broadcast(room);
  });

  socket.on('action', (action) => {
    const room = rooms.get(joinedRoom);
    if (!room || !room.engine) return;
    try {
      room.engine.handleAction(myId, action);
      broadcast(room);
    } catch (e) {
      socket.emit('err', e.message || '操作失败');
    }
  });

  socket.on('disconnect', () => {
    const room = rooms.get(joinedRoom);
    if (!room) return;
    if (!room.engine || room.engine.state !== 'playing') {
      room.players = room.players.filter(p => p.id !== myId);
      if (!room.players.length) return rooms.delete(joinedRoom);
      if (room.hostId === myId) room.hostId = room.players[0].id;
      broadcast(room);
    }
  });
});

function broadcast(room) {
  if (room.engine) {
    for (const p of room.players) {
      const s = io.sockets.sockets.get(p.socketId);
      if (s) s.emit('state', room.engine.getViewFor(p.id));
    }
  } else {
    io.to(room.id).emit('lobby', {
      roomId: room.id,
      players: room.players.map(p => ({ id: p.id, name: p.name, icon: p.icon })),
      hostId: room.hostId,
    });
  }
}

setInterval(() => {
  for (const [id, room] of rooms.entries()) {
    if (room.engine && room.engine.tick()) broadcast(room);
    if (room.players.length === 0 || Date.now() - room.createdAt > 2 * 60 * 60 * 1000) {
      rooms.delete(id);
    }
  }
}, 1000);

const PORT = process.env.PORT || 3000;
server.listen(PORT, '0.0.0.0', () => {
  console.log(`🐱 喵喵牌服务器：http://localhost:${PORT}`);
});