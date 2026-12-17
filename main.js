// 桌面宠物主进程：严格照搬 PAGE-19 原 HTML 的渲染参数，透明窗口、鼠标穿透
// 跨平台：Windows 走 koffi/Win32；macOS 走 osascript（辅助功能）查询飞书窗口，层级跟随降级为不置顶
const { app, BrowserWindow, screen, globalShortcut, Notification, session } = require('electron');
const path = require('path');
const fs = require('fs');
const { spawn } = require('child_process');
const { pipeline } = require('stream/promises');
const koffi = require('koffi');
const IS_WIN = process.platform === 'win32';
const IS_MAC = process.platform === 'darwin';

// 单实例锁：重复双击 exe 不会弹出第二只鸟（第二个实例直接退出，已有实例继续运行）
// 没有这把锁，双击多次 = 屏幕上多条鸟 + 各自的气泡，看起来就是「重复显示多个」
const gotLock = app.requestSingleInstanceLock();
if (!gotLock) {
  app.quit();
} else {
  app.on('second-instance', () => {
    if (mainWin && !mainWin.isDestroyed()) mainWin.show();
  });
}

// 给无边框窗口一个内部标题，便于 FindWindowW 拿句柄（不显示，仅用于 Z 顺序控制）
const PET_TITLE = '__WittyBirdPet__';

// 横条：原 PAGE-19 舞台 1280 缩放 0.5，窗口只裁头到胸口（640x64），贴底居中
const H_W = 640, H_H = 64;
// 竖条：整条横幅旋转90°贴侧边，窗口 64x640
//   贴左侧 rotate(90deg)（头朝右），贴右侧 rotate(-90deg)（头朝左）
const V_W = 64, V_H = 640;
const MODES = ['h', 'left', 'right', 'feishu'];  // Ctrl+P 循环四态
let modeIdx = 3;   // 启动默认飞书态（用户指定）
let mainWin = null;
let followTimer = null;

// —— Win32 API：找飞书窗口并取矩形（koffi 纯 JS FFI，无需编译；仅 Windows 初始化）——
let user32 = null, FindWindowW = null, GetWindowRect = null, IsIconic = null,
    IsWindowVisible = null, GetWindow = null, SetWindowPos = null;
const GW_HWNDPREV = 3;                       // 取 Z 顺序中「前面」（更靠上）的窗口
const SWP_NOSIZE_MOVE_NOACTIVATE = 0x1 | 0x2 | 0x10;  // 只调层级，不动位置尺寸、不抢焦点
let rectBuf = Buffer.alloc(16);
if (IS_WIN) {
  user32 = koffi.load('user32.dll');
  FindWindowW = user32.func('void* FindWindowW(str16, str16)');
  GetWindowRect = user32.func('bool GetWindowRect(void*, void*)');
  IsIconic = user32.func('bool IsIconic(void*)');
  IsWindowVisible = user32.func('bool IsWindowVisible(void*)');
  GetWindow = user32.func('void* GetWindow(void*, uint)');
  SetWindowPos = user32.func('bool SetWindowPos(void*, void*, int, int, int, int, uint)');
  rectBuf = Buffer.alloc(16);
}

// macOS：用 osascript（System Events）查飞书窗口 {position, size}——需在
// 系统设置 -> 隐私与安全 -> 辅助功能 中给本应用授权，未授权时查询失败返回 null
function feishuRectMac() {
  try {
    const { execFileSync } = require('child_process');
    for (const proc of ['Feishu', 'Lark']) {       // 飞书国内版/Lark 国际版进程名不同，逐一尝试
      try {
        const out = execFileSync('osascript', ['-e',
          `tell application "System Events" to tell (first process whose name is "${proc}") to get {position, size} of front window`],
          { encoding: 'utf8', timeout: 800 });
        const m = out.trim().split(',').map(s => parseInt(s.trim(), 10));
        // macOS 返回逻辑点坐标（points），与 Electron setBounds 的逻辑坐标同系，无需 DPI 换算
        if (m.length === 4 && m.every(Number.isFinite) && m[2] > 0 && m[3] > 0)
          return { hwnd: null, x: m[0], y: m[1], w: m[2], h: m[3] };
      } catch (e) { /* 该进程名不存在或未授权，试下一个 */ }
    }
  } catch (e) { /* osascript 不可用 */ }
  return null;
}

// 取飞书窗口矩形：y 就是窗口最顶端（贴窗口上边缘）；返回 null 表示不可跟随
function feishuRect() {
  if (!IS_WIN) return feishuRectMac();
  const hwnd = FindWindowW(null, '飞书');
  if (!hwnd || !IsWindowVisible(hwnd) || IsIconic(hwnd)) return null;
  if (!GetWindowRect(hwnd, rectBuf)) return null;
  const left = rectBuf.readInt32LE(0), top = rectBuf.readInt32LE(4);
  const right = rectBuf.readInt32LE(8), bottom = rectBuf.readInt32LE(12);
  return { hwnd, x: left, y: top, w: right - left, h: bottom - top };
}

// 把宠物放到「飞书前面一层」：不置顶，飞书被别的窗口盖住时宠物也一起被盖住
// 实测语义（Windows）：SetWindowPos(目标, 参考) 把目标放在参考的「后面」（Z 顺序更靠下）
// 所以要取飞书的前一个窗口作为参考，宠物插到它后面 = 正好在飞书上方
// macOS 没有 InsertAfter 语义：跟随位置但不强控层级（no-op），见交付说明
function placeAboveFeishu(win, feishuHwnd) {
  if (!IS_WIN) return;
  const petHwnd = FindWindowW(null, PET_TITLE);
  if (!petHwnd) return;
  const above = GetWindow(feishuHwnd, GW_HWNDPREV);
  // 飞书前面没有窗口时 above 为 NULL，传 NULL 等价于 HWND_TOP（置于普通窗口顶层）
  SetWindowPos(petHwnd, above || null, 0, 0, 0, 0, SWP_NOSIZE_MOVE_NOACTIVATE);
}

// macOS：飞书进程是否在运行（pgrep 不需要辅助功能权限，用于区分「未授权」与「没开飞书」）
function macFeishuRunning() {
  try {
    const { execFileSync } = require('child_process');
    execFileSync('pgrep', ['-x', 'Feishu'], { timeout: 500 });
    return true;
  } catch (e) {
    try {
      const { execFileSync } = require('child_process');
      execFileSync('pgrep', ['-x', 'Lark'], { timeout: 500 });
      return true;
    } catch (e2) { return false; }
  }
}

let macA11yPrompted = false;   // 授权引导每次启动只弹一次
// macOS 未授权降级：宠物贴屏幕顶部居中（不跟飞书窗口但功能可用），
// 并一键直达授权面板——授权后无需重启，下一个轮询周期自动升级为真跟随
function followScreenTopFallback(win) {
  const area = screen.getPrimaryDisplay().workArea;
  win.show();
  const h = bubbleExpanded ? bubbleExpandedH : H_H;
  win.setBounds({ x: Math.round(area.x + (area.width - H_W) / 2), y: area.y, width: H_W, height: h });
  if (!macA11yPrompted) {
    macA11yPrompted = true;
    try {
      spawn('open', ['x-apple.systempreferences:com.apple.preference.security?Privacy_Accessibility'], { detached: true });
    } catch (e) { /* 引导失败不影响降级运行 */ }
    new Notification({
      title: 'WittyBird 待机宠物',
      body: '在左侧列表勾选本应用（授权辅助功能）后，小鸟即可跟随飞书窗口；不授权也能用，小鸟固定在屏幕顶部',
      silent: true,
    }).show();
  }
}

// 把宠物贴到飞书窗口顶端：横条底边对齐窗口上沿，鸟「站在」窗口顶上，
// 整体悬在窗口外侧上方，不遮挡飞书的标题栏和内容
function followFeishu(win) {
  const r = feishuRect();
  if (!r || r.w <= 0) {
    // macOS：飞书开着但辅助功能未授权 -> 降级贴屏幕顶（不授权也能用）
    if (IS_MAC && macFeishuRunning()) { followScreenTopFallback(win); return; }
    if (bubbleSession) cleanupBubble();  // 气泡显示中飞书最小化 -> 走统一清理缩回
    win.hide();              // 飞书最小化/关闭 -> 隐藏宠物，避免飘在屏幕角落
    return;
  }
  win.show();
  // Win32 GetWindowRect 返回物理像素，Electron setBounds 要逻辑坐标，必须按 DPI 换算
  const scale = screen.getPrimaryDisplay().scaleFactor || 1;
  const lx = r.x / scale, ly = r.y / scale, lw = r.w / scale;
  const x = Math.round(lx + (lw - H_W) / 2);   // 飞书窗口水平居中（逻辑坐标）
  // 底边对齐窗口顶边：宠物顶 = 窗口顶 - 宠物高；窗口贴近屏幕顶时兜底不越出屏幕
  // 气泡扩窗期间维持扩出高度（底边仍贴飞书顶，鸟带纹丝不动），100ms 轮询持续重贴层级
  const h = bubbleExpanded ? bubbleExpandedH : H_H;
  const y = Math.round(Math.max(0, ly - h));
  win.setBounds({ x, y, width: H_W, height: h });
  placeAboveFeishu(win, r.hwnd);                // 先定位置，再调层级，避免被 setBounds 顶回上层
}

// 启动/停止跟随定时器（只在飞书态运行）
function setFollow(win, on) {
  if (followTimer) { clearInterval(followTimer); followTimer = null; }
  if (on) {
    followFeishu(win);
    followTimer = setInterval(() => followFeishu(win), 100);  // 100ms 轮询，跟手不卡顿
  }
}

// 按当前模式设窗口位置/尺寸，并把模式写给渲染层用于选择旋转方向
function applyMode(win) {
  const mode = MODES[modeIdx];
  // 飞书态退出置顶，交给 SetWindowPos 跟随飞书层级；其余三态仍需置顶才能贴在桌面/屏幕边缘
  win.setAlwaysOnTop(mode !== 'feishu');
  setFollow(win, mode === 'feishu');   // 非飞书态停轮询；切换时先恢复显示
  if (mode !== 'feishu') win.show();

  const area = screen.getPrimaryDisplay().workArea;
  let x, y, w, h;
  if (mode === 'h' || mode === 'feishu') {
    w = H_W; h = H_H;
    if (mode === 'h') {
      x = Math.round(area.x + (area.width - w) / 2);
      y = area.y + area.height - h;
    }
  } else {
    w = V_W; h = V_H;
    x = mode === 'left' ? area.x : area.x + area.width - w;
    y = Math.round(area.y + (area.height - h) / 2);
  }
  if (mode !== 'feishu') win.setBounds({ x, y, width: w, height: h });

  // 飞书态是横条不旋转，等价于 'h'；其余按模式选旋转方向
  const renderMode = mode === 'feishu' ? 'h' : mode;
  win.webContents.executeJavaScript(`document.body.dataset.mode='${renderMode}'`).catch(() => {});
}

// ===================== 整点台词气泡（每小时随机一只鸟说一句话） =====================
// 方案：单窗口扩窗——气泡与鸟同住现有窗口，显示期间临时扩窗约 8.3s 后缩回。
// 所有定时器挂在会话对象上统一 cleanup；feishu 态每次 setBounds 后重跑 placeAboveFeishu（层级红线）。
const LINES = [
  'YoudooBox有45款游戏啦！',
  '波哥很帅！',
  '记得每天【点赞转发】官号推文！',
  '我们是哪个游戏的主角？',
  '谁是乐乐？',
  '谁是闹闹？',
  '谁是皮皮？',
  '谁是聪聪？',
  '奥特曼你玩了吗？超屌的！',
  '愿望喵喵叠叠乐真好玩！',
  '奇妙萌可之闪耀流星很火爆呢！',
  '小猪佩奇什么时候上呀？',
  '小马宝莉什么时候上呀？',
  '考考你！《墨韵寻诗》收录了几首古诗？',
  '光能守护者开一枪，我们剩几只？',
  'b-i-r-d？还是多玩玩《悦动英语单词》吧！',
  '我能去《绿野箭踪》当群演吗？',
  '《悦钓时光》能支持我们一起钓吗？',
  '《客厅运动会》是最多人玩的游戏！',
  '别盯着飞书了，玩玩《律动达人》吧！',
  '一天一把《凯斯节奏》你也能拿SSS。',
  '今天《网球大师》明天《冠军乒乓》！',
  '《萝卜蹲》完小鸡炖~蘑菇！',
  '《森林树乐园》里有几只小鸟？',
  '我要开《体感卡丁车》！',
];
const BIRD_X = [128, 256, 384, 512];      // 四只鸟中心 x（逻辑px，h/feishu 态窗口坐标）
const BIRD_COLORS = ['#F7A831', '#7EC26E', '#5B8FD9', '#9B7ED9'];  // role1-4 主色
const EXP_H = 150;                        // h/feishu 态扩窗高度（64 + 86 向上扩）
const SIDE_W = 320;                       // left/right 态扩窗宽（64 + 256 向内扩）
const SHOW_MS = 8000;                     // 气泡停留时长
const LEAVE_MS = 320;                     // 出场动画时长
const EXPAND_SETTLE = 120;                // 扩窗完成到注入 DOM 的小间隔（裁定3 防裁切）
let bubbleSession = null;                 // 当前会话（持有全部定时器，统一 cleanup）
let bubbleExpanded = false;               // feishu 态扩窗中（followFeishu 按扩出高度维持）
let bubbleExpandedH = EXP_H;              // feishu 态扩窗高度（越顶降级时 = 飞书顶 y）
let lastBubbleBird = -1;                  // 上一轮说话的鸟（本轮排除）
let lineBag = [];                         // 台词洗牌袋
let lastTriggerHour = -1;                 // 哨兵：本小时已触发
let lastModeSwitchAt = 0;                 // 切模式后 2s 内不触发

// 台词洗牌袋：25 条洗乱依次抽，抽尽重洗
function drawLine() {
  if (!lineBag.length) {
    lineBag = LINES.slice();
    for (let i = lineBag.length - 1; i > 0; i--) {
      const j = Math.floor(Math.random() * (i + 1));
      [lineBag[i], lineBag[j]] = [lineBag[j], lineBag[i]];
    }
  }
  return lineBag.pop();
}

// 说话鸟：4 选 1 但排除上一轮（其余 3 只随机）
function pickBird() {
  const pool = [0, 1, 2, 3].filter(i => i !== lastBubbleBird);
  const bird = pool[Math.floor(Math.random() * pool.length)];
  lastBubbleBird = bird;
  return bird;
}

// 层级红线：feishu 态任何 setBounds 之后重跑 placeAboveFeishu
function repositionAboveFeishu() {
  const r = feishuRect();
  if (r) placeAboveFeishu(mainWin, r.hwnd);
}

// feishu 态扩窗计划：正常向上扩 86；飞书贴近屏幕顶时越顶降级（compact 单行 32px），
// 头顶空间连单行都放不下时返回 null（跳过本轮）
function feishuExpandPlan(r) {
  const scale = screen.getPrimaryDisplay().scaleFactor || 1;
  const lx = r.x / scale, ly = r.y / scale, lw = r.w / scale;
  const x = Math.round(lx + (lw - H_W) / 2);
  if (ly >= EXP_H) return { x, y: Math.round(ly - EXP_H), h: EXP_H, shift: EXP_H - H_H, compact: false };
  if (ly >= H_H + 44) {   // 越顶降级：窗口顶贴屏幕顶，气泡区 = ly-64，用 compact 单行
    return { x, y: 0, h: ly, shift: ly - H_H, compact: true };
  }
  return null;
}

// 扩窗：返回是否 compact（null = 失败/跳过）。
// 顺序（裁定2/3）：先给渲染层打扩窗标记（鸟带位移）-> setBounds -> feishu 态重贴层级 -> 校验兜底。
async function expandForBubble(mode) {
  const before = mainWin.getBounds();
  let expect, shift = EXP_H - H_H, compact = false;
  if (mode === 'h') {
    // 底边不动、向上扩 86
    expect = { x: before.x, y: before.y - (EXP_H - H_H), width: H_W, height: EXP_H };
  } else if (mode === 'left') {
    // 左缘不动、向内扩（鸟带贴左缘，#stage 无需位移）
    expect = { x: before.x, y: before.y, width: SIDE_W, height: V_H };
  } else if (mode === 'right') {
    // 右缘不动、向左扩（#stage 右移 256 保持鸟带贴屏幕右缘）
    const area = screen.getPrimaryDisplay().workArea;
    expect = { x: area.x + area.width - SIDE_W, y: before.y, width: SIDE_W, height: V_H };
  } else {
    const r = feishuRect();
    if (!r) return null;
    const plan = feishuExpandPlan(r);
    if (!plan) return null;
    expect = { x: plan.x, y: plan.y, width: H_W, height: plan.h };
    shift = plan.shift; compact = plan.compact;
  }
  try {
    await mainWin.webContents.executeJavaScript(`setBubbleExpanded(true, ${shift})`);
  } catch (e) { return null; }
  if (mode === 'feishu') { bubbleExpanded = true; bubbleExpandedH = expect.height; }
  mainWin.setBounds(expect);
  if (mode === 'feishu') repositionAboveFeishu();
  // 兜底：getBounds 校验，不一致重试 1 次，仍失败返回 null（调用方恢复并跳过本轮）
  const match = (b) => Math.abs(b.x - expect.x) <= 2 && Math.abs(b.y - expect.y) <= 2 &&
                      b.width === expect.width && b.height === expect.height;
  if (!match(mainWin.getBounds())) {
    mainWin.setBounds(expect);
    if (mode === 'feishu') repositionAboveFeishu();
  }
  if (!match(mainWin.getBounds())) return null;
  return compact;
}

// 统一清理：移除气泡 DOM + 撤扩窗标记 -> 再缩回基础尺寸（feishu 态缩回后重贴层级）
// bubbleRestoreDone 记录「缩回真正落地」的 promise：下一次扩窗前必须等它完成，
// 否则 Alt+\ 连按时旧气泡的移除与新气泡的注入乱序，会出现多气泡或气泡闪没
let bubbleRestoreDone = null;
function abortSession(s) {
  s.timers.forEach(clearTimeout);
  bubbleSession = null;
  bubbleExpanded = false;
  const restore = () => { restoreBaseBounds(); bubbleRestoreDone = null; };
  if (mainWin && !mainWin.isDestroyed()) {
    bubbleRestoreDone = mainWin.webContents.executeJavaScript('hideBubbleNow(); setBubbleExpanded(false);')
      .then(restore, restore);
  } else {
    bubbleRestoreDone = null;
    restore();
  }
}
function cleanupBubble() { if (bubbleSession) abortSession(bubbleSession); }

// 缩回基础尺寸：feishu 态经 followFeishu 立即落位（顺带重贴层级），其余走 applyMode
function restoreBaseBounds() {
  if (!mainWin || mainWin.isDestroyed()) return;
  if (MODES[modeIdx] === 'feishu') setFollow(mainWin, true);
  else applyMode(mainWin);
}

// 触发一轮气泡：默认随机鸟 + 洗牌袋台词，扩窗 -> 注入 DOM -> 停留 -> 出场 320ms -> 清理缩回
// opts: { line?: string, duration?: number, force?: boolean, bird?: number }
//   line/duration 供固定文案场景（每日打卡提醒）；force=true 时打断当前气泡强制重播
async function triggerBubble(opts = {}) {
  if (bubbleSession) {
    if (!opts.force) return;      // 常规触发显示中直接跳过；打卡提醒走 force 打断
    cleanupBubble();
    await new Promise(res => setTimeout(res, 60));
    if (bubbleRestoreDone) await bubbleRestoreDone;   // 等旧气泡移除+窗口缩回真正落地，消除竞态
  }
  const mode = MODES[modeIdx];
  if (Date.now() - lastModeSwitchAt < 2000) return;   // 切模式后 2s 内不触发
  if (!mainWin || mainWin.isDestroyed()) return;
  if (mode === 'feishu' && !feishuRect()) return;     // 飞书最小化/关闭 -> 跳过本轮
  if (!mainWin.isVisible()) return;                   // 宠物不可见 -> 跳过本轮

  const bird = opts.bird !== undefined ? (lastBubbleBird = opts.bird) : pickBird();
  const line = opts.line || drawLine();               // 指定文案优先（打卡提醒），否则洗牌袋
  const showMs = Math.max(1000, opts.duration || SHOW_MS);
  const s = { timers: [] };
  bubbleSession = s;
  const dead = () => bubbleSession !== s;

  const compact = await expandForBubble(mode);
  if (dead() || compact === null) { abortSession(s); return; }  // 扩窗失败/中断：恢复并跳过本轮

  // 裁定3：扩窗完成后再注入气泡 DOM（小停一拍），避免在 64px 基础窗口里被裁切
  await new Promise(res => s.timers.push(setTimeout(res, EXPAND_SETTLE)));
  if (dead()) { abortSession(s); return; }

  const payload = {
    mode, bird,
    color: BIRD_COLORS[bird],
    text: line,
    variant: compact ? 'wb-bubble--compact' : '',
    // 鸟中心 x 钳制 [140,500]：气泡最宽 264px（最长台词单行），中心在此范围内保证不出窗口
    ax: Math.min(500, Math.max(140, BIRD_X[bird])),
  };
  mainWin.webContents.executeJavaScript(`showBubble(${JSON.stringify(payload)})`)
    .then(() => console.log('[bubble] showBubble injected ok, payload =', JSON.stringify(payload)))
    .catch(e => console.error('[bubble] showBubble FAILED:', e.message));

  s.timers.push(setTimeout(() => {
    if (dead()) return;
    mainWin.webContents.executeJavaScript('leaveBubble()').catch(() => {});
  }, showMs));
  s.timers.push(setTimeout(() => { if (!dead()) cleanupBubble(); }, showMs + LEAVE_MS));
}

// 便携版增强：首次运行在桌面创建快捷方式（图标随 exe），方便下次双击启动
// portable 单文件 exe 双击时会解压到 Temp 运行，process.execPath 是临时副本；
// electron-builder 会把【原始 exe 的真实路径】通过 PORTABLE_EXECUTABLE_FILE 环境变量传进来，
// 快捷方式必须指向原始路径才是活链，否则下次启动路径变了就成死链
// 注意：不做开机自启（用户指定）；原始 exe 请放在固定目录，移动后需删掉桌面快捷方式重开一次
function ensureDesktopShortcut() {
  if (!IS_WIN) return;    // macOS 的 .app 本身即启动单元，无需快捷方式
  try {
    // 原始 exe 路径：portable 运行时由 SFX 注入；直接跑 win-unpacked 时回退 process.execPath
    const origExe = process.env.PORTABLE_EXECUTABLE_FILE || process.execPath;
    const origDir = process.env.PORTABLE_EXECUTABLE_DIR || path.dirname(process.execPath);
    if (/\\Temp\\/i.test(origExe) && !process.env.PORTABLE_EXECUTABLE_FILE) return; // 无原始路径可指则跳过
    const desktop = app.getPath('desktop');
    const lnk = path.join(desktop, 'WittyBird.lnk');
    const legacyLnk = path.join(desktop, 'WittyBird待机宠物.lnk');   // 旧版中文命名，升级时清理
    if (fs.existsSync(legacyLnk)) { fs.unlinkSync(legacyLnk); console.log('[setup] removed legacy shortcut:', legacyLnk); }
    if (fs.existsSync(lnk)) return;          // 已有则不再创建
    const q = s => s.replace(/'/g, "''");    // PowerShell 单引号转义
    const ps = `$ws = New-Object -ComObject WScript.Shell;` +
      ` $s = $ws.CreateShortcut('${q(lnk)}');` +
      ` $s.TargetPath = '${q(origExe)}';` +
      ` $s.WorkingDirectory = '${q(origDir)}';` +
      ` $s.Save()`;
    spawn('powershell', ['-NoProfile', '-ExecutionPolicy', 'Bypass', '-Command', ps],
      { windowsHide: true, stdio: 'ignore' });
    console.log('[setup] desktop shortcut created:', lnk, '->', origExe);
  } catch (e) { console.error('[setup] shortcut failed:', e.message); }  // 失败不影响主功能
}

function createWindow() {
  const area = screen.getPrimaryDisplay().workArea;
  mainWin = new BrowserWindow({
    width: H_W,
    height: H_H,
    x: Math.round(area.x + (area.width - H_W) / 2),
    y: area.y + area.height - H_H,
    transparent: true,
    frame: false,
    movable: false,
    focusable: false,
    hasShadow: false,
    alwaysOnTop: true,
    skipTaskbar: true,
    webPreferences: { nodeIntegration: false, contextIsolation: true },
  });
  mainWin.setTitle(PET_TITLE);          // 无边框窗口不显示标题，仅用于 Win32 查找句柄
  mainWin.loadFile(path.join(__dirname, 'index.html'), {
    query: { t: String(Date.now()) },   // 时间戳绕开 file:// 缓存：改了页面代码重启必须生效（实测踩坑）
  });
  mainWin.setIgnoreMouseEvents(true);   // 鼠标穿透
  mainWin.webContents.on('did-finish-load', () => {
    // 按当前模式写渲染层朝向（不能写死 'h'：applyMode 在页面加载完成前排队的 executeJavaScript
    // 会被本回调后执行的 'h' 覆盖，导致 right/left 态启动时渲染成横条布局——实测踩中的竞态）
    const renderMode = MODES[modeIdx] === 'feishu' ? 'h' : MODES[modeIdx];
    mainWin.webContents.executeJavaScript(`document.body.dataset.mode='${renderMode}'`).catch(() => {});
  });
}

app.whenReady().then(async () => {
  if (IS_MAC && app.dock) app.dock.hide();   // macOS：不在 Dock 显示图标（与 Win 侧 skipTaskbar 对齐）
  await session.defaultSession.clearCache(); // file:// 页面会命中 Chromium 磁盘缓存，清掉保证改版即生效（实测踩坑）
  createWindow();
  ensureDesktopShortcut();                    // 首次运行建桌面快捷方式（不做开机自启）
  applyMode(mainWin);   // 应用初始模式
  // 穿透窗口没有可见关闭入口，全局快捷键是唯一不干扰视觉的退出方式
  if (!globalShortcut.register('Ctrl+Alt+Q', () => app.quit()))
    console.error('快捷键 Ctrl+Alt+Q 注册失败（可能已被占用）');
  // Ctrl+P 循环：横条 -> 贴左 -> 贴右 -> 飞书顶端 -> 横条
  // Ctrl+P 可能被其他程序的全局快捷键占用（实测错误 1409），失败时自动回退备选键
  const cycleMode = () => {
    console.log('[cycle] shortcut fired, from', MODES[modeIdx], '-> to', MODES[(modeIdx + 1) % MODES.length]);
    cleanupBubble();                    // 气泡显示中切模式：先清理缩回，再切换
    lastModeSwitchAt = Date.now();      // 切模式后 2s 内不触发气泡
    modeIdx = (modeIdx + 1) % MODES.length;
    applyMode(mainWin);
  };
  const CYCLE_KEYS = ['Ctrl+P', 'Ctrl+Alt+P', 'Ctrl+Shift+P'];
  let cycleKey = null;
  for (const key of CYCLE_KEYS) {
    if (globalShortcut.register(key, cycleMode)) { cycleKey = key; break; }
  }
  if (!cycleKey) console.error('切换快捷键注册全部失败（Ctrl+P / Ctrl+Alt+P / Ctrl+Shift+P 均被占用）');
  else console.log('[cycle] registered shortcut =', cycleKey);
  // Ctrl+P 被占用而回退时，用系统通知告知实际生效的按键
  if (cycleKey && cycleKey !== 'Ctrl+P') {
    new Notification({
      title: 'WittyBird 待机宠物',
      body: `Ctrl+P 已被其他程序占用，切换快捷键改为 ${cycleKey}`,
      silent: true,
    }).show();
  }
  // —— 调度：每日 09:50 打卡提醒（固定文案 10s，优先于整点）+ 整点随机播报 ——
  const CHECKIN_LINE = '抓紧【打卡】，最后10分钟！';
  const CHECKIN_MS = 10000;                 // 用户要求持续 10 秒
  let lastCheckinKey = '';                  // 哨兵：当天打卡提醒已触发（本地日期）
  setInterval(() => {
    const now = new Date();
    const dayKey = `${now.getFullYear()}-${now.getMonth() + 1}-${now.getDate()}`;
    // 每日 09:50 打卡提醒：force 打断当前气泡（提醒优先级最高），固定文案持续 10 秒
    if (now.getHours() === 9 && now.getMinutes() === 50 && lastCheckinKey !== dayKey) {
      lastCheckinKey = dayKey;
      triggerBubble({ line: CHECKIN_LINE, duration: CHECKIN_MS, force: true });
      return;
    }
    if (now.getMinutes() !== 0) return;   // 整点随机播报（每 30s 检查，避免休眠唤醒漂移）
    const hr = now.getHours();
    if (lastTriggerHour === hr) return;   // 哨兵：本小时已触发过
    lastTriggerHour = hr;
    triggerBubble();
  }, 30000);
  // Alt+\ 随机播一条对话：气泡显示中连按 -> 清旧会话缩回，稍候完整重播（复用已验证路径，
  // 不引入"显示中换内容"的新分支；重播的新入场动画也让"又冒一句话"更有卡通感）
  const talkNow = () => {
    if (bubbleSession) { cleanupBubble(); setTimeout(() => triggerBubble(), 60); }
    else triggerBubble();
  };
  const TALK_KEYS = ['Alt+\\', 'Ctrl+\\'];
  let talkKey = null;
  for (const key of TALK_KEYS) {
    if (globalShortcut.register(key, talkNow)) { talkKey = key; break; }
  }
  if (!talkKey) console.error('对话快捷键注册全部失败（Alt+\\ / Ctrl+\\ 均被占用）');
  else console.log('[talk] registered shortcut =', talkKey);
  if (talkKey && talkKey !== 'Alt+\\') {
    new Notification({
      title: 'WittyBird 待机宠物',
      body: `Alt+\\ 已被其他程序占用，对话快捷键改为 ${talkKey}`,
      silent: true,
    }).show();
  }
  // 演示钩子（验收用，默认关闭）：WB_BUBBLE_DEMO=1 启动 5s 播一次随机对话；
  // WB_CHECKIN_DEMO=1 启动 8s 模拟一次打卡提醒（不依赖系统时间到 9:50）
  if (process.env.WB_BUBBLE_DEMO === '1') {
    setTimeout(() => { console.log('[bubble] demo trigger'); triggerBubble(); }, 5000);
  }
  if (process.env.WB_CHECKIN_DEMO === '1') {
    setTimeout(() => { console.log('[bubble] checkin demo trigger'); triggerBubble({ line: CHECKIN_LINE, duration: CHECKIN_MS, force: true }); }, 8000);
  }
  // 线上自动更新：启动 10s 首查，之后每 4h（固定开启，portable 环境专属）
  setTimeout(() => checkForUpdate(), UPDATE_CHECK_FIRST_MS);
  setInterval(() => checkForUpdate(), UPDATE_CHECK_INTERVAL_MS);
});

// ===================== 线上自动更新（固定开启，portable 环境专属） =====================
// 发布源：GitHub Releases（NYQ3316/wittybird-pet），tag 即版本（如 v1.18），asset 由 CI 自动上传
// 流程：检查（启动 10s + 每 4h）-> 比对 tag 与当前版本 -> 后台下载新 exe
//      -> 原子替换原始 exe（portable 运行的是 Temp 解压副本，原始文件未被占用，可直接覆盖）
//      -> cmd 延迟 2s 启动新版（等当前实例退出释放单实例锁）
// 源码开发环境（无 PORTABLE_EXECUTABLE_FILE）不启用，避免覆盖 electron.exe
const UPDATE_REPO = 'NYQ3316/wittybird-pet';
const UPDATE_CHECK_FIRST_MS = 10000;        // 启动 10s 首查
const UPDATE_CHECK_INTERVAL_MS = 4 * 3600 * 1000;  // 之后每 4h
let updateState = 'idle';                   // idle | downloading | done（更新期间不再并发检查）

// 更新日志落文件（打包版无 stdout，排障需要）：写原始 exe 同目录 update.log
function updLog(msg) {
  try {
    const dir = path.dirname(process.env.PORTABLE_EXECUTABLE_FILE || process.execPath);
    fs.appendFileSync(path.join(dir, 'update.log'),
      new Date().toISOString().slice(11, 19) + ' ' + msg + '\n');
  } catch (e) { /* 日志失败不影响主流程 */ }
}

function cmpVer(a, b) {                     // '1.18'/'1.18.0' 归一化三段比较
  const pa = String(a).replace(/^v/, '').split('.').map(n => parseInt(n, 10) || 0);
  const pb = String(b).replace(/^v/, '').split('.').map(n => parseInt(n, 10) || 0);
  for (let i = 0; i < 3; i++) {
    const d = (pa[i] || 0) - (pb[i] || 0);
    if (d) return d;
  }
  return 0;
}

async function checkForUpdate() {
  updLog('check start, state=' + updateState + ' ver=' + app.getVersion());
  if (!IS_WIN) { updLog('skip: not win'); return; }
  const origFile = process.env.PORTABLE_EXECUTABLE_FILE;
  if (!origFile || !fs.existsSync(origFile)) { updLog('skip: no portable origFile, env=' + (origFile || '(unset)')); return; }
  if (updateState !== 'idle') { updLog('skip: state=' + updateState); return; }
  try {
    updLog('fetching latest release info');
    const res = await fetch(`https://api.github.com/repos/${UPDATE_REPO}/releases/latest`, {
      headers: { 'User-Agent': 'WittyBird-Pet' },
      signal: AbortSignal.timeout(15000),
    });
    updLog('latest res.ok=' + res.ok + ' status=' + res.status);
    if (!res.ok) return;
    const rel = await res.json();
    const latest = String(rel.tag_name || '').replace(/^v/, '');
    updLog('latest tag=' + latest + ' cmp=' + cmpVer(latest, app.getVersion()));
    if (!latest || cmpVer(latest, app.getVersion()) <= 0) return;   // 无新版
    const asset = (rel.assets || []).find(a => /^WittyBirdv.*\.exe$/i.test(a.name));
    if (!asset) { updLog('skip: no exe asset'); return; }
    updateState = 'downloading';
    updLog('downloading ' + asset.name + ' (' + Math.round(asset.size / 1048576) + 'MB) id=' + asset.id);
    new Notification({ title: 'WittyBird 待机宠物', body: `发现新版本 v${latest}，正在后台下载更新…`, silent: true }).show();

    const origDir = path.dirname(origFile);
    const tmp = origFile + '.update-tmp';
    // 下载走 api.github.com 资产端点（与版本检查同域）：部分网络环境对 github.com 的
    // releases 下载域不稳定（实测直连 443 反复被断），API 端点匿名 + octet-stream 可用
    const dl = await fetch(`https://api.github.com/repos/${UPDATE_REPO}/releases/assets/${asset.id}`, {
      headers: { 'User-Agent': 'WittyBird-Pet', Accept: 'application/octet-stream' },
    });
    updLog('download res.ok=' + dl.ok + ' status=' + dl.status);
    if (!dl.ok) { updateState = 'idle'; return; }
    // 按 Content-Length 字节校验的确定性下载：某些 CDN 传完数据后不关连接，
    // pipeline 会永久挂起等流结束（实测 93MB 后冻结，替换永不执行）——够量即完成
    const expected = Number(dl.headers.get('content-length') || 0);
    const chunks = [];
    let got = 0, lastTick = Date.now();
    for await (const chunk of dl.body) {
      chunks.push(chunk);
      got += chunk.length;
      lastTick = Date.now();
      if (expected && got >= expected) break;   // 够量即停，不等连接关闭
      if (Date.now() - lastTick > 60000) break; // 60s 无新数据兜底退出
    }
    if (expected && got < expected) throw new Error(`incomplete download ${got}/${expected}`);
    fs.writeFileSync(tmp, Buffer.concat(chunks));
    // portable 的 SFX stub 进程全程持有原始 exe 句柄，运行中无法直接 rename 覆盖（实测 EPERM）
    // -> 经典自杀替换：写批处理（等所有 WittyBird.exe 退出 -> 覆盖 -> 自清理 -> 重启），本应用退出交棒
    const bat = path.join(origDir, 'update.bat');
    const exeName = path.basename(origFile);
    fs.writeFileSync(bat, [
      '@echo off',
      ':loop',
      // findstr 用 Windows 原生（find 会因 PATH 优先级解析成 GNU find 报错）
      `tasklist /FI "IMAGENAME eq ${exeName}" | C:\\Windows\\System32\\findstr.exe /I "${exeName}" >nul`,
      // 延时用 ping 不用 timeout：detached 环境无控制台 stdin，timeout 必报错致 errorlevel 恒非零死循环（实测踩坑）
      'if not errorlevel 1 (ping -n 2 127.0.0.1 >nul & goto loop)',
      // 全部绝对路径：bat 的 cwd 不可靠（spawn cwd 与执行环境差异实测导致 copy 静默失败）
      `copy /y "${tmp}" "${origFile}" >nul`,
      `del /f /q "${tmp}" >nul 2>&1`,
      `start "" "${origFile}"`,
      `del /f /q "${bat}" >nul 2>&1`,
    ].join('\r\n'));
    updateState = 'done';
    updLog('update.bat written, quitting to hand over');
    new Notification({ title: 'WittyBird 待机宠物', body: '更新完成，正在重启应用…', silent: true }).show();
    // cmd /c 传参不再包内层引号：Node spawn 会给带引号参数再包一层导致 cmd 解析错乱，bat 从未执行（实测踩坑）
    spawn('cmd', ['/c', bat], { detached: true, windowsHide: true, stdio: 'ignore', cwd: origDir }).unref();
    setTimeout(() => app.quit(), 500);
  } catch (e) {
    updateState = 'idle';
    updLog('FAILED: ' + e.message);
    console.error('[update] failed:', e.message);           // 失败静默，下轮重试；残留 .update-tmp 下轮覆盖
  }
}

// 退出时清理定时器和全局快捷键
app.on('will-quit', () => {
  cleanupBubble();
  if (followTimer) clearInterval(followTimer);
  globalShortcut.unregisterAll();
});
