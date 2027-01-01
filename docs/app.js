import {
  SolanaRpc,
  STATE_SIZE, COMPACT_STATE_SIZE,
  BTN_RIGHT, BTN_LEFT, BTN_UP, BTN_DOWN, BTN_A, BTN_B, BTN_SELECT, BTN_START,
  initIx, stepFrameIx, createAccountIx, closeAcctIx, transferSolIx,
  parseStateAccount, renderFbToRgba,
  generateKeypair, importKeypairFromJwk, keypairFromSeed, signLegacyTx, detectBrowserWallet,
  setComputeUnitLimitIx, concat, b58decode, ConfirmTimeoutError,
} from './solana_gb.js?v=18';
import { loadWeb3 } from './web3_loader.js?v=3';
import { GameBoy } from './gb.js?v=3';

const REPO = 'https://github.com/socialitehermit/gameboy/blob/main/';
const STORAGE_KP_KEY = 'leangb_solana_session_jwk_v1';
const STORAGE_STATE_KEY = 'leangb_solana_state_jwk_v1';
const STORAGE_WALLET_KEY = 'leangb_session_wallet_v1';
const STORAGE_NONCE_KEY = 'leangb_session_nonce_v1';
const STORAGE_TX_LOG_KEY = 'leangb_tx_log_v1';
const MAX_FEED_ROWS = 60;
const MAX_TX_LOG = 3000;
const FUNDING_FEE_BUFFER_LAMPORTS = 20_000_000; // 0.02 SOL over StateAcct rent for tx fees
const FUNDING_MIN_BUFFER_LAMPORTS = 5_000_000;  // 0.005 SOL over rent counts as a funded session wallet
const SESSION_KEY_MESSAGE_PREFIX = 'hrmt.cc/gameboy session key v1';
const NON_DETERMINISTIC_WALLET_MSG = "Your wallet signs non-deterministically, so this session can't be recovered after clearing browser data. Use Backup session or Close & Reclaim before leaving.";
const EXPECTED_GENESIS = {
  'mainnet-beta': '5eykt4UsFv8P8NJdTREpY1vzqKqZKvdpKuc147dw2N9d',
  devnet: 'EtWTRABZaYq6iMfeYKouRu166VU2xqa1wcaWoxPkrZBG',
};
let rpcTrusted = false;

// ---------------------------------------------------------------------------
// Sponsored Mainnet arcade pure helpers (DOM-free; tested in tests/test_onchain_batching.mjs)
// ARCADE_PURE_HELPERS_START
// ---------------------------------------------------------------------------
const ARCADE_STORAGE_TOKEN_KEY = 'leangb_arcade_token_v1';
const ARCADE_SPONSOR_PUBKEY = 'Competes2zprAMzXTGK5m8UG7pC9Cx5pGUJTfHgUNhcA';
const ARCADE_TOKEN_RE = /^[0-9a-f]{64}$/;
const ARCADE_SIGN_PER_IX_SAFE = 43_000;
const ARCADE_SIGN_PER_IX_FAST = 56_000;
const ARCADE_DEFAULT_LAMPORTS_PER_CREDIT = 5000;
const ARCADE_TXS_PER_TOPUP = 2000;
const ARCADE_MAX_SIGN_BURST = 8;

function arcadeTokenFromStorage(storage, cryptoObj) {
  let stored = null;
  try { stored = storage.getItem(ARCADE_STORAGE_TOKEN_KEY); } catch { stored = null; }
  if (stored && ARCADE_TOKEN_RE.test(stored)) return stored;
  const bytes = new Uint8Array(32);
  cryptoObj.getRandomValues(bytes);
  let token = '';
  for (let i = 0; i < bytes.length; i++) token += bytes[i].toString(16).padStart(2, '0');
  try { storage.setItem(ARCADE_STORAGE_TOKEN_KEY, token); } catch { /* ignore */ }
  return token;
}

function arcadeApiHeaders(token) {
  return {
    Authorization: `Bearer ${token}`,
    'Content-Type': 'application/json',
  };
}

function arcadeDockLabelFor(player) {
  if (!player || typeof player !== 'object') return 'Arcade';
  if (player.freeState === 1) return 'Free Run';
  const credits = Number(player.txCredits || 0);
  if (credits > 0) return `${credits.toLocaleString('en-US')} txs`;
  if (player.freeState === 0) return '1 Free Run';
  return 'Top Up';
}

function arcadeCreditsLabel(player) {
  if (!player || typeof player !== 'object') return 'Top Up';
  if (player.freeState === 1) return 'Free Run';
  const credits = Number(player.txCredits || 0);
  if (credits > 0) return `${credits.toLocaleString('en-US')} tx credits`;
  if (player.freeState === 0) return '1 Free Attempt';
  return 'Top Up';
}

function arcadeRecoverMessage(senderWallet, ts) {
  return `gameboy.hrmt.cc recover ${senderWallet} ${ts}`;
}

function arcadeTopupLamports(lamportsPerCredit) {
  return (Number(lamportsPerCredit) || ARCADE_DEFAULT_LAMPORTS_PER_CREDIT) * ARCADE_TXS_PER_TOPUP;
}

function arcadeNeedsTopup(status, data) {
  return status === 402 || data?.code === 'NEED_TOPUP';
}

function buildArcadeFrameBatch({ joypadMask = 0, framesPerTx = 1, maxInsns = 17000 } = {}) {
  const count = Math.max(1, Math.floor(Number(framesPerTx) || 1));
  const frames = [];
  for (let i = 0; i < count; i++) {
    frames.push({
      joypadMask,
      maxInsns,
      renderPpu: i === count - 1 ? 1 : 0,
    });
  }
  return frames;
}

function arcadeSignPerIxInsns(landedInsns, queuedMaxEnd) {
  if (landedInsns >= 1_450_000 && queuedMaxEnd + 112_256 <= 16_000_000) return ARCADE_SIGN_PER_IX_FAST;
  return ARCADE_SIGN_PER_IX_SAFE;
}

function buildArcadeSignBurst({ landedInsns = 0, queuedInsns = 0, nonce = 1, targetInsns = 17_550_000, maxBurst = ARCADE_MAX_SIGN_BURST } = {}) {
  let queuedEnd = landedInsns + queuedInsns;
  const items = [];
  let burstInsns = 0;
  for (let i = 0; i < maxBurst && queuedEnd < targetInsns; i++) {
    const perIx = arcadeSignPerIxInsns(landedInsns, queuedEnd);
    const ix0Insns = perIx + ((nonce + i) & 0xff);
    items.push({ ix0Insns, ix1Insns: perIx });
    const txInsns = ix0Insns + perIx;
    burstInsns += txInsns;
    queuedEnd += txInsns;
  }
  return { items, nextNonce: nonce + items.length, burstInsns };
}
// ARCADE_PURE_HELPERS_END

const CARTRIDGES = [
  { id: 'v2_pq', title: 'V2 PQ', fullTitle: 'V2 PQ (SIMD-0759)', tag: null, tagCls: '', mode: 'signer' },
  { id: 'legacy_multi_danger', title: 'Legacy 3-ix', fullTitle: 'Legacy, 3 instructions', tag: 'DANGER', tagCls: 'tag-danger', mode: 'signer' },
  { id: 'v0_alt', title: 'V0 + ALT', fullTitle: 'V0 + Lookup Table', tag: null, tagCls: '', mode: 'signer' },
  { id: 'v1', title: 'V1 TX', fullTitle: 'V1 (0x81) Transfer', tag: null, tagCls: '', mode: 'signer' },
  { id: 'tetris', title: 'Tetris', fullTitle: 'Tetris', tag: 'GAME', tagCls: 'tag-game', mode: 'game', onchain: { framesPerTx: 14, maxInsns: 17000, cuLimit: 1400000 } },
];

const PROOFS = [
  ['rom_size_32768', 'Emitted cartridge from buildSignerRomWithSeed is always 32,768 bytes', 'LeanGB/Proofs.lean'],
  ['rom_header_checksum_ok', 'Header byte 0x014D matches Nintendo complement checksum over 0x0134..0x014C', 'LeanGB/Proofs.lean'],
  ['versionDispatch_rom_bytes_correct', 'Exact 19 B LR35902 routine at 0x0160 matches classifyVersion on all 256 bytes', 'LeanGB/Proofs.lean'],
  ['configMask_rom_bytes_correct', 'Exact 58 B routine at 0x0180 matches parseConfigMask on all 2^32 masks', 'LeanGB/Proofs.lean'],
  ['checkedAdvance_rom_bytes_correct', 'Exact 21 B routine at 0x01C0 rejects 16-bit wraparound and OOB slices', 'LeanGB/ProofsByte.lean'],
  ['checkExactEnd_rom_bytes_correct', 'Exact 12 B routine at 0x01E0 clears Carry iff HL == DE (zero trailing bytes)', 'LeanGB/ProofsByte.lean'],
  ['compactU16_rom_bytes_correct', 'Exact 91 B routine at 0x0200 matches canonical 1/2/3-byte decodeCompactU16', 'LeanGB/ProofsCompactU16.lean'],
  ['approvalGate_rom_bytes_correct', 'Exact 38 B routine at 0x0260 unlocks only when valid, signer, and all pages viewed', 'LeanGB/ProofsByte.lean'],
  ['compactU16_roundtrip_65536', 'Canonical encode/decode round-trip across all values 0..65,535', 'LeanGB/Proofs.lean'],
  ['compactU16_rejects_overlong_2', 'Rejects non-canonical 2-byte compact-u16 (b1 == 0)', 'LeanGB/Proofs.lean'],
  ['compactU16_rejects_overlong_3', 'Rejects non-canonical 3-byte compact-u16 (b2 == 0)', 'LeanGB/Proofs.lean'],
  ['compactU16_rejects_gt_65535', 'Rejects 3-byte compact-u16 above 65,535 (b2 >= 4)', 'LeanGB/Proofs.lean'],
  ['checkedAdvance_rejects_wraparound', 'Parser checkedAdvance returns none whenever pos + len > 65,535', 'LeanGB/Proofs.lean'],
  ['parseTxMessage_rejects_trailing_bytes', 'Appending any trailing byte makes parseTxMessage return none (Legacy/V0/V1/V2)', 'LeanGB/ProofsTrailing.lean'],
  ['cannot_approve_before_all_pages_viewed', 'Clear-signer state machine blocks approval while any page is unviewed', 'LeanGB/Proofs.lean'],
  ['cannot_approve_if_not_signer', 'Clear-signer state machine blocks approval when walletIsSigner is false', 'LeanGB/Proofs.lean'],
  ['cannot_approve_invalid_tx', 'Clear-signer state machine blocks approval on any invalid transaction', 'LeanGB/Proofs.lean'],
  ['cannot_approve_invalid_tx_trace', 'Arbitrary button/navigation sequences cannot approve an invalid transaction', 'LeanGB/Proofs.lean'],
  ['danger_flag_sticky', 'Arbitrary navigation sequences preserve stickyDanger once latched (0 axioms)', 'LeanGB/Proofs.lean'],
  ['rom_no_sram_header', 'Cartridge header locks 0 KB Save RAM (0x0147=0x00, 0x0149=0x00)', 'LeanGB/ProofsWipe.lean'],
  ['stateless_rom_zero_seed', 'Keyless ROM stores zero private key bytes in 0x3FBC..0x3FDB', 'LeanGB/ProofsWipe.lean'],
  ['scrub_rom_len_le_96', 'Emitted 83 B LR35902 scrub routine fits inside reserved low-ROM slot 0x02A0..0x02FF', 'LeanGB/ProofsWipe.lean'],
  ['scrub_no_static_sram_writes', 'Decoded LR35902 instruction stream contains zero static writes to MBC or cartridge SRAM', 'LeanGB/ProofsWipe.lean'],
  ['scrub_phase1_noise_writes_all', '8 DIV/user-entropy noise rounds overwrite every signing byte before final zeroization', 'LeanGB/ProofsWipe.lean'],
  ['scrub_rom_bytes_correct', 'Exact LR35902 bytes at 0x02A0 zero all 2,336 B of signing WRAM/HRAM and preserve signature', 'LeanGB/ProofsWipe.lean'],
  ['scrub_rom_bytes_noninterference', 'Final memory is mathematically independent of any prior secret key bytes in signing RAM', 'LeanGB/ProofsWipe.lean'],
];

const BTN_MAP = {
  right: BTN_RIGHT, left: BTN_LEFT, up: BTN_UP, down: BTN_DOWN,
  a: BTN_A, b: BTN_B, select: BTN_SELECT, start: BTN_START,
};

const DEMO_KEY_NAMES = ['up', 'down', 'left', 'right'];

const BTN_LABEL = {
  [BTN_RIGHT]: 'Right',
  [BTN_LEFT]: 'Left',
  [BTN_UP]: 'Up',
  [BTN_DOWN]: 'Down',
  [BTN_A]: 'A',
  [BTN_B]: 'B',
  [BTN_SELECT]: 'Select',
  [BTN_START]: 'Start',
};

// DOM elements
const canvas = document.getElementById('lcd');
const ctx = canvas.getContext('2d');
const imgData = ctx.createImageData(480, 432);
const mStatus = document.getElementById('mStatus');
const mPageLabel = document.getElementById('mPageLabel');
const mPage = document.getElementById('mPage');
const mCu = document.getElementById('mCu');
const sigBlock = document.getElementById('sigBlock');
const sigHexEl = document.getElementById('sigHex');
const sigHeadLabel = document.getElementById('sigHeadLabel');
const verifyBadge = document.getElementById('verifyBadge');
const keylessPrompt = document.getElementById('keylessPrompt');
const keylessTitle = document.getElementById('keylessTitle');
const demoKeyBtn = document.getElementById('demoKeyBtn');
const scrubStrip = document.getElementById('scrubStrip');
const txFeed = document.getElementById('txFeed');
const txEmpty = document.getElementById('txEmpty');
const stage3d = document.getElementById('stage3d');
const lcdFallback = document.getElementById('lcdFallback');
const viewer3dMount = document.getElementById('viewer3dMount');

const modeSwitchBtn = document.getElementById('modeSwitchBtn');
const sessionDockBtn = document.getElementById('sessionDockBtn');
const chainLabel = document.getElementById('chainLabel');
const closeSessionBtn = document.getElementById('closeSessionBtn');
const sessionDrawer = document.getElementById('sessionDrawer');
const sessionCluster = document.getElementById('sessionCluster');
const explorerProgramLink = document.getElementById('explorerProgramLink');
const sessionPubkeyEl = document.getElementById('sessionPubkey');
const sessionBalanceEl = document.getElementById('sessionBalance');
const fundWalletBtn = document.getElementById('fundWalletBtn');
const refreshBalBtn = document.getElementById('refreshBalBtn');
const backupSessionBtn = document.getElementById('backupSessionBtn');
const restoreSessionBtn = document.getElementById('restoreSessionBtn');
const restoreSessionFile = document.getElementById('restoreSessionFile');
const sessionMsg = document.getElementById('sessionMsg');
const downloadRomBtn = document.getElementById('downloadRomBtn');
const exportTxnsBtn = document.getElementById('exportTxnsBtn');
const sessionRentNote = document.getElementById('sessionRentNote');
const gameControls = document.getElementById('gameControls');
const gamePauseBtn = document.getElementById('gamePauseBtn');
const sessionDrawerTitle = document.getElementById('sessionDrawerTitle');
const closeSessionDrawerBtn = document.getElementById('closeSessionDrawerBtn');
const arcadePane = document.getElementById('arcadePane');
const legacyPane = document.getElementById('legacyPane');
const arcadeCreditsPill = document.getElementById('arcadeCreditsPill');
const arcadeBestPill = document.getElementById('arcadeBestPill');
const arcadeWalletInput = document.getElementById('arcadeWalletInput');
const arcadeNameInput = document.getElementById('arcadeNameInput');
const saveWalletBtn = document.getElementById('saveWalletBtn');
const recoverWalletBtn = document.getElementById('recoverWalletBtn');
const arcadeSponsorAddr = document.getElementById('arcadeSponsorAddr');
const copySponsorBtn = document.getElementById('copySponsorBtn');
const sendSolBtn = document.getElementById('sendSolBtn');
const checkDepositBtn = document.getElementById('checkDepositBtn');
const arcadeTopupStatus = document.getElementById('arcadeTopupStatus');
const legacyReclaimWrap = document.getElementById('legacyReclaimWrap');
const legacyReclaimToggle = document.getElementById('legacyReclaimToggle');
const legacySessionBox = document.getElementById('legacySessionBox');
const openLeaderboardBtn = document.getElementById('openLeaderboardBtn');
const leaderboardModal = document.getElementById('leaderboardModal');
const closeLeaderboardBtn = document.getElementById('closeLeaderboardBtn');
const closeLeaderboardDot = document.getElementById('closeLeaderboardDot');
const refreshLeaderboardBtn = document.getElementById('refreshLeaderboardBtn');
const leaderboardEmpty = document.getElementById('leaderboardEmpty');
const leaderboardRows = document.getElementById('leaderboardRows');

// Runtime state
let deployment = null;
let rpc = null;
let activeCart = null;
let activeRomPubkey = null;
let romCache = new Map();
let romInFlight = new Map();
let localGb = null;
let lastState = null;
let busy = false;
let signingAbort = false;
let signingRowEl = null;
let demoKeyRunning = false;
let pressWaiting = false;
let scrubStripToken = 0;

// Continuous game loop state
let heldGameMask = 0;
let tapGameMask = 0;
let gameLoopActive = false;
let gamePaused = false;
let gameLoopEpoch = 0;
let gameLoopPromise = null;
let gameRowEl = null;

const GAME_HOLD_KEYS = new Set(['left', 'right', 'up', 'down', 'a', 'start']);
const LOCAL_GAME_FRAME_MS = 1000 / 60;
const ONCHAIN_GAME_FRAMES_PER_TX = 6;
const ONCHAIN_SIGN_PER_IX_SAFE = 43_000;
const ONCHAIN_SIGN_PER_IX_FAST = 56_000;

function expectedSignInsns(cartId) {
  return (cartId === 'legacy_multi_danger' || cartId === 'v0_alt') ? 18_010_000 : 17_550_000;
}

function pickSignPerIxInsns(landedInsns, queuedMaxEnd) {
  if (landedInsns >= 1_450_000 && queuedMaxEnd + 112_256 <= 16_000_000) {
    return ONCHAIN_SIGN_PER_IX_FAST;
  }
  return ONCHAIN_SIGN_PER_IX_SAFE;
}

// Live Mainnet session state
let sessionKp = null;
let stateKp = null;
let liveSessionActive = false;
let connectedWalletPubkey = null;
let sessionNotice = '';
let clusterShortLabel = 'Mainnet';
let clusterPrettyLabel = 'Solana Mainnet';
let stateRentLamports = null;
let txLog = loadTxLog();

// Sponsored Mainnet arcade state
let arcadeMode = false;
let arcadeConfig = {
  sponsorPubkey: ARCADE_SPONSOR_PUBKEY,
  lamportsPerCredit: ARCADE_DEFAULT_LAMPORTS_PER_CREDIT,
  freeMaxTxs: 180,
};
let arcadePlayer = null;
let arcadeSlotPubkey = null;
let arcadeWaitingToPlay = false;
let arcadeTopupTimer = null;
let arcadeTopupChecking = false;
let arcadeWalletBusy = false;
let arcadeSolBusy = false;
let arcadeRecover = null;
let modeSwitching = false;
let leaderboardEntries = [];
let leaderboardReqSeq = 0;

// 3D Viewer state
let viewer = null;
let viewerLoading = false;
let signingActive = false;

function shortPk(pk) {
  if (!pk || pk.length < 12) return pk || '-';
  return `${pk.slice(0, 6)}…${pk.slice(-4)}`;
}

function explorerAddress(pk) {
  return `https://explorer.solana.com/address/${pk}${deployment?.explorerCluster || ''}`;
}

function explorerTx(sig) {
  return `https://explorer.solana.com/tx/${sig}${deployment?.explorerCluster || ''}`;
}

function toHex(bytes) {
  let s = '';
  for (let i = 0; i < bytes.length; i++) s += bytes[i].toString(16).padStart(2, '0');
  return s;
}

// ---------------------------------------------------------------------------
// Mainnet transaction log: every confirmed on-chain tx, persisted for export
// ---------------------------------------------------------------------------
function loadTxLog() {
  try {
    const raw = localStorage.getItem(STORAGE_TX_LOG_KEY);
    if (!raw) return [];
    const arr = JSON.parse(raw);
    if (!Array.isArray(arr)) return [];
    return arr.filter((e) => e && typeof e === 'object' && typeof e.signature === 'string').slice(-MAX_TX_LOG);
  } catch {
    return [];
  }
}

function persistTxLog() {
  if (!txLog.length) {
    try { localStorage.removeItem(STORAGE_TX_LOG_KEY); } catch { /* ignore */ }
    return;
  }
  while (txLog.length) {
    try {
      localStorage.setItem(STORAGE_TX_LOG_KEY, JSON.stringify(txLog));
      return;
    } catch {
      // Quota exceeded: keep compact fields and drop the oldest quarter, then retry.
      txLog.splice(0, Math.max(1, Math.floor(txLog.length / 4)));
    }
  }
  try { localStorage.removeItem(STORAGE_TX_LOG_KEY); } catch { /* ignore */ }
}

function makeTxEntry({ kind, title, signature, cu = null, insns = null, frame = null, frameFrom = null, slot = null }) {
  if (!signature) return null;
  const entry = {
    ts: new Date().toISOString(),
    cluster: deployment?.cluster || '',
    programId: deployment?.programId || '',
    kind,
    title,
    signature,
  };
  if (cu != null) entry.cu = cu;
  if (insns != null) entry.insns = insns;
  if (frame != null) entry.frame = frame;
  if (frameFrom != null) entry.frameFrom = frameFrom;
  if (slot != null) entry.slot = slot;
  return entry;
}

function appendTxEntries(entries) {
  let changed = false;
  for (const entry of entries) {
    if (!entry) continue;
    const last = txLog[txLog.length - 1];
    if (last && last.signature === entry.signature) {
      // Same confirmed tx reported by two flows (e.g. an input tx that starts signing): merge, never duplicate.
      for (const key of ['cu', 'insns', 'frame', 'frameFrom', 'slot']) {
        if (last[key] == null && entry[key] != null) { last[key] = entry[key]; changed = true; }
      }
      continue;
    }
    txLog.push(entry);
    changed = true;
  }
  if (!changed) return;
  if (txLog.length > MAX_TX_LOG) txLog.splice(0, txLog.length - MAX_TX_LOG);
  persistTxLog();
  updateExportBtn();
}

function recordTx(fields) {
  appendTxEntries([makeTxEntry(fields)]);
}

function recordTxs(fieldsList) {
  appendTxEntries(fieldsList.map(makeTxEntry));
}

function updateExportBtn() {
  if (!exportTxnsBtn) return;
  exportTxnsBtn.hidden = !(modeSwitchBtn.dataset.mode === 'live' || txLog.length > 0);
  exportTxnsBtn.title = `Download ${txLog.length} recorded mainnet transaction${txLog.length === 1 ? '' : 's'} as JSON`;
}

function exportTxLog() {
  if (!deployment) return;
  const exportedAt = new Date().toISOString();
  const payload = {
    cluster: deployment.cluster,
    programId: deployment.programId,
    exportedAt,
    count: txLog.length,
    txs: txLog,
  };
  const filename = `gameboy-txns-${deployment.cluster}-${exportedAt.replace(/[:.]/g, '-')}.json`;
  const blob = new Blob([JSON.stringify(payload, null, 2)], { type: 'application/json' });
  const url = URL.createObjectURL(blob);
  const a = document.createElement('a');
  a.href = url;
  a.download = filename;
  document.body.appendChild(a);
  a.click();
  a.remove();
  setTimeout(() => URL.revokeObjectURL(url), 1000);
  pushTxRow({
    title: `Exported ${txLog.length} txns`,
    tag: 'EXPORT',
    tagCls: 'tag-ok',
    meta: filename,
  });
  if (!sessionDrawer.hidden) sessionMsg.textContent = `Exported ${txLog.length} transactions to ${filename}.`;
}


function setSigningVisual(on) {
  signingActive = on;
  if (viewer) viewer.setSigning(on);
}

function updateModeLabels() {
  if (!chainLabel) return;
  const isLive = modeSwitchBtn.dataset.mode === 'live';
  chainLabel.textContent = isLive ? clusterShortLabel : 'Simulated';
  if (sessionDockBtn) {
    sessionDockBtn.hidden = !isLive;
    const labelEl = sessionDockBtn.querySelector('span') || sessionDockBtn;
    if (arcadeMode) {
      labelEl.textContent = arcadeDockLabelFor(arcadePlayer);
      sessionDockBtn.title = 'Open the Mainnet Arcade credits & top-up panel';
    } else {
      labelEl.textContent = 'Session';
      sessionDockBtn.title = 'Open the Mainnet session panel (fund, backup, restore, close & reclaim)';
    }
  }
}

function updateCartDemoMode() {
  // Signature cartridge cards keep their normal artwork and captions in every mode.
  document.querySelectorAll('.cart-btn.cart-demo-muted').forEach((btn) => btn.classList.remove('cart-demo-muted'));
}

function setModeSwitch(mode) {
  const isLive = mode === 'live';
  modeSwitchBtn.dataset.mode = isLive ? 'live' : 'sim';
  modeSwitchBtn.setAttribute('aria-checked', String(isLive));
  updateModeLabels();
  updateCartDemoMode();
  updateExportBtn();
}

function pushTxRow({ title, tag = 'SIM', tagCls = 'tag-ok', meta = '', txSig = null, addr = null, progress = null }) {
  if (txEmpty) txEmpty.hidden = true;
  const row = document.createElement('div');
  row.className = 'tx-row';

  const top = document.createElement('div');
  top.className = 'tx-top';
  const titleEl = document.createElement('span');
  titleEl.textContent = title;
  const tagEl = document.createElement('span');
  tagEl.className = `tag ${tagCls}`;
  tagEl.textContent = tag;
  top.append(titleEl, tagEl);

  const metaRow = document.createElement('div');
  metaRow.className = 'tx-meta';
  const metaEl = document.createElement('span');
  metaEl.textContent = meta;
  metaRow.appendChild(metaEl);

  if (txSig) {
    const a = document.createElement('a');
    a.href = explorerTx(txSig);
    a.target = '_blank';
    a.rel = 'noopener';
    a.textContent = `${shortPk(txSig)} ↗`;
    metaRow.appendChild(a);
  } else if (addr) {
    const a = document.createElement('a');
    a.href = explorerAddress(addr);
    a.target = '_blank';
    a.rel = 'noopener';
    a.textContent = `${shortPk(addr)} ↗`;
    metaRow.appendChild(a);
  }

  row.append(top, metaRow);

  if (progress !== null) {
    const track = document.createElement('div');
    track.className = 'tx-progress';
    const fill = document.createElement('div');
    fill.className = 'tx-progress-fill';
    fill.style.width = `${progress}%`;
    track.appendChild(fill);
    row.appendChild(track);
  }

  txFeed.prepend(row);
  const rows = txFeed.querySelectorAll('.tx-row');
  for (let i = MAX_FEED_ROWS; i < rows.length; i++) rows[i].remove();
  return row;
}

function updateTxRow(row, { title, tag, tagCls, meta, txSig, progress }) {
  if (!row) return;
  if (title !== undefined) row.querySelector('.tx-top span:first-child').textContent = title;
  if (tag !== undefined) {
    const tagEl = row.querySelector('.tx-top .tag');
    tagEl.textContent = tag;
    if (tagCls) tagEl.className = `tag ${tagCls}`;
  }
  if (meta !== undefined) row.querySelector('.tx-meta span:first-child').textContent = meta;
  if (txSig) {
    let a = row.querySelector('.tx-meta a');
    if (!a) {
      a = document.createElement('a');
      a.target = '_blank';
      a.rel = 'noopener';
      row.querySelector('.tx-meta').appendChild(a);
    }
    a.href = explorerTx(txSig);
    a.textContent = `${shortPk(txSig)} ↗`;
  }
  if (progress !== undefined) {
    const fill = row.querySelector('.tx-progress-fill');
    if (fill) fill.style.width = `${progress}%`;
  }
}

function normalizeWalletSignature(result) {
  const sig = result instanceof Uint8Array ? result : result?.signature;
  const bytes = sig instanceof Uint8Array ? sig : Array.isArray(sig) ? Uint8Array.from(sig) : null;
  if (!bytes || bytes.length !== 64) {
    throw new Error(`Wallet returned an invalid Ed25519 signature (${bytes ? bytes.length : 0} bytes; expected 64).`);
  }
  return bytes;
}

async function verifyWalletSignature(walletPubBytes, msgBytes, sigBytes) {
  try {
    const key = await crypto.subtle.importKey('raw', walletPubBytes, { name: 'Ed25519' }, false, ['verify']);
    return await crypto.subtle.verify('Ed25519', key, sigBytes, msgBytes);
  } catch (err) {
    throw new Error(`Could not verify wallet signature: ${err?.message || err}`);
  }
}

async function verifyEd25519WebCrypto(pubBytes, msgBytes, sigBytes) {
  if (!globalThis.crypto?.subtle) return null;
  try {
    const spkiPrefix = new Uint8Array([0x30, 0x2a, 0x30, 0x05, 0x06, 0x03, 0x2b, 0x65, 0x70, 0x03, 0x21, 0x00]);
    const spki = new Uint8Array(spkiPrefix.length + 32);
    spki.set(spkiPrefix, 0);
    spki.set(pubBytes, spkiPrefix.length);
    const key = await crypto.subtle.importKey('spki', spki, { name: 'Ed25519' }, false, ['verify']);
    return await crypto.subtle.verify('Ed25519', key, sigBytes, msgBytes);
  } catch {
    return null;
  }
}

function bytesToHex(bytes) {
  return Array.from(new Uint8Array(bytes), (b) => b.toString(16).padStart(2, '0')).join('');
}

async function sha256HexBytes(bytes) {
  const digest = await crypto.subtle.digest('SHA-256', bytes);
  return bytesToHex(digest);
}

async function verifyRpcTrust() {
  if (rpcTrusted) return;
  if (!deployment || !deployment.rpcUrl || !/^https:\/\//.test(deployment.rpcUrl)) {
    throw new Error('Mainnet mode requires an https:// RPC endpoint.');
  }
  const expected = EXPECTED_GENESIS[deployment.cluster];
  if (!expected) throw new Error(`Unsupported Solana cluster: ${deployment.cluster}`);
  const genesis = await rpc.call('getGenesisHash');
  if (genesis !== expected) {
    throw new Error(`RPC genesis hash mismatch: expected ${expected}, got ${genesis}. Refusing to sign on an unexpected cluster.`);
  }
  rpcTrusted = true;
}

// Bind the wallet-derived session key to this origin + program + a per-browser random nonce
// so the same signed message cannot be replayed by another same-origin page to derive the
// session/state keypairs. Recovery after clearing storage is via the signed backup file.
function getOrCreateSessionNonce() {
  let nonce = localStorage.getItem(STORAGE_NONCE_KEY);
  if (!nonce || !/^[0-9a-f]{64}$/.test(nonce)) {
    const bytes = new Uint8Array(32);
    crypto.getRandomValues(bytes);
    nonce = bytesToHex(bytes);
    localStorage.setItem(STORAGE_NONCE_KEY, nonce);
  }
  return nonce;
}

function walletSessionBinding(nonce) {
  return {
    origin: location.origin,
    programId: deployment?.programId || '',
    cluster: deployment?.cluster || '',
    nonce,
  };
}

function walletSessionMessage(walletPk, binding) {
  return [
    SESSION_KEY_MESSAGE_PREFIX,
    `origin: ${binding.origin}`,
    `cluster: ${binding.cluster}`,
    `program: ${binding.programId}`,
    `nonce: ${binding.nonce}`,
    `wallet: ${walletPk}`,
    'This signature derives a temporary session key that controls a session wallet funded with your SOL. It cannot move funds from your main wallet.',
  ].join('\n');
}

const walletEventProviders = new WeakSet();
function bindWalletAccountEvents(provider) {
  if (!provider || typeof provider.on !== 'function' || walletEventProviders.has(provider)) return;
  walletEventProviders.add(provider);
  provider.on('accountChanged', (publicKey) => {
    const next = publicKey?.toBase58?.() || (typeof publicKey === 'string' ? publicKey : null);
    if (next && connectedWalletPubkey && next !== connectedWalletPubkey) {
      sessionMsg.textContent = 'Wallet account changed. Reconnect to derive this account’s session.';
    }
  });
}

async function fetchOnChainRom(romPubkey, fallbackFile = null) {
  if (romCache.has(romPubkey)) return romCache.get(romPubkey);
  let pending = romInFlight.get(romPubkey);
  if (!pending) {
    pending = (async () => {
      const expectedHashes = Object.values(deployment?.roms || {})
        .filter((entry) => entry && entry.pubkey === romPubkey && entry.sha256)
        .map((entry) => entry.sha256.toLowerCase());
      const matchesExpected = async (bytes) => {
        if (!expectedHashes.length) return true;
        const digest = await sha256HexBytes(bytes);
        return expectedHashes.includes(digest);
      };
      try {
        const bytes = await rpc.getAccountBytes(romPubkey);
        if (bytes && bytes.length >= 2048 && await matchesExpected(bytes)) {
          romCache.set(romPubkey, bytes);
          return bytes;
        }
      } catch { /* fall through to static ROM copy if RPC throttles under viral traffic */ }
      if (fallbackFile) {
        const r = await fetch(`roms/${fallbackFile}`);
        if (r.ok) {
          const bytes = new Uint8Array(await r.arrayBuffer());
          if (!(await matchesExpected(bytes))) throw new Error(`ROM sha256 mismatch for ${fallbackFile}`);
          romCache.set(romPubkey, bytes);
          return bytes;
        }
      }
      throw new Error(`On-chain RomAcct ${romPubkey} not found`);
    })().finally(() => romInFlight.delete(romPubkey));
    romInFlight.set(romPubkey, pending);
  }
  return pending;
}

function activeRomEntry() {
  return activeCart && deployment ? deployment.roms[activeCart.id] : null;
}

function extractSlotTx(romBytes, slotIndex = 0) {
  if (romBytes.length >= 32768 && romBytes[0x3fb8] === 0x4d && romBytes[0x3fb9] === 0x34) {
    const lenOff = 0x3fb0 + slotIndex * 2;
    const txLen = romBytes[lenOff] | (romBytes[lenOff + 1] << 8);
    const base = 0x4000 + slotIndex * 0x400;
    return romBytes.subarray(base, base + txLen);
  }
  const txLen = romBytes[0x3ffe] | (romBytes[0x3fff] << 8);
  return romBytes.subarray(0x4000, 0x4000 + txLen);
}

function buildStandaloneCartridge(romBytes, entry) {
  const out = new Uint8Array(32768);
  out.set(romBytes.subarray(0, Math.min(romBytes.length, 32768)), 0);
  if (entry && entry.slot !== undefined && out[0x3fb8] === 0x4d && out[0x3fb9] === 0x34) {
    const tx = extractSlotTx(romBytes, entry.slot);
    out[0x3fb8] = 0;
    out[0x3fb9] = 0;
    out[0x3ffe] = tx.length & 0xff;
    out[0x3fff] = (tx.length >> 8) & 0xff;
    out.fill(0, 0x4000, 0x5000);
    out.set(tx, 0x4000);
    let chk = 0;
    for (let a = 0x0134; a < 0x014d; a++) chk = (chk - out[a] - 1) & 0xff;
    out[0x014d] = chk;
    let g = 0;
    for (let i = 0; i < out.length; i++) if (i !== 0x014e && i !== 0x014f) g = (g + out[i]) & 0xffff;
    out[0x014e] = (g >> 8) & 0xff;
    out[0x014f] = g & 0xff;
  }
  return out;
}

function applyCartridgeModeUI(cart) {
  mPageLabel.textContent = cart.mode === 'game' ? 'Frame' : 'Page';
  const gameControlsLabel = document.getElementById('gameControlsLabel');
  if (gameControlsLabel && cart.mode === 'game') gameControlsLabel.textContent = `${cart.title} · continuous`;
  gameControls.hidden = cart.mode !== 'game';
  const gameHelp = document.getElementById('gameHelp');
  if (gameHelp) gameHelp.hidden = cart.mode !== 'game';
  if (cart.mode === 'game') updateGameControlUI();
}

function syncCartSelection() {
  document.querySelectorAll('.cart-btn[data-id]').forEach((el) => {
    el.classList.toggle('active', Boolean(activeCart) && el.dataset.id === activeCart.id);
  });
}

// Local standby screen shown until a cartridge is selected (no home ROM exists on-chain)
function drawHomeScreen() {
  const w = canvas.width;
  const h = canvas.height;
  ctx.fillStyle = '#0e0d16';
  ctx.fillRect(0, 0, w, h);

  ctx.fillStyle = '#6f4fb8';
  ctx.fillRect(0, 0, w, 42);
  ctx.fillStyle = '#f5f4ff';
  ctx.font = '700 22px "IBM Plex Mono", monospace';
  ctx.textAlign = 'center';
  ctx.textBaseline = 'middle';
  ctx.fillText('CHROMATIC SIGNER', w / 2, 22);

  ctx.fillStyle = '#a791e0';
  ctx.font = '600 16px "IBM Plex Mono", monospace';
  ctx.fillText('STANDBY  ·  NO CARTRIDGE', w / 2, 86);

  ctx.fillStyle = '#c0ff01';
  const bx = w / 2 - 58;
  const drawBar = (y) => {
    ctx.beginPath();
    ctx.moveTo(bx + 14, y);
    ctx.lineTo(bx + 116, y);
    ctx.lineTo(bx + 102, y + 14);
    ctx.lineTo(bx, y + 14);
    ctx.closePath();
    ctx.fill();
  };
  drawBar(142);
  ctx.fillStyle = '#9270cc';
  drawBar(166);
  ctx.fillStyle = '#f5f4ff';
  drawBar(190);

  ctx.fillStyle = '#f5f4ff';
  ctx.font = '700 22px "IBM Plex Mono", monospace';
  ctx.fillText('SELECT A CARTRIDGE', w / 2, 266);

  ctx.fillStyle = '#b9b4d1';
  ctx.font = '600 16px "IBM Plex Mono", monospace';
  ctx.fillText('◀ PICK ON THE LEFT', w / 2, 336);

  ctx.strokeStyle = '#332d4f';
  ctx.lineWidth = 2;
  ctx.beginPath();
  ctx.moveTo(28, 376);
  ctx.lineTo(w - 28, 376);
  ctx.stroke();

  ctx.fillStyle = '#8b84aa';
  ctx.font = '500 14px "IBM Plex Mono", monospace';
  ctx.fillText('LIVE ON SOLANA ONCE LOADED', w / 2, 404);

  if (viewer) viewer.updateScreen();
}

function hideScrubStrip() {
  scrubStripToken++;
  scrubStrip.hidden = true;
}

function scrubStripLabel(scrub, romKeyZeroBytes = -1) {
  const fmt = (n) => n.toLocaleString('en-US');
  if (!scrub.allClean) {
    return `RAM SCRUB: ${fmt(scrub.zeroBytes)}/${fmt(scrub.totalBytes)} B ZEROED · ${fmt(scrub.nonZeroBytes)} B REMAIN · ${scrub.scrubRounds}/8 ROUNDS`;
  }
  let label = `RAM SCRUBBED: ${fmt(scrub.zeroBytes)}/${fmt(scrub.totalBytes)} B ZEROED · ${scrub.scrubRounds} ENTROPY ROUNDS`;
  if (scrub.keyMode === 1 && romKeyZeroBytes === 32) label += ' · KEYLESS ROM (0 B stored)';
  return label;
}

async function renderScrubStrip(scrub) {
  if (!scrub) {
    hideScrubStrip();
    return;
  }
  const token = ++scrubStripToken;
  scrubStrip.hidden = false;
  scrubStrip.className = scrub.allClean ? 'scrub-strip clean' : 'scrub-strip warn';
  scrubStrip.textContent = scrubStripLabel(scrub);
  if (!scrub.allClean || scrub.keyMode !== 1) return;
  try {
    const romBytes = await fetchOnChainRom(activeRomPubkey);
    if (token !== scrubStripToken) return;
    const keySlice = romBytes.subarray(0x3fbc, 0x3fdc);
    let zeroBytes = 0;
    for (let i = 0; i < keySlice.length; i++) if (keySlice[i] === 0) zeroBytes++;
    scrubStrip.textContent = scrubStripLabel(scrub, zeroBytes);
  } catch { /* keep the live RAM scrub readout even if ROM fetch fails */ }
}

function renderSolanaState(state, { cu = null } = {}) {
  lastState = state;
  const w = state.wram;
  const st = w[0];
  const hasDanger = w[0x4b];
  let theme = 'violet';
  if (activeCart.mode === 'game') theme = 'game';
  else if (st === 0xa1) theme = 'signed';
  else if (st === 0xee || hasDanger) theme = 'danger';

  renderFbToRgba(state.fb, imgData.data, { theme, scale: 3 });
  ctx.putImageData(imgData, 0, 0);
  if (viewer) viewer.updateScreen();

  if (cu !== null) mCu.textContent = cu.toLocaleString();

  sigHexEl.hidden = false;
  sigHexEl.classList.remove('prose');
  keylessPrompt.hidden = true;
  hideScrubStrip();
  gameControls.hidden = true;

  if (activeCart.mode === 'game') {
    mStatus.textContent = liveSessionActive ? 'LIVE' : 'SIMULATED';
    mStatus.className = 'metric-v ok';
    mPage.textContent = String(state.frameCount);
    sigBlock.hidden = true;
    gameControls.hidden = false;
    updateGameControlUI();
    return;
  }

  const numIx = w[4];
  const curPage = w[0x49];
  mPage.textContent = numIx > 0 ? `${curPage + 1} / ${numIx}` : '-';

  if (st === 0x01) {
    mStatus.textContent = hasDanger ? 'DANGER' : 'READY';
    mStatus.className = hasDanger ? 'metric-v danger' : 'metric-v';
    sigBlock.hidden = true;
  } else if (st === 0x50) {
    const passLen = Math.min(4, state.scrub?.passLen ?? w[0x53] ?? 0);
    mStatus.textContent = `KEYLESS ${passLen}/4`;
    mStatus.className = 'metric-v warn';
    sigBlock.hidden = false;
    sigHeadLabel.textContent = 'Signing key';
    verifyBadge.textContent = '0 B ROM key';
    verifyBadge.className = 'verify-badge';
    sigHexEl.hidden = true;
    keylessPrompt.hidden = false;
    keylessTitle.textContent = `Keyless passphrase (${passLen}/4)`;
    demoKeyBtn.disabled = demoKeyRunning || passLen >= 4;
  } else if (st === 0x51) {
    mStatus.textContent = 'SIGNING';
    mStatus.className = 'metric-v warn';
    sigBlock.hidden = false;
    sigHeadLabel.textContent = 'Ed25519 signature';
    sigHexEl.classList.add('prose');
    sigHexEl.textContent = liveSessionActive
      ? 'Computing RFC 8032 Ed25519 on-chain…'
      : 'Computing RFC 8032 Ed25519 + 8-round RAM scrub on 8-bit LR35902 CPU…';
    verifyBadge.textContent = 'Running 8-bit CPU…';
    verifyBadge.className = 'verify-badge';
  } else if (st === 0xa1) {
    mStatus.textContent = 'SIGNED';
    mStatus.className = 'metric-v ok';
    sigBlock.hidden = false;
    sigHeadLabel.textContent = 'Ed25519 signature';
    verifyAndShowSignature(state.sig);
    renderScrubStrip(state.scrub);
  } else if (st === 0xb0) {
    mStatus.textContent = 'REJECTED';
    mStatus.className = 'metric-v warn';
    sigBlock.hidden = false;
    sigHeadLabel.textContent = 'Result';
    sigHexEl.classList.add('prose');
    sigHexEl.textContent = 'You rejected this transaction.';
    verifyBadge.textContent = 'Rejected';
    verifyBadge.className = 'verify-badge';
  } else {
    mStatus.textContent = 'BLOCKED';
    mStatus.className = 'metric-v danger';
    sigBlock.hidden = false;
    sigHeadLabel.textContent = 'Result';
    sigHexEl.classList.add('prose');
    sigHexEl.textContent = 'The cartridge refused this transaction. Signing stays locked.';
    verifyBadge.textContent = 'Blocked';
    verifyBadge.className = 'verify-badge invalid';
  }
}

async function verifyAndShowSignature(sigBytes) {
  const hex = toHex(sigBytes);
  sigHexEl.textContent = hex;
  try {
    const romBytes = await fetchOnChainRom(activeRomPubkey);
    const entry = activeRomEntry();
    const txMsg = extractSlotTx(romBytes, entry?.slot ?? 0);
    const pub = romBytes.subarray(0x3fdc, 0x3ffc);
    const ok = await verifyEd25519WebCrypto(pub, txMsg, sigBytes);
    if (ok === true) {
      verifyBadge.textContent = 'VALID';
      verifyBadge.className = 'verify-badge valid';
    } else if (ok === false) {
      verifyBadge.textContent = 'INVALID';
      verifyBadge.className = 'verify-badge invalid';
    } else {
      verifyBadge.textContent = 'Signed';
      verifyBadge.className = 'verify-badge valid';
    }
  } catch {
    verifyBadge.textContent = 'Signed';
    verifyBadge.className = 'verify-badge valid';
  }
}

// ---------------------------------------------------------------------------
// Mode 1: In-Browser Local Simulation (fetches live on-chain ROM once, 60 FPS)
// ---------------------------------------------------------------------------
async function bootLocalCartridge() {
  const entry = activeRomEntry();
  const romBytes = await fetchOnChainRom(activeRomPubkey, entry?.file);
  const bootJoy = entry?.bootJoy ?? 0;
  localGb = new GameBoy(romBytes);
  const rc = localGb.init();
  if (rc !== 0) throw new Error(`Cartridge init failed (code ${rc})`);
  localGb.stepFrame(bootJoy, 25000, 1);
  const st = parseStateAccount(localGb.state);
  renderSolanaState(st, { cu: entry?.bootCu ?? null });
  const isGame = activeCart.mode === 'game';
  const hasDanger = !isGame && st.wram[0x4b];
  pushTxRow({
    title: `Boot ${activeCart.title}`,
    tag: hasDanger ? 'DANGER' : 'SIM',
    tagCls: hasDanger ? 'tag-danger' : (isGame ? 'tag-game' : 'tag-ok'),
    meta: `local LR35902 · ${st.totalInsns.toLocaleString()} insns`,
    addr: activeRomPubkey,
  });
}

async function runLocalEd25519Signing(insnsStart) {
  signingAbort = false;
  setSigningVisual(true);
  verifyBadge.textContent = 'Running 8-bit CPU…';
  verifyBadge.className = 'verify-badge';
  sigHexEl.classList.add('prose');
  sigHexEl.textContent = 'Computing RFC 8032 Ed25519 + 8-round RAM scrub on 8-bit LR35902 CPU…';

  signingRowEl = pushTxRow({
    title: 'Local 8-bit Ed25519 + 8x scrub',
    tag: 'SIGNING',
    tagCls: 'tag-game',
    meta: '0% · running LR35902',
    addr: activeRomPubkey,
    progress: 1,
  });

  const t0 = performance.now();
  const gb = localGb;
  let worker = null;
  let abortPoll = null;
  try {
    if (!gb) return;
    worker = new Worker(new URL('./gb_worker.js?v=1', import.meta.url), { type: 'module' });
    const romCopy = gb.rom.slice();
    const stateCopy = gb.state.slice();
    const result = await new Promise((resolve, reject) => {
      let settled = false;
      const finish = (fn, val) => {
        if (settled) return;
        settled = true;
        clearInterval(abortPoll);
        fn(val);
      };
      const abort = () => {
        if (settled || !signingAbort) return;
        if (worker) { worker.terminate(); worker = null; }
        finish(resolve, null);
      };
      abortPoll = setInterval(abort, 100);
      const expInsns = expectedSignInsns(activeCart?.id);
      worker.onmessage = (ev) => {
        if (signingAbort) { abort(); return; }
        const msg = ev.data;
        if (msg.type === 'progress') {
          const done = msg.totalInsns - insnsStart;
          const pct = Math.min(99, Math.round((done / expInsns) * 100));
          mStatus.textContent = `SIGNING ${pct}%`;
          updateTxRow(signingRowEl, {
            meta: `${pct}% · ${(done / 1e6).toFixed(1)}M insns`,
            progress: pct,
          });
        } else if (msg.type === 'done') {
          finish(resolve, msg);
        } else if (msg.type === 'error') {
          finish(reject, new Error(msg.message || 'LR35902 signing error'));
        }
      };
      worker.onerror = (ev) => {
        finish(reject, new Error(ev?.message || 'Signing worker failed'));
      };
      worker.postMessage({ type: 'sign', rom: romCopy, state: stateCopy }, [romCopy.buffer, stateCopy.buffer]);
    });
    if (!signingAbort && result && localGb === gb) {
      localGb.state.set(result.state);
      const finalState = parseStateAccount(localGb.state);
      const secs = ((performance.now() - t0) / 1000).toFixed(2);
      const totalSignInsns = finalState.totalInsns - insnsStart;
      renderSolanaState(finalState);
      updateTxRow(signingRowEl, {
        title: 'Ed25519 signed + RAM scrubbed (SIM)',
        tag: 'SIGNED',
        tagCls: 'tag-ok',
        meta: `${(totalSignInsns / 1e6).toFixed(1)}M LR35902 insns · ${secs}s`,
        progress: 100,
      });
    }
  } finally {
    clearInterval(abortPoll);
    if (worker) worker.terminate();
    setSigningVisual(false);
    signingRowEl = null;
  }
}

async function stepLocalButton(bit) {
  if (!localGb) await bootLocalCartridge();
  const insnsBefore = localGb.getTotalInsns();
  localGb.stepFrame(bit, 20000, 1);
  if (localGb.state[8320] !== 0x51) {
    localGb.stepFrame(0, 5000, 1);
  }
  const st = parseStateAccount(localGb.state);
  renderSolanaState(st);
  if (st.wram[0] === 0x51) {
    await runLocalEd25519Signing(insnsBefore);
    return;
  }
  const hasDanger = st.wram[0x4b];
  pushTxRow({
    title: `${activeCart.title} · ${BTN_LABEL[bit]}`,
    tag: hasDanger ? 'DANGER' : 'SIM',
    tagCls: hasDanger ? 'tag-danger' : 'tag-ok',
    meta: `local LR35902 · ${st.totalInsns.toLocaleString()} insns`,
    addr: activeRomPubkey,
  });
}

// ---------------------------------------------------------------------------
// Sponsored Mainnet Arcade: free attempt, sender-wallet credits, top-up, leaderboard
// ---------------------------------------------------------------------------
function bytesToBase64(bytes) {
  let bin = '';
  for (let i = 0; i < bytes.length; i += 0x8000) {
    bin += String.fromCharCode(...bytes.subarray(i, i + 0x8000));
  }
  return btoa(bin);
}

function base64ToBytes(b64) {
  const bin = atob(b64);
  const out = new Uint8Array(bin.length);
  for (let i = 0; i < bin.length; i++) out[i] = bin.charCodeAt(i);
  return out;
}

async function arcadeApi(path, { method = 'GET', body = null } = {}) {
  const token = arcadeTokenFromStorage(localStorage, crypto);
  const init = { method, headers: arcadeApiHeaders(token), cache: 'no-store' };
  if (body !== null) init.body = JSON.stringify(body);
  const res = await fetch(`/api/${path}`, init);
  let data = null;
  try { data = await res.json(); } catch { data = null; }
  return { status: res.status, ok: res.ok, data };
}

function arcadeStep(payload) {
  return arcadeApi('step', { method: 'POST', body: payload });
}

function isValidSolanaAddress(addr) {
  if (!addr) return false;
  try { return b58decode(addr).length === 32; } catch { return false; }
}

function parseArcadeState(stateBase64) {
  if (!stateBase64) throw new Error('Arcade response missing stateBase64');
  return parseStateAccount(base64ToBytes(stateBase64));
}

function setSessionMsg(text, { highlight = false, ok = false } = {}) {
  if (!sessionMsg) return;
  sessionMsg.textContent = text || '';
  sessionMsg.classList.toggle('highlight', Boolean(highlight));
  sessionMsg.classList.toggle('ok', Boolean(ok));
}

async function fetchArcadeStatusSafe() {
  try {
    const r = await arcadeApi('status');
    if (r.status === 404 || !r.ok || r.data?.ok !== true || r.data?.arcadeEnabled === false) {
      return { arcade: false };
    }
    return { arcade: true, data: r.data };
  } catch {
    return { arcade: false };
  }
}

function applyArcadeStatus(data) {
  if (!data || typeof data !== 'object') return;
  if (typeof data.sponsorPubkey === 'string' && data.sponsorPubkey) arcadeConfig.sponsorPubkey = data.sponsorPubkey;
  if (Number.isFinite(Number(data.lamportsPerCredit))) arcadeConfig.lamportsPerCredit = Number(data.lamportsPerCredit);
  if (Number.isFinite(Number(data.freeMaxTxs))) arcadeConfig.freeMaxTxs = Number(data.freeMaxTxs);
  if (data.player && typeof data.player === 'object') {
    arcadePlayer = data.player;
    updateModeLabels();
    if (!sessionDrawer.hidden) {
      updateArcadeDrawer();
      syncArcadePolling();
    }
  }
}

async function refreshArcadeStatus() {
  const r = await arcadeApi('status');
  if (!r.ok || r.data?.ok !== true) throw new Error(r.data?.error || `Arcade status failed (HTTP ${r.status})`);
  applyArcadeStatus(r.data);
  return r.data;
}

async function probeArcadeMode() {
  const status = await fetchArcadeStatusSafe();
  if (!status.arcade) {
    arcadeMode = false;
    updateModeLabels();
    return false;
  }
  arcadeMode = true;
  applyArcadeStatus(status.data);
  updateModeLabels();
  return true;
}

function updateDrawerMode() {
  if (!arcadePane || !legacyPane) return;
  const isArcade = arcadeMode;
  arcadePane.hidden = !isArcade;
  legacyPane.hidden = isArcade;
  if (sessionDrawerTitle) sessionDrawerTitle.textContent = isArcade ? 'Mainnet Arcade' : 'Mainnet Session';
  if (isArcade) {
    let hasLegacy = false;
    try { hasLegacy = Boolean(localStorage.getItem(STORAGE_KP_KEY)); } catch { hasLegacy = false; }
    legacyReclaimWrap.hidden = !hasLegacy;
    legacySessionBox.hidden = true;
    legacyReclaimToggle.setAttribute('aria-expanded', 'false');
    arcadeRecover = null;
    recoverWalletBtn.hidden = true;
    setSessionMsg('');
  } else {
    legacyReclaimWrap.hidden = true;
    legacySessionBox.hidden = false;
    setSessionMsg('');
  }
}

function updateArcadeDrawer() {
  if (!arcadeMode || !arcadePane) return;
  const sponsor = arcadeConfig.sponsorPubkey || ARCADE_SPONSOR_PUBKEY;
  if (arcadeSponsorAddr) arcadeSponsorAddr.textContent = sponsor;
  const p = arcadePlayer;
  if (arcadeCreditsPill) arcadeCreditsPill.textContent = arcadeCreditsLabel(p);
  if (arcadeBestPill) {
    const best = Number(p?.bestScore || 0);
    arcadeBestPill.hidden = !(best > 0);
    arcadeBestPill.textContent = best > 0 ? `Best: ${best.toLocaleString()} pts` : '';
  }
  if (arcadeWalletInput && document.activeElement !== arcadeWalletInput) {
    arcadeWalletInput.value = p?.senderWallet || '';
  }
  if (arcadeNameInput && document.activeElement !== arcadeNameInput) {
    arcadeNameInput.value = p?.displayName || '';
  }
  if (sendSolBtn) {
    const detected = detectBrowserWallet();
    sendSolBtn.hidden = !detected;
    if (detected) sendSolBtn.title = `Send 0.01 SOL to Competes… from ${detected.name} for 2,000 tx credits`;
  }
  if (recoverWalletBtn && !arcadeRecover) recoverWalletBtn.hidden = true;
}

function stopArcadeTopupPolling() {
  if (arcadeTopupTimer) {
    clearInterval(arcadeTopupTimer);
    arcadeTopupTimer = null;
  }
  if (arcadeTopupStatus) {
    arcadeTopupStatus.classList.remove('polling');
    arcadeTopupStatus.textContent = arcadeMode && !arcadePlayer?.senderWallet
      ? 'Save your sending wallet to auto-check deposits.'
      : 'Checking every 5s…';
  }
}

function syncArcadePolling() {
  if (!arcadeTopupStatus || !sessionDrawer) return;
  const shouldPoll = arcadeMode && !sessionDrawer.hidden && Boolean(arcadePlayer?.senderWallet);
  if (!shouldPoll) {
    stopArcadeTopupPolling();
    return;
  }
  if (!arcadeTopupTimer) {
    arcadeTopupTimer = setInterval(() => {
      if (!arcadeMode || sessionDrawer.hidden || !arcadePlayer?.senderWallet) {
        stopArcadeTopupPolling();
        return;
      }
      checkArcadeTopup();
    }, 5000);
  }
  arcadeTopupStatus.classList.add('polling');
  arcadeTopupStatus.textContent = 'Checking every 5s…';
}

function handleArcadeNeedTopup(message) {
  const msg = message || 'Your free attempt is used and tx credits are empty. Top up Competes… to keep playing.';
  gamePaused = true;
  stopGameLoop();
  arcadeSlotPubkey = null;
  arcadeWaitingToPlay = true;
  mStatus.textContent = 'TOP UP';
  mStatus.className = 'metric-v warn';
  pushTxRow({ title: 'Top-up needed', tag: 'TOP UP', tagCls: 'tag-game', meta: msg });
  showSessionDrawer();
  setSessionMsg(msg, { highlight: true });
  refreshArcadeStatus().catch(() => {});
  loadLeaderboard().catch(() => {});
}

async function bootArcadeCartridge(cart) {
  if (!cart) return false;
  const r = await arcadeApi('boot', { method: 'POST', body: { cartId: cart.id } });
  if (arcadeNeedsTopup(r.status, r.data)) {
    mStatus.textContent = 'TOP UP';
    mStatus.className = 'metric-v warn';
    handleArcadeNeedTopup(r.data?.error || 'Your free attempt is used. Top up Competes… to keep playing.');
    return false;
  }
  if (r.status === 503 || r.data?.code === 'POOL_BUSY') {
    const msg = r.data?.error || 'All Mainnet arcade slots are busy right now. Try again in a moment.';
    mStatus.textContent = 'POOL BUSY';
    mStatus.className = 'metric-v warn';
    pushTxRow({ title: 'Arcade pool busy', tag: 'WAIT', tagCls: 'tag-game', meta: msg });
    setSessionMsg(msg);
    return false;
  }
  if (!r.ok || r.data?.ok !== true) throw new Error(r.data?.error || `Arcade boot failed (HTTP ${r.status})`);
  const d = r.data;
  arcadeSlotPubkey = d.slotPubkey || null;
  applyArcadeStatus({ player: d.player });
  if (!d.stateBase64) throw new Error('Arcade boot response missing stateBase64');
  const st = parseArcadeState(d.stateBase64);
  const bootCu = deployment?.roms?.[cart.id]?.bootCu ?? null;
  renderSolanaState(st, { cu: bootCu });
  if (d.signature) {
    recordTx({
      kind: 'boot',
      title: `Boot ${cart.title}`,
      signature: d.signature,
      cu: bootCu,
      insns: st.totalInsns,
      frame: cart.mode === 'game' ? st.frameCount : null,
      slot: d.slotPubkey || null,
    });
    pushTxRow({
      title: `Boot ${cart.title}`,
      tag: 'CONFIRMED',
      tagCls: cart.mode === 'game' ? 'tag-game' : 'tag-ok',
      meta: `${bootCu ? `${bootCu.toLocaleString()} CU · ` : ''}${st.totalInsns.toLocaleString()} insns`,
      txSig: d.signature,
    });
  }
  arcadeWaitingToPlay = false;
  liveSessionActive = true;
  gamePaused = false;
  hideSessionDrawer();
  return true;
}

async function runArcadeGameLoop(epoch) {
  const title = activeCart.title;
  const slotPubkey = arcadeSlotPubkey;
  if (!slotPubkey) throw new Error('No active Mainnet arcade slot.');
  if (!gameRowEl) {
    gameRowEl = pushTxRow({
      title: `${title} · Frame ${lastState?.frameCount ?? 0}`,
      tag: 'LIVE',
      tagCls: 'tag-game',
      meta: 'Sponsored Mainnet arcade',
      addr: activeRomPubkey,
    });
  }
  const gameCfg = activeCart.onchain || {};
  const frameInsns = gameCfg.maxInsns ?? 17000;
  const txCuLimit = gameCfg.cuLimit ?? 1_400_000;
  const maxFramesPerTx = Math.max(1, Math.min(14, gameCfg.framesPerTx ?? 14));
  let framesPerTx = Math.min(2, maxFramesPerTx);
  let safeCeiling = maxFramesPerTx;
  let steadyAtCeiling = 0;
  while (epoch === gameLoopEpoch && gameLoopActive && !gamePaused) {
    const sentTap = tapGameMask;
    tapGameMask = 0;
    const mask = heldGameMask | sentTap;
    const prevFrame = lastState?.frameCount ?? 0;
    const frames = buildArcadeFrameBatch({ joypadMask: mask, framesPerTx, maxInsns: frameInsns });
    const res = await arcadeStep({ slotPubkey, cuLimit: txCuLimit, frames });
    if (arcadeNeedsTopup(res.status, res.data)) {
      tapGameMask |= sentTap;
      handleArcadeNeedTopup(res.data?.error || 'Out of tx credits. Top up Competes… to keep playing.');
      return;
    }
    if (res.status === 504) {
      tapGameMask |= sentTap;
      continue;
    }
    const errMsg = res.data?.error || '';
    const isCuOverflow = res.data?.code === 'CU_OVERFLOW'
      || errMsg.includes('ProgramFailedToComplete')
      || errMsg.includes('Program failed to complete')
      || errMsg.includes('exceeded CUs')
      || errMsg.includes('ComputationalBudgetExceeded');
    if (framesPerTx > 1 && isCuOverflow) {
      safeCeiling = Math.max(1, framesPerTx - 1);
      framesPerTx = Math.max(1, framesPerTx - 2);
      steadyAtCeiling = 0;
      tapGameMask |= sentTap;
      continue;
    }
    if (!res.ok || res.data?.ok !== true) {
      throw new Error(errMsg || `Arcade step failed (HTTP ${res.status})`);
    }
    const d = res.data;
    applyArcadeStatus({ player: d.player });
    const st = parseArcadeState(d.stateBase64);
    if (epoch !== gameLoopEpoch) return;
    if (st.haltFf === 1 || st.lastInsns < frameInsns - 80) {
      if (framesPerTx < safeCeiling) {
        framesPerTx = Math.min(safeCeiling, framesPerTx < 4 ? framesPerTx * 2 : framesPerTx + 2);
      } else if (safeCeiling < maxFramesPerTx && ++steadyAtCeiling >= 12) {
        steadyAtCeiling = 0;
        safeCeiling = Math.min(maxFramesPerTx, safeCeiling + 1);
      }
    }
    recordTx({
      kind: 'game',
      title: `${title} · frames ${prevFrame + 1}–${st.frameCount}`,
      signature: d.signature,
      cu: txCuLimit,
      insns: st.totalInsns,
      frame: st.frameCount,
      frameFrom: prevFrame + 1,
    });
    renderSolanaState(st);
    updateTxRow(gameRowEl, {
      title: `${title} · Frame ${st.frameCount}`,
      tag: 'LIVE',
      tagCls: 'tag-game',
      meta: `${st.lastInsns.toLocaleString()} insns · ${framesPerTx} frames/tx · sponsored`,
      txSig: d.signature,
    });
    if (d.tetris?.freeRunJustEnded) {
      await handleArcadeFreeRunEnd(d.tetris, d.signature);
      return;
    }
    if (d.tetris?.gameOver) {
      handleArcadePaidGameOver(d.tetris, d.signature);
      return;
    }
  }
}

async function handleArcadeFreeRunEnd(tetris, sig) {
  const score = Number(tetris?.score || 0);
  const lines = Number(tetris?.lines || 0);
  const level = Number(tetris?.level || 1);
  gamePaused = true;
  stopGameLoop();
  arcadeSlotPubkey = null;
  arcadeWaitingToPlay = true;
  const title = activeCart?.title || 'Tetris';
  updateTxRow(gameRowEl, {
    title: `${title} · Game Over`,
    tag: 'COMPLETE',
    tagCls: 'tag-game',
    meta: `Score ${score.toLocaleString()} · ${lines.toLocaleString()} lines`,
    txSig: sig || null,
    progress: 100,
  });
  pushTxRow({
    title: `Free run complete · Score ${score.toLocaleString()} on leaderboard`,
    tag: 'GAME OVER',
    tagCls: 'tag-game',
    meta: `${lines.toLocaleString()} lines · Level ${level}`,
    txSig: sig || null,
  });
  showSessionDrawer();
  setSessionMsg(
    `Free run complete — your score of ${score.toLocaleString()} is recorded on the leaderboard. Top up Competes… (0.01 SOL = 2,000 txs) to keep playing!`,
    { highlight: true },
  );
  await loadLeaderboard().catch(() => {});
}

function handleArcadePaidGameOver(tetris, sig) {
  const score = Number(tetris?.score || 0);
  const lines = Number(tetris?.lines || 0);
  gamePaused = true;
  stopGameLoop();
  arcadeSlotPubkey = null;
  const title = activeCart?.title || 'Tetris';
  updateTxRow(gameRowEl, {
    title: `${title} · Game Over`,
    tag: 'GAME OVER',
    tagCls: 'tag-game',
    meta: `Score ${score.toLocaleString()} · ${lines.toLocaleString()} lines`,
    txSig: sig || null,
    progress: 100,
  });
  pushTxRow({
    title: `Game Over · Score ${score.toLocaleString()}`,
    tag: 'GAME OVER',
    tagCls: 'tag-game',
    meta: `${lines.toLocaleString()} lines · Level ${Number(tetris?.level || 1)}`,
    txSig: sig || null,
  });
  loadLeaderboard().catch(() => {});
}

async function sendArcadeButton(bit) {
  const slotPubkey = arcadeSlotPubkey;
  if (!slotPubkey) throw new Error('No active Mainnet arcade slot.');
  const btnName = BTN_LABEL[bit] || 'Input';
  const press = await arcadeStep({
    slotPubkey,
    cuLimit: 1_400_000,
    frames: buildArcadeFrameBatch({ joypadMask: bit, framesPerTx: 1, maxInsns: 30000 }),
  });
  if (arcadeNeedsTopup(press.status, press.data)) {
    handleArcadeNeedTopup(press.data?.error || 'Out of tx credits. Top up Competes… to keep playing.');
    return;
  }
  if (!press.ok || press.data?.ok !== true) throw new Error(press.data?.error || `Arcade press failed (HTTP ${press.status})`);
  applyArcadeStatus({ player: press.data.player });
  let st = parseArcadeState(press.data.stateBase64);
  renderSolanaState(st);
  if (st.wram[0] === 0x51) {
    await runArcadeEd25519Signing(st.totalInsns, press.data.signature, 1_400_000);
    return;
  }
  recordTx({
    kind: 'input',
    title: `${activeCart.title} · ${btnName}`,
    signature: press.data.signature,
    cu: 1_400_000,
    insns: st.totalInsns,
  });
  const release = await arcadeStep({
    slotPubkey,
    cuLimit: 400_000,
    frames: buildArcadeFrameBatch({ joypadMask: 0, framesPerTx: 1, maxInsns: 20000 }),
  });
  if (arcadeNeedsTopup(release.status, release.data)) {
    handleArcadeNeedTopup(release.data?.error || 'Out of tx credits. Top up Competes… to keep playing.');
    return;
  }
  if (!release.ok || release.data?.ok !== true) throw new Error(release.data?.error || `Arcade release failed (HTTP ${release.status})`);
  applyArcadeStatus({ player: release.data.player });
  st = parseArcadeState(release.data.stateBase64);
  renderSolanaState(st);
  if (st.wram[0] === 0x51) {
    await runArcadeEd25519Signing(st.totalInsns, release.data.signature || press.data.signature, 400_000);
    return;
  }
  recordTx({
    kind: 'input',
    title: `${activeCart.title} · ${btnName} release`,
    signature: release.data.signature,
    cu: 400_000,
    insns: st.totalInsns,
  });
  pushTxRow({
    title: `${activeCart.title} · ${btnName}`,
    tag: 'CONFIRMED',
    tagCls: 'tag-ok',
    meta: `${st.totalInsns.toLocaleString()} insns`,
    txSig: release.data.signature || press.data.signature,
  });
}

async function runArcadeEd25519Signing(insnsStart, startSig, startCu = null) {
  const slotPubkey = arcadeSlotPubkey;
  const initialState = lastState;
  if (!slotPubkey) throw new Error('No active Mainnet arcade slot.');
  if (!initialState || !initialState.wram) throw new Error('Missing signing state.');
  signingAbort = false;
  setSigningVisual(true);
  verifyBadge.textContent = 'Running on-chain signing';
  verifyBadge.className = 'verify-badge';
  sigHexEl.classList.add('prose');
  sigHexEl.textContent = 'Computing RFC 8032 Ed25519 on-chain…';

  signingRowEl = pushTxRow({
    title: 'On-chain Ed25519 signing',
    tag: 'SIGNING',
    tagCls: 'tag-game',
    meta: '1 tx confirmed · 1%',
    txSig: startSig,
    progress: 1,
  });
  recordTx({
    kind: 'sign-start',
    title: 'On-chain Ed25519 signing start',
    signature: startSig,
    cu: startCu,
    insns: insnsStart,
  });

  const t0 = performance.now();
  const MAX_CONCURRENT = 2;
  let sentTxs = 1;
  let nonce = 1;
  let lastSig = startSig;
  let cur = initialState;
  let targetInsns = expectedSignInsns(activeCart?.id);
  let landedInsns = Math.max(0, cur.totalInsns - insnsStart);
  let queuedInsns = 0;
  let burstError = null;
  const inFlight = new Set();

  const launchBurst = () => {
    if (signingAbort || cur.wram[0] === 0xa1) return;
    const burst = buildArcadeSignBurst({
      landedInsns,
      queuedInsns,
      nonce,
      targetInsns,
      maxBurst: ARCADE_MAX_SIGN_BURST,
    });
    if (!burst.items.length) return;
    nonce = burst.nextNonce;
    queuedInsns += burst.burstInsns;
    const promise = arcadeStep({ slotPubkey, signBurst: burst.items })
      .then((res) => {
        if (signingAbort) return;
        if (arcadeNeedsTopup(res.status, res.data)) {
          burstError = Object.assign(new Error(res.data?.error || 'Out of tx credits during signing.'), { needTopup: true });
          signingAbort = true;
          return;
        }
        if (!res.ok || res.data?.ok !== true) {
          throw new Error(res.data?.error || `Signing burst failed (HTTP ${res.status})`);
        }
        applyArcadeStatus({ player: res.data.player });
        const sigs = Array.isArray(res.data.signatures)
          ? res.data.signatures.filter((s) => typeof s === 'string' && s)
          : [];
        sentTxs += sigs.length;
        if (sigs.length) {
          lastSig = sigs[sigs.length - 1];
          recordTxs(sigs.map((signature) => ({
            kind: 'sign',
            title: 'On-chain Ed25519 sign batch',
            signature,
            cu: 1_400_000,
            insns: burst.burstInsns,
          })));
        }
        if (res.data.stateBase64) {
          const next = parseArcadeState(res.data.stateBase64);
          if (next.totalInsns >= cur.totalInsns || next.wram[0] === 0xa1) cur = next;
          landedInsns = Math.max(0, cur.totalInsns - insnsStart);
        }
        if (cur.wram[0] !== 0xa1 && landedInsns >= targetInsns) {
          targetInsns = landedInsns + ARCADE_SIGN_PER_IX_SAFE * 2;
        }
        const pct = Math.min(99, Math.round((landedInsns / targetInsns) * 100));
        mStatus.textContent = `SIGNING ${pct}%`;
        updateTxRow(signingRowEl, {
          meta: `${sentTxs} txs · ${pct}%`,
          txSig: lastSig,
          progress: pct,
        });
      })
      .catch((err) => {
        if (!burstError) burstError = err;
      })
      .finally(() => {
        queuedInsns = Math.max(0, queuedInsns - burst.burstInsns);
        inFlight.delete(promise);
      });
    inFlight.add(promise);
  };

  try {
    while (!signingAbort && cur.wram[0] !== 0xa1) {
      while (!signingAbort && inFlight.size < MAX_CONCURRENT && cur.wram[0] !== 0xa1) {
        const before = inFlight.size;
        launchBurst();
        if (inFlight.size === before) break;
      }
      if (burstError) break;
      if (!inFlight.size) {
        if (cur.wram[0] === 0xa1) break;
        if (landedInsns >= targetInsns) {
          targetInsns = landedInsns + ARCADE_SIGN_PER_IX_SAFE * 2;
          continue;
        }
        break;
      }
      await Promise.race(inFlight);
    }
    if (inFlight.size) await Promise.all([...inFlight]);
    if (burstError) {
      if (burstError.needTopup) {
        handleArcadeNeedTopup(burstError.message);
        return;
      }
      throw burstError;
    }
    if (signingAbort) return;
    if (cur.wram[0] !== 0xa1) throw new Error('Signing stalled before completion.');
    const finalRes = await arcadeStep({
      slotPubkey,
      cuLimit: 400_000,
      frames: buildArcadeFrameBatch({ joypadMask: 0, framesPerTx: 1, maxInsns: 25000 }),
    });
    if (arcadeNeedsTopup(finalRes.status, finalRes.data)) {
      handleArcadeNeedTopup(finalRes.data?.error || 'Out of tx credits.');
      return;
    }
    if (!finalRes.ok || finalRes.data?.ok !== true) {
      throw new Error(finalRes.data?.error || `Final frame failed (HTTP ${finalRes.status})`);
    }
    applyArcadeStatus({ player: finalRes.data.player });
    const finalState = parseArcadeState(finalRes.data.stateBase64);
    const finalSig = finalRes.data.signature;
    const secs = ((performance.now() - t0) / 1000).toFixed(2);
    renderSolanaState(finalState);
    recordTx({
      kind: 'sign',
      title: 'On-chain Ed25519 final frame',
      signature: finalSig,
      cu: 400_000,
      insns: finalState.totalInsns,
    });
    updateTxRow(signingRowEl, {
      title: 'On-chain Ed25519 signed',
      tag: 'SIGNED',
      tagCls: 'tag-ok',
      meta: `${sentTxs + 1} txs · ${secs}s`,
      txSig: finalSig,
      progress: 100,
    });
  } finally {
    signingAbort = true;
    setSigningVisual(false);
    signingRowEl = null;
  }
}

async function resumeArcadeAfterTopup() {
  if (busy) return false;
  arcadeWaitingToPlay = false;
  const cart = activeCart || CARTRIDGES.find((c) => c.id === 'tetris') || CARTRIDGES[4];
  liveSessionActive = true;
  gamePaused = false;
  arcadeSlotPubkey = null;
  setModeSwitch('live');
  hideSessionDrawer();
  await selectCartridge(cart);
  return true;
}

async function maybeResumeArcadeAfterTopup() {
  if (!arcadeMode || !arcadePlayer?.canPlay) return false;
  if (busy) {
    try { await waitForIdle(15000); } catch { return false; }
  }
  return resumeArcadeAfterTopup();
}

async function checkArcadeTopup({ manual = false } = {}) {
  if (arcadeTopupChecking || !arcadeMode) return null;
  if (manual && !arcadePlayer?.senderWallet) {
    setSessionMsg('Save your sending wallet first, then send SOL to Competes… and check again.', { highlight: true });
    return null;
  }
  arcadeTopupChecking = true;
  try {
    const r = await arcadeApi('check-topup', { method: 'POST', body: {} });
    if (!r.ok || r.data?.ok !== true) {
      if (manual) setSessionMsg(r.data?.error || `Deposit check failed (HTTP ${r.status}).`, { highlight: true });
      return null;
    }
    const d = r.data;
    applyArcadeStatus({ player: d.player });
    const newlyTxs = Number(d.newlyCreditedTxs || 0);
    const newlyLamports = Number(d.newlyCreditedLamports || 0);
    const matched = Array.isArray(d.matchedSigs) ? d.matchedSigs.filter((sig) => typeof sig === 'string' && sig) : [];
    if (newlyTxs > 0) {
      const creditMsg = `+${newlyTxs.toLocaleString()} tx credits added!`;
      if (matched.length) {
        recordTxs(matched.map((signature) => ({
          kind: 'topup',
          title: `Arcade top-up +${newlyTxs.toLocaleString()} tx credits`,
          signature,
        })));
      }
      const solText = newlyLamports > 0 ? `${solAmount(newlyLamports, 4)} SOL · ` : '';
      pushTxRow({
        title: creditMsg,
        tag: 'CREDITED',
        tagCls: 'tag-ok',
        meta: `${solText}${matched.length} tx${matched.length === 1 ? '' : 's'} matched`,
        txSig: matched[matched.length - 1] || null,
      });
      updateArcadeDrawer();
      updateModeLabels();
      setSessionMsg(creditMsg, { ok: true });
      if (arcadeWaitingToPlay) await maybeResumeArcadeAfterTopup();
    } else if (manual) {
      setSessionMsg('No new deposit found yet. Send SOL to Competes… and we\'ll credit it automatically.', { highlight: false });
    }
    return d;
  } catch (err) {
    if (manual) setSessionMsg(err?.message || String(err), { highlight: true });
    return null;
  } finally {
    arcadeTopupChecking = false;
  }
}

function renderLeaderboardError(message) {
  leaderboardEntries = [];
  if (leaderboardRows) leaderboardRows.textContent = '';
  if (leaderboardEmpty) {
    leaderboardEmpty.hidden = false;
    leaderboardEmpty.textContent = message;
  }
}

function renderLeaderboard(entries) {
  if (!leaderboardRows || !leaderboardEmpty) return;
  leaderboardRows.textContent = '';
  if (!entries.length) {
    leaderboardEmpty.hidden = false;
    leaderboardEmpty.textContent = 'No verified runs yet. Play your free attempt on Mainnet to claim #1.';
    return;
  }
  leaderboardEmpty.hidden = true;
  const selfWallet = arcadePlayer?.senderWallet || null;
  for (const entry of entries) {
    const row = document.createElement('div');
    row.className = 'lb-row';
    if (selfWallet && entry.senderWallet && entry.senderWallet === selfWallet) row.classList.add('self');

    const rank = Number(entry.rank || 0);
    const rankEl = document.createElement('span');
    rankEl.className = 'lb-rank';
    if (rank >= 1 && rank <= 3) rankEl.classList.add(`lb-rank-${rank}`);
    rankEl.textContent = rank > 0 ? String(rank) : '–';

    const playerEl = document.createElement('div');
    playerEl.className = 'lb-player';
    const nameEl = document.createElement('span');
    nameEl.className = 'lb-name';
    nameEl.textContent = entry.displayName || 'Anonymous';
    const walletEl = document.createElement('span');
    walletEl.className = 'lb-wallet';
    walletEl.textContent = entry.walletShort || shortPk(entry.senderWallet);
    playerEl.append(nameEl, walletEl);

    const scoreEl = document.createElement('span');
    scoreEl.className = 'lb-score';
    scoreEl.textContent = Number(entry.score || 0).toLocaleString();

    const linesEl = document.createElement('span');
    linesEl.className = 'lb-lines';
    linesEl.textContent = `${Number(entry.lines || 0).toLocaleString()} · Lv ${Number(entry.level || 1)}`;

    const proofEl = document.createElement('a');
    proofEl.className = 'lb-proof';
    if (entry.txSig) {
      proofEl.href = `https://explorer.solana.com/tx/${entry.txSig}`;
      proofEl.target = '_blank';
      proofEl.rel = 'noopener noreferrer';
      proofEl.textContent = 'Proof ↗';
      proofEl.setAttribute('aria-label', `View proof for ${entry.displayName || 'player'} on Solana Explorer`);
    } else {
      proofEl.textContent = '—';
    }

    row.append(rankEl, playerEl, scoreEl, linesEl, proofEl);
    leaderboardRows.appendChild(row);
  }
}

async function loadLeaderboard() {
  const seq = ++leaderboardReqSeq;
  if (refreshLeaderboardBtn) refreshLeaderboardBtn.disabled = true;
  if (leaderboardEmpty && !leaderboardEntries.length) {
    leaderboardEmpty.hidden = false;
    leaderboardEmpty.textContent = 'Loading leaderboard…';
  }
  try {
    const r = await arcadeApi('leaderboard');
    if (seq !== leaderboardReqSeq) return;
    if (!r.ok || r.data?.ok !== true) {
      renderLeaderboardError(r.status === 404
        ? 'Leaderboard is unavailable in offline preview.'
        : (r.data?.error || `Could not load leaderboard (HTTP ${r.status}).`));
      return;
    }
    if (typeof r.data.sponsorPubkey === 'string' && r.data.sponsorPubkey) arcadeConfig.sponsorPubkey = r.data.sponsorPubkey;
    leaderboardEntries = Array.isArray(r.data.entries) ? r.data.entries : [];
    renderLeaderboard(leaderboardEntries);
  } catch (err) {
    if (seq !== leaderboardReqSeq) return;
    renderLeaderboardError(err?.message ? `Could not load leaderboard: ${err.message}` : 'Could not load leaderboard.');
  } finally {
    if (seq === leaderboardReqSeq && refreshLeaderboardBtn) refreshLeaderboardBtn.disabled = false;
  }
}

function openLeaderboardModal() {
  if (!leaderboardModal || !leaderboardModal.hidden) return;
  heldGameMask = 0;
  tapGameMask = 0;
  leaderboardModal.hidden = false;
  requestAnimationFrame(() => leaderboardModal.classList.add('open'));
  document.body.classList.add('modal-open');
  closeLeaderboardBtn.focus({ preventScroll: true });
  loadLeaderboard();
}

function closeLeaderboardModal() {
  if (!leaderboardModal || leaderboardModal.hidden) return;
  leaderboardModal.classList.remove('open');
  if (proofsModal.hidden) document.body.classList.remove('modal-open');
  setTimeout(() => {
    if (!leaderboardModal.classList.contains('open')) leaderboardModal.hidden = true;
  }, 200);
  openLeaderboardBtn.focus({ preventScroll: true });
}

async function walletMatchesSender(detected, senderWallet) {
  if (!detected?.provider) return false;
  let pk = detected.provider.publicKey?.toBase58?.() || null;
  if (!pk) {
    try {
      const resp = await detected.provider.connect();
      pk = (resp?.publicKey ?? detected.provider.publicKey)?.toBase58?.() || null;
    } catch {
      return false;
    }
  }
  return pk === senderWallet;
}

// ---------------------------------------------------------------------------
// Mode 2: Live Mainnet Session
// ---------------------------------------------------------------------------
async function ensureSessionKeypairs() {
  if (!sessionKp) {
    const saved = localStorage.getItem(STORAGE_KP_KEY);
    if (saved) {
      try {
        sessionKp = await importKeypairFromJwk(JSON.parse(saved));
      } catch {
        throw new Error('Stored session key could not be read. It was left untouched to avoid losing any funds — export/back up the value of leangb_solana_session_jwk_v1 or clear it explicitly to generate a new session.');
      }
    } else {
      sessionKp = await generateKeypair();
      localStorage.setItem(STORAGE_KP_KEY, JSON.stringify(sessionKp.jwk));
      localStorage.removeItem(STORAGE_WALLET_KEY);
      connectedWalletPubkey = null;
    }
  }
  if (!stateKp) {
    const savedSt = localStorage.getItem(STORAGE_STATE_KEY);
    if (savedSt) {
      try {
        stateKp = await importKeypairFromJwk(JSON.parse(savedSt));
      } catch {
        throw new Error('Stored state key could not be read. It was left untouched to avoid orphaning a funded StateAcct — export/back up leangb_solana_state_jwk_v1 or clear it explicitly to generate a new one.');
      }
    } else {
      stateKp = await generateKeypair();
      localStorage.setItem(STORAGE_STATE_KEY, JSON.stringify(stateKp.jwk));
    }
  }
  if (!connectedWalletPubkey) connectedWalletPubkey = localStorage.getItem(STORAGE_WALLET_KEY);
  sessionPubkeyEl.textContent = sessionKp.pubkey;
}

async function ensureStateRent() {
  if (stateRentLamports == null) {
    stateRentLamports = await rpc.getMinimumBalanceForRentExemption(COMPACT_STATE_SIZE);
  }
  return stateRentLamports;
}

function fundingLamports() {
  return (stateRentLamports ?? 0) + FUNDING_FEE_BUFFER_LAMPORTS;
}

function fundingMinLamports() {
  return (stateRentLamports ?? 0) + FUNDING_MIN_BUFFER_LAMPORTS;
}

function solAmount(lamports, digits = 4) {
  return (lamports / 1e9).toFixed(digits).replace(/\.?0+$/, '');
}

function noWalletMsg() {
  const amount = stateRentLamports != null ? `~${solAmount(fundingLamports(), 4)} SOL` : 'the required SOL amount';
  return `No Solana wallet extension found. This session wallet is stored only in this browser — clearing browser data loses it and any SOL sent to it. Use Backup session to save a private-key backup file, send ${amount} to the session address above, then enter a refund address above before using Close & Reclaim.`;
}

function updateFundingUI(detected) {
  if (sessionRentNote && stateRentLamports != null) {
    sessionRentNote.textContent = `~${solAmount(stateRentLamports, 4)} SOL refundable rent`;
  }
  if (!fundWalletBtn) return;
  const exact = stateRentLamports != null ? solAmount(fundingLamports(), 4) : null;
  const label = stateRentLamports != null ? solAmount(fundingLamports(), 3) : null;
  if (detected) {
    fundWalletBtn.textContent = label ? `Fund ${label} SOL via ${detected.name}` : `Fund session wallet via ${detected.name}`;
    fundWalletBtn.title = exact
      ? `Connect ${detected.name}, sign twice to derive this browser's session keys, then approve ${exact} SOL funding`
      : "Connect a Solana wallet, sign twice to derive this browser's session keys, then approve the session funding transfer";
  } else {
    fundWalletBtn.textContent = label ? `Fund ${label} SOL manually` : 'Fund session wallet';
    fundWalletBtn.title = exact
      ? `No wallet extension found — send ${exact} SOL to the session address above, then use Refresh balance & boot`
      : 'No wallet extension found — send the session rent plus fee amount to the session address above';
  }
}

async function refreshSessionBalance() {
  await ensureSessionKeypairs();
  const lamports = await rpc.getBalance(sessionKp.pubkey);
  const sol = lamports / 1e9;
  sessionBalanceEl.textContent = `${sol.toFixed(4)} SOL`;
  if (stateRentLamports == null) {
    try { await ensureStateRent(); } catch { /* keep neutral tag when rent is unavailable */ }
  }
  sessionBalanceEl.className = stateRentLamports != null && lamports >= fundingMinLamports() ? 'tag tag-ok' : 'tag';
  return lamports;
}

async function ensureOnChainStateAccount() {
  const existing = await rpc.getAccountBytes(stateKp.pubkey);
  if (existing && existing.length >= COMPACT_STATE_SIZE) return false;
  const rent = await ensureStateRent();
  const bal = await rpc.getBalance(sessionKp.pubkey);
  if (bal < rent + 500_000) {
    throw new Error(`Need at least ${solAmount(rent + 500_000, 4)} SOL in session wallet (have ${solAmount(bal, 4)} SOL)`);
  }
  sessionMsg.textContent = 'Creating personal StateAcct on Solana…';
  const sig = await rpc.sendAndConfirm(
    sessionKp,
    [stateKp],
    [createAccountIx(sessionKp.pubkey, stateKp.pubkey, rent, COMPACT_STATE_SIZE, deployment.programId)],
    { cuLimit: 100_000 },
  );
  recordTx({ kind: 'init', title: 'Create StateAcct', signature: sig, cu: 100_000 });
  return true;
}

async function activateLiveSession() {
  try {
    busy = true;
    await verifyRpcTrust();
    const detected = detectBrowserWallet();
    if (detected && !sessionKp && !localStorage.getItem(STORAGE_KP_KEY)) {
      sessionMsg.textContent = `Connect ${detected.name} to derive your recoverable session wallet (2 signatures).`;
      return;
    }
    await ensureSessionKeypairs();
    const bal = await refreshSessionBalance();
    await ensureStateRent();
    const existing = await rpc.getAccountBytes(stateKp.pubkey);
    if (!existing && bal < fundingMinLamports()) {
      sessionMsg.textContent = `Fund ${shortPk(sessionKp.pubkey)} with ≥${solAmount(fundingMinLamports(), 4)} ${deployment.cluster} SOL, then click Refresh & Boot.`;
      setModeSwitch('sim');
      return;
    }

    await ensureOnChainStateAccount();
    liveSessionActive = true;
    setModeSwitch('live');
    closeSessionBtn.hidden = false;
    hideSessionDrawer();
    sessionMsg.textContent = sessionNotice;

    if (activeCart) await bootCurrentCartridgeOnChain();
  } catch (err) {
    sessionMsg.textContent = err.message || String(err);
  } finally {
    busy = false;
  }
}

async function bootCurrentCartridgeOnChain() {
  const prog = deployment.programId;
  const rom = activeRomPubkey;
  const bootJoy = activeRomEntry()?.bootJoy ?? 0;
  const sig = await rpc.sendAndConfirm(
    sessionKp,
    [],
    [
      initIx(prog, rom, stateKp.pubkey),
      stepFrameIx(prog, rom, stateKp.pubkey, bootJoy, 25000, 1),
    ],
    { cuLimit: 1_200_000 },
  );
  const raw = await rpc.getAccountBytes(stateKp.pubkey);
  const st = parseStateAccount(raw);
  const bootCu = deployment.roms[activeCart.id]?.bootCu ?? null;
  renderSolanaState(st, { cu: bootCu });
  recordTx({
    kind: 'boot',
    title: `Boot ${activeCart.title}`,
    signature: sig,
    cu: bootCu,
    insns: st.totalInsns,
    frame: activeCart.mode === 'game' ? st.frameCount : null,
  });
  pushTxRow({
    title: `Boot ${activeCart.title}`,
    tag: 'CONFIRMED',
    tagCls: activeCart.mode === 'game' ? 'tag-game' : 'tag-ok',
    meta: `${bootCu ? `${bootCu.toLocaleString()} CU · ` : ''}${st.totalInsns.toLocaleString()} insns`,
    txSig: sig,
  });
  await refreshSessionBalance();
  if (activeCart.mode === 'game') startGameLoop();
}

async function sendOnChainButton(bit) {
  const prog = deployment.programId;
  const rom = activeRomPubkey;
  const btnName = BTN_LABEL[bit] || 'Input';

  const sig = await rpc.sendAndConfirm(
    sessionKp,
    [],
    [stepFrameIx(prog, rom, stateKp.pubkey, bit, 30000, 1)],
    { cuLimit: 1_400_000 },
  );
  let st = parseStateAccount(await rpc.getAccountBytes(stateKp.pubkey));
  renderSolanaState(st);

  if (st.wram[0] === 0x51) {
    await runOnChainEd25519Signing(st.totalInsns, sig, 1_400_000);
    return;
  }
  recordTx({
    kind: 'input',
    title: `${activeCart.title} · ${btnName}`,
    signature: sig,
    cu: 1_400_000,
    insns: st.totalInsns,
  });

  const relSig = await rpc.sendAndConfirm(
    sessionKp,
    [],
    [stepFrameIx(prog, rom, stateKp.pubkey, 0, 20000, 1)],
    { cuLimit: 400_000 },
  );
  st = parseStateAccount(await rpc.getAccountBytes(stateKp.pubkey));
  renderSolanaState(st);
  if (st.wram[0] === 0x51) {
    await runOnChainEd25519Signing(st.totalInsns, relSig || sig, 400_000);
    return;
  }
  recordTx({
    kind: 'input',
    title: `${activeCart.title} · ${btnName} release`,
    signature: relSig,
    cu: 400_000,
    insns: st.totalInsns,
  });
  pushTxRow({
    title: `${activeCart.title} · ${btnName}`,
    tag: 'CONFIRMED',
    tagCls: 'tag-ok',
    meta: `${st.totalInsns.toLocaleString()} insns`,
    txSig: relSig || sig,
  });
}

async function runOnChainEd25519Signing(insnsStart, startSig, startCu = null) {
  signingAbort = false;
  setSigningVisual(true);
  verifyBadge.textContent = 'Running ~170 live txs';
  verifyBadge.className = 'verify-badge';
  sigHexEl.textContent = 'Computing RFC 8032 Ed25519 on-chain…';

  // Collapse the entire ~170-tx pipelined signing stream into ONE live updating row
  signingRowEl = pushTxRow({
    title: 'On-chain Ed25519 signing',
    tag: 'SIGNING',
    tagCls: 'tag-game',
    meta: '1 tx confirmed · 1%',
    txSig: startSig,
    progress: 1,
  });
  recordTx({
    kind: 'sign-start',
    title: 'On-chain Ed25519 signing start',
    signature: startSig,
    cu: startCu,
    insns: insnsStart,
  });

  const t0 = performance.now();
  const prog = deployment.programId;
  const rom = activeRomPubkey;
  const isPublicDevnet = rpc.url.includes('api.devnet.solana.com');
  const isLocalRpc = /^https?:\/\/(127\.0\.0\.1|localhost)(:|\/|$)/.test(rpc.url);
  const maxInFlight = isPublicDevnet ? 6 : (isLocalRpc ? 40 : 28);
  const sendBurst = isPublicDevnet ? 1 : (isLocalRpc ? 16 : 8);
  const sendStaggerMs = isPublicDevnet ? 560 : (isLocalRpc ? 0 : 8);
  const pollMs = isPublicDevnet ? 250 : 60;
  const okProcessed = new Set(['processed', 'confirmed', 'finalized']);

  let sentTxs = 1;
  let nonce = 1;
  let lastSig = startSig;

  try {
    let cur = parseStateAccount(await rpc.getAccountBytes(stateKp.pubkey, 'processed'));
    let targetInsns = expectedSignInsns(activeCart?.id);
    let landedInsns = Math.max(0, cur.totalInsns - insnsStart);
    const inFlight = [];

    const sumInFlightInsns = () => {
      let s = 0;
      for (let i = 0; i < inFlight.length; i++) s += inFlight[i].insns;
      return s;
    };

    while (!signingAbort && cur.wram[0] !== 0xa1) {
      if (sentTxs > 600) throw new Error('Signing exceeded 600 txs');

      // Keep the validator banking stage continuously fed with 2-ix transactions
      while (!signingAbort && inFlight.length < maxInFlight && (landedInsns + sumInFlightInsns()) < targetInsns) {
        const slotsFree = maxInFlight - inFlight.length;
        const burst = Math.min(sendBurst, slotsFree);
        const bh = await rpc.getLatestBlockhash(true);
        let queuedEnd = landedInsns + sumInFlightInsns();
        const specs = [];
        for (let i = 0; i < burst && queuedEnd < targetInsns; i++) {
          const perIx = pickSignPerIxInsns(landedInsns, queuedEnd);
          const ix0Insns = perIx + ((nonce + i) & 0xff);
          const txInsns = ix0Insns + perIx;
          const ixs = [
            setComputeUnitLimitIx(1_400_000),
            stepFrameIx(prog, rom, stateKp.pubkey, 0, ix0Insns, 0),
            stepFrameIx(prog, rom, stateKp.pubkey, 0, perIx, 0),
          ];
          specs.push({ txInsns, ixs });
          queuedEnd += txInsns;
        }
        if (!specs.length) break;
        nonce += specs.length;

        const signedBatch = await Promise.all(
          specs.map((sp) => signLegacyTx(sessionKp, [], bh, sp.ixs)),
        );
        const sentBatch = await Promise.all(
          signedBatch.map(async (signed, idx) => {
            if (sendStaggerMs > 0 && idx > 0) {
              await new Promise((r) => setTimeout(r, idx * sendStaggerMs));
            }
            const sig = await rpc.call('sendTransaction', [signed.b64, { encoding: 'base64', skipPreflight: true }]);
            return {
              sig,
              b64: signed.b64,
              insns: specs[idx].txInsns,
              sentAt: Date.now(),
              lastSendAt: Date.now(),
              entry: { kind: 'sign', title: 'On-chain Ed25519 sign batch', signature: sig, cu: 1_400_000, insns: specs[idx].txInsns },
            };
          }),
        );
        inFlight.push(...sentBatch);
      }

      if (signingAbort) break;

      if (inFlight.length > 0) {
        const statuses = (await rpc.call('getSignatureStatuses', [inFlight.map((x) => x.sig)])).value;
        const now = Date.now();
        const newlyConfirmed = [];
        let writeIdx = 0;
        let evicted = false;
        for (let i = 0; i < inFlight.length; i++) {
          const item = inFlight[i];
          const v = statuses[i];
          if (v && okProcessed.has(v.confirmationStatus)) {
            if (v.err) throw new Error(`Tx ${item.sig} failed: ${JSON.stringify(v.err)}`);
            landedInsns += item.insns;
            sentTxs++;
            lastSig = item.sig;
            newlyConfirmed.push(item.entry);
            continue;
          }
          if (now - item.sentAt >= 15000) {
            evicted = true;
            rpc._cachedBh = null;
            continue;
          }
          if (now - item.lastSendAt >= 2200) {
            item.lastSendAt = now;
            rpc.call('sendTransaction', [item.b64, { encoding: 'base64', skipPreflight: true }]).catch(() => {});
          }
          inFlight[writeIdx++] = item;
        }
        inFlight.length = writeIdx;

        if (newlyConfirmed.length > 0) {
          recordTxs(newlyConfirmed);
          const pct = Math.min(99, Math.round((landedInsns / targetInsns) * 100));
          mStatus.textContent = `SIGNING ${pct}%`;
          updateTxRow(signingRowEl, {
            meta: `${sentTxs} txs · ${pct}%`,
            txSig: lastSig,
            progress: pct,
          });
        }

        if (evicted && inFlight.length === 0) {
          cur = parseStateAccount(await rpc.getAccountBytes(stateKp.pubkey, 'processed'));
          landedInsns = Math.max(0, cur.totalInsns - insnsStart);
          continue;
        }

        if (newlyConfirmed.length === 0 && inFlight.length > 0) {
          await new Promise((r) => setTimeout(r, pollMs));
        }
      }

      if (inFlight.length === 0) {
        cur = parseStateAccount(await rpc.getAccountBytes(stateKp.pubkey, 'processed'));
        if (cur.wram[0] === 0xa1) break;
        landedInsns = Math.max(0, cur.totalInsns - insnsStart);
        if (landedInsns >= targetInsns) {
          targetInsns = landedInsns + ONCHAIN_SIGN_PER_IX_SAFE * 2;
        }
      }
    }

    if (!signingAbort) {
      const finalSig = await rpc.sendAndConfirm(
        sessionKp,
        [],
        [stepFrameIx(prog, rom, stateKp.pubkey, 0, 25000, 1)],
        { cuLimit: 400_000, commitment: 'confirmed' },
      );
      const finalState = parseStateAccount(await rpc.getAccountBytes(stateKp.pubkey, 'confirmed'));
      const secs = ((performance.now() - t0) / 1000).toFixed(2);
      renderSolanaState(finalState);
      recordTx({
        kind: 'sign',
        title: 'On-chain Ed25519 final frame',
        signature: finalSig,
        cu: 400_000,
        insns: finalState.totalInsns,
      });
      updateTxRow(signingRowEl, {
        title: 'On-chain Ed25519 signed',
        tag: 'SIGNED',
        tagCls: 'tag-ok',
        meta: `${sentTxs + 1} txs · ${secs}s`,
        txSig: finalSig,
        progress: 100,
      });
    }
  } finally {
    setSigningVisual(false);
    signingRowEl = null;
    await refreshSessionBalance();
  }
}

// ---------------------------------------------------------------------------
// Continuous Game Loop (Space Invaders)
// ---------------------------------------------------------------------------
function updateGameControlUI() {
  const isGame = activeCart?.mode === 'game';
  gameControls.hidden = !isGame;
  if (!isGame) return;
  gamePauseBtn.textContent = gamePaused ? 'Play' : 'Pause';
  gamePauseBtn.classList.toggle('btn-primary', gamePaused);
}

function handleGameHold(name, down) {
  if (!GAME_HOLD_KEYS.has(name)) return;
  const bit = BTN_MAP[name];
  if (!bit) return;
  if (down) {
    // Start/Select are pulse-only so holding the key (OS key-repeat) keeps re-tapping them —
    // lets players get past Tetris title/input gates without having to time a single press.
    if (name !== 'start' && name !== 'select') heldGameMask |= bit;
    tapGameMask |= bit;
    if (!gamePaused) startGameLoop();
  } else if (name !== 'start' && name !== 'select') {
    heldGameMask &= ~bit;
  }
}

function stopGameLoop() {
  gameLoopEpoch++;
  gameLoopActive = false;
  updateGameControlUI();
}

async function haltGameLoop() {
  const pending = gameLoopPromise;
  stopGameLoop();
  if (pending) await pending.catch(() => {});
}

async function runSimGameLoop(epoch) {
  const title = activeCart.title;
  if (!localGb) return;
  if (!gameRowEl) {
    gameRowEl = pushTxRow({
      title: `${title} · 60 FPS (sim)`,
      tag: 'SIM',
      tagCls: 'tag-game',
      meta: 'Continuous local 60 FPS · switch to Mainnet for live Solana txs',
      addr: activeRomPubkey,
    });
  }
  // Fixed-timestep accumulator: game time stays at 60 Hz on 30/60/120/144 Hz displays,
  // catching up to 4 frames per paint if the browser stutters; renders once per paint.
  let lastTickAt = performance.now();
  let pendingMs = 0;
  let uiCounter = 0;
  await new Promise((resolve) => {
    function tick(now) {
      if (epoch !== gameLoopEpoch || !gameLoopActive || gamePaused || !localGb) {
        resolve();
        return;
      }
      pendingMs += Math.min(now - lastTickAt, 250);
      lastTickAt = now;
      let steps = 0;
      while (pendingMs >= LOCAL_GAME_FRAME_MS && steps < 4) {
        const mask = heldGameMask | tapGameMask;
        tapGameMask = 0;
        pendingMs -= LOCAL_GAME_FRAME_MS;
        steps++;
        localGb.stepFrame(mask, 25000, pendingMs < LOCAL_GAME_FRAME_MS || steps === 4 ? 1 : 0);
      }
      if (steps === 4) pendingMs = 0;
      if (steps > 0) {
        const st = parseStateAccount(localGb.state);
        renderSolanaState(st);
        if (++uiCounter % 20 === 0) {
          updateTxRow(gameRowEl, {
            title: `${title} · Frame ${st.frameCount} (sim)`,
            tag: 'SIM',
            tagCls: 'tag-game',
            meta: `60 FPS local · ${st.totalInsns.toLocaleString()} insns`,
          });
        }
      }
      requestAnimationFrame(tick);
    }
    requestAnimationFrame(tick);
  });
}

async function runOnChainGameLoop(epoch) {
  const prog = deployment.programId;
  const rom = activeRomPubkey;
  const title = activeCart.title;
  if (!gameRowEl) {
    gameRowEl = pushTxRow({
      title: `${title} · Frame ${lastState?.frameCount ?? 0}`,
      tag: 'LIVE',
      tagCls: 'tag-game',
      meta: 'Continuous on-chain play',
      addr: rom,
    });
  }
  let tickNonce = 0;
  const gameCfg = activeCart.onchain || {};
  const frameInsns = gameCfg.maxInsns ?? 17000;
  const txCuLimit = gameCfg.cuLimit ?? 800_000;
  const maxFramesPerTx = Math.max(1, gameCfg.framesPerTx ?? ONCHAIN_GAME_FRAMES_PER_TX);
  let framesPerTx = Math.min(2, maxFramesPerTx);
  let safeCeiling = maxFramesPerTx;
  let steadyAtCeiling = 0;
  while (epoch === gameLoopEpoch && gameLoopActive && !gamePaused) {
    // Consume the tap bits for this batch; a CU overflow restores them so the tap is retried,
    // and a tap pressed while the batch is in flight stays queued for the next batch.
    const sentTap = tapGameMask;
    tapGameMask = 0;
    const mask = heldGameMask | sentTap;
    const prevFrame = lastState?.frameCount ?? 0;
    const ixs = [];
    const nonce = tickNonce++ & 0xff;
    for (let i = 0; i < framesPerTx; i++) {
      const isLast = i === framesPerTx - 1;
      ixs.push(stepFrameIx(prog, rom, stateKp.pubkey, mask, frameInsns + (i === 0 ? nonce : 0), isLast ? 1 : 0));
    }
    const lastStepMaxInsns = frameInsns + (framesPerTx === 1 ? nonce : 0);
    let sig;
    try {
      sig = await rpc.sendAndConfirm(sessionKp, [], ixs, {
        cuLimit: txCuLimit,
        skipPreflight: framesPerTx <= 2,
        commitment: 'processed',
        reuseBlockhash: true,
        timeoutMs: 15000,
      });
    } catch (err) {
      // One dropped frame batch must not end the game: refresh the blockhash and send the next batch.
      if (err instanceof ConfirmTimeoutError) continue;
      const msg = err instanceof Error ? err.message : '';
      const isCuOverflow = msg.includes('ProgramFailedToComplete')
        || msg.includes('Program failed to complete')
        || msg.includes('exceeded CUs')
        || msg.includes('ComputationalBudgetExceeded');
      if (framesPerTx > 1 && isCuOverflow) {
        // A batch blew the compute budget: remember ceiling and step back cleanly
        // with the same mask (the failed tx rolled back, so the tap must not be lost).
        safeCeiling = Math.max(1, framesPerTx - 1);
        framesPerTx = Math.max(1, framesPerTx - 2);
        steadyAtCeiling = 0;
        tapGameMask |= sentTap;
        continue;
      }
      throw err;
    }
    if (epoch !== gameLoopEpoch) {
      return;
    }
    const st = parseStateAccount(await rpc.getAccountBytes(stateKp.pubkey, 'processed'));
    // A batch finished light/VBlank-early iff the last frame HALT-fast-forwarded or stopped short
    // of its instruction ceiling (VBlank ISR RETI leaves r9 > 0 at ~16,520..16,780 < 16,920).
    if (st.haltFf === 1 || st.lastInsns < lastStepMaxInsns - 80) {
      if (framesPerTx < safeCeiling) {
        framesPerTx = Math.min(safeCeiling, framesPerTx < 4 ? framesPerTx * 2 : framesPerTx + 2);
      } else if (safeCeiling < maxFramesPerTx && ++steadyAtCeiling >= 12) {
        steadyAtCeiling = 0;
        safeCeiling = Math.min(maxFramesPerTx, safeCeiling + 1);
      }
    }
    recordTx({
      kind: 'game',
      title: `${title} · frames ${prevFrame + 1}–${st.frameCount}`,
      signature: sig,
      cu: txCuLimit,
      insns: st.totalInsns,
      frame: st.frameCount,
      frameFrom: prevFrame + 1,
    });
    if (epoch !== gameLoopEpoch) {
      return;
    }
    renderSolanaState(st);
    updateTxRow(gameRowEl, {
      title: `${title} · Frame ${st.frameCount}`,
      tag: 'LIVE',
      tagCls: 'tag-game',
      meta: `${st.lastInsns.toLocaleString()} insns · ${framesPerTx} frames/tx`,
      txSig: sig,
    });
  }
}

async function runGameLoop(epoch) {
  try {
    if (liveSessionActive) {
      if (arcadeMode) await runArcadeGameLoop(epoch);
      else await runOnChainGameLoop(epoch);
    } else {
      await runSimGameLoop(epoch);
    }
  } catch (err) {
    if (epoch !== gameLoopEpoch) return;
    pushTxRow({
      title: 'Game loop error',
      tag: 'ERROR',
      tagCls: 'tag-danger',
      meta: err.message || String(err),
    });
  } finally {
    if (epoch === gameLoopEpoch) {
      gameLoopActive = false;
      gameLoopPromise = null;
      updateGameControlUI();
    }
  }
}

function startGameLoop() {
  if (!activeCart || activeCart.mode !== 'game') return;
  if (arcadeMode && liveSessionActive && !arcadeSlotPubkey) {
    gamePaused = true;
    updateGameControlUI();
    if (arcadePlayer?.canPlay) {
      resumeArcadeAfterTopup().catch(() => {});
    } else {
      arcadeWaitingToPlay = true;
      showSessionDrawer();
      setSessionMsg('Top up Competes… to keep playing.', { highlight: true });
    }
    return;
  }
  if (gamePaused || gameLoopActive) return;
  if (!deployment || !activeRomPubkey) return;
  gameLoopActive = true;
  const epoch = ++gameLoopEpoch;
  updateGameControlUI();
  gameLoopPromise = runGameLoop(epoch);
}

// ---------------------------------------------------------------------------
// Cartridge Selection & Input Handling
// ---------------------------------------------------------------------------
function playCartridgeInsertFor(cart, sourceBtn = null) {
  if (!viewer || typeof viewer.playCartridgeInsert !== 'function') return;
  const btn = sourceBtn || document.querySelector(`.cart-btn[data-id="${cart.id}"]`);
  const art = btn && (btn.querySelector('.cart-art') || btn);
  const rect = art && typeof art.getBoundingClientRect === 'function' ? art.getBoundingClientRect() : null;
  const fromRect = rect && rect.width > 0 && rect.height > 0
    ? { left: rect.left, top: rect.top, width: rect.width, height: rect.height }
    : undefined;
  viewer.playCartridgeInsert(cart.id, fromRect ? { fromRect } : {});
}

async function selectCartridge(cart, sourceBtn = null) {
  if (busy) return;
  busy = true;
  let bootOk = false;
  const prevCartId = activeCart?.id ?? null;
  try {
    await haltGameLoop();
    heldGameMask = 0;
    tapGameMask = 0;
    gamePaused = false;
    gameRowEl = null;
    signingAbort = true;
    activeCart = cart;
    activeRomPubkey = deployment.roms[cart.id]?.pubkey;
    downloadRomBtn.hidden = !activeRomPubkey;
    localGb = null;
    applyCartridgeModeUI(cart);
    syncCartSelection();
    // Only animate an actual cartridge change triggered from a cart card; mode toggles,
    // boot refreshes and re-selecting the active cart must not replay the insertion.
    if (sourceBtn && cart.id !== prevCartId) playCartridgeInsertFor(cart, sourceBtn);

    if (liveSessionActive) {
      if (arcadeMode) {
        bootOk = await bootArcadeCartridge(cart);
      } else {
        await bootCurrentCartridgeOnChain();
        bootOk = true;
      }
    } else {
      await bootLocalCartridge();
      bootOk = true;
    }
  } catch (err) {
    mStatus.textContent = 'RPC ERROR';
    mStatus.className = 'metric-v danger';
    pushTxRow({
      title: `Error · ${cart.title}`,
      tag: 'ERROR',
      tagCls: 'tag-danger',
      meta: err.message || String(err),
    });
  } finally {
    busy = false;
    if (bootOk && activeCart?.mode === 'game') startGameLoop();
  }
}

async function waitForIdle(timeoutMs = 15000) {
  const deadline = Date.now() + timeoutMs;
  while (busy) {
    if (Date.now() >= deadline) throw new Error('Still busy with the previous action, try again');
    await new Promise((resolve) => setTimeout(resolve, 100));
  }
}

async function handleButtonPress(name) {
  const bit = BTN_MAP[name];
  if (!bit || !deployment || !activeRomPubkey) return;
  if (activeCart?.mode === 'game') return;
  if (busy) {
    if (pressWaiting) return;
    pressWaiting = true;
    try {
      await waitForIdle();
    } catch (err) {
      pushTxRow({ title: 'Busy', tag: 'WAIT', tagCls: 'tag-game', meta: err.message });
      return;
    } finally {
      pressWaiting = false;
    }
  }
  busy = true;
  try {
    if (liveSessionActive) {
      if (arcadeMode) await sendArcadeButton(bit);
      else await sendOnChainButton(bit);
    } else {
      await stepLocalButton(bit);
    }
  } catch (err) {
    pushTxRow({
      title: 'RPC error',
      tag: 'ERROR',
      tagCls: 'tag-danger',
      meta: err.message || String(err),
    });
  } finally {
    busy = false;
  }
}

async function tapDemoKey() {
  if (demoKeyRunning || !deployment || !activeRomPubkey) return;
  const startLen = Math.min(4, lastState?.scrub?.passLen ?? 0);
  if (startLen >= 4) return;
  demoKeyRunning = true;
  demoKeyBtn.disabled = true;
  try {
    await waitForIdle();
    for (let i = startLen; i < DEMO_KEY_NAMES.length; i++) {
      if (!lastState || lastState.wram[0] !== 0x50) break;
      await waitForIdle();
      await handleButtonPress(DEMO_KEY_NAMES[i]);
    }
  } catch (err) {
    pushTxRow({ title: 'Busy', tag: 'WAIT', tagCls: 'tag-game', meta: err.message });
  } finally {
    demoKeyRunning = false;
    demoKeyBtn.disabled = lastState?.wram?.[0] === 0x50 && (lastState.scrub?.passLen ?? 0) >= 4;
  }
}

// ---------------------------------------------------------------------------
// UI Wiring: Cartridges, Proofs, Mode Switch, Session Drawer
// ---------------------------------------------------------------------------
const cartGrid = document.getElementById('cartGrid');
const tetrisSlot = document.getElementById('tetrisSlot');

function makeCartButton(cart, variant) {
  const btn = document.createElement('button');
  btn.type = 'button';
  btn.className = 'cart-btn';
  if (variant === 'invaders') btn.classList.add('cart-invaders');
  btn.dataset.id = cart.id;
  btn.dataset.mode = cart.mode || '';
  btn.setAttribute('aria-label', cart.fullTitle);
  const tagHtml = cart.tag ? `<span class="tag ${cart.tagCls}">${cart.tag}</span>` : '';
  btn.innerHTML =
    `<span class="cart-art-wrap"><img class="cart-art" src="assets/carts/${cart.id}.webp?v=4" alt="" width="440" height="520" decoding="async" /></span>` +
    `<span class="cart-meta"><span class="cart-title">${cart.title}${tagHtml}</span></span>`;
  btn.addEventListener('click', () => selectCartridge(cart, btn));
  return btn;
}

for (const c of CARTRIDGES.slice(0, 4)) {
  cartGrid.appendChild(makeCartButton(c));
}
tetrisSlot.appendChild(makeCartButton(CARTRIDGES[4], 'invaders'));
updateCartDemoMode();

const proofsModal = document.getElementById('proofsModal');
const openProofsBtn = document.getElementById('openProofsBtn');
const closeProofsBtn = document.getElementById('closeProofsBtn');
const closeProofsDot = document.getElementById('closeProofsDot');
const proofsModalTitle = document.getElementById('proofsModalTitle');
const proofsCountBadge = document.getElementById('proofsCountBadge');
const proofsFilters = document.getElementById('proofsFilters');
const proofsList = document.getElementById('proofsList');

let activeProofFilter = 'All';

function shortProofFile(file) {
  return file.replace('LeanGB/', '');
}

function proofFilterLabel(file) {
  return shortProofFile(file).replace(/^Proofs/, '').replace(/\.lean$/, '') || 'Core';
}

function renderProofsList(filter = 'All') {
  activeProofFilter = filter;
  proofsList.textContent = '';
  const items = filter === 'All'
    ? PROOFS
    : PROOFS.filter(([, , file]) => proofFilterLabel(file) === filter);
  for (const [name, desc, file] of items) {
    const row = document.createElement('div');
    row.className = 'proof-row';
    row.innerHTML =
      `<div class="proof-row-top">` +
        `<code class="proof-name">${name}</code>` +
        `<a class="proof-file" href="${REPO}${file}" target="_blank" rel="noopener noreferrer">${shortProofFile(file)} ↗</a>` +
      `</div>` +
      `<div class="proof-desc">${desc}</div>`;
    proofsList.appendChild(row);
  }
  for (const btn of proofsFilters.querySelectorAll('.seg-btn')) {
    const isActive = btn.dataset.filter === filter;
    btn.classList.toggle('active', isActive);
    btn.setAttribute('aria-selected', String(isActive));
  }
}

function openProofsModal() {
  if (!proofsModal.hidden) return;
  heldGameMask = 0;
  tapGameMask = 0;
  proofsModal.hidden = false;
  requestAnimationFrame(() => proofsModal.classList.add('open'));
  document.body.classList.add('modal-open');
  closeProofsBtn.focus({ preventScroll: true });
}

function closeProofsModal() {
  if (proofsModal.hidden) return;
  proofsModal.classList.remove('open');
  if (!leaderboardModal || leaderboardModal.hidden) document.body.classList.remove('modal-open');
  setTimeout(() => {
    if (!proofsModal.classList.contains('open')) proofsModal.hidden = true;
  }, 200);
  openProofsBtn.focus({ preventScroll: true });
}

proofsModalTitle.textContent = `${PROOFS.length} Lean proofs`;
proofsCountBadge.textContent = String(PROOFS.length);

const uniqueProofFilters = ['All', ...new Set(PROOFS.map(([, , file]) => proofFilterLabel(file)))];
for (const label of uniqueProofFilters) {
  const btn = document.createElement('button');
  btn.type = 'button';
  btn.className = 'seg-btn';
  btn.dataset.filter = label;
  btn.setAttribute('role', 'tab');
  btn.textContent = label;
  btn.addEventListener('click', () => renderProofsList(label));
  proofsFilters.appendChild(btn);
}
renderProofsList('All');

openProofsBtn.addEventListener('click', openProofsModal);
closeProofsBtn.addEventListener('click', closeProofsModal);
if (closeProofsDot) closeProofsDot.addEventListener('click', closeProofsModal);
proofsModal.addEventListener('click', (e) => {
  if (e.target === proofsModal) closeProofsModal();
});

const menuClock = document.getElementById('menuClock');
function updateMenuClock() {
  if (!menuClock) return;
  menuClock.textContent = new Date().toLocaleTimeString([], { hour: 'numeric', minute: '2-digit' });
}
updateMenuClock();
setInterval(updateMenuClock, 15000);

demoKeyBtn.addEventListener('click', tapDemoKey);

for (const btn of document.querySelectorAll('.keyless-pad-btn')) {
  btn.addEventListener('click', () => {
    const name = btn.dataset.btn;
    if (!name) return;
    if (viewer) {
      viewer.pressVisual(name, true);
      setTimeout(() => viewer.pressVisual(name, false), 140);
    }
    handleButtonPress(name);
  });
}

// Keyboard shortcuts stay wired silently (no on-page key legend)
const KEY_MAP = {
  ArrowRight: 'right', KeyD: 'right',
  ArrowLeft: 'left', KeyA: 'left',
  ArrowUp: 'up', KeyW: 'up',
  ArrowDown: 'down', KeyS: 'down',
  Enter: 'start', KeyZ: 'a', Space: 'a',
  Escape: 'b', KeyX: 'b',
  KeyQ: 'select', Backspace: 'select',
};

function isTypingTarget(target) {
  if (!target || typeof target !== 'object') return false;
  if (target.isContentEditable) return true;
  const tag = target.tagName;
  return tag === 'INPUT' || tag === 'TEXTAREA' || tag === 'SELECT';
}

window.addEventListener('keydown', (e) => {
  if (leaderboardModal && !leaderboardModal.hidden) {
    if (e.code === 'Escape') {
      e.preventDefault();
      closeLeaderboardModal();
    }
    return;
  }
  if (!proofsModal.hidden) {
    if (e.code === 'Escape') {
      e.preventDefault();
      closeProofsModal();
    }
    return;
  }
  if (isTypingTarget(e.target)) return;
  if (e.code === 'KeyP' && activeCart?.mode === 'game') {
    e.preventDefault();
    gamePauseBtn.click();
    return;
  }
  const name = KEY_MAP[e.code];
  if (!name || (e.repeat && name !== 'start' && name !== 'select')) return;
  e.preventDefault();
  if (viewer) viewer.pressVisual(name, true);
  if (activeCart?.mode === 'game') handleGameHold(name, true);
  else handleButtonPress(name);
});

window.addEventListener('keyup', (e) => {
  if (!proofsModal.hidden) return;
  if (leaderboardModal && !leaderboardModal.hidden) return;
  if (isTypingTarget(e.target)) return;
  const name = KEY_MAP[e.code];
  if (!name) return;
  if (viewer) viewer.pressVisual(name, false);
  if (activeCart?.mode === 'game') handleGameHold(name, false);
});

window.addEventListener('blur', () => {
  heldGameMask = 0;
  tapGameMask = 0;
});

gamePauseBtn.addEventListener('click', async () => {
  if (busy || !activeCart || activeCart.mode !== 'game') return;
  if (arcadeMode && liveSessionActive && !arcadeSlotPubkey) {
    if (arcadePlayer?.canPlay) {
      await resumeArcadeAfterTopup();
      return;
    }
    arcadeWaitingToPlay = true;
    showSessionDrawer();
    setSessionMsg('Top up Competes… to keep playing.', { highlight: true });
    return;
  }
  if (gamePaused) {
    gamePaused = false;
    startGameLoop();
  } else {
    gamePaused = true;
    stopGameLoop();
  }
  updateGameControlUI();
});

// ---------------------------------------------------------------------------
// Floating Mainnet session window (centered on open, draggable by its title bar)
// ---------------------------------------------------------------------------
function clampSessionDrawerPosition(left, top) {
  const margin = 8;
  const w = sessionDrawer.offsetWidth || 320;
  const h = sessionDrawer.offsetHeight || 120;
  const maxLeft = Math.max(margin, window.innerWidth - w - margin);
  const maxTop = Math.max(margin, window.innerHeight - h - margin);
  return {
    left: Math.min(Math.max(margin, left), maxLeft),
    top: Math.min(Math.max(margin, top), maxTop),
  };
}

function centerSessionDrawer() {
  const rect = sessionDrawer.getBoundingClientRect();
  const w = rect.width || sessionDrawer.offsetWidth;
  const h = rect.height || sessionDrawer.offsetHeight;
  const pos = clampSessionDrawerPosition(
    Math.round((window.innerWidth - w) / 2),
    Math.round((window.innerHeight - h) / 2),
  );
  sessionDrawer.style.left = `${pos.left}px`;
  sessionDrawer.style.top = `${pos.top}px`;
}

let sessionDrawerMoved = false;

function showSessionDrawer() {
  const wasHidden = sessionDrawer.hidden;
  sessionDrawer.hidden = false;
  sessionDrawer.classList.remove('dragging');
  sessionDrawerMoved = false;
  sessionDrawer.style.left = '0px';
  sessionDrawer.style.top = '0px';
  centerSessionDrawer();
  if (wasHidden) updateDrawerMode();
  updateArcadeDrawer();
  syncArcadePolling();
  if (wasHidden && arcadeMode && arcadePlayer?.senderWallet) {
    checkArcadeTopup();
  }
  requestAnimationFrame(() => {
    if (!sessionDrawer.hidden && !sessionDrawerMoved) centerSessionDrawer();
  });
}

function hideSessionDrawer() {
  if (!sessionDrawer) return;
  sessionDrawer.hidden = true;
  sessionDrawer.classList.remove('dragging');
  stopArcadeTopupPolling();
}

if (typeof ResizeObserver !== 'undefined') {
  // Content (wallet/balance/messages) arrives asynchronously after opening: keep the popup
  // centered while it grows, until the user drags it.
  const sessionResizeObserver = new ResizeObserver(() => {
    if (!sessionDrawer.hidden && !sessionDrawerMoved) centerSessionDrawer();
  });
  sessionResizeObserver.observe(sessionDrawer);
}

let sessionDrag = null;
const sessionDragBar = sessionDrawer ? sessionDrawer.querySelector('.win-bar') : null;
if (sessionDrawer && sessionDragBar) {
  sessionDragBar.addEventListener('pointerdown', (e) => {
    if (e.button !== 0) return;
    if (e.target && e.target.closest && e.target.closest('button')) return;
    const rect = sessionDrawer.getBoundingClientRect();
    sessionDrawerMoved = true;
    sessionDrag = { pointerId: e.pointerId, dx: e.clientX - rect.left, dy: e.clientY - rect.top };
    sessionDrawer.classList.add('dragging');
    try { sessionDragBar.setPointerCapture(e.pointerId); } catch { /* ignore */ }
    e.preventDefault();
  });
  sessionDragBar.addEventListener('pointermove', (e) => {
    if (!sessionDrag || e.pointerId !== sessionDrag.pointerId) return;
    const pos = clampSessionDrawerPosition(e.clientX - sessionDrag.dx, e.clientY - sessionDrag.dy);
    sessionDrawer.style.left = `${pos.left}px`;
    sessionDrawer.style.top = `${pos.top}px`;
  });
  const endSessionDrag = (e) => {
    if (!sessionDrag) return;
    if (e && e.pointerId !== undefined && e.pointerId !== sessionDrag.pointerId) return;
    const id = sessionDrag.pointerId;
    sessionDrag = null;
    sessionDrawer.classList.remove('dragging');
    try { if (sessionDragBar.hasPointerCapture(id)) sessionDragBar.releasePointerCapture(id); } catch { /* ignore */ }
  };
  sessionDragBar.addEventListener('pointerup', endSessionDrag);
  sessionDragBar.addEventListener('pointercancel', endSessionDrag);
  sessionDragBar.addEventListener('lostpointercapture', endSessionDrag);
}
window.addEventListener('resize', () => {
  if (!sessionDrawer || sessionDrawer.hidden) return;
  const rect = sessionDrawer.getBoundingClientRect();
  const pos = clampSessionDrawerPosition(rect.left, rect.top);
  sessionDrawer.style.left = `${pos.left}px`;
  sessionDrawer.style.top = `${pos.top}px`;
});

// Left-to-right mode toggle: Simulate <-> Mainnet
async function handleModeToggle() {
  await haltGameLoop();
  heldGameMask = 0;
  tapGameMask = 0;
  gamePaused = false;
  gameRowEl = null;
  localGb = null;
  const wantLive = modeSwitchBtn.dataset.mode !== 'live';
  if (!wantLive) {
    hideSessionDrawer();
    liveSessionActive = false;
    arcadeSlotPubkey = null;
    arcadeWaitingToPlay = false;
    setModeSwitch('sim');
    if (activeCart) await selectCartridge(activeCart);
    return;
  }

  // Sponsored Mainnet arcade: zero-deposit flip when /api/status is live.
  const arcadeStatus = await fetchArcadeStatusSafe();
  if (arcadeStatus.arcade) {
    arcadeMode = true;
    applyArcadeStatus(arcadeStatus.data);
    updateModeLabels();
    if (arcadePlayer?.canPlay) {
      liveSessionActive = true;
      setModeSwitch('live');
      hideSessionDrawer();
      const cart = activeCart || CARTRIDGES.find((c) => c.id === 'tetris') || CARTRIDGES[4];
      await selectCartridge(cart);
      return;
    }
    arcadeWaitingToPlay = true;
    setModeSwitch('sim');
    showSessionDrawer();
    setSessionMsg('Your free attempt is used. Link your sending wallet and top up Competes… to play on Mainnet.', { highlight: true });
    return;
  }
  arcadeMode = false;
  updateModeLabels();
  updateDrawerMode();

  showSessionDrawer();
  setModeSwitch('live');
  if (!globalThis.crypto?.subtle) {
    sessionPubkeyEl.textContent = 'unavailable on HTTP';
    sessionMsg.textContent = 'Mainnet mode requires HTTPS (or localhost) for WebCrypto key generation.';
    return;
  }
  try {
    await Promise.all([verifyRpcTrust(), ensureStateRent().catch(() => { /* neutral funding label until rent is available */ })]);
    const detected = detectBrowserWallet();
    if (detected) bindWalletAccountEvents(detected.provider);
    const hasCachedKeys = Boolean(localStorage.getItem(STORAGE_KP_KEY) && localStorage.getItem(STORAGE_STATE_KEY));
    if (detected && !hasCachedKeys) {
      sessionPubkeyEl.textContent = 'connect wallet';
      sessionBalanceEl.textContent = '0.0000 SOL';
      sessionBalanceEl.className = 'tag';
      updateFundingUI(detected);
      sessionMsg.textContent = `Connect ${detected.name} to derive your recoverable session wallet (2 signatures), then approve ${solAmount(fundingLamports(), 4)} SOL funding.`;
      return;
    }
    await ensureSessionKeypairs();
    try {
      const [stateExists, sessionBal] = await Promise.all([
        rpc.getAccountBytes(stateKp.pubkey),
        rpc.getBalance(sessionKp.pubkey),
      ]);
      closeSessionBtn.hidden = !(stateExists || sessionBal > 10_000);
      sessionBalanceEl.textContent = `${(sessionBal / 1e9).toFixed(4)} SOL`;
      sessionBalanceEl.className = stateRentLamports != null && sessionBal >= fundingMinLamports() ? 'tag tag-ok' : 'tag';
    } catch {
      closeSessionBtn.hidden = true;
    }
    updateFundingUI(detected);
    if (!detected) {
      sessionNotice = noWalletMsg();
      sessionMsg.textContent = sessionNotice;
    } else if (sessionNotice !== NON_DETERMINISTIC_WALLET_MSG) {
      sessionNotice = '';
      sessionMsg.textContent = localStorage.getItem(STORAGE_WALLET_KEY)
        ? ''
        : `Connect ${detected.name} to derive your recoverable session wallet (2 signatures), then approve ${solAmount(fundingLamports(), 4)} SOL funding.`;
    }
  } catch (err) {
    sessionMsg.textContent = err.message || String(err);
  }
}

modeSwitchBtn.addEventListener('click', async () => {
  if (busy || modeSwitching) return;
  modeSwitching = true;
  try {
    await handleModeToggle();
  } finally {
    modeSwitching = false;
  }
});

fundWalletBtn.addEventListener('click', async () => {
  if (busy) return;
  busy = true;
  fundWalletBtn.disabled = true;
  try {
    await verifyRpcTrust();
    await ensureStateRent();
    const detected = detectBrowserWallet();
    if (detected) bindWalletAccountEvents(detected.provider);
    if (!detected) {
      updateFundingUI(null);
      sessionNotice = noWalletMsg();
      sessionMsg.textContent = sessionNotice;
      return;
    }
    sessionMsg.textContent = `Connecting to ${detected.name}…`;
    const resp = await detected.provider.connect();
    const walletPk = (resp?.publicKey ?? detected.provider.publicKey).toBase58();

    const precheckStoredKeys = async (storageKey, label) => {
      const saved = localStorage.getItem(storageKey);
      if (!saved) return;
      try {
        await importKeypairFromJwk(JSON.parse(saved));
      } catch {
        throw new Error(`Stored ${label} key could not be read. It was left untouched to avoid losing any funds — export/back up ${storageKey} or clear it explicitly to continue.`);
      }
    };
    await precheckStoredKeys(STORAGE_KP_KEY, 'session');
    await precheckStoredKeys(STORAGE_STATE_KEY, 'state');

    // Never destroy session keys bound to a different wallet without checking for funds first.
    const cachedWallet = localStorage.getItem(STORAGE_WALLET_KEY);
    if (cachedWallet && cachedWallet !== walletPk) {
      let oldSession = null;
      let oldState = null;
      try {
        const savedSk = localStorage.getItem(STORAGE_KP_KEY);
        if (savedSk) oldSession = await importKeypairFromJwk(JSON.parse(savedSk));
      } catch { /* corrupt key is left untouched below */ }
      try {
        const savedSt = localStorage.getItem(STORAGE_STATE_KEY);
        if (savedSt) oldState = await importKeypairFromJwk(JSON.parse(savedSt));
      } catch { /* ignore */ }
      if (oldSession) {
        let oldFunded = false;
        try {
          const oldBal = await rpc.getBalance(oldSession.pubkey);
          const oldAcct = oldState ? await rpc.getAccountBytes(oldState.pubkey) : null;
          oldFunded = oldBal > 0 || Boolean(oldAcct);
        } catch { /* if balance check fails, be conservative and keep old keys */ oldFunded = true; }
        if (oldFunded) {
          sessionMsg.textContent = `This browser has a funded session bound to a different wallet (${shortPk(oldSession.pubkey)}). Use Close & Reclaim (or move its SOL out) before connecting another wallet.`;
          return;
        }
      }
      sessionKp = null;
      stateKp = null;
      connectedWalletPubkey = null;
      localStorage.removeItem(STORAGE_KP_KEY);
      localStorage.removeItem(STORAGE_STATE_KEY);
      localStorage.removeItem(STORAGE_WALLET_KEY);
      localStorage.removeItem(STORAGE_NONCE_KEY);
      sessionPubkeyEl.textContent = '—';
    }

    const binding = walletSessionBinding(getOrCreateSessionNonce());
    const msgBytes = new TextEncoder().encode(walletSessionMessage(walletPk, binding));
    sessionMsg.textContent = `Approve signature 1 of 2 in ${detected.name} to derive your session keys…`;
    const sigA = normalizeWalletSignature(await detected.provider.signMessage(msgBytes, 'utf8'));
    sessionMsg.textContent = `Approve signature 2 of 2 in ${detected.name} to derive your session keys…`;
    const sigB = normalizeWalletSignature(await detected.provider.signMessage(msgBytes, 'utf8'));

    const walletPubBytes = b58decode(walletPk);
    if (walletPubBytes.length !== 32) throw new Error('Wallet public key is not a valid 32-byte Ed25519 key.');
    const [okA, okB] = await Promise.all([
      verifyWalletSignature(walletPubBytes, msgBytes, sigA),
      verifyWalletSignature(walletPubBytes, msgBytes, sigB),
    ]);
    if (!okA || !okB) throw new Error('Wallet signature failed Ed25519 verification. Session keys were not derived.');

    let deterministic = true;
    for (let i = 0; i < 64; i++) {
      if (sigA[i] !== sigB[i]) { deterministic = false; break; }
    }

    // A funded random session from before this wallet connected would be orphaned if we overwrote its keys.
    if (deterministic && !cachedWallet && localStorage.getItem(STORAGE_KP_KEY)) {
      await ensureSessionKeypairs();
      const oldBal = await rpc.getBalance(sessionKp.pubkey);
      const oldState = await rpc.getAccountBytes(stateKp.pubkey);
      if (oldBal > 0 || oldState) {
        sessionMsg.textContent = `This browser already has a funded session wallet (${shortPk(sessionKp.pubkey)}). Use Close & Reclaim or move its SOL out before connecting ${detected.name}.`;
        return;
      }
    }

    if (deterministic) {
      const enc = new TextEncoder();
      const bindingBytes = enc.encode(`\norigin:${binding.origin}\ncluster:${binding.cluster}\nprogram:${binding.programId}\nnonce:${binding.nonce}\n`);
      const sessionSeed = new Uint8Array(await crypto.subtle.digest('SHA-256', concat(enc.encode('gb-session-v1'), bindingBytes, sigA)));
      const stateSeed = new Uint8Array(await crypto.subtle.digest('SHA-256', concat(enc.encode('gb-state-v1'), bindingBytes, sigA)));
      sessionKp = await keypairFromSeed(sessionSeed);
      stateKp = await keypairFromSeed(stateSeed);
      localStorage.setItem(STORAGE_KP_KEY, JSON.stringify(sessionKp.jwk));
      localStorage.setItem(STORAGE_STATE_KEY, JSON.stringify(stateKp.jwk));
      localStorage.setItem(STORAGE_WALLET_KEY, walletPk);
      connectedWalletPubkey = walletPk;
      sessionNotice = '';
      sessionPubkeyEl.textContent = sessionKp.pubkey;
    } else {
      localStorage.removeItem(STORAGE_WALLET_KEY);
      await ensureSessionKeypairs();
      connectedWalletPubkey = walletPk;
      sessionNotice = NON_DETERMINISTIC_WALLET_MSG;
      sessionMsg.textContent = sessionNotice;
    }

    const bal = await rpc.getBalance(sessionKp.pubkey);
    const existing = await rpc.getAccountBytes(stateKp.pubkey);
    if (existing || bal >= fundingMinLamports()) {
      await activateLiveSession();
      try {
        const stateExists = await rpc.getAccountBytes(stateKp.pubkey);
        const sessionBal = await rpc.getBalance(sessionKp.pubkey);
        closeSessionBtn.hidden = !(stateExists || sessionBal > 10_000);
      } catch {
        closeSessionBtn.hidden = true;
      }
      return;
    }

    const amountLamports = fundingLamports();
    const amountSol = solAmount(amountLamports, 4);
    sessionMsg.textContent = `Approve ${amountSol} SOL transfer to session wallet in ${detected.name}…`;
    const web3 = await loadWeb3();
    const bh = await rpc.getLatestBlockhash();
    const fromPub = new web3.PublicKey(walletPk);
    const toPub = new web3.PublicKey(sessionKp.pubkey);
    const tx = new web3.Transaction({ recentBlockhash: bh, feePayer: fromPub }).add(
      web3.SystemProgram.transfer({ fromPubkey: fromPub, toPubkey: toPub, lamports: amountLamports }),
    );
    let sig;
    if (typeof detected.provider.signAndSendTransaction === 'function') {
      const sent = await detected.provider.signAndSendTransaction(tx);
      sig = typeof sent === 'string' ? sent : sent?.signature;
    } else if (typeof detected.provider.signTransaction === 'function') {
      const signed = await detected.provider.signTransaction(tx);
      const b64 = btoa(String.fromCharCode(...signed.serialize()));
      sig = await rpc.call('sendTransaction', [b64, { encoding: 'base64', preflightCommitment: 'confirmed' }]);
    } else {
      throw new Error(`${detected.name} does not support signAndSendTransaction.`);
    }
    if (typeof sig !== 'string' || !sig) throw new Error(`${detected.name} did not return a transaction signature.`);
    if (b58decode(sig).length !== 64) throw new Error(`${detected.name} returned an invalid transaction signature.`);
    sessionMsg.textContent = `Confirming ${shortPk(sig)}…`;
    await rpc.confirmSignatures([sig]);
    recordTx({ kind: 'fund', title: `Fund session wallet ${amountSol} SOL`, signature: sig });
    await activateLiveSession();
  } catch (err) {
    sessionMsg.textContent = err.message || String(err);
  } finally {
    busy = false;
    fundWalletBtn.disabled = false;
  }
});

refreshBalBtn.addEventListener('click', () => activateLiveSession());

if (sessionDockBtn) {
  sessionDockBtn.addEventListener('click', () => {
    showSessionDrawer();
    if (arcadeMode) refreshArcadeStatus().catch(() => {});
    else if (rpc) refreshSessionBalance().catch(() => {});
  });
}

// ---------------------------------------------------------------------------
// Sponsored arcade drawer, wallet link/recovery, top-up, legacy reclaim, leaderboard
// ---------------------------------------------------------------------------
function resetArcadeRecover() {
  arcadeRecover = null;
  if (recoverWalletBtn) recoverWalletBtn.hidden = true;
}

arcadeWalletInput.addEventListener('input', () => {
  if (arcadeRecover && arcadeWalletInput.value.trim() !== arcadeRecover.senderWallet) resetArcadeRecover();
});

saveWalletBtn.addEventListener('click', async () => {
  if (arcadeWalletBusy) return;
  const senderWallet = (arcadeWalletInput.value || '').trim();
  const displayName = (arcadeNameInput.value || '').trim();
  if (!isValidSolanaAddress(senderWallet)) {
    setSessionMsg('Enter a valid Solana wallet address (32-byte base58).', { highlight: true });
    return;
  }
  arcadeWalletBusy = true;
  saveWalletBtn.disabled = true;
  try {
    const body = { senderWallet };
    if (displayName) body.displayName = displayName;
    const r = await arcadeApi('register-wallet', { method: 'POST', body });
    if (r.status === 409) {
      const err = r.data?.error || 'This wallet is already linked to another browser.';
      const detected = detectBrowserWallet();
      if (detected && await walletMatchesSender(detected, senderWallet)) {
        arcadeRecover = { senderWallet, displayName };
        recoverWalletBtn.hidden = false;
        setSessionMsg(`${err} Sign a recovery message with ${detected.name} to verify ownership.`, { highlight: true });
      } else {
        resetArcadeRecover();
        setSessionMsg(`${err} Open this site in the wallet's original browser, or use a different wallet.`, { highlight: true });
      }
      return;
    }
    if (!r.ok || r.data?.ok !== true) throw new Error(r.data?.error || `Wallet link failed (HTTP ${r.status})`);
    resetArcadeRecover();
    applyArcadeStatus({ player: r.data.player });
    updateArcadeDrawer();
    syncArcadePolling();
    setSessionMsg(r.data.player?.displayName ? `Wallet linked as ${r.data.player.displayName}.` : 'Sending wallet linked.', { ok: true });
  } catch (err) {
    setSessionMsg(err?.message || String(err), { highlight: true });
  } finally {
    arcadeWalletBusy = false;
    saveWalletBtn.disabled = false;
  }
});

recoverWalletBtn.addEventListener('click', async () => {
  if (arcadeWalletBusy || !arcadeRecover) return;
  const detected = detectBrowserWallet();
  if (!detected) {
    setSessionMsg('No Solana wallet extension found to verify ownership.', { highlight: true });
    return;
  }
  const { senderWallet, displayName } = arcadeRecover;
  arcadeWalletBusy = true;
  recoverWalletBtn.disabled = true;
  try {
    const resp = await detected.provider.connect();
    const walletPk = (resp?.publicKey ?? detected.provider.publicKey).toBase58();
    if (walletPk !== senderWallet) {
      throw new Error(`Connected ${detected.name} wallet ${shortPk(walletPk)} does not match ${shortPk(senderWallet)}.`);
    }
    const ts = Math.floor(Date.now() / 1000);
    const msgBytes = new TextEncoder().encode(arcadeRecoverMessage(senderWallet, ts));
    const sig = normalizeWalletSignature(await detected.provider.signMessage(msgBytes, 'utf8'));
    const body = {
      senderWallet,
      recoverSignatureBase64: bytesToBase64(sig),
      recoverTimestamp: ts,
    };
    if (displayName) body.displayName = displayName;
    const r = await arcadeApi('register-wallet', { method: 'POST', body });
    if (!r.ok || r.data?.ok !== true) throw new Error(r.data?.error || `Recovery failed (HTTP ${r.status})`);
    resetArcadeRecover();
    applyArcadeStatus({ player: r.data.player });
    updateArcadeDrawer();
    syncArcadePolling();
    setSessionMsg('Wallet verified and linked to this browser.', { ok: true });
  } catch (err) {
    setSessionMsg(err?.message || String(err), { highlight: true });
  } finally {
    arcadeWalletBusy = false;
    recoverWalletBtn.disabled = false;
  }
});

copySponsorBtn.addEventListener('click', async () => {
  const sponsor = arcadeConfig.sponsorPubkey || ARCADE_SPONSOR_PUBKEY;
  try {
    await navigator.clipboard.writeText(sponsor);
    copySponsorBtn.textContent = 'Copied!';
    setTimeout(() => { copySponsorBtn.textContent = 'Copy Address'; }, 1500);
    setSessionMsg('Sponsor address copied.');
  } catch {
    setSessionMsg('Copy failed — select the address above and copy it manually.', { highlight: true });
  }
});

checkDepositBtn.addEventListener('click', async () => {
  if (arcadeTopupChecking) return;
  checkDepositBtn.disabled = true;
  try {
    await checkArcadeTopup({ manual: true });
  } finally {
    checkDepositBtn.disabled = false;
  }
});

sendSolBtn.addEventListener('click', async () => {
  if (arcadeSolBusy) return;
  const detected = detectBrowserWallet();
  if (!detected) {
    setSessionMsg('No Solana wallet extension found. Send 0.01 SOL manually to Competes… and click Check Deposit.', { highlight: true });
    return;
  }
  arcadeSolBusy = true;
  sendSolBtn.disabled = true;
  try {
    const resp = await detected.provider.connect();
    const walletPk = (resp?.publicKey ?? detected.provider.publicKey).toBase58();
    arcadeWalletInput.value = walletPk;
    const displayName = (arcadeNameInput.value || '').trim();
    if (arcadePlayer?.senderWallet !== walletPk) {
      const body = { senderWallet: walletPk };
      if (displayName) body.displayName = displayName;
      const reg = await arcadeApi('register-wallet', { method: 'POST', body });
      if (reg.status === 409) {
        const err = reg.data?.error || 'This wallet is already linked to another browser.';
        arcadeRecover = { senderWallet: walletPk, displayName };
        recoverWalletBtn.hidden = false;
        setSessionMsg(`${err} Click "Verify & Recover via Wallet Signature" to link it to this browser.`, { highlight: true });
        return;
      }
      if (!reg.ok || reg.data?.ok !== true) throw new Error(reg.data?.error || `Wallet link failed (HTTP ${reg.status})`);
      applyArcadeStatus({ player: reg.data.player });
      updateArcadeDrawer();
      syncArcadePolling();
    }
    if (!rpc) throw new Error('Solana RPC is not configured.');
    const sponsor = arcadeConfig.sponsorPubkey || ARCADE_SPONSOR_PUBKEY;
    const lamports = arcadeTopupLamports(arcadeConfig.lamportsPerCredit);
    const amountSol = solAmount(lamports, 4);
    setSessionMsg(`Approve ${amountSol} SOL top-up to ${shortPk(sponsor)} in ${detected.name}…`);
    const web3 = await loadWeb3();
    const bh = await rpc.getLatestBlockhash();
    const fromPub = new web3.PublicKey(walletPk);
    const toPub = new web3.PublicKey(sponsor);
    const tx = new web3.Transaction({ recentBlockhash: bh, feePayer: fromPub }).add(
      web3.SystemProgram.transfer({ fromPubkey: fromPub, toPubkey: toPub, lamports }),
    );
    let sig;
    if (typeof detected.provider.signAndSendTransaction === 'function') {
      const sent = await detected.provider.signAndSendTransaction(tx);
      sig = typeof sent === 'string' ? sent : sent?.signature;
    } else if (typeof detected.provider.signTransaction === 'function') {
      const signed = await detected.provider.signTransaction(tx);
      const b64 = bytesToBase64(signed.serialize());
      sig = await rpc.call('sendTransaction', [b64, { encoding: 'base64', preflightCommitment: 'confirmed' }]);
    } else {
      throw new Error(`${detected.name} does not support signAndSendTransaction.`);
    }
    if (typeof sig !== 'string' || !sig) throw new Error(`${detected.name} did not return a transaction signature.`);
    if (b58decode(sig).length !== 64) throw new Error(`${detected.name} returned an invalid transaction signature.`);
    setSessionMsg(`Confirming ${shortPk(sig)}…`);
    await rpc.confirmSignatures([sig]);
    recordTx({ kind: 'topup', title: `Arcade top-up ${amountSol} SOL`, signature: sig });
    pushTxRow({
      title: `Arcade top-up sent · ${amountSol} SOL`,
      tag: 'SENT',
      tagCls: 'tag-ok',
      meta: `Crediting ${shortPk(sponsor)}…`,
      txSig: sig,
    });
    setSessionMsg(`Top-up sent (${shortPk(sig)}). Checking for credit…`);
    await checkArcadeTopup({ manual: true });
  } catch (err) {
    setSessionMsg(err?.message || String(err), { highlight: true });
  } finally {
    arcadeSolBusy = false;
    sendSolBtn.disabled = false;
  }
});

if (closeSessionDrawerBtn) closeSessionDrawerBtn.addEventListener('click', hideSessionDrawer);

legacyReclaimToggle.addEventListener('click', async () => {
  const show = legacySessionBox.hidden;
  legacySessionBox.hidden = !show;
  legacyReclaimToggle.setAttribute('aria-expanded', String(show));
  if (!show) return;
  closeSessionBtn.hidden = false;
  try {
    if (!globalThis.crypto?.subtle) throw new Error('Legacy reclaim requires HTTPS (or localhost) for WebCrypto.');
    await ensureSessionKeypairs();
    if (rpc) await refreshSessionBalance();
    setSessionMsg('Legacy session ready. Enter a refund address, then Close & reclaim rent.');
  } catch (err) {
    setSessionMsg(err?.message || String(err), { highlight: true });
  }
});

openLeaderboardBtn.addEventListener('click', openLeaderboardModal);
refreshLeaderboardBtn.addEventListener('click', () => { loadLeaderboard(); });
closeLeaderboardBtn.addEventListener('click', closeLeaderboardModal);
if (closeLeaderboardDot) closeLeaderboardDot.addEventListener('click', closeLeaderboardModal);
leaderboardModal.addEventListener('click', (e) => {
  if (e.target === leaderboardModal) closeLeaderboardModal();
});

backupSessionBtn.addEventListener('click', async () => {
  if (busy) return;
  busy = true;
  try {
    await ensureSessionKeypairs();
    const payload = {
      version: 1,
      app: 'hrmt.cc/gameboy',
      origin: location.origin,
      cluster: deployment?.cluster || '',
      programId: deployment?.programId || '',
      wallet: connectedWalletPubkey || localStorage.getItem(STORAGE_WALLET_KEY) || null,
      nonce: localStorage.getItem(STORAGE_NONCE_KEY) || null,
      sessionJwk: sessionKp.jwk,
      stateJwk: stateKp.jwk,
      exportedAt: new Date().toISOString(),
    };
    const blob = new Blob([JSON.stringify(payload, null, 2)], { type: 'application/json' });
    const url = URL.createObjectURL(blob);
    const a = document.createElement('a');
    a.href = url;
    a.download = `gameboy-session-${shortPk(sessionKp.pubkey)}.json`;
    document.body.appendChild(a);
    a.click();
    a.remove();
    setTimeout(() => URL.revokeObjectURL(url), 1000);
    sessionMsg.textContent = 'Backup downloaded. The file contains private session keys — keep it secret.';
  } catch (err) {
    sessionMsg.textContent = err.message || String(err);
  } finally {
    busy = false;
  }
});

restoreSessionBtn.addEventListener('click', () => {
  if (busy) return;
  restoreSessionFile.value = '';
  restoreSessionFile.click();
});

restoreSessionFile.addEventListener('change', async () => {
  if (busy || !restoreSessionFile.files?.length) return;
  busy = true;
  try {
    const file = restoreSessionFile.files[0];
    const data = JSON.parse(await file.text());
    if (!data || data.version !== 1 || !data.sessionJwk || !data.stateJwk) {
      throw new Error('Not a valid Game Boy session backup file.');
    }
    if (data.programId && deployment?.programId && data.programId !== deployment.programId) {
      throw new Error('Backup belongs to a different Solana program.');
    }
    const nextSession = await importKeypairFromJwk(data.sessionJwk);
    const nextState = await importKeypairFromJwk(data.stateJwk);
    sessionKp = nextSession;
    stateKp = nextState;
    localStorage.setItem(STORAGE_KP_KEY, JSON.stringify(data.sessionJwk));
    localStorage.setItem(STORAGE_STATE_KEY, JSON.stringify(data.stateJwk));
    if (typeof data.nonce === 'string' && /^[0-9a-f]{64}$/.test(data.nonce)) {
      localStorage.setItem(STORAGE_NONCE_KEY, data.nonce);
    }
    if (typeof data.wallet === 'string' && data.wallet) {
      connectedWalletPubkey = data.wallet;
      localStorage.setItem(STORAGE_WALLET_KEY, data.wallet);
    } else {
      connectedWalletPubkey = null;
      localStorage.removeItem(STORAGE_WALLET_KEY);
    }
    sessionPubkeyEl.textContent = sessionKp.pubkey;
    sessionNotice = '';
    sessionMsg.textContent = `Session restored (${shortPk(sessionKp.pubkey)}).`;
    if (rpc) refreshSessionBalance().catch(() => {});
  } catch (err) {
    sessionMsg.textContent = `Restore failed: ${err.message || err}`;
  } finally {
    busy = false;
  }
});

closeSessionBtn.addEventListener('click', async () => {
  if (busy) return;
  const preserveArcade = arcadeMode;
  busy = true;
  try {
    await verifyRpcTrust();
    await ensureSessionKeypairs();
    if (!preserveArcade) {
      await haltGameLoop();
      heldGameMask = 0;
      tapGameMask = 0;
      gamePaused = false;
      gameRowEl = null;
    }
    const stateExists = await rpc.getAccountBytes(stateKp.pubkey);
    const sessionBal = await rpc.getBalance(sessionKp.pubkey);
    if (!stateExists && sessionBal <= 10_000) {
      sessionMsg.textContent = 'No open session account to close.';
      return;
    }
    let dest = connectedWalletPubkey;
    if (!dest) {
      const inputEl = document.getElementById('closeDestInput');
      const raw = (inputEl?.value || '').trim();
      if (!raw) {
        throw new Error('Enter a destination Solana address to refund the StateAcct rent and session balance.');
      }
      if (b58decode(raw).length !== 32) {
        throw new Error('Destination address is not a valid 32-byte Solana address.');
      }
      dest = raw;
    }
    let sig;
    if (stateExists) {
      const closeIxs = [closeAcctIx(deployment.programId, stateKp.pubkey, dest)];
      sig = await rpc.sendAndConfirm(sessionKp, [stateKp], closeIxs, { cuLimit: 50_000 });
      recordTx({ kind: 'close', title: 'Close StateAcct', signature: sig, cu: 50_000 });
    }
    // Sweep any leftover session SOL back to the destination wallet (leaving 5,000 lamports for the sweep tx fee)
    if (dest && dest !== sessionKp.pubkey) {
      try {
        const rem = await rpc.getBalance(sessionKp.pubkey);
        if (rem > 10_000) {
          const sweepSig = await rpc.sendAndConfirm(sessionKp, [], [transferSolIx(sessionKp.pubkey, dest, rem - 5_000)], { cuLimit: 50_000 });
          recordTx({ kind: 'sweep', title: 'Sweep session balance', signature: sweepSig, cu: 50_000 });
        }
      } catch { /* rent already reclaimed */ }
    }
    if (!preserveArcade) liveSessionActive = false;
    const derived = Boolean(connectedWalletPubkey && localStorage.getItem(STORAGE_WALLET_KEY) === connectedWalletPubkey);
    if (!derived) {
      stateKp = await generateKeypair();
      localStorage.setItem(STORAGE_STATE_KEY, JSON.stringify(stateKp.jwk));
    }
    sessionNotice = '';
    sessionMsg.textContent = '';

    if (!preserveArcade) setModeSwitch('sim');
    closeSessionBtn.hidden = true;
    hideSessionDrawer();
    pushTxRow({
      title: 'Closed StateAcct',
      tag: 'RECLAIMED',
      tagCls: 'tag-ok',
      meta: `Refunded to ${shortPk(dest)}`,
      txSig: sig,
    });
    if (preserveArcade) {
      sessionBalanceEl.textContent = '0.0000 SOL';
      sessionBalanceEl.className = 'tag';
    } else {
      await refreshSessionBalance();
    }
  } catch (err) {
    pushTxRow({
      title: 'Close error',
      tag: 'ERROR',
      tagCls: 'tag-danger',
      meta: err.message || String(err),
    });
  } finally {
    busy = false;
  }
});

if (exportTxnsBtn) exportTxnsBtn.addEventListener('click', exportTxLog);

// Download standalone 32 KB .gb from on-chain RomAcct
downloadRomBtn.addEventListener('click', async () => {
  if (!activeRomPubkey) return;
  try {
    const raw = await fetchOnChainRom(activeRomPubkey);
    const entry = activeRomEntry();
    const rom32k = buildStandaloneCartridge(raw, entry);
    const blob = new Blob([rom32k], { type: 'application/octet-stream' });
    const url = URL.createObjectURL(blob);
    const a = document.createElement('a');
    a.href = url;
    a.download = entry?.downloadFile || entry?.file || 'lean_gb.gb';
    a.click();
    setTimeout(() => URL.revokeObjectURL(url), 1000);
  } catch (err) {
    pushTxRow({
      title: 'Download error',
      tag: 'ERROR',
      tagCls: 'tag-danger',
      meta: err.message || String(err),
    });
  }
});

// ---------------------------------------------------------------------------
// 3D ModRetro Chromatic Viewer
// ---------------------------------------------------------------------------
async function initViewer3D() {
  if (viewer || viewerLoading) return;
  viewerLoading = true;
  try {
    const mod = await import('./viewer3d.js?v=21');
    const instance = await mod.createModRetroViewer(viewer3dMount, canvas, {
      onButtonDown: (name) => {
        if (activeCart?.mode === 'game') handleGameHold(name, true);
        else handleButtonPress(name);
      },
      onButtonUp: (name) => {
        if (activeCart?.mode === 'game') handleGameHold(name, false);
      },
    });
    viewer = instance;
    viewerLoading = false;
    if (signingActive) viewer.setSigning(true);
    stage3d.classList.add('ready');
    stage3d.hidden = false;
    lcdFallback.hidden = true;
    if (typeof viewer.preloadCartridges === 'function') {
      viewer.preloadCartridges(CARTRIDGES.map((c) => c.id));
    }
  } catch (err) {
    viewer = null;
    viewerLoading = false;
    stage3d.hidden = true;
    lcdFallback.hidden = false;
    console.warn('[modretro] 3D viewer unavailable, showing plain screen:', err && err.message ? err.message : err);
  }
}

// ---------------------------------------------------------------------------
// Bootstrap
// ---------------------------------------------------------------------------
async function bootstrap() {
  drawHomeScreen();
  if (document.fonts?.ready) {
    document.fonts.ready.then(() => { if (!activeCart) drawHomeScreen(); });
  }
  initViewer3D();
  try {
    const res = await fetch('deployment.json', { cache: 'no-cache' });
    if (!res.ok) throw new Error(`Missing deployment.json (HTTP ${res.status})`);
    deployment = await res.json();

    rpc = new SolanaRpc(deployment.rpcUrl);
    clusterShortLabel = deployment.cluster === 'mainnet-beta' ? 'Mainnet' : 'Devnet';
    clusterPrettyLabel = deployment.cluster === 'mainnet-beta' ? 'Solana Mainnet' : 'Solana Devnet';
    sessionCluster.textContent = clusterPrettyLabel;
    updateModeLabels();
    updateCartDemoMode();

    explorerProgramLink.href = explorerAddress(deployment.programId);
    mStatus.textContent = 'STANDBY';
    updateExportBtn();
    await probeArcadeMode();
  } catch (err) {
    mStatus.textContent = 'OFFLINE';
    mStatus.className = 'metric-v danger';
    pushTxRow({
      title: 'Offline',
      tag: 'ERROR',
      tagCls: 'tag-danger',
      meta: err.message || String(err),
    });
  }
}

bootstrap();
