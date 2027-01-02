import {
  SolanaRpc,
  BTN_RIGHT, BTN_LEFT, BTN_UP, BTN_DOWN, BTN_A, BTN_B, BTN_SELECT, BTN_START,
  parseStateAccount, renderFbToRgba,
  detectBrowserWallet, b58decode,
} from './solana_gb.js?v=20';
import { loadWeb3 } from './web3_loader.js?v=3';
import { GameBoy } from './gb.js?v=4';

const REPO = 'https://github.com/socialitehermit/gameboy/blob/main/';
const MAX_FEED_ROWS = 60;

// ---------------------------------------------------------------------------
// Sponsored Mainnet arcade pure helpers (DOM-free; tested in tests/test_onchain_batching.mjs)
// ARCADE_PURE_HELPERS_START
// ---------------------------------------------------------------------------
const ARCADE_STORAGE_TOKEN_KEY = 'leangb_arcade_token_v1';
const ARCADE_SPONSOR_PUBKEY = 'Competes2zprAMzXTGK5m8UG7pC9Cx5pGUJTfHgUNhcA';
const ARCADE_TOKEN_RE = /^[0-9a-f]{64}$/;
const ARCADE_DEFAULT_LAMPORTS_PER_CREDIT = 5000;
const ARCADE_TXS_PER_TOPUP = 2000;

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

const ARCADE_NAME_STORAGE_KEY = 'leangb_player_name_v1';
const ARCADE_NAME_MAX = 16;
const ARCADE_NAME_REQUIRED_MSG = 'Enter your leaderboard name first so your score can be recorded.';
const ARCADE_COMPETE_NAME = 'Compete…';

function arcadeCleanName(raw) {
  const s = String(raw ?? '').replace(/[\u0000-\u001f\u007f]/g, '').replace(/\s+/g, ' ').trim();
  return Array.from(s).slice(0, ARCADE_NAME_MAX).join('');
}

function arcadeNameValid(name) {
  const clean = arcadeCleanName(name);
  return clean.length >= 1 && clean.length <= ARCADE_NAME_MAX;
}

function arcadeGamesFromCredits(txCredits) {
  const c = Number(txCredits || 0);
  if (c <= 0) return 0;
  return Math.max(1, Math.round(c / 100));
}

function arcadeAllowanceLabel(player) {
  if (!player || typeof player !== 'object') return 'Add games to play';
  const credits = Number(player.txCredits || 0);
  if (credits > 0) {
    const games = arcadeGamesFromCredits(credits);
    return `${games} ${games === 1 ? 'game' : 'games'} left`;
  }
  if (player.freeState === 0 || player.freeState === 1) return '1 free game';
  return 'Free game used';
}

function arcadeCabinetLabel(poolAvailable, poolTotal = 5) {
  const total = Number.isFinite(Number(poolTotal)) && Number(poolTotal) > 0 ? Number(poolTotal) : 5;
  const avail = Number.isFinite(Number(poolAvailable)) ? Math.max(0, Math.min(total, Number(poolAvailable))) : 0;
  return `${avail} / ${total} cabinets open`;
}

function arcadeBestLabel(bestScore) {
  const best = Number(bestScore || 0);
  return best > 0 ? `Best: ${best.toLocaleString('en-US')}` : '';
}

function arcadeLevelNum(v) {
  const n = Number(v);
  return Number.isFinite(n) && n >= 0 ? Math.floor(n) : 0;
}

function arcadeTopupSummary() {
  return 'Add more games (0.01 SOL ≈ 20 games)';
}

// Mirror of solana_gb BTN_* bit masks so the extracted pure-helper block stays self-contained.
const ARCADE_BTN = Object.freeze({ RIGHT: 0x01, LEFT: 0x02, UP: 0x04, DOWN: 0x08, A: 0x10, B: 0x20, SELECT: 0x40, START: 0x80 });

function arcadeInputLabel(mask, cartId = 'tetris') {
  if (!mask) return '';
  if (cartId === 'bit_hopper') {
    const labels = [];
    if (mask & ARCADE_BTN.A) labels.push('Jump');
    if (mask & ARCADE_BTN.UP) labels.push('Jump');
    if (mask & ARCADE_BTN.START) labels.push('Start');
    if (mask & ARCADE_BTN.SELECT) labels.push('Select');
    return [...new Set(labels)].join(' / ');
  }
  const labels = [];
  if (mask & ARCADE_BTN.LEFT) labels.push('Move left');
  if (mask & ARCADE_BTN.RIGHT) labels.push('Move right');
  if (mask & ARCADE_BTN.A) labels.push('Rotate');
  if (mask & ARCADE_BTN.B) labels.push('Rotate');
  if (mask & ARCADE_BTN.DOWN) labels.push('Drop');
  if (mask & ARCADE_BTN.UP) labels.push('Drop');
  if (mask & ARCADE_BTN.START) labels.push('Start');
  if (mask & ARCADE_BTN.SELECT) labels.push('Select');
  return [...new Set(labels)].join(' / ');
}

function arcadeViewFromLocation(hash, search) {
  const h = String(hash || '').replace(/^#/, '').trim().toLowerCase();
  let q = '';
  try { q = String(new URLSearchParams(String(search || '')).get('view') || '').trim().toLowerCase(); } catch { q = ''; }
  if (h === 'tetris' || q === 'tetris') return 'tetris';
  if (h === 'hopper' || h === 'bit_hopper' || h === 'bithopper' || q === 'bit_hopper' || q === 'hopper') return 'bit_hopper';
  return 'signatures';
}

function isArcadeGameView(view) {
  return view === 'tetris' || view === 'bit_hopper';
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

const MAX_TRANSIENT_STEP_RETRIES = 3;

function isTransientArcadeStepStatus(status) {
  return status === 0 || status === 429 || status === 500 || status === 502 || status === 503 || status === 504;
}

function arcadeStepRetryDelayMs(attempt) {
  return 350 * Math.max(1, Math.min(3, Number(attempt) || 1));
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

const ARCADE_MAX_BATCHES_PER_STEP = 5;
const ARCADE_SUBTX_CU_BUDGET = 1_250_000;
const ARCADE_TARGET_FPS = 56;
const ARCADE_MAX_UNCONFIRMED_FRAMES = 105;

function isArcadeStaticMenuFfe1(ffe1) {
  return ffe1 === 0x07 || ffe1 === 0x35 || ffe1 === 0x0e || ffe1 === 0x11;
}

function isArcadeGameOverFfe1(ffe1) {
  return ffe1 === 0x04 || ffe1 === 0x05 || ffe1 === 0x15 || ffe1 === 0x16 || ffe1 === 0x22;
}

function decodeLocalTetrisMetrics(state22560) {
  const OFF_WRAM = 8320;
  const OFF_HRAM = 16672;
  const decodeBcdByte = (b) => {
    const hi = (b >> 4) & 0x0f;
    const lo = b & 0x0f;
    if (hi > 9 || lo > 9) return null;
    return hi * 10 + lo;
  };
  const d0 = decodeBcdByte(state22560[OFF_WRAM + 0xa0]);
  const d1 = decodeBcdByte(state22560[OFF_WRAM + 0xa1]);
  const d2 = decodeBcdByte(state22560[OFF_WRAM + 0xa2]);
  const score = d0 === null || d1 === null || d2 === null ? null : d2 * 10000 + d1 * 100 + d0;
  const hramC0 = state22560[OFF_HRAM + 0x40];
  let lines = 0;
  if (hramC0 !== 0x77) {
    const l0 = decodeBcdByte(state22560[OFF_HRAM + 0x1e]);
    const l1 = decodeBcdByte(state22560[OFF_HRAM + 0x1f]);
    lines = l0 === null || l1 === null ? 0 : l1 * 100 + l0;
  }
  const lvByte = state22560[OFF_HRAM + 0x29];
  const lvHi = (lvByte >> 4) & 0x0f;
  const lvLo = lvByte & 0x0f;
  const level = lvHi <= 9 && lvLo <= 9 ? lvHi * 10 + lvLo : lvByte;
  const ffe1 = state22560[OFF_HRAM + 0x61];
  const inActiveGameplay = ffe1 === 0x00 && hramC0 !== 0x00;
  const isGameOverScreen = isArcadeGameOverFfe1(ffe1);
  return { score, lines, level, hramC0, ffe1, inActiveGameplay, isGameOverScreen };
}

function decodeLocalHopperMetrics(state22560) {
  const OFF_WRAM = 8320;
  const empty = { score: 0, lines: 0, chips: 0, level: 1, phase: 0, inActiveGameplay: false, isGameOverScreen: false };
  if (!state22560 || state22560.length < OFF_WRAM + 11) return empty;
  if (state22560[OFF_WRAM] !== 0x42 || state22560[OFF_WRAM + 1] !== 0x48) return empty;
  const dv = new DataView(state22560.buffer, state22560.byteOffset, state22560.byteLength);
  const phase = state22560[OFF_WRAM + 2];
  const score = Math.min(999999, dv.getUint32(OFF_WRAM + 4, true));
  const chips = dv.getUint16(OFF_WRAM + 8, true);
  const level = Math.max(1, state22560[OFF_WRAM + 10] || 1);
  return {
    score,
    lines: chips,
    chips,
    level,
    phase,
    inActiveGameplay: phase === 0x01,
    isGameOverScreen: phase === 0x02,
  };
}

function estimateArcadeFrameCu({ realInsns = null, lastInsns = 17000, haltFf = 0, ffe1 = 0, maxInsns = 17000, cartId = 'tetris' } = {}) {
  const hopper = cartId === 'bit_hopper';
  if (realInsns !== null && Number.isFinite(Number(realInsns))) {
    const r = Math.max(0, Number(realInsns));
    if (hopper) return 68_000 + r * 22;
    if (ffe1 === 0x25) return Math.min(620_000, 80_000 + r * 24);
    return 152_000 + r * 28;
  }
  if (hopper) return 92_000;
  if (haltFf !== 1 && lastInsns >= maxInsns - 80) return 350_000;
  if (ffe1 === 0x25) return 89_000;
  return 175_000;
}

function packArcadeFrameBatches(queue, {
  maxBatches = ARCADE_MAX_BATCHES_PER_STEP,
  maxFramesPerBatch = 15,
  cuBudget = ARCADE_SUBTX_CU_BUDGET,
} = {}) {
  const items = Array.isArray(queue) ? queue : [];
  const rawBatchLimit = Number(maxBatches);
  const batchLimit = Number.isFinite(rawBatchLimit) ? Math.max(0, Math.floor(rawBatchLimit)) : ARCADE_MAX_BATCHES_PER_STEP;
  const rawFrameLimit = Number(maxFramesPerBatch);
  const frameLimit = Number.isFinite(rawFrameLimit) ? Math.max(1, Math.floor(rawFrameLimit)) : 15;
  const rawBudget = Number(cuBudget);
  const budget = Number.isFinite(rawBudget) ? rawBudget : ARCADE_SUBTX_CU_BUDGET;
  const batches = [];
  const batchMasks = [];
  let idx = 0;
  while (idx < items.length && batches.length < batchLimit) {
    const frames = [];
    let usedCu = 0;
    let maskOr = 0;
    while (idx < items.length && frames.length < frameLimit) {
      const item = items[idx] || {};
      const estCu = Math.max(0, Number(item.estCu) || 0);
      if (frames.length > 0 && usedCu + estCu > budget) break;
      const joypadMask = (Number(item.joypadMask) || 0) & 0xff;
      frames.push({ joypadMask, maxInsns: item.maxInsns, renderPpu: 0 });
      maskOr |= joypadMask;
      usedCu += estCu;
      idx++;
      if (estCu > budget) break;
    }
    if (!frames.length) break;
    frames[frames.length - 1].renderPpu = 1;
    batches.push(frames);
    batchMasks.push(maskOr);
  }
  let count = 0;
  for (const batch of batches) count += batch.length;
  return { batches, batchMasks, count };
}

function arcadeStateCoreMatches(localSnap16800, onchainRaw22560) {
  if (!localSnap16800 || !onchainRaw22560) return false;
  if (localSnap16800.length < 16800 || onchainRaw22560.length < 16800) return false;
  for (let i = 0; i < 80; i++) {
    if (localSnap16800[i] !== onchainRaw22560[i]) return false;
  }
  for (let i = 128; i < 16800; i++) {
    if (localSnap16800[i] !== onchainRaw22560[i]) return false;
  }
  return true;
}
// ARCADE_PURE_HELPERS_END

const CARTRIDGES = [
  { id: 'v2_pq', title: 'V2 Post-Quantum', fullTitle: 'V2 Post-Quantum Transfer', tag: null, tagCls: '', mode: 'signer' },
  { id: 'legacy_multi_danger', title: 'Legacy 3-Step', fullTitle: 'Legacy 3-Step Approval', tag: 'DANGER', tagCls: 'tag-danger', mode: 'signer' },
  { id: 'v0_alt', title: 'V0 Lookup', fullTitle: 'V0 Address Lookup', tag: null, tagCls: '', mode: 'signer' },
  { id: 'v1', title: 'V1 Transfer', fullTitle: 'V1 SOL Transfer', tag: null, tagCls: '', mode: 'signer' },
  { id: 'tetris', title: 'Tetris', fullTitle: 'Play Tetris on Solana', tag: 'SOLANA', tagCls: 'tag-game', mode: 'game', onchain: { framesPerTx: 14, maxInsns: 17000, cuLimit: 1400000 } },
  { id: 'bit_hopper', title: 'Bit Hopper', fullTitle: 'Play Bit Hopper on Solana', tag: 'GROKBOY', tagCls: 'tag-game', mode: 'game', onchain: { framesPerTx: 15, maxInsns: 10000, cuLimit: 1400000 } },
];
const SIGN_CARTS = CARTRIDGES.filter((c) => c.mode === 'signer');
const GAME_CARTS = CARTRIDGES.filter((c) => c.mode === 'game');
const TETRIS_CART = CARTRIDGES.find((c) => c.id === 'tetris');
const HOPPER_CART = CARTRIDGES.find((c) => c.id === 'bit_hopper');

function activeGameCart(game = activeArcadeGame) {
  return game === 'bit_hopper' ? HOPPER_CART : TETRIS_CART;
}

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
const mSecurity = document.getElementById('mSecurity');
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

const viewSignaturesBtn = document.getElementById('viewSignaturesBtn');
const viewTetrisBtn = document.getElementById('viewTetrisBtn');
const viewHopperBtn = document.getElementById('viewHopperBtn');
const openProofsBtn = document.getElementById('openProofsBtn');
const sigLeftCol = document.getElementById('sigLeftCol');
const sigRightCol = document.getElementById('sigRightCol');
const tetrisLeftCol = document.getElementById('tetrisLeftCol');
const tetrisRightCol = document.getElementById('tetrisRightCol');
const explorerProgramLink = document.getElementById('explorerProgramLink');
const downloadRomBtn = document.getElementById('downloadRomBtn');
const gameHelp = document.getElementById('gameHelp');
const arcadeWinTitle = document.getElementById('arcadeWinTitle');
const arcadeCartImg = document.getElementById('arcadeCartImg');
const arcadeGameName = document.getElementById('arcadeGameName');
const arcadeGameSub = document.getElementById('arcadeGameSub');
const tLinesLabel = document.getElementById('tLinesLabel');
const tLevelLabel = document.getElementById('tLevelLabel');
const leaderboardSub = document.getElementById('leaderboardSub');
const tetrisAllowancePill = document.getElementById('tetrisAllowancePill');
const tetrisCabinetPill = document.getElementById('tetrisCabinetPill');
const tetrisBestPill = document.getElementById('tetrisBestPill');
const tetrisGameOverBanner = document.getElementById('tetrisGameOverBanner');
const tetrisGameOverTitle = document.getElementById('tetrisGameOverTitle');
const tetrisGameOverMeta = document.getElementById('tetrisGameOverMeta');
const tetrisGameOverLink = document.getElementById('tetrisGameOverLink');
const tetrisStartBox = document.getElementById('tetrisStartBox');
const tetrisNameInput = document.getElementById('tetrisNameInput');
const startTetrisRunBtn = document.getElementById('startTetrisRunBtn');
const tetrisLiveBox = document.getElementById('tetrisLiveBox');
const tScore = document.getElementById('tScore');
const tLines = document.getElementById('tLines');
const tLevel = document.getElementById('tLevel');
const tetrisHandle = document.getElementById('tetrisHandle');
const tetrisLatestTx = document.getElementById('tetrisLatestTx');
const leaveCabinetBtn = document.getElementById('leaveCabinetBtn');
const tetrisMsg = document.getElementById('tetrisMsg');
const tetrisTopupDetails = document.getElementById('tetrisTopupDetails');
const tetrisTopupSummary = document.getElementById('tetrisTopupSummary');
const arcadeWalletInput = document.getElementById('arcadeWalletInput');
const arcadeNameInput = document.getElementById('arcadeNameInput');
const saveWalletBtn = document.getElementById('saveWalletBtn');
const useWalletBtn = document.getElementById('useWalletBtn');
const recoverWalletBtn = document.getElementById('recoverWalletBtn');
const arcadeWalletSaved = document.getElementById('arcadeWalletSaved');
const arcadeStep2Locked = document.getElementById('arcadeStep2Locked');
const arcadeStep2Unlocked = document.getElementById('arcadeStep2Unlocked');
const arcadeAddressWrap = document.getElementById('arcadeAddressWrap');
const arcadeSponsorAddr = document.getElementById('arcadeSponsorAddr');
const copySponsorBtn = document.getElementById('copySponsorBtn');
const sendSolBtn = document.getElementById('sendSolBtn');
const checkDepositBtn = document.getElementById('checkDepositBtn');
const arcadeTopupStatus = document.getElementById('arcadeTopupStatus');
const refreshLeaderboardBtn = document.getElementById('refreshLeaderboardBtn');
const leaderboardEmpty = document.getElementById('leaderboardEmpty');
const leaderboardRows = document.getElementById('leaderboardRows');
const tetrisTxCount = document.getElementById('tetrisTxCount');
const tetrisTxEmpty = document.getElementById('tetrisTxEmpty');
const tetrisTxFeed = document.getElementById('tetrisTxFeed');
const handheldCol = document.getElementById('handheldCol');
const tetrisLeftWin = tetrisLeftCol ? tetrisLeftCol.querySelector('.win') : null;
const tetrisRightWin = tetrisRightCol ? tetrisRightCol.querySelector('.win') : null;

const PHONE_MEDIA_QUERY = '(max-width: 767px), ((hover: none) and (pointer: coarse) and (max-width: 960px)), ((hover: none) and (pointer: coarse) and (max-height: 520px))';

function isPhoneBlocked() {
  return Boolean(window.matchMedia && window.matchMedia(PHONE_MEDIA_QUERY).matches);
}

function scheduleColumnMaxHeightSync() {
  syncColumnMaxHeight();
  requestAnimationFrame(syncColumnMaxHeight);
}

function syncColumnMaxHeight() {
  if (isPhoneBlocked()) return;
  const anchor = (!gameHelp.hidden && gameHelp.offsetHeight > 0) ? gameHelp : stage3d;
  if (!anchor) return;
  const bottom = anchor.getBoundingClientRect().bottom;
  if (!(bottom > 0)) return;
  for (const winEl of [tetrisLeftWin, tetrisRightWin]) {
    if (!winEl || winEl.offsetParent === null) continue;
    const top = winEl.getBoundingClientRect().top;
    const maxH = Math.max(260, Math.floor(bottom - top));
    winEl.style.setProperty('--col-max-h', `${maxH}px`);
  }
}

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

// Top-switched view: 'signatures' (pure local Simulation), 'tetris', or 'bit_hopper' (live Mainnet arcade)
let currentView = arcadeViewFromLocation(location.hash, location.search);
let activeArcadeGame = isArcadeGameView(currentView) ? currentView : 'tetris';
let sigCart = null;
let viewSwitching = false;

// Mainnet arcade state (Tetris + Bit Hopper)
const ARCADE_POOL_TOTAL_FALLBACK = 5;
let arcadeConfig = {
  sponsorPubkey: ARCADE_SPONSOR_PUBKEY,
  lamportsPerCredit: ARCADE_DEFAULT_LAMPORTS_PER_CREDIT,
  freeMaxTxs: 360,
  poolTotal: ARCADE_POOL_TOTAL_FALLBACK,
  poolAvailable: ARCADE_POOL_TOTAL_FALLBACK,
};
let arcadePlayer = null;
let arcadeSlotPubkey = null;
let arcadeRunActive = false;
let arcadeBootBusy = false;
let arcadeEverBooted = false;
let arcadeRunFinished = false;
let arcadeGameOverInfo = null;
let arcadeTopupPinned = false;
let arcadeTopupTimer = null;
let arcadeTopupChecking = false;
let arcadeWalletBusy = false;
let arcadeSolBusy = false;
let arcadeRecover = null;
let arcadeViewTimer = null;
let arcadeRefreshInFlight = null;
let arcadeRefreshInFlightGame = null;
let leaveBusy = false;
let tetrisLastTxSig = null;
let tetrisLastMetrics = { score: 0, lines: 0, level: 0 };
let arcadeLastFrameCount = 0;
let autoSkipCreditsPending = false;
let queuedTitleStart = false;
let titleLoadingShown = false;
let tetrisTitleFb = null;
let tetrisTitleInFlight = null;
let tetrisRomBytesCache = null;
let hopperTitleFb = null;
let hopperTitleInFlight = null;
let hopperRomBytesCache = null;
const TETRIS_TX_MAX_ROWS = 400;
let tetrisTxTotal = 0;
let tetrisMoveNum = 0;
let leaderboardEntries = [];
let leaderboardReqSeq = 0;
let leaderboardLoadedOnce = false;
let lastLeaderboardRenderKey = '';
let lastLeaderboardGame = '';
let leaseHonorTimer = null;

// Mainnet Tetris arcade game loop state (keyboard / 3D handheld input)
let heldGameMask = 0;
let tapGameMask = 0;
let gameLoopActive = false;
let gameLoopEpoch = 0;
let gameLoopPromise = null;
let gameRowEl = null;
let arcadeLocalGb = null;
let arcadePendingFrames = [];
let arcadeInFlightCount = 0;
let arcadeSnapshots = new Map();
let arcadeInGameSeen = false;
let arcadeLocalGameOver = false;
let arcadeRunPeakScore = 0;
let arcadeMenuIdleSettle = 0;
let arcadeRafId = 0;
let arcadeRafIsTimeout = false;
let arcadeCommitWake = null;

function cancelArcadeTickerTimer() {
  if (!arcadeRafId) return;
  if (arcadeRafIsTimeout) clearTimeout(arcadeRafId);
  else cancelAnimationFrame(arcadeRafId);
  arcadeRafId = 0;
  arcadeRafIsTimeout = false;
}

function wakeArcadeCommit() {
  if (arcadeCommitWake) {
    const fn = arcadeCommitWake;
    arcadeCommitWake = null;
    fn();
  }
}

const GAME_HOLD_KEYS = new Set(['left', 'right', 'up', 'down', 'a', 'start']);

function expectedSignInsns(cartId) {
  return (cartId === 'legacy_multi_danger' || cartId === 'v0_alt') ? 18_010_000 : 17_550_000;
}

// 3D Viewer state
let viewer = null;
let viewerLoading = false;
let signingActive = false;

function shortPk(pk) {
  if (!pk || pk.length < 12) return pk || '-';
  return `${pk.slice(0, 6)}…${pk.slice(-4)}`;
}

function solAmount(lamports, digits = 4) {
  return (Number(lamports || 0) / 1e9).toFixed(digits).replace(/\.?0+$/, '');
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

function setSigningVisual(on) {
  signingActive = on;
  if (viewer) viewer.setSigning(on);
}

function seatViewerCartridge(cartId) {
  if (viewer && typeof viewer.setSeatedCartridge === 'function') viewer.setSeatedCartridge(cartId);
}

function notifyViewerInput() {
  if (viewer && typeof viewer.notifyUserInput === 'function') viewer.notifyUserInput();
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

function pushTetrisTxRow({ title, tag, tagCls = 'tag-ok', meta = '', txSig = null }) {
  if (!tetrisTxFeed) return null;
  if (tetrisTxEmpty) tetrisTxEmpty.hidden = true;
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
    a.href = `https://solscan.io/tx/${txSig}`;
    a.target = '_blank';
    a.rel = 'noopener noreferrer';
    a.textContent = 'Solscan ↗';
    metaRow.appendChild(a);
  }

  row.append(top, metaRow);
  tetrisTxFeed.prepend(row);
  tetrisTxTotal++;
  if (tetrisTxCount) tetrisTxCount.textContent = String(tetrisTxTotal);
  const rows = tetrisTxFeed.querySelectorAll('.tx-row');
  for (let i = TETRIS_TX_MAX_ROWS; i < rows.length; i++) rows[i].remove();
  syncColumnMaxHeight();
  return row;
}

function resetTetrisTxFeed() {
  if (tetrisTxFeed) tetrisTxFeed.textContent = '';
  if (tetrisTxEmpty) tetrisTxEmpty.hidden = false;
  tetrisTxTotal = 0;
  tetrisMoveNum = 0;
  if (tetrisTxCount) tetrisTxCount.textContent = '0';
}

function normalizeWalletSignature(result) {
  const sig = result instanceof Uint8Array ? result : result?.signature;
  const bytes = sig instanceof Uint8Array ? sig : Array.isArray(sig) ? Uint8Array.from(sig) : null;
  if (!bytes || bytes.length !== 64) {
    throw new Error(`Wallet returned an invalid Ed25519 signature (${bytes ? bytes.length : 0} bytes; expected 64).`);
  }
  return bytes;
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

function applySignatureCartUI() {
  mPageLabel.textContent = 'Screen';
  gameHelp.hidden = false;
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
  ctx.font = '700 22px "Inter", "Helvetica Neue", -apple-system, sans-serif';
  ctx.textAlign = 'center';
  ctx.textBaseline = 'middle';
  ctx.fillText('CHROMATIC SIGNER', w / 2, 22);

  ctx.fillStyle = '#a791e0';
  ctx.font = '600 17px "Inter", "Helvetica Neue", -apple-system, sans-serif';
  ctx.fillText('Pick a cartridge on the left', w / 2, 94);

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
  drawBar(150);
  ctx.fillStyle = '#9270cc';
  drawBar(174);
  ctx.fillStyle = '#f5f4ff';
  drawBar(198);

  ctx.fillStyle = '#f5f4ff';
  ctx.font = '600 17px "Inter", "Helvetica Neue", -apple-system, sans-serif';
  ctx.fillText('Review & sign transactions or play Tetris on Solana', w / 2, 290);

  ctx.strokeStyle = '#332d4f';
  ctx.lineWidth = 2;
  ctx.beginPath();
  ctx.moveTo(28, 376);
  ctx.lineTo(w - 28, 376);
  ctx.stroke();

  ctx.fillStyle = '#8b84aa';
  ctx.font = '500 15px "Inter", "Helvetica Neue", -apple-system, sans-serif';
  ctx.fillText('Tap a cartridge to begin', w / 2, 404);

  if (viewer) viewer.updateScreen();
}

// Authentic Game Boy Tetris title screen rendered locally from the ROM for the standby LCD.
async function tetrisRomBytesValid(bytes) {
  if (!bytes || bytes.length < 2048) return false;
  const expected = deployment?.roms?.tetris?.sha256;
  if (!expected) return true;
  if (!globalThis.crypto?.subtle) return false;
  const digest = await sha256HexBytes(bytes);
  return digest.toLowerCase() === String(expected).toLowerCase();
}

async function loadTetrisRomBytes() {
  if (tetrisRomBytesCache) {
    if (await tetrisRomBytesValid(tetrisRomBytesCache)) return tetrisRomBytesCache;
    tetrisRomBytesCache = null;
  }
  try {
    const res = await fetch('roms/gb_tetris.gb');
    if (res.ok) {
      const romBytes = new Uint8Array(await res.arrayBuffer());
      if (await tetrisRomBytesValid(romBytes)) {
        tetrisRomBytesCache = romBytes;
        return romBytes;
      }
    }
  } catch { /* fall through to the on-chain ROM */ }
  activeRomPubkey = deployment?.roms?.tetris?.pubkey || activeRomPubkey;
  if (!activeRomPubkey) throw new Error('Tetris ROM is unavailable.');
  const romBytes = await fetchOnChainRom(activeRomPubkey, 'gb_tetris.gb');
  if (!(await tetrisRomBytesValid(romBytes))) throw new Error('Tetris ROM sha256 mismatch');
  tetrisRomBytesCache = romBytes;
  return romBytes;
}

function ensureTetrisTitlePreview() {
  if (tetrisTitleFb) return Promise.resolve(tetrisTitleFb);
  if (tetrisTitleInFlight) return tetrisTitleInFlight;
  tetrisTitleInFlight = (async () => {
    try {
      const romBytes = await loadTetrisRomBytes();
      const gb = new GameBoy(romBytes);
      if (gb.init() !== 0) throw new Error('Tetris ROM init failed');
      for (let f = 1; f <= 265; f++) {
        gb.stepFrame(f === 256 ? BTN_START : 0, f <= 4 ? 25000 : 17000, f === 265 ? 1 : 0);
      }
      tetrisTitleFb = parseStateAccount(gb.state).fb;
      return tetrisTitleFb;
    } catch (err) {
      console.warn('[tetris] title preview unavailable:', err?.message || err);
      return null;
    } finally {
      tetrisTitleInFlight = null;
    }
  })();
  return tetrisTitleInFlight;
}

function renderTetrisTitlePreview() {
  if (currentView !== 'tetris' || arcadeRunActive || arcadeGameOverInfo) return;
  if (!tetrisTitleFb) {
    ensureTetrisTitlePreview().then((fb) => {
      if (fb && currentView === 'tetris' && !arcadeRunActive && !arcadeGameOverInfo) renderTetrisTitlePreview();
    });
    return;
  }
  renderFbToRgba(tetrisTitleFb, imgData.data, { theme: 'game', scale: 3 });
  ctx.putImageData(imgData, 0, 0);
  if (viewer?.updateScreen) viewer.updateScreen();
}

// GrokBoy Bit Hopper title screen (2,048 B ROM) rendered locally for the standby LCD.
async function hopperRomBytesValid(bytes) {
  if (!bytes || bytes.length < 2048) return false;
  const expected = deployment?.roms?.bit_hopper?.sha256;
  if (!expected) return true;
  if (!globalThis.crypto?.subtle) return false;
  const digest = await sha256HexBytes(bytes);
  return digest.toLowerCase() === String(expected).toLowerCase();
}

async function loadHopperRomBytes() {
  if (hopperRomBytesCache) {
    if (await hopperRomBytesValid(hopperRomBytesCache)) return hopperRomBytesCache;
    hopperRomBytesCache = null;
  }
  try {
    const res = await fetch('roms/gb_hopper.gb');
    if (res.ok) {
      const romBytes = new Uint8Array(await res.arrayBuffer());
      if (await hopperRomBytesValid(romBytes)) {
        hopperRomBytesCache = romBytes;
        return romBytes;
      }
    }
  } catch { /* fall through to the on-chain ROM */ }
  activeRomPubkey = deployment?.roms?.bit_hopper?.pubkey || activeRomPubkey;
  if (!activeRomPubkey) throw new Error('Bit Hopper ROM is unavailable.');
  const romBytes = await fetchOnChainRom(activeRomPubkey, 'gb_hopper.gb');
  if (!(await hopperRomBytesValid(romBytes))) throw new Error('Bit Hopper ROM sha256 mismatch');
  hopperRomBytesCache = romBytes;
  return romBytes;
}

function ensureHopperTitlePreview() {
  if (hopperTitleFb) return Promise.resolve(hopperTitleFb);
  if (hopperTitleInFlight) return hopperTitleInFlight;
  hopperTitleInFlight = (async () => {
    try {
      const romBytes = await loadHopperRomBytes();
      const gb = new GameBoy(romBytes);
      if (gb.init() !== 0) throw new Error('Bit Hopper ROM init failed');
      gb.stepFrame(0, 25000, 0);
      gb.stepFrame(0, 25000, 1);
      hopperTitleFb = parseStateAccount(gb.state).fb;
      return hopperTitleFb;
    } catch (err) {
      console.warn('[hopper] title preview unavailable:', err?.message || err);
      return null;
    } finally {
      hopperTitleInFlight = null;
    }
  })();
  return hopperTitleInFlight;
}

function renderHopperTitlePreview() {
  if (currentView !== 'bit_hopper' || arcadeRunActive || arcadeGameOverInfo) return;
  if (!hopperTitleFb) {
    ensureHopperTitlePreview().then((fb) => {
      if (fb && currentView === 'bit_hopper' && !arcadeRunActive && !arcadeGameOverInfo) renderHopperTitlePreview();
    });
    return;
  }
  renderFbToRgba(hopperTitleFb, imgData.data, { theme: 'hopper', scale: 3 });
  ctx.putImageData(imgData, 0, 0);
  if (viewer?.updateScreen) viewer.updateScreen();
}

function renderGameTitlePreview(game = activeArcadeGame) {
  if (game === 'bit_hopper') renderHopperTitlePreview();
  else renderTetrisTitlePreview();
}

function decodeArcadeMetrics(state22560, game = activeArcadeGame) {
  return game === 'bit_hopper' ? decodeLocalHopperMetrics(state22560) : decodeLocalTetrisMetrics(state22560);
}

function emptyArcadeMetrics(game = activeArcadeGame) {
  return { score: 0, lines: 0, level: game === 'bit_hopper' ? 1 : 0 };
}

function hideScrubStrip() {
  scrubStrip.hidden = true;
}

function scrubStripLabel(scrub) {
  if (!scrub?.allClean) {
    const rounds = Number(scrub?.scrubRounds || 0);
    return `Wiping signing memory (${rounds}/8 passes)…`;
  }
  return 'Signing memory wiped clean across 8 passes · Zero key bytes stored on cartridge';
}

function renderScrubStrip(scrub) {
  if (!scrub) {
    hideScrubStrip();
    return;
  }
  scrubStrip.hidden = false;
  scrubStrip.className = scrub.allClean ? 'scrub-strip clean' : 'scrub-strip warn';
  scrubStrip.textContent = scrubStripLabel(scrub);
}

function renderSolanaState(state) {
  lastState = state;
  const w = state.wram;
  const st = w[0];
  const hasDanger = w[0x4b];
  let theme = 'violet';
  if (activeCart?.mode === 'game') theme = activeCart.id === 'bit_hopper' ? 'hopper' : 'game';
  else if (st === 0xa1) theme = 'signed';
  else if (st === 0xee || hasDanger) theme = 'danger';

  renderFbToRgba(state.fb, imgData.data, { theme, scale: 3 });
  ctx.putImageData(imgData, 0, 0);
  if (viewer) viewer.updateScreen();

  sigHexEl.hidden = false;
  sigHexEl.classList.remove('prose');
  keylessPrompt.hidden = true;
  hideScrubStrip();
  mSecurity.textContent = 'No key in ROM';
  mSecurity.className = 'metric-v';

  if (activeCart?.mode === 'game') {
    mStatus.textContent = 'Playing';
    mStatus.className = 'metric-v ok';
    mPage.textContent = String(state.frameCount);
    mSecurity.textContent = 'Simulated';
    sigBlock.hidden = true;
    return;
  }

  const numIx = w[4];
  const curPage = w[0x49];
  mPage.textContent = numIx > 0 ? `${curPage + 1} of ${numIx}` : '–';

  if (st === 0x01) {
    mStatus.textContent = hasDanger ? 'High-risk warning' : 'Ready to review';
    mStatus.className = hasDanger ? 'metric-v danger' : 'metric-v';
    sigBlock.hidden = true;
  } else if (st === 0x50) {
    const passLen = Math.min(4, state.scrub?.passLen ?? w[0x53] ?? 0);
    mStatus.textContent = `Enter passphrase (${passLen}/4)`;
    mStatus.className = 'metric-v warn';
    sigBlock.hidden = false;
    sigHeadLabel.textContent = 'Signing key';
    verifyBadge.textContent = 'Keyless';
    verifyBadge.className = 'verify-badge';
    sigHexEl.hidden = true;
    keylessPrompt.hidden = false;
    keylessTitle.textContent = `Tap 4-button passphrase (${passLen}/4)`;
    demoKeyBtn.disabled = demoKeyRunning || passLen >= 4;
  } else if (st === 0x51) {
    mStatus.textContent = 'Signing…';
    mStatus.className = 'metric-v warn';
    sigBlock.hidden = false;
    sigHeadLabel.textContent = 'Ed25519 signature';
    sigHexEl.classList.add('prose');
    sigHexEl.textContent = 'Signing your transaction and wiping memory clean…';
    verifyBadge.textContent = 'Signing…';
    verifyBadge.className = 'verify-badge';
  } else if (st === 0xa1) {
    mStatus.textContent = 'Signed';
    mStatus.className = 'metric-v ok';
    mSecurity.textContent = 'Key wiped';
    mSecurity.className = 'metric-v ok';
    sigBlock.hidden = false;
    sigHeadLabel.textContent = 'Ed25519 signature';
    verifyAndShowSignature(state.sig);
    renderScrubStrip(state.scrub);
  } else if (st === 0xb0) {
    mStatus.textContent = 'Rejected';
    mStatus.className = 'metric-v warn';
    sigBlock.hidden = false;
    sigHeadLabel.textContent = 'Result';
    sigHexEl.classList.add('prose');
    sigHexEl.textContent = 'You rejected this transaction.';
    verifyBadge.textContent = 'Rejected';
    verifyBadge.className = 'verify-badge';
  } else {
    mStatus.textContent = 'Blocked';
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
      verifyBadge.textContent = 'Verified';
      verifyBadge.className = 'verify-badge valid';
    } else if (ok === false) {
      verifyBadge.textContent = 'Signature mismatch';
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
  renderSolanaState(st);
  const isGame = activeCart.mode === 'game';
  const hasDanger = !isGame && st.wram[0x4b];
  pushTxRow({
    title: `Opened ${activeCart.title}`,
    tag: hasDanger ? 'DANGER' : 'SIM',
    tagCls: hasDanger ? 'tag-danger' : (isGame ? 'tag-game' : 'tag-ok'),
    meta: 'Simulated locally · Tap buttons to review',
    addr: activeRomPubkey,
  });
}

async function runLocalEd25519Signing(insnsStart) {
  signingAbort = false;
  setSigningVisual(true);
  verifyBadge.textContent = 'Signing…';
  verifyBadge.className = 'verify-badge';
  sigHexEl.classList.add('prose');
  sigHexEl.textContent = 'Signing your transaction and wiping memory clean…';

  signingRowEl = pushTxRow({
    title: 'Signing transaction & wiping memory…',
    tag: 'SIGNING',
    tagCls: 'tag-game',
    meta: '0%',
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
          mStatus.textContent = 'Signing…';
          updateTxRow(signingRowEl, {
            meta: `${pct}%`,
            progress: pct,
          });
        } else if (msg.type === 'done') {
          finish(resolve, msg);
        } else if (msg.type === 'error') {
          finish(reject, new Error(msg.message || 'Signing failed'));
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
      renderSolanaState(finalState);
      updateTxRow(signingRowEl, {
        title: `Signed & wiped memory clean (${secs}s)`,
        tag: 'SIGNED',
        tagCls: 'tag-ok',
        meta: 'Memory wiped clean',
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
  const totalScreens = Math.max(1, Number(st.wram[4] || 0));
  const curScreen = Math.min(totalScreens, Number(st.wram[0x49] || 0) + 1);
  pushTxRow({
    title: `${activeCart.title} · Pressed ${BTN_LABEL[bit]}`,
    tag: hasDanger ? 'DANGER' : 'SIM',
    tagCls: hasDanger ? 'tag-danger' : 'tag-ok',
    meta: `Screen ${curScreen} of ${totalScreens}`,
    addr: activeRomPubkey,
  });
}

// ---------------------------------------------------------------------------
// Sponsored Mainnet Tetris arcade: cabinets, top-up, live run, leaderboard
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

async function arcadeStep(payload) {
  try {
    return await arcadeApi('step', { method: 'POST', body: payload });
  } catch (err) {
    return { status: 0, ok: false, data: { error: err?.message || 'Network error during move.' } };
  }
}

function isValidSolanaAddress(addr) {
  if (!addr) return false;
  try { return b58decode(addr).length === 32; } catch { return false; }
}

function parseArcadeState(stateBase64) {
  if (!stateBase64) throw new Error('Arcade response missing stateBase64');
  return parseStateAccount(base64ToBytes(stateBase64));
}

function setTetrisMsg(text, { highlight = false, ok = false } = {}) {
  if (!tetrisMsg) return;
  tetrisMsg.textContent = text || '';
  tetrisMsg.classList.toggle('highlight', Boolean(highlight));
  tetrisMsg.classList.toggle('ok', Boolean(ok));
}

function savedArcadeName() {
  try { return arcadeCleanName(localStorage.getItem(ARCADE_NAME_STORAGE_KEY) || ''); } catch { return ''; }
}

function rememberArcadeName(name) {
  const clean = arcadeCleanName(name);
  if (!clean) return;
  try { localStorage.setItem(ARCADE_NAME_STORAGE_KEY, clean); } catch { /* ignore */ }
}

function syncArcadeNameInputs(source) {
  if (!source) return;
  if (source === tetrisNameInput && arcadeNameInput && document.activeElement !== arcadeNameInput) {
    arcadeNameInput.value = source.value;
  } else if (source === arcadeNameInput && tetrisNameInput && document.activeElement !== tetrisNameInput) {
    tetrisNameInput.value = source.value;
  }
}

function flagNameRequired(message) {
  if (tetrisNameInput) {
    tetrisNameInput.focus();
    tetrisNameInput.classList.add('attention');
  }
  setTetrisMsg(message || ARCADE_NAME_REQUIRED_MSG, { highlight: true });
}

function setTetrisLatestTx(sig) {
  tetrisLastTxSig = sig || null;
  if (!tetrisLatestTx) return;
  if (!sig) {
    tetrisLatestTx.hidden = true;
    return;
  }
  tetrisLatestTx.hidden = false;
  tetrisLatestTx.href = `https://solscan.io/tx/${sig}`;
  tetrisLatestTx.textContent = `Latest tx ${shortPk(sig)} ↗`;
}

function storeArcadeStatus(data) {
  if (!data || typeof data !== 'object') return;
  if (typeof data.sponsorPubkey === 'string' && data.sponsorPubkey) arcadeConfig.sponsorPubkey = data.sponsorPubkey;
  if (Number.isFinite(Number(data.lamportsPerCredit))) arcadeConfig.lamportsPerCredit = Number(data.lamportsPerCredit);
  if (Number.isFinite(Number(data.freeMaxTxs))) arcadeConfig.freeMaxTxs = Number(data.freeMaxTxs);
  if (data.poolTotal != null && Number.isFinite(Number(data.poolTotal))) arcadeConfig.poolTotal = Number(data.poolTotal);
  if (data.poolAvailable != null && Number.isFinite(Number(data.poolAvailable))) arcadeConfig.poolAvailable = Number(data.poolAvailable);
  if (data.player && typeof data.player === 'object') arcadePlayer = data.player;
}

function applyArcadeStatus(data) {
  storeArcadeStatus(data);
  honorActiveLeaseCart();
  updateTetrisUI();
}

// After a reload, the backend may still hold a leased cabinet for this player
// (activeSlotPubkey + activeCartId). Switch to that cartridge's arcade view so the
// player lands back on the game they were playing.
function honorActiveLeaseCart() {
  const p = arcadePlayer;
  if (!p?.activeSlotPubkey || !p?.activeCartId) return;
  const leaseGame = p.activeCartId === 'bit_hopper' ? 'bit_hopper' : (p.activeCartId === 'tetris' ? 'tetris' : null);
  if (!leaseGame || leaseGame === activeArcadeGame) return;
  if (arcadeRunActive || arcadeSlotPubkey || arcadeBootBusy || leaveBusy) return;
  if (leaseHonorTimer) return;
  const trySwitch = () => {
    leaseHonorTimer = null;
    const cur = arcadePlayer;
    const cart = cur?.activeSlotPubkey
      ? (cur.activeCartId === 'bit_hopper' ? 'bit_hopper' : (cur.activeCartId === 'tetris' ? 'tetris' : null))
      : null;
    if (!cart || cart === activeArcadeGame || arcadeRunActive || arcadeSlotPubkey || arcadeBootBusy || leaveBusy) return;
    if (!isArcadeGameView(currentView)) return;
    if (viewSwitching) {
      leaseHonorTimer = setTimeout(trySwitch, 80);
      return;
    }
    viewSwitching = true;
    switchView(cart, { initial: true }).catch(() => {}).finally(() => { viewSwitching = false; });
  };
  leaseHonorTimer = setTimeout(trySwitch, 0);
}

async function refreshArcadeStatus() {
  const r = await arcadeApi('status');
  if (!r.ok || r.data?.ok !== true || r.data?.arcadeEnabled === false) {
    throw new Error(r.data?.error || `Arcade status failed (HTTP ${r.status})`);
  }
  applyArcadeStatus(r.data);
  return r.data;
}

function updateTetrisLiveMetrics(tetris) {
  if (tetris && typeof tetris === 'object') {
    tetrisLastMetrics = {
      score: Math.max(Number(tetris.runBestScore || 0), Number(tetris.score || 0)),
      lines: Number(tetris.lines || 0),
      level: arcadeLevelNum(tetris.level),
    };
  }
  if (tScore) tScore.textContent = tetrisLastMetrics.score.toLocaleString('en-US');
  if (tLines) tLines.textContent = tetrisLastMetrics.lines.toLocaleString('en-US');
  if (tLevel) tLevel.textContent = String(tetrisLastMetrics.level);
}

function arcadePlayButtonLabel(game = activeArcadeGame) {
  if (arcadeRunFinished) return 'Play Again';
  return game === 'bit_hopper' ? 'Play Bit Hopper' : 'Play Tetris';
}

function applyArcadeGameChrome(game = activeArcadeGame) {
  const hopper = game === 'bit_hopper';
  if (arcadeWinTitle) arcadeWinTitle.textContent = hopper ? 'Bit Hopper on Solana' : 'Tetris on Solana';
  if (arcadeCartImg) arcadeCartImg.src = hopper ? 'assets/carts/bit_hopper.webp?v=1' : 'assets/carts/tetris.webp?v=5';
  if (arcadeGameName) arcadeGameName.textContent = hopper ? 'Bit Hopper' : 'Tetris';
  if (arcadeGameSub) arcadeGameSub.textContent = hopper ? 'GrokBoy · Live on Solana · 5 cabinets' : 'Live on Solana · 5 arcade cabinets';
  if (tLinesLabel) tLinesLabel.textContent = hopper ? 'Chips' : 'Lines';
  if (tLevelLabel) tLevelLabel.textContent = hopper ? 'Speed' : 'Level';
  if (leaderboardSub) {
    leaderboardSub.textContent = hopper
      ? 'Live Bit Hopper scores verified on Solana. Your first game is free.'
      : 'Live Tetris scores verified on Solana. Your first game is free.';
  }
  if (startTetrisRunBtn) startTetrisRunBtn.textContent = arcadePlayButtonLabel(game);
}

function updateTetrisUI() {
  const p = arcadePlayer;
  const canPlay = Boolean(p?.canPlay);
  const statusLoaded = Boolean(p);

  if (tetrisAllowancePill) {
    tetrisAllowancePill.textContent = statusLoaded ? arcadeAllowanceLabel(p) : 'Checking…';
    tetrisAllowancePill.classList.toggle('warn', statusLoaded && !canPlay);
  }
  if (tetrisCabinetPill) tetrisCabinetPill.textContent = arcadeCabinetLabel(arcadeConfig.poolAvailable, arcadeConfig.poolTotal);
  if (tetrisBestPill) {
    const gameBest = p?.gameBests?.[activeArcadeGame];
    const bestScore = gameBest?.bestScore != null
      ? gameBest.bestScore
      : (activeArcadeGame === 'tetris' ? p?.bestScore : 0);
    const bestLabel = arcadeBestLabel(bestScore);
    tetrisBestPill.hidden = !bestLabel;
    tetrisBestPill.textContent = bestLabel;
  }
  if (arcadeSponsorAddr) arcadeSponsorAddr.textContent = arcadeConfig.sponsorPubkey || ARCADE_SPONSOR_PUBKEY;

  // Prefill the leaderboard name from the player record or localStorage; never clobber active typing.
  const preferredName = arcadeCleanName(p?.displayName) || savedArcadeName();
  if (tetrisNameInput && document.activeElement !== tetrisNameInput && !tetrisNameInput.value) {
    tetrisNameInput.value = preferredName;
  }
  if (arcadeNameInput && document.activeElement !== arcadeNameInput && !arcadeNameInput.value) {
    arcadeNameInput.value = preferredName;
  }
  if (arcadeWalletInput && document.activeElement !== arcadeWalletInput) {
    arcadeWalletInput.value = p?.senderWallet || arcadeWalletInput.value || '';
  }

  if (arcadeWalletSaved) {
    const savedWallet = p?.senderWallet || '';
    arcadeWalletSaved.hidden = !savedWallet;
    arcadeWalletSaved.textContent = savedWallet ? `Saved: ${shortPk(savedWallet)}` : '';
  }

  const hasWallet = Boolean(p?.senderWallet);
  const detected = detectBrowserWallet();
  if (arcadeStep2Locked) arcadeStep2Locked.hidden = hasWallet;
  if (arcadeStep2Unlocked) arcadeStep2Unlocked.hidden = !hasWallet;
  if (arcadeAddressWrap) arcadeAddressWrap.hidden = !hasWallet;
  if (copySponsorBtn) copySponsorBtn.hidden = !hasWallet;
  if (checkDepositBtn) checkDepositBtn.hidden = !hasWallet;
  if (sendSolBtn) {
    sendSolBtn.hidden = !hasWallet || !detected;
    if (detected) sendSolBtn.title = `Send 0.01 SOL to ${ARCADE_COMPETE_NAME} from ${detected.name} for about 20 games`;
  }
  if (useWalletBtn) {
    useWalletBtn.hidden = !detected;
    if (detected) useWalletBtn.textContent = `Use ${detected.name}`;
  }
  if (recoverWalletBtn) recoverWalletBtn.hidden = !arcadeRecover;

  const live = arcadeRunActive && Boolean(arcadeSlotPubkey);
  if (tetrisLiveBox) tetrisLiveBox.hidden = !live;
  if (tetrisStartBox) tetrisStartBox.hidden = live || !canPlay || arcadeBootBusy;
  if (startTetrisRunBtn) {
    startTetrisRunBtn.textContent = arcadePlayButtonLabel();
    startTetrisRunBtn.disabled = arcadeBootBusy;
  }
  if (tetrisHandle) tetrisHandle.textContent = arcadeCleanName(p?.displayName || tetrisNameInput?.value) || 'Player';
  if (tetrisLatestTx) {
    if (tetrisLastTxSig) setTetrisLatestTx(tetrisLastTxSig);
    else tetrisLatestTx.hidden = true;
  }

  if (tetrisGameOverBanner) {
    const go = arcadeGameOverInfo;
    tetrisGameOverBanner.hidden = !go;
    if (go) {
      if (tetrisGameOverTitle) tetrisGameOverTitle.textContent = `Game Over · Score ${Number(go.score || 0).toLocaleString('en-US')}`;
      if (tetrisGameOverMeta) {
        const count = Number(go.lines || 0);
        const freeTail = go.freeRunEnded ? ' · Free game complete' : '';
        tetrisGameOverMeta.textContent = activeArcadeGame === 'bit_hopper'
          ? `${count.toLocaleString('en-US')} ${count === 1 ? 'chip' : 'chips'} · Speed ${arcadeLevelNum(go.level)}${freeTail}`
          : `${count.toLocaleString('en-US')} lines · Level ${arcadeLevelNum(go.level)}${freeTail}`;
      }
      if (tetrisGameOverLink) {
        if (go.sig) {
          tetrisGameOverLink.hidden = false;
          tetrisGameOverLink.href = `https://solscan.io/tx/${go.sig}`;
          tetrisGameOverLink.textContent = `Proof ${shortPk(go.sig)} on Solscan ↗`;
        } else {
          tetrisGameOverLink.hidden = true;
        }
      }
    }
  }

  if (tetrisTopupDetails) {
    tetrisTopupDetails.hidden = !statusLoaded;
    if (statusLoaded && !canPlay) {
      tetrisTopupDetails.classList.add('prominent');
      // Don't slam open the deposit form right on the Game Over frame (which hides Your Solana Transactions);
      // open automatically on fresh revisit or when they click Play Again while out of games.
      if (!arcadeTopupPinned && !arcadeGameOverInfo) {
        arcadeTopupPinned = true;
        tetrisTopupDetails.open = true;
      }
    } else {
      if (arcadeTopupPinned) {
        arcadeTopupPinned = false;
        tetrisTopupDetails.open = false;
      }
      tetrisTopupDetails.classList.remove('prominent');
    }
    if (tetrisTopupSummary) tetrisTopupSummary.textContent = arcadeTopupSummary();
  }
  syncArcadePolling();
}

function stopArcadeTopupPolling() {
  if (arcadeTopupTimer) {
    clearInterval(arcadeTopupTimer);
    arcadeTopupTimer = null;
  }
  if (arcadeTopupStatus) {
    arcadeTopupStatus.classList.remove('polling');
    arcadeTopupStatus.textContent = arcadePlayer?.senderWallet
      ? 'Checking every 5s…'
      : 'Save your sending wallet to auto-check deposits.';
  }
}

function syncArcadePolling() {
  if (!arcadeTopupStatus || !tetrisTopupDetails) return;
  const openOnTetris = isArcadeGameView(currentView) && !tetrisTopupDetails.hidden && tetrisTopupDetails.open;
  const shouldPoll = openOnTetris && Boolean(arcadePlayer?.senderWallet);
  if (!shouldPoll) {
    stopArcadeTopupPolling();
    return;
  }
  if (!arcadeTopupTimer) {
    arcadeTopupTimer = setInterval(() => {
      if (!isArcadeGameView(currentView) || !tetrisTopupDetails.open || !arcadePlayer?.senderWallet) {
        stopArcadeTopupPolling();
        return;
      }
      checkArcadeTopup();
    }, 5000);
  }
  arcadeTopupStatus.classList.add('polling');
  arcadeTopupStatus.textContent = 'Checking every 5s…';
}

async function checkArcadeTopup({ manual = false } = {}) {
  if (arcadeTopupChecking || !isArcadeGameView(currentView)) return null;
  if (manual && !arcadePlayer?.senderWallet) {
    setTetrisMsg('Save your sending wallet in Step 1 first to unlock deposits.', { highlight: true });
    return null;
  }
  arcadeTopupChecking = true;
  try {
    const r = await arcadeApi('check-topup', { method: 'POST', body: {} });
    if (!r.ok || r.data?.ok !== true) {
      if (manual) setTetrisMsg(r.data?.error || `Deposit check failed (HTTP ${r.status}).`, { highlight: true });
      return null;
    }
    const d = r.data;
    applyArcadeStatus({ player: d.player });
    const newlyTxs = Number(d.newlyCreditedTxs || 0);
    const newlyLamports = Number(d.newlyCreditedLamports || 0);
    if (newlyTxs > 0) {
      const games = arcadeGamesFromCredits(newlyTxs);
      const solText = newlyLamports > 0 ? `${solAmount(newlyLamports, 4)} SOL · ` : '';
      setTetrisMsg(
        `Added ~${games} ${games === 1 ? 'game' : 'games'} (${solText}verified on Solana). Click Play ${activeGameCart().title} to start.`,
        { ok: true },
      );
      refreshArcadeStatus().catch(() => {});
    } else if (manual) {
      setTetrisMsg(`No new deposit found yet. Send SOL to ${ARCADE_COMPETE_NAME} and we'll credit it automatically.`);
    }
    return d;
  } catch (err) {
    if (manual) setTetrisMsg(err?.message || String(err), { highlight: true });
    return null;
  } finally {
    arcadeTopupChecking = false;
  }
}

function stopGameLoop() {
  gameLoopEpoch++;
  gameLoopActive = false;
  gameLoopPromise = null;
  cancelArcadeTickerTimer();
  wakeArcadeCommit();
  arcadeInFlightCount = 0;
  arcadePendingFrames = [];
  arcadeSnapshots.clear();
  arcadeLocalGb = null;
  arcadeInGameSeen = false;
  arcadeLocalGameOver = false;
  arcadeRunPeakScore = 0;
  arcadeMenuIdleSettle = 0;
  if (viewer && typeof viewer.setActiveUse === 'function') viewer.setActiveUse(false);
}

async function haltGameLoop() {
  const pending = gameLoopPromise;
  stopGameLoop();
  if (pending) await pending.catch(() => {});
}

function handleArcadeNeedTopup(message) {
  const msg = message || `Out of games. ${arcadeTopupSummary()}.`;
  stopGameLoop();
  arcadeRunActive = false;
  arcadeSlotPubkey = null;
  arcadeRunFinished = true;
  arcadeGameOverInfo = null;
  heldGameMask = 0;
  tapGameMask = 0;
  autoSkipCreditsPending = false;
  queuedTitleStart = false;
  titleLoadingShown = false;
  setTetrisMsg(msg, { highlight: true });
  refreshArcadeStatus().catch(() => {});
  loadLeaderboard({ silent: true }).catch(() => {});
  updateTetrisUI();
}

function handleArcadeGameOver(tetris, sig) {
  const score = Math.max(Number(tetris?.runBestScore || 0), Number(tetris?.score || 0));
  const lines = Number(tetris?.lines || 0);
  const level = arcadeLevelNum(tetris?.level);
  stopGameLoop();
  arcadeRunActive = false;
  arcadeSlotPubkey = null;
  arcadeRunFinished = true;
  heldGameMask = 0;
  tapGameMask = 0;
  arcadeGameOverInfo = {
    score,
    lines,
    level,
    sig: sig || null,
    freeRunEnded: Boolean(tetris?.freeRunJustEnded),
  };
  queuedTitleStart = false;
  titleLoadingShown = false;
  tetrisLastMetrics = { score, lines, level };
  if (sig) setTetrisLatestTx(sig);
  updateTetrisLiveMetrics();
  setTetrisMsg('');
  // The backend has already recorded the verified score and released the cabinet.
  updateTetrisUI();
  refreshArcadeStatus().catch(() => {});
  loadLeaderboard({ silent: true }).catch(() => {});
}

async function abortArcadeRun(err) {
  const message = err?.message || String(err);
  const slot = arcadeSlotPubkey;
  stopGameLoop();
  arcadeRunActive = false;
  arcadeSlotPubkey = null;
  arcadeRunFinished = true;
  heldGameMask = 0;
  tapGameMask = 0;
  autoSkipCreditsPending = false;
  queuedTitleStart = false;
  titleLoadingShown = false;
  setTetrisMsg(message, { highlight: true });
  if (slot) {
    try {
      await arcadeApi('release', {
        method: 'POST',
        body: { playerToken: arcadeTokenFromStorage(localStorage, crypto) },
      });
    } catch { /* best-effort release */ }
  }
  refreshArcadeStatus().catch(() => {});
  loadLeaderboard({ silent: true }).catch(() => {});
  updateTetrisUI();
}

function handleGameHold(name, down) {
  if (!GAME_HOLD_KEYS.has(name)) return;
  if (!isArcadeGameView(currentView) || !arcadeRunActive) return;
  const bit = BTN_MAP[name];
  if (!bit) return;
  notifyViewerInput();
  if (down) {
    // Start/Select are pulse-only so holding the key keeps re-tapping them.
    if (name !== 'start' && name !== 'select') heldGameMask |= bit;
    tapGameMask |= bit;
    arcadeMenuIdleSettle = 16;
    if (name === 'start' && activeArcadeGame === 'tetris' && arcadeLastFrameCount < 256) {
      queuedTitleStart = true;
      titleLoadingShown = true;
      setTetrisMsg('Loading Tetris title screen on Solana…');
    }
    if (!gameLoopActive) startArcadeGameLoop();
  } else if (name !== 'start' && name !== 'select') {
    heldGameMask &= ~bit;
  }
}

async function attemptStartTetrisRun() {
  if (!isArcadeGameView(currentView) || arcadeBootBusy || arcadeRunActive) return;
  const gameId = activeArcadeGame;
  const gameCart = activeGameCart(gameId);
  if (busy) {
    try { await waitForIdle(); } catch { return; }
  }
  const rawName = tetrisNameInput ? tetrisNameInput.value : '';
  const name = arcadeCleanName(rawName);
  if (!arcadeNameValid(name)) {
    flagNameRequired(ARCADE_NAME_REQUIRED_MSG);
    return;
  }
  if (!arcadePlayer?.canPlay) {
    if (tetrisTopupDetails) {
      tetrisTopupDetails.open = true;
      arcadeTopupPinned = true;
    }
    setTetrisMsg(`You're out of games. ${arcadeTopupSummary()}.`, { highlight: true });
    updateTetrisUI();
    return;
  }
  if (tetrisNameInput) {
    tetrisNameInput.value = name;
    tetrisNameInput.classList.remove('attention');
    tetrisNameInput.blur();
  }
  if (arcadeNameInput) arcadeNameInput.value = name;
  rememberArcadeName(name);

  arcadeBootBusy = true;
  setTetrisMsg('Claiming a Mainnet cabinet…');
  updateTetrisUI();
  try {
    await haltGameLoop();
    heldGameMask = 0;
    tapGameMask = 0;
    autoSkipCreditsPending = false;
    queuedTitleStart = false;
    titleLoadingShown = false;
    gameRowEl = null;
    localGb = null;
    const firstBoot = !arcadeEverBooted;
    const romBytes = gameId === 'bit_hopper' ? await loadHopperRomBytes() : await loadTetrisRomBytes();
    const r = await arcadeApi('boot', { method: 'POST', body: { cartId: activeArcadeGame, displayName: name } });
    if (r.status === 400 || r.data?.code === 'NAME_REQUIRED') {
      flagNameRequired(r.data?.error || ARCADE_NAME_REQUIRED_MSG);
      return;
    }
    if (arcadeNeedsTopup(r.status, r.data)) {
      const msg = r.data?.error || `You're out of games. ${arcadeTopupSummary()}.`;
      stopGameLoop();
      arcadeRunActive = false;
      arcadeSlotPubkey = null;
      setTetrisMsg(msg, { highlight: true });
      await refreshArcadeStatus().catch(() => {});
      return;
    }
    if (r.status === 503 || r.data?.code === 'POOL_BUSY') {
      setTetrisMsg(r.data?.error || 'All Mainnet cabinets are busy right now. Try again in a moment.', { highlight: true });
      await refreshArcadeStatus().catch(() => {});
      return;
    }
    if (!r.ok || r.data?.ok !== true) throw new Error(r.data?.error || `Mainnet boot failed (HTTP ${r.status})`);
    const d = r.data;
    if (!d.slotPubkey) throw new Error('Mainnet boot response missing slotPubkey.');
    if (!d.stateBase64) throw new Error('Mainnet boot response missing stateBase64.');

    arcadeSlotPubkey = d.slotPubkey;
    arcadeRunActive = true;
    arcadeGameOverInfo = null;
    arcadeRunFinished = false;
    arcadeEverBooted = true;
    activeCart = gameCart;
    activeRomPubkey = deployment?.roms?.[gameId]?.pubkey || null;
    mPageLabel.textContent = 'Screen';
    gameHelp.hidden = false;
    tetrisLastMetrics = emptyArcadeMetrics(gameId);
    setTetrisLatestTx(d.signature || null);
    updateTetrisLiveMetrics();
    if (firstBoot && (!viewer || typeof viewer.getSeatedCartridge !== 'function' || viewer.getSeatedCartridge() !== gameId)) {
      playCartridgeInsertFor(gameCart, null);
    }
    applyArcadeStatus({ player: d.player, poolAvailable: d.poolAvailable });
    const st = parseArcadeState(d.stateBase64);
    arcadeLocalGb = new GameBoy(romBytes);
    arcadeLocalGb.state.set(st.raw);
    arcadeLastFrameCount = Number(st.frameCount || 0);
    const initMetrics = decodeArcadeMetrics(arcadeLocalGb.state, gameId);
    arcadeInGameSeen = Boolean(initMetrics.inActiveGameplay);
    arcadeLocalGameOver = false;
    arcadeRunPeakScore = 0;
    arcadePendingFrames = [];
    arcadeInFlightCount = 0;
    arcadeSnapshots = new Map([[arcadeLastFrameCount, arcadeLocalGb.state.slice(0, 16800)]]);
    autoSkipCreditsPending = gameId === 'tetris' && arcadeLastFrameCount < 256;
    arcadeMenuIdleSettle = autoSkipCreditsPending ? 16 : 0;
    if (tetrisTopupDetails) tetrisTopupDetails.open = false;
    resetTetrisTxFeed();
    const bootSigs = Array.isArray(d.bootSignatures)
      ? d.bootSignatures.filter((sig) => typeof sig === 'string' && sig)
      : [];
    const sigs = bootSigs.length ? bootSigs : (d.signature ? [d.signature] : []);
    for (let i = 0; i < sigs.length; i++) {
      const isFinalBootTx = i === sigs.length - 1;
      pushTetrisTxRow({
        title: isFinalBootTx ? 'Game started' : 'Cartridge boot',
        tag: 'BOOT',
        tagCls: 'tag-game',
        meta: `Cabinet ${shortPk(d.slotPubkey)}`,
        txSig: sigs[i],
      });
    }
    renderSolanaState(st);
    if (autoSkipCreditsPending) {
      titleLoadingShown = true;
      setTetrisMsg('Loading Tetris title screen on Solana…');
    } else {
      titleLoadingShown = false;
      setTetrisMsg('');
    }
    updateTetrisUI();
    refreshArcadeStatus().catch(() => {});
    startArcadeGameLoop();
  } catch (err) {
    setTetrisMsg(err?.message || String(err), { highlight: true });
  } finally {
    arcadeBootBusy = false;
    updateTetrisUI();
  }
}

async function leaveCabinet() {
  if (leaveBusy || !arcadeSlotPubkey) return;
  leaveBusy = true;
  if (leaveCabinetBtn) leaveCabinetBtn.disabled = true;
  try {
    await haltGameLoop();
    heldGameMask = 0;
    tapGameMask = 0;
    arcadeRunActive = false;
    arcadeSlotPubkey = null;
    arcadeRunFinished = true;
    arcadeGameOverInfo = null;
    setTetrisMsg('');
    const r = await arcadeApi('release', {
      method: 'POST',
      body: { playerToken: arcadeTokenFromStorage(localStorage, crypto) },
    });
    if (r.ok && r.data?.ok === true) {
      storeArcadeStatus({ poolAvailable: r.data.poolAvailable, player: r.data.player });
      setTetrisMsg('Cabinet released.', { ok: true });
    } else if (r.data?.error) {
      setTetrisMsg(r.data.error, { highlight: true });
    }
    queuedTitleStart = false;
    titleLoadingShown = false;
    tetrisLastMetrics = emptyArcadeMetrics();
    updateTetrisLiveMetrics();
    if (isArcadeGameView(currentView) && currentView === activeArcadeGame) renderGameTitlePreview(activeArcadeGame);
    updateTetrisUI();
    refreshArcadeStatus().catch(() => {});
    loadLeaderboard({ silent: true }).catch(() => {});
  } catch (err) {
    setTetrisMsg(err?.message || String(err), { highlight: true });
    updateTetrisUI();
  } finally {
    leaveBusy = false;
    if (leaveCabinetBtn) leaveCabinetBtn.disabled = false;
  }
}

function startArcadeLocalTicker(epoch) {
  const frameInsns = activeGameCart()?.onchain?.maxInsns ?? 17000;
  const STEP_MS = 1000 / ARCADE_TARGET_FPS;
  let lastTickTs = performance.now();
  let acc = 0;

  function scheduleNext() {
    if (epoch !== gameLoopEpoch || !gameLoopActive || !arcadeRunActive || !arcadeLocalGb || arcadeLocalGameOver) {
      arcadeRafId = 0;
      arcadeRafIsTimeout = false;
      return;
    }
    arcadeRafIsTimeout = true;
    arcadeRafId = setTimeout(() => tick(performance.now()), 16);
  }

  function tick(now) {
    if (epoch !== gameLoopEpoch || !gameLoopActive || !arcadeRunActive || !arcadeLocalGb) {
      arcadeRafId = 0;
      arcadeRafIsTimeout = false;
      return;
    }
    let dt = now - lastTickTs;
    if (!Number.isFinite(dt) || dt < 0) dt = 0;
    lastTickTs = now;
    acc += Math.min(200, dt);

    let steps = 0;
    let lastSteppedSt = null;
    let lastSteppedMetrics = null;
    while (acc >= STEP_MS && steps < 12) {
      if (epoch !== gameLoopEpoch || !gameLoopActive || !arcadeRunActive || !arcadeLocalGb || arcadeLocalGameOver) {
        acc = 0;
        break;
      }
      if (arcadeInFlightCount + arcadePendingFrames.length >= ARCADE_MAX_UNCONFIRMED_FRAMES) {
        acc = 0;
        break;
      }
      const curFfe1 = arcadeLocalGb.state[16769];
      const titleMenuStatic = activeArcadeGame === 'bit_hopper'
        ? arcadeLocalGb.state[8320 + 2] === 0x00
        : (!arcadeInGameSeen && !autoSkipCreditsPending && arcadeLastFrameCount >= 256 && isArcadeStaticMenuFfe1(curFfe1));
      if (titleMenuStatic) {
        if ((heldGameMask | tapGameMask) !== 0) {
          arcadeMenuIdleSettle = 16;
        } else if (arcadeMenuIdleSettle > 0) {
          arcadeMenuIdleSettle--;
        } else {
          acc = 0;
          break;
        }
      }
      const sentTap = tapGameMask;
      tapGameMask = 0;
      let mask = (heldGameMask | sentTap) & 0xff;
      if (autoSkipCreditsPending && arcadeLastFrameCount === 255) {
        autoSkipCreditsPending = false;
        mask |= BTN_START;
      }
      if (!autoSkipCreditsPending && arcadeLastFrameCount >= 256 && queuedTitleStart) {
        queuedTitleStart = false;
        mask |= BTN_START;
      }
      arcadeLocalGb.stepFrame(mask, frameInsns, 1);
      const st = parseStateAccount(arcadeLocalGb.state);
      arcadeLastFrameCount = st.frameCount;
      if (arcadeLastFrameCount >= 256 && titleLoadingShown) {
        titleLoadingShown = false;
        setTetrisMsg('');
      }
      const m = decodeArcadeMetrics(arcadeLocalGb.state);
      if (m.inActiveGameplay) arcadeInGameSeen = true;
      if (arcadeInGameSeen && m.score !== null && m.score > arcadeRunPeakScore) {
        arcadeRunPeakScore = m.score;
      }
      lastSteppedSt = st;
      lastSteppedMetrics = m;
      arcadeSnapshots.set(st.frameCount, arcadeLocalGb.state.slice(0, 16800));
      if (arcadeSnapshots.size > 180) {
        const oldestKey = arcadeSnapshots.keys().next().value;
        if (oldestKey !== undefined) arcadeSnapshots.delete(oldestKey);
      }
      const estCu = estimateArcadeFrameCu({
        realInsns: arcadeLocalGb.lastRealInsns,
        lastInsns: st.lastInsns,
        haltFf: st.haltFf,
        ffe1: m.ffe1 ?? 0,
        maxInsns: frameInsns,
        cartId: activeArcadeGame,
      });
      arcadePendingFrames.push({
        frameCount: st.frameCount,
        joypadMask: mask,
        maxInsns: frameInsns,
        estCu,
      });
      if (arcadeInGameSeen && m.isGameOverScreen) {
        arcadeLocalGameOver = true;
        setTetrisMsg('Confirming final score on Solana…');
        wakeArcadeCommit();
        break;
      }
      wakeArcadeCommit();
      acc -= STEP_MS;
      steps++;
    }
    if (lastSteppedMetrics) {
      updateTetrisLiveMetrics({
        score: lastSteppedMetrics.score || 0,
        runBestScore: arcadeRunPeakScore,
        lines: lastSteppedMetrics.lines,
        level: lastSteppedMetrics.level,
      });
    }
    if (lastSteppedSt) {
      renderSolanaState(lastSteppedSt);
    }
    scheduleNext();
  }

  scheduleNext();
}

function arcadeRunTelemetry(data) {
  const raw = (data && (data.tetris || data.hopper || data.game || data.bit_hopper)) || {};
  const chipsRaw = Number(raw.chips);
  const hasChips = raw.chips != null && Number.isFinite(chipsRaw);
  const lines = activeArcadeGame === 'bit_hopper' && hasChips ? chipsRaw : Number(raw.lines || 0);
  const levelRaw = raw.level != null ? raw.level : raw.speed;
  return {
    score: Number(raw.score || 0),
    runBestScore: Number(raw.runBestScore || 0),
    lines,
    chips: hasChips ? chipsRaw : Number(raw.lines || 0),
    level: arcadeLevelNum(levelRaw),
    gameOver: Boolean(raw.gameOver),
    freeRunJustEnded: Boolean(raw.freeRunJustEnded),
  };
}

async function runArcadeCommitLoop(epoch) {
  const slotPubkey = arcadeSlotPubkey;
  if (!slotPubkey) throw new Error('No active Mainnet cabinet.');
  const gameCfg = activeGameCart()?.onchain || {};
  const txCuLimit = gameCfg.cuLimit ?? 1_400_000;
  let transientFailures = 0;
  let cuBudgetOverride = null;

  while (epoch === gameLoopEpoch && gameLoopActive && arcadeRunActive && arcadeSlotPubkey === slotPubkey) {
    if (arcadePendingFrames.length === 0) {
      if (arcadeLocalGameOver) break;
      await new Promise((resolve) => {
        let settled = false;
        const finish = () => {
          if (settled) return;
          settled = true;
          if (arcadeCommitWake === finish) arcadeCommitWake = null;
          clearTimeout(timer);
          resolve();
        };
        const timer = setTimeout(finish, 80);
        arcadeCommitWake = finish;
      });
      if (epoch !== gameLoopEpoch || !gameLoopActive || !arcadeRunActive || arcadeSlotPubkey !== slotPubkey) return;
      continue;
    }

    if (!arcadeLocalGameOver && arcadePendingFrames.length < 14) {
      const coalesceDeadline = performance.now() + 95;
      while (epoch === gameLoopEpoch && gameLoopActive && arcadeRunActive && arcadeSlotPubkey === slotPubkey
        && !arcadeLocalGameOver && arcadePendingFrames.length < 21 && performance.now() < coalesceDeadline) {
        await new Promise((resolve) => setTimeout(resolve, 6));
      }
      if (epoch !== gameLoopEpoch || !gameLoopActive || !arcadeRunActive || arcadeSlotPubkey !== slotPubkey) return;
    }

    let activeCuBudget = cuBudgetOverride || ARCADE_SUBTX_CU_BUDGET;
    const packed = packArcadeFrameBatches(arcadePendingFrames, { cuBudget: activeCuBudget });
    if (!packed.count) continue;
    const inFlight = arcadePendingFrames.splice(0, packed.count);
    arcadeInFlightCount = inFlight.length;
    const res = await arcadeStep({ slotPubkey, cuLimit: txCuLimit, batches: packed.batches, skipPreflight: true });
    arcadeInFlightCount = 0;
    if (epoch !== gameLoopEpoch) return;
    if (arcadeNeedsTopup(res.status, res.data)) {
      handleArcadeNeedTopup(res.data?.error || `Out of games. ${arcadeTopupSummary()}.`);
      return;
    }
    if (res.status === 409) {
      const msg = res.data?.error || 'Your cabinet lease expired. Start a new run.';
      stopGameLoop();
      arcadeRunActive = false;
      arcadeSlotPubkey = null;
      arcadeRunFinished = true;
      heldGameMask = 0;
      tapGameMask = 0;
      setTetrisMsg(msg, { highlight: true });
      refreshArcadeStatus().catch(() => {});
      loadLeaderboard({ silent: true }).catch(() => {});
      updateTetrisUI();
      return;
    }
    const errMsg = res.data?.error || '';
    const isCuOverflow = res.status === 422 || res.data?.code === 'CU_OVERFLOW';
    if (isCuOverflow) {
      arcadePendingFrames = [...inFlight, ...arcadePendingFrames];
      cuBudgetOverride = Math.max(360_000, Math.floor(activeCuBudget * 0.72));
      continue;
    }
    if (isTransientArcadeStepStatus(res.status)) {
      arcadePendingFrames = [...inFlight, ...arcadePendingFrames];
      if (transientFailures < MAX_TRANSIENT_STEP_RETRIES) {
        transientFailures++;
        await new Promise((resolve) => setTimeout(resolve, arcadeStepRetryDelayMs(transientFailures)));
        if (epoch !== gameLoopEpoch || !gameLoopActive || !arcadeRunActive || arcadeSlotPubkey !== slotPubkey) return;
        continue;
      }
      throw new Error(errMsg || `Mainnet step failed (HTTP ${res.status})`);
    }
    if (!res.ok || res.data?.ok !== true) {
      throw new Error(errMsg || `Mainnet step failed (HTTP ${res.status})`);
    }
    transientFailures = 0;
    cuBudgetOverride = null;
    const d = res.data;
    if (Number.isInteger(d.framesCommitted) && d.framesCommitted > 0 && d.framesCommitted < inFlight.length) {
      arcadePendingFrames = [...inFlight.slice(d.framesCommitted), ...arcadePendingFrames];
    }
    storeArcadeStatus({ player: d.player, poolAvailable: d.poolAvailable });
    const sigs = Array.isArray(d.signatures) && d.signatures.length ? d.signatures : (d.signature ? [d.signature] : []);
    setTetrisLatestTx(sigs[sigs.length - 1] || null);
    const tet = arcadeRunTelemetry(d);
    const onchainScore = Math.max(Number(tet.runBestScore || 0), Number(tet.score || 0));
    const liveScore = Math.max(onchainScore, arcadeRunPeakScore);
    const finalChips = Number(tet.chips ?? tet.lines ?? 0);
    const finalLevel = arcadeLevelNum(tet.level);
    for (let i = 0; i < sigs.length; i++) {
      const isFinalDeathSig = Boolean(tet.gameOver) && i === sigs.length - 1;
      if (isFinalDeathSig) {
        pushTetrisTxRow({
          title: 'Game over · Score ' + onchainScore.toLocaleString('en-US'),
          tag: 'FINAL',
          tagCls: 'tag-ok',
          meta: activeArcadeGame === 'bit_hopper'
            ? `${finalChips.toLocaleString('en-US')} ${finalChips === 1 ? 'chip' : 'chips'} · Speed ${finalLevel}`
            : Number(tet.lines || 0).toLocaleString('en-US') + ' lines · Level ' + finalLevel,
          txSig: sigs[i],
        });
      } else {
        tetrisMoveNum++;
        const inputs = arcadeInputLabel(packed.batchMasks[i] || 0, activeArcadeGame);
        pushTetrisTxRow({
          title: inputs ? ('Move #' + tetrisMoveNum + ' · ' + inputs) : ('Move #' + tetrisMoveNum),
          tag: 'LIVE',
          tagCls: 'tag-ok',
          meta: 'Score ' + liveScore.toLocaleString('en-US'),
          txSig: sigs[i],
        });
      }
    }
    const onchainSt = parseArcadeState(d.stateBase64);
    const snap = arcadeSnapshots.get(onchainSt.frameCount);
    const inSync = snap ? arcadeStateCoreMatches(snap, onchainSt.raw) : false;
    for (const k of arcadeSnapshots.keys()) {
      if (k <= onchainSt.frameCount) arcadeSnapshots.delete(k);
    }
    if (!inSync && arcadeLocalGb && !tet.gameOver) {
      arcadeLocalGb.state.set(onchainSt.raw);
      arcadePendingFrames = arcadePendingFrames.filter((f) => f.frameCount > onchainSt.frameCount);
      arcadeSnapshots.clear();
      arcadeSnapshots.set(onchainSt.frameCount, arcadeLocalGb.state.slice(0, 16800));
      for (let i = 0; i < arcadePendingFrames.length; i++) {
        const pf = arcadePendingFrames[i];
        arcadeLocalGb.stepFrame(pf.joypadMask, pf.maxInsns, i === arcadePendingFrames.length - 1 ? 1 : 0);
        const rst = parseStateAccount(arcadeLocalGb.state);
        pf.frameCount = rst.frameCount;
        arcadeSnapshots.set(rst.frameCount, arcadeLocalGb.state.slice(0, 16800));
      }
      const curSt = parseStateAccount(arcadeLocalGb.state);
      arcadeLastFrameCount = curSt.frameCount;
      renderSolanaState(curSt);
    }
    if (tet.gameOver) {
      renderSolanaState(onchainSt);
      handleArcadeGameOver(tet, sigs[sigs.length - 1] || d.signature);
      return;
    }
  }
}

function startArcadeGameLoop() {
  if (!arcadeRunActive || !arcadeSlotPubkey) return;
  if (gameLoopActive) return;
  gameLoopActive = true;
  if (viewer && typeof viewer.setActiveUse === 'function') viewer.setActiveUse(true);
  const epoch = ++gameLoopEpoch;
  startArcadeLocalTicker(epoch);
  gameLoopPromise = runArcadeCommitLoop(epoch)
    .catch(async (err) => {
      if (epoch !== gameLoopEpoch) return;
      await abortArcadeRun(err);
    })
    .finally(() => {
      if (epoch === gameLoopEpoch) {
        gameLoopActive = false;
        gameLoopPromise = null;
        cancelArcadeTickerTimer();
        if (viewer && typeof viewer.setActiveUse === 'function') viewer.setActiveUse(false);
      }
    });
}

function renderLeaderboardError(message) {
  leaderboardEntries = [];
  leaderboardLoadedOnce = false;
  lastLeaderboardRenderKey = '';
  if (leaderboardRows) leaderboardRows.textContent = '';
  if (leaderboardEmpty) {
    leaderboardEmpty.hidden = false;
    leaderboardEmpty.textContent = message;
  }
}

function resetLeaderboardForGame(game = activeArcadeGame) {
  if (lastLeaderboardGame === game) return;
  leaderboardEntries = [];
  if (leaderboardRows) leaderboardRows.textContent = '';
  if (leaderboardEmpty) {
    leaderboardEmpty.hidden = false;
    leaderboardEmpty.textContent = 'Loading leaderboard…';
  }
}

function renderLeaderboard(entries) {
  if (!leaderboardRows || !leaderboardEmpty) return;
  leaderboardRows.textContent = '';
  if (!entries.length) {
    leaderboardEmpty.hidden = false;
    leaderboardEmpty.textContent = 'No verified runs yet. Play your free game on Solana to claim #1.';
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

    const proofEl = document.createElement('a');
    proofEl.className = 'lb-proof';
    if (entry.txSig) {
      proofEl.href = `https://solscan.io/tx/${entry.txSig}`;
      proofEl.target = '_blank';
      proofEl.rel = 'noopener noreferrer';
      proofEl.textContent = 'Solscan ↗';
      proofEl.setAttribute('aria-label', `View ${entry.displayName || 'player'}'s transaction on Solscan`);
    } else {
      proofEl.textContent = '—';
    }

    row.append(rankEl, playerEl, scoreEl, proofEl);
    leaderboardRows.appendChild(row);
  }
}

async function loadLeaderboard({ silent = false, game = activeArcadeGame } = {}) {
  const requestGame = game === 'bit_hopper' ? 'bit_hopper' : 'tetris';
  const seq = ++leaderboardReqSeq;
  const hadSameGame = leaderboardLoadedOnce && lastLeaderboardGame === requestGame;
  if (!silent && refreshLeaderboardBtn) refreshLeaderboardBtn.disabled = true;
  if (!silent && leaderboardEmpty && (!leaderboardEntries.length || lastLeaderboardGame !== requestGame)) {
    leaderboardEmpty.hidden = false;
    leaderboardEmpty.textContent = 'Loading leaderboard…';
  }
  try {
    const r = await arcadeApi(`leaderboard?game=${encodeURIComponent(requestGame)}`);
    if (seq !== leaderboardReqSeq) return;
    if (!r.ok || r.data?.ok !== true) {
      if (!silent || !hadSameGame) {
        renderLeaderboardError(r.status === 404
          ? 'Leaderboard is unavailable in offline preview.'
          : (r.data?.error || `Could not load leaderboard (HTTP ${r.status}).`));
        lastLeaderboardGame = requestGame;
      }
      return;
    }
    if (typeof r.data.sponsorPubkey === 'string' && r.data.sponsorPubkey) arcadeConfig.sponsorPubkey = r.data.sponsorPubkey;
    leaderboardEntries = Array.isArray(r.data.entries) ? r.data.entries : [];
    const renderKey = JSON.stringify({
      game: requestGame,
      entries: leaderboardEntries,
      self: arcadePlayer?.senderWallet || null,
      selfName: arcadePlayer?.displayName || null,
    });
    if (leaderboardLoadedOnce && renderKey === lastLeaderboardRenderKey) return;
    leaderboardLoadedOnce = true;
    lastLeaderboardGame = requestGame;
    lastLeaderboardRenderKey = renderKey;
    renderLeaderboard(leaderboardEntries);
  } catch (err) {
    if (seq !== leaderboardReqSeq) return;
    if (!silent || !hadSameGame) {
      renderLeaderboardError(err?.message ? `Could not load leaderboard: ${err.message}` : 'Could not load leaderboard.');
      lastLeaderboardGame = requestGame;
    }
  } finally {
    if (seq === leaderboardReqSeq && refreshLeaderboardBtn) refreshLeaderboardBtn.disabled = false;
  }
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

function startArcadeViewPolling() {
  if (arcadeViewTimer) return;
  arcadeViewTimer = setInterval(() => {
    if (!isArcadeGameView(currentView) || viewSwitching) return;
    refreshTetrisViewData({ silent: true });
  }, 15000);
}

function stopArcadeViewPolling() {
  if (arcadeViewTimer) {
    clearInterval(arcadeViewTimer);
    arcadeViewTimer = null;
  }
}

function refreshTetrisViewData({ silent = false } = {}) {
  const game = activeArcadeGame;
  if (arcadeRefreshInFlight && arcadeRefreshInFlightGame === game) return arcadeRefreshInFlight;
  const pending = (async () => {
    const [statusRes] = await Promise.all([
      refreshArcadeStatus().then(() => ({ ok: true })).catch((err) => ({ ok: false, err })),
      loadLeaderboard({ silent, game }).catch(() => {}),
    ]);
    if (!statusRes.ok && !silent && isArcadeGameView(currentView)) {
      setTetrisMsg(statusRes.err?.message || 'Could not reach the Mainnet arcade. Retrying automatically…', { highlight: true });
    }
    return statusRes;
  })();
  arcadeRefreshInFlight = pending;
  arcadeRefreshInFlightGame = game;
  pending.finally(() => {
    if (arcadeRefreshInFlight === pending) {
      arcadeRefreshInFlight = null;
      arcadeRefreshInFlightGame = null;
    }
  }).catch(() => {});
  return pending;
}

function applyViewChrome(view) {
  const isArcade = isArcadeGameView(view);
  viewSignaturesBtn.classList.toggle('active', !isArcade);
  viewSignaturesBtn.setAttribute('aria-selected', String(!isArcade));
  viewTetrisBtn.classList.toggle('active', view === 'tetris');
  viewTetrisBtn.setAttribute('aria-selected', String(view === 'tetris'));
  if (viewHopperBtn) {
    viewHopperBtn.classList.toggle('active', view === 'bit_hopper');
    viewHopperBtn.setAttribute('aria-selected', String(view === 'bit_hopper'));
  }
  sigLeftCol.hidden = isArcade;
  sigRightCol.hidden = isArcade;
  tetrisLeftCol.hidden = !isArcade;
  tetrisRightCol.hidden = !isArcade;
  if (isArcade) applyArcadeGameChrome(view);
  requestAnimationFrame(syncColumnMaxHeight);
}

function syncViewHash(view) {
  try {
    const url = new URL(location.href);
    url.searchParams.delete('view');
    url.hash = view === 'tetris' ? 'tetris' : (view === 'bit_hopper' ? 'hopper' : '');
    history.replaceState(null, '', url);
  } catch { /* ignore */ }
}

async function enterArcadeView(gameId = 'tetris', { animateInsertRect = null, fromCartClick = false } = {}) {
  const targetGame = gameId === 'bit_hopper' ? 'bit_hopper' : 'tetris';
  const prevGame = activeArcadeGame;
  const switchingGame = prevGame !== targetGame;
  if (switchingGame) {
    if (arcadeSlotPubkey) {
      await leaveCabinet();
    } else if (arcadeRunActive) {
      await haltGameLoop();
      arcadeRunActive = false;
      arcadeRunFinished = true;
      arcadeGameOverInfo = null;
    }
  }
  await haltGameLoop();
  heldGameMask = 0;
  tapGameMask = 0;
  gameRowEl = null;
  localGb = null;
  activeArcadeGame = targetGame;
  const gameCart = activeGameCart(targetGame);
  activeCart = gameCart;
  activeRomPubkey = deployment?.roms?.[targetGame]?.pubkey || null;
  downloadRomBtn.hidden = true;
  mPageLabel.textContent = 'Screen';
  gameHelp.hidden = false;
  applyArcadeGameChrome(targetGame);
  if (fromCartClick && animateInsertRect && viewer && typeof viewer.playCartridgeInsert === 'function') {
    viewer.playCartridgeInsert(targetGame, { fromRect: animateInsertRect });
  } else {
    seatViewerCartridge(targetGame);
  }
  if (switchingGame) {
    arcadeRunFinished = false;
    arcadeGameOverInfo = null;
    queuedTitleStart = false;
    titleLoadingShown = false;
    tetrisLastTxSig = null;
    setTetrisLatestTx(null);
    tetrisLastMetrics = emptyArcadeMetrics(targetGame);
    updateTetrisLiveMetrics();
    resetTetrisTxFeed();
    resetLeaderboardForGame(targetGame);
    setTetrisMsg('');
  }
  if (arcadeRunActive && arcadeSlotPubkey) {
    updateTetrisLiveMetrics();
    updateTetrisUI();
    startArcadeGameLoop();
  } else {
    arcadeGameOverInfo = null;
    updateTetrisUI();
    renderGameTitlePreview(targetGame);
  }
  startArcadeViewPolling();
  refreshTetrisViewData({ silent: false })
    .then(() => {
      if (currentView === targetGame && !arcadeRunActive && !arcadeGameOverInfo) renderGameTitlePreview(targetGame);
    })
    .catch(() => {});
}

async function enterSignaturesView() {
  stopArcadeViewPolling();
  stopArcadeTopupPolling();
  await haltGameLoop();
  heldGameMask = 0;
  tapGameMask = 0;
  gameRowEl = null;
  if (viewer && typeof viewer.setActiveUse === 'function') viewer.setActiveUse(false);
  seatViewerCartridge(sigCart ? sigCart.id : null);
  if (sigCart) {
    await selectSignatureCart(sigCart);
    return;
  }
  activeCart = null;
  activeRomPubkey = null;
  lastState = null;
  localGb = null;
  downloadRomBtn.hidden = true;
  gameHelp.hidden = true;
  sigBlock.hidden = true;
  hideScrubStrip();
  mStatus.textContent = 'Standby';
  mStatus.className = 'metric-v';
  mPageLabel.textContent = 'Screen';
  mPage.textContent = '–';
  mSecurity.textContent = 'Simulated';
  mSecurity.className = 'metric-v';
  drawHomeScreen();
}

async function switchView(next, { initial = false, animateInsertRect = null, fromCartClick = false } = {}) {
  const view = isArcadeGameView(next) ? next : 'signatures';
  if (!initial && view === currentView) return;
  currentView = view;
  if (!initial) syncViewHash(view);
  applyViewChrome(view);
  if (isArcadeGameView(view)) {
    await enterArcadeView(view, { animateInsertRect, fromCartClick });
  } else {
    await enterSignaturesView();
  }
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

async function selectSignatureCart(cart, sourceBtn = null) {
  if (busy || currentView !== 'signatures' || !cart) return;
  busy = true;
  const prevCartId = activeCart?.id ?? null;
  try {
    heldGameMask = 0;
    tapGameMask = 0;
    gameRowEl = null;
    signingAbort = true;
    sigCart = cart;
    activeCart = cart;
    activeRomPubkey = deployment.roms[cart.id]?.pubkey;
    downloadRomBtn.hidden = !activeRomPubkey;
    localGb = null;
    applySignatureCartUI();
    syncCartSelection();
    // Only animate an actual cartridge change triggered from a cart card; view toggles
    // and re-selecting the active cart must not replay the insertion.
    if (sourceBtn && cart.id !== prevCartId) playCartridgeInsertFor(cart, sourceBtn);
    await bootLocalCartridge();
  } catch (err) {
    mStatus.textContent = 'Unavailable';
    mStatus.className = 'metric-v danger';
    pushTxRow({
      title: `Could not open ${cart.title}`,
      tag: 'ERROR',
      tagCls: 'tag-danger',
      meta: err.message || String(err),
    });
  } finally {
    busy = false;
  }
}

async function handleArcadeCartClick(btn, gameId = 'tetris') {
  if (viewSwitching || busy || arcadeBootBusy || leaveBusy || currentView !== 'signatures') return;
  const art = btn && (btn.querySelector('.cart-art') || btn);
  const rect = art && typeof art.getBoundingClientRect === 'function' ? art.getBoundingClientRect() : null;
  const fromRect = rect && rect.width > 0 && rect.height > 0
    ? { left: rect.left, top: rect.top, width: rect.width, height: rect.height }
    : null;
  viewSwitching = true;
  try {
    await switchView(gameId, { animateInsertRect: fromRect, fromCartClick: true });
    await refreshTetrisViewData().catch(() => {});
    const preferredName = arcadeCleanName(tetrisNameInput?.value || savedArcadeName() || arcadePlayer?.displayName || '');
    if (arcadeNameValid(preferredName) && arcadePlayer?.canPlay) {
      if (tetrisNameInput && !tetrisNameInput.value) tetrisNameInput.value = preferredName;
      attemptStartTetrisRun();
      return;
    }
    if (tetrisNameInput) {
      if (arcadeNameValid(preferredName) && !tetrisNameInput.value) tetrisNameInput.value = preferredName;
      tetrisNameInput.focus();
    }
    if (!arcadeNameValid(preferredName)) {
      flagNameRequired('Enter your name and press Enter to start your first free game.');
    } else if (!arcadePlayer) {
      setTetrisMsg('Enter your name and press Enter to start your game.');
    } else if (!arcadePlayer.canPlay) {
      setTetrisMsg(`You're out of games. ${arcadeTopupSummary()}.`, { highlight: true });
      updateTetrisUI();
    }
  } finally {
    viewSwitching = false;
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
  if (currentView !== 'signatures' || activeCart?.mode !== 'signer') return;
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
    await stepLocalButton(bit);
  } catch (err) {
    pushTxRow({
      title: 'Error',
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
// UI Wiring: Signature Cartridges, Proofs, View Switch, Top-Up, Leaderboard
// ---------------------------------------------------------------------------
const cartGrid = document.getElementById('cartGrid');
const tetrisCartSlot = document.getElementById('tetrisCartSlot');
const proofsModal = document.getElementById('proofsModal');
const closeProofsBtn = document.getElementById('closeProofsBtn');
const closeProofsDot = document.getElementById('closeProofsDot');
const proofsModalTitle = document.getElementById('proofsModalTitle');
const proofsCountBadge = document.getElementById('proofsCountBadge');
const proofsFilters = document.getElementById('proofsFilters');
const proofsList = document.getElementById('proofsList');

function makeCartButton(cart, { onSelect = null } = {}) {
  const btn = document.createElement('button');
  btn.type = 'button';
  btn.className = 'cart-btn';
  btn.dataset.id = cart.id;
  btn.dataset.mode = cart.mode || '';
  btn.setAttribute('aria-label', cart.fullTitle);
  const tagHtml = cart.tag ? `<span class="tag ${cart.tagCls}">${cart.tag}</span>` : '';
  const artVer = cart.id === 'bit_hopper' ? 1 : 5;
  btn.innerHTML =
    `<span class="cart-art-wrap"><img class="cart-art" src="assets/carts/${cart.id}.webp?v=${artVer}" alt="" width="440" height="520" decoding="async" /></span>` +
    `<span class="cart-meta"><span class="cart-title">${cart.title}${tagHtml}</span></span>`;
  btn.addEventListener('click', () => (onSelect ? onSelect(btn) : selectSignatureCart(cart, btn)));
  return btn;
}

for (const c of SIGN_CARTS) cartGrid.appendChild(makeCartButton(c));
if (tetrisCartSlot) {
  for (const cart of GAME_CARTS) {
    tetrisCartSlot.appendChild(makeCartButton(cart, { onSelect: (btn) => handleArcadeCartClick(btn, cart.id) }));
  }
}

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
  document.body.classList.remove('modal-open');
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

// ---------------------------------------------------------------------------
// View switch, leaderboard name inputs, Tetris start/leave controls
// ---------------------------------------------------------------------------
tetrisNameInput.addEventListener('input', () => {
  tetrisNameInput.classList.remove('attention');
  syncArcadeNameInputs(tetrisNameInput);
});
arcadeNameInput.addEventListener('input', () => syncArcadeNameInputs(arcadeNameInput));
tetrisNameInput.addEventListener('keydown', (e) => {
  if (e.key === 'Enter' && !e.repeat) {
    e.preventDefault();
    attemptStartTetrisRun();
  }
});

function requestViewSwitch(view) {
  if (viewSwitching || busy || arcadeBootBusy || leaveBusy) return;
  if (view === currentView) return;
  viewSwitching = true;
  switchView(view)
    .catch(() => {})
    .finally(() => { viewSwitching = false; });
}

viewSignaturesBtn.addEventListener('click', () => requestViewSwitch('signatures'));
viewTetrisBtn.addEventListener('click', () => requestViewSwitch('tetris'));
if (viewHopperBtn) viewHopperBtn.addEventListener('click', () => requestViewSwitch('bit_hopper'));

window.addEventListener('hashchange', () => {
  const next = arcadeViewFromLocation(location.hash, location.search);
  if (next === currentView || viewSwitching || busy || arcadeBootBusy || leaveBusy) return;
  viewSwitching = true;
  switchView(next, { initial: true })
    .catch(() => {})
    .finally(() => { viewSwitching = false; });
});

// Closing the tab mid-run releases the leased cabinet immediately.
window.addEventListener('pagehide', () => {
  if (arcadeSlotPubkey == null) return;
  const playerToken = arcadeTokenFromStorage(localStorage, crypto);
  try {
    navigator.sendBeacon('/api/release', new Blob([JSON.stringify({ playerToken })], { type: 'application/json' }));
  } catch { /* ignore */ }
});

startTetrisRunBtn.addEventListener('click', () => { attemptStartTetrisRun(); });
leaveCabinetBtn.addEventListener('click', () => { leaveCabinet(); });
refreshLeaderboardBtn.addEventListener('click', () => { loadLeaderboard(); });
tetrisTopupDetails.addEventListener('toggle', () => {
  syncArcadePolling();
  syncColumnMaxHeight();
});

// ---------------------------------------------------------------------------
// Keyboard controls
// ---------------------------------------------------------------------------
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
  if (!proofsModal.hidden) {
    if (e.code === 'Escape') {
      e.preventDefault();
      closeProofsModal();
    }
    return;
  }
  if (isTypingTarget(e.target)) return;
  if (isArcadeGameView(currentView)) {
    if (!arcadeRunActive) {
      if (e.code === 'Enter' && !e.repeat && tetrisStartBox && !tetrisStartBox.hidden && !arcadeBootBusy) {
        e.preventDefault();
        notifyViewerInput();
        attemptStartTetrisRun();
      }
      return;
    }
    const name = KEY_MAP[e.code];
    if (!name || (e.repeat && name !== 'start' && name !== 'select')) return;
    e.preventDefault();
    notifyViewerInput();
    if (viewer) viewer.pressVisual(name, true);
    handleGameHold(name, true);
    return;
  }
  if (activeCart?.mode !== 'signer') return;
  const name = KEY_MAP[e.code];
  if (!name || e.repeat) return;
  e.preventDefault();
  notifyViewerInput();
  if (viewer) viewer.pressVisual(name, true);
  handleButtonPress(name);
});

window.addEventListener('keyup', (e) => {
  if (!proofsModal.hidden) return;
  if (isTypingTarget(e.target)) return;
  const name = KEY_MAP[e.code];
  if (!name) return;
  if (viewer) viewer.pressVisual(name, false);
  if (isArcadeGameView(currentView)) handleGameHold(name, false);
});

window.addEventListener('blur', () => {
  heldGameMask = 0;
  tapGameMask = 0;
});

// ---------------------------------------------------------------------------
// Tetris top-up: wallet link/recovery and game-credit deposits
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
  const displayName = arcadeCleanName(arcadeNameInput.value || tetrisNameInput.value);
  if (!isValidSolanaAddress(senderWallet)) {
    setTetrisMsg('Enter a valid Solana wallet address.', { highlight: true });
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
        setTetrisMsg(`${err} Sign a recovery message with ${detected.name} to verify ownership.`, { highlight: true });
      } else {
        resetArcadeRecover();
        setTetrisMsg(`${err} Open this site in the wallet's original browser, or use a different wallet.`, { highlight: true });
      }
      return;
    }
    if (!r.ok || r.data?.ok !== true) throw new Error(r.data?.error || `Wallet link failed (HTTP ${r.status})`);
    resetArcadeRecover();
    applyArcadeStatus({ player: r.data.player });
    const savedName = arcadeCleanName(r.data.player?.displayName);
    if (savedName) {
      rememberArcadeName(savedName);
      if (tetrisNameInput && document.activeElement !== tetrisNameInput) tetrisNameInput.value = savedName;
      if (arcadeNameInput && document.activeElement !== arcadeNameInput) arcadeNameInput.value = savedName;
    }
    setTetrisMsg(r.data.player?.displayName ? `Wallet linked as ${r.data.player.displayName}.` : 'Sending wallet linked.', { ok: true });
  } catch (err) {
    setTetrisMsg(err?.message || String(err), { highlight: true });
  } finally {
    arcadeWalletBusy = false;
    saveWalletBtn.disabled = false;
  }
});

useWalletBtn.addEventListener('click', async () => {
  if (arcadeWalletBusy) return;
  const detected = detectBrowserWallet();
  if (!detected) {
    setTetrisMsg('No Solana wallet extension found. Paste your wallet address in Step 1 instead.', { highlight: true });
    return;
  }
  arcadeWalletBusy = true;
  useWalletBtn.disabled = true;
  try {
    const resp = await detected.provider.connect();
    const walletPk = (resp?.publicKey ?? detected.provider.publicKey).toBase58();
    arcadeWalletInput.value = walletPk;
    const displayName = arcadeCleanName(arcadeNameInput.value || tetrisNameInput.value);
    const body = { senderWallet: walletPk };
    if (displayName) body.displayName = displayName;
    const r = await arcadeApi('register-wallet', { method: 'POST', body });
    if (r.status === 409) {
      const err = r.data?.error || 'This wallet is already linked to another browser.';
      arcadeRecover = { senderWallet: walletPk, displayName };
      recoverWalletBtn.hidden = false;
      setTetrisMsg(`${err} Click "Verify & Recover via Wallet Signature" to link it to this browser.`, { highlight: true });
      return;
    }
    if (!r.ok || r.data?.ok !== true) throw new Error(r.data?.error || `Wallet link failed (HTTP ${r.status})`);
    resetArcadeRecover();
    applyArcadeStatus({ player: r.data.player });
    const savedName = arcadeCleanName(r.data.player?.displayName);
    if (savedName) {
      rememberArcadeName(savedName);
      if (tetrisNameInput && document.activeElement !== tetrisNameInput) tetrisNameInput.value = savedName;
      if (arcadeNameInput && document.activeElement !== arcadeNameInput) arcadeNameInput.value = savedName;
    }
    setTetrisMsg(`Sending wallet saved: ${shortPk(walletPk)}.`, { ok: true });
  } catch (err) {
    setTetrisMsg(err?.message || String(err), { highlight: true });
  } finally {
    arcadeWalletBusy = false;
    useWalletBtn.disabled = false;
  }
});

recoverWalletBtn.addEventListener('click', async () => {
  if (arcadeWalletBusy || !arcadeRecover) return;
  const detected = detectBrowserWallet();
  if (!detected) {
    setTetrisMsg('No Solana wallet extension found to verify ownership.', { highlight: true });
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
    if (displayName) rememberArcadeName(displayName);
    setTetrisMsg('Wallet verified and linked to this browser.', { ok: true });
  } catch (err) {
    setTetrisMsg(err?.message || String(err), { highlight: true });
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
    setTetrisMsg('Sponsor address copied.');
  } catch {
    setTetrisMsg('Copy failed — select the address above and copy it manually.', { highlight: true });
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
    setTetrisMsg(`No Solana wallet extension found. Send 0.01 SOL manually to ${ARCADE_COMPETE_NAME} and click Check Deposit.`, { highlight: true });
    return;
  }
  arcadeSolBusy = true;
  sendSolBtn.disabled = true;
  try {
    const resp = await detected.provider.connect();
    const walletPk = (resp?.publicKey ?? detected.provider.publicKey).toBase58();
    arcadeWalletInput.value = walletPk;
    const displayName = arcadeCleanName(arcadeNameInput.value || tetrisNameInput.value);
    if (arcadePlayer?.senderWallet !== walletPk) {
      const body = { senderWallet: walletPk };
      if (displayName) body.displayName = displayName;
      const reg = await arcadeApi('register-wallet', { method: 'POST', body });
      if (reg.status === 409) {
        const err = reg.data?.error || 'This wallet is already linked to another browser.';
        arcadeRecover = { senderWallet: walletPk, displayName };
        recoverWalletBtn.hidden = false;
        setTetrisMsg(`${err} Click "Verify & Recover via Wallet Signature" to link it to this browser.`, { highlight: true });
        return;
      }
      if (!reg.ok || reg.data?.ok !== true) throw new Error(reg.data?.error || `Wallet link failed (HTTP ${reg.status})`);
      applyArcadeStatus({ player: reg.data.player });
    }
    if (!rpc) throw new Error('Solana RPC is not configured.');
    const sponsor = arcadeConfig.sponsorPubkey || ARCADE_SPONSOR_PUBKEY;
    const lamports = arcadeTopupLamports(arcadeConfig.lamportsPerCredit);
    const amountSol = solAmount(lamports, 4);
    setTetrisMsg(`Approve ${amountSol} SOL top-up to ${ARCADE_COMPETE_NAME} in ${detected.name}…`);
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
    setTetrisMsg(`Confirming ${shortPk(sig)}…`);
    await rpc.confirmSignatures([sig]);
    setTetrisMsg('Top-up sent. Checking for credit…');
    await checkArcadeTopup({ manual: true });
  } catch (err) {
    setTetrisMsg(err?.message || String(err), { highlight: true });
  } finally {
    arcadeSolBusy = false;
    sendSolBtn.disabled = false;
  }
});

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
    const mod = await import('./viewer3d.js?v=23');
    const instance = await mod.createModRetroViewer(viewer3dMount, canvas, {
      onButtonDown: (name) => {
        notifyViewerInput();
        if (isArcadeGameView(currentView)) {
          if (!arcadeRunActive && name === 'start') {
            attemptStartTetrisRun();
            return;
          }
          handleGameHold(name, true);
        } else if (activeCart?.mode === 'signer') {
          handleButtonPress(name);
        }
      },
      onButtonUp: (name) => {
        if (isArcadeGameView(currentView)) handleGameHold(name, false);
      },
    });
    viewer = instance;
    viewerLoading = false;
    if (signingActive) viewer.setSigning(true);
    if (isArcadeGameView(currentView)) seatViewerCartridge(activeArcadeGame);
    else seatViewerCartridge(sigCart ? sigCart.id : null);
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
  if (typeof ResizeObserver === 'function') {
    const ro = new ResizeObserver(() => scheduleColumnMaxHeightSync());
    if (handheldCol) ro.observe(handheldCol);
    if (stage3d) ro.observe(stage3d);
    if (gameHelp) ro.observe(gameHelp);
  }
  window.addEventListener('resize', () => {
    const blocked = isPhoneBlocked();
    document.body.classList.toggle('is-phone', blocked);
    if (!blocked) {
      if (!viewer && !viewerLoading) initViewer3D();
      scheduleColumnMaxHeightSync();
    }
  });

  if (isPhoneBlocked()) {
    document.body.classList.add('is-phone');
    return;
  }

  drawHomeScreen();
  ensureTetrisTitlePreview();
  if (document.fonts?.ready) {
    document.fonts.ready.then(() => {
      if (!activeCart && currentView === 'signatures') drawHomeScreen();
    });
  }
  initViewer3D();

  const startView = arcadeViewFromLocation(location.hash, location.search);
  currentView = startView;
  if (isArcadeGameView(startView)) activeArcadeGame = startView;
  applyViewChrome(startView);
  if (isArcadeGameView(startView)) enterArcadeView(startView);
  syncColumnMaxHeight();

  try {
    const res = await fetch('deployment.json', { cache: 'no-cache' });
    if (!res.ok) throw new Error(`Missing deployment.json (HTTP ${res.status})`);
    deployment = await res.json();
    rpc = new SolanaRpc(deployment.rpcUrl);
    explorerProgramLink.href = explorerAddress(deployment.programId);
    if (!activeCart && currentView === 'signatures') mStatus.textContent = 'Standby';
    if (isArcadeGameView(currentView)) activeRomPubkey = deployment.roms?.[activeArcadeGame]?.pubkey || activeRomPubkey;
  } catch (err) {
    mStatus.textContent = 'Offline';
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
