import {
  SolanaRpc,
  STATE_SIZE,
  BTN_RIGHT, BTN_LEFT, BTN_UP, BTN_DOWN, BTN_A, BTN_B, BTN_SELECT, BTN_START,
  initIx, stepFrameIx, createAccountIx, closeAcctIx, transferSolIx,
  parseStateAccount, renderFbToRgba,
  generateKeypair, importKeypairFromJwk, signLegacyTx, detectBrowserWallet,
  setComputeUnitLimitIx,
} from './solana_gb.js?v=2';

const REPO = 'https://github.com/socialitehermit/gameboy/blob/main/';
const STORAGE_KP_KEY = 'leangb_solana_session_jwk_v1';
const STORAGE_STATE_KEY = 'leangb_solana_state_jwk_v1';

const CARTRIDGES = [
  { id: 'v2_pq', title: 'V2 PQ (SIMD-0759)', desc: '1.5 SOL transfer · 1 page · ready to sign', tag: null, tagCls: '', mode: 'signer' },
  { id: 'legacy_multi_danger', title: 'Legacy, 3 instructions', desc: 'ComputeBudget + SPL Approve + Transfer', tag: 'DANGER', tagCls: 'tag-danger', mode: 'signer' },
  { id: 'v0_alt', title: 'V0 + Lookup Table', desc: '2 instructions · unresolved ALT#04', tag: null, tagCls: '', mode: 'signer' },
  { id: 'v1', title: 'V1 (0x81) Transfer', desc: '0.25 SOL · test B reject or A sign', tag: null, tagCls: '', mode: 'signer' },
  { id: 'invaders', title: 'Space Invaders', desc: 'Bonus game on the same on-chain emulator', tag: 'GAME', tagCls: 'tag-game', mode: 'game' },
];

const ATTACKS = [
  { id: 'attack_notsigner', label: 'Not a signer', desc: 'Wallet absent from signers · A locked', tag: 'DENY' },
  { id: 'attack_trailing', label: 'Trailing byte', desc: '1 extra byte appended · rejected', tag: 'DENY' },
  { id: 'attack_badmask', label: 'Illegal mask', desc: 'Invalid V2 configMask=0x01 · rejected', tag: 'DENY' },
];
const ATTACK_IDS = new Set(ATTACKS.map((a) => a.id));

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
];

const BTN_MAP = {
  right: BTN_RIGHT, left: BTN_LEFT, up: BTN_UP, down: BTN_DOWN,
  a: BTN_A, b: BTN_B, select: BTN_SELECT, start: BTN_START,
};

// DOM elements
const canvas = document.getElementById('lcd');
const ctx = canvas.getContext('2d');
const imgData = ctx.createImageData(480, 432);
const mStatus = document.getElementById('mStatus');
const mPageLabel = document.getElementById('mPageLabel');
const mPage = document.getElementById('mPage');
const mCu = document.getElementById('mCu');
const receiptText = document.getElementById('receiptText');
const receiptLink = document.getElementById('receiptLink');
const sigBlock = document.getElementById('sigBlock');
const sigHexEl = document.getElementById('sigHex');
const sigHeadLabel = document.getElementById('sigHeadLabel');
const verifyBadge = document.getElementById('verifyBadge');
const signProgress = document.getElementById('signProgress');
const signProgressFill = document.getElementById('signProgressFill');
const handheldCol = document.getElementById('handheldCol');
const stage3d = document.getElementById('stage3d');
const lcdFallback = document.getElementById('lcdFallback');
const viewer3dMount = document.getElementById('viewer3dMount');
const resetViewBtn = document.getElementById('resetViewBtn');
const buttonBar = document.getElementById('buttonBar');
const barABtn = document.getElementById('barABtn');
const barBBtn = document.getElementById('barBBtn');
const barALabel = document.getElementById('barALabel');
const barBLabel = document.getElementById('barBLabel');

const chainDot = document.getElementById('chainDot');
const chainLabel = document.getElementById('chainLabel');
const execModePill = document.getElementById('execModePill');
const startSessionBtn = document.getElementById('startSessionBtn');
const closeSessionBtn = document.getElementById('closeSessionBtn');
const sessionDrawer = document.getElementById('sessionDrawer');
const sessionCluster = document.getElementById('sessionCluster');
const explorerProgramLink = document.getElementById('explorerProgramLink');
const sessionPubkeyEl = document.getElementById('sessionPubkey');
const sessionBalanceEl = document.getElementById('sessionBalance');
const fundWalletBtn = document.getElementById('fundWalletBtn');
let airdropBtn = document.getElementById('airdropBtn');
let faucetLink = document.getElementById('faucetLink');
const refreshBalBtn = document.getElementById('refreshBalBtn');
const sessionMsg = document.getElementById('sessionMsg');

// Runtime state
let deployment = null;
let rpc = null;
let activeCart = CARTRIDGES[0];
let activeRomPubkey = null;
let romCache = new Map(); // pubkey -> Uint8Array
let simInputHistory = []; // button press history for stateless simulateTransaction
let lastState = null;
let busy = false;
let signingAbort = false;

// Live On-Chain Session state (personal StateAcct + ephemeral session keypair)
let sessionKp = null;
let stateKp = null;
let liveSessionActive = false;
let connectedWalletPubkey = null;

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

function setChainDot(state) {
  chainDot.className = `chain-dot ${state}`;
}

function setSigningVisual(on) {
  signingActive = on;
  if (viewer) viewer.setSigning(on);
}

function setReceipt(text, txSig = null, addr = null) {
  receiptText.textContent = text;
  if (txSig) {
    receiptLink.href = explorerTx(txSig);
    receiptLink.textContent = `Tx ${shortPk(txSig)} ↗`;
    receiptLink.hidden = false;
  } else if (addr) {
    receiptLink.href = explorerAddress(addr);
    receiptLink.textContent = `RomAcct ${shortPk(addr)} ↗`;
    receiptLink.hidden = false;
  } else {
    receiptLink.hidden = true;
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

async function fetchOnChainRom(romPubkey) {
  if (romCache.has(romPubkey)) return romCache.get(romPubkey);
  const bytes = await rpc.getAccountBytes(romPubkey);
  if (!bytes || bytes.length < 32768) throw new Error(`On-chain RomAcct ${romPubkey} not found`);
  romCache.set(romPubkey, bytes);
  return bytes;
}

function applyCartridgeModeUI(cart) {
  const isGame = cart.mode === 'game';
  buttonBar.classList.toggle('game-mode', isGame);
  barALabel.textContent = isGame ? 'A' : 'Sign';
  barBLabel.textContent = isGame ? 'B' : 'Reject';
  barABtn.setAttribute('aria-label', isGame ? 'A' : 'A, sign');
  barBBtn.setAttribute('aria-label', isGame ? 'B' : 'B, reject');
  mPageLabel.textContent = isGame ? 'Frame' : 'Page';
}

function syncCartSelection() {
  document.querySelectorAll('.cart-btn[data-id]').forEach((el) => {
    el.classList.toggle('active', el.dataset.id === activeCart.id);
  });
  const attackTile = document.querySelector('.cart-attacks');
  if (attackTile) attackTile.classList.toggle('active', ATTACK_IDS.has(activeCart.id));
  document.querySelectorAll('.cart-chip').forEach((el) => {
    el.classList.toggle('active', el.dataset.id === activeCart.id);
  });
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

  if (activeCart.mode === 'game') {
    mStatus.textContent = liveSessionActive ? 'LIVE' : 'SIMULATED';
    mStatus.className = 'metric-v ok';
    mPage.textContent = String(state.frameCount);
    sigBlock.hidden = true;
    return;
  }

  const numIx = w[4];
  const curPage = w[0x49];

  mPage.textContent = numIx > 0 ? `${curPage + 1} / ${numIx}` : '-';

  if (st === 0x01) {
    mStatus.textContent = hasDanger ? 'READY (!DANGER!)' : 'READY';
    mStatus.className = hasDanger ? 'metric-v danger' : 'metric-v';
    sigBlock.hidden = true;
  } else if (st === 0x51) {
    mStatus.textContent = 'SIGNING';
    mStatus.className = 'metric-v warn';
    sigBlock.hidden = false;
    sigHeadLabel.textContent = 'Ed25519 signature';
    if (!liveSessionActive) {
      sigHexEl.textContent =
        '8-bit Ed25519 signing started inside the Solana VM.\n' +
        'Full RFC 8032 signing runs ~40M Game Boy instructions (~1,120 chained Solana txs).\n' +
        'Click "Start On-Chain Session" above to execute all ~1,120 live txs.';
      verifyBadge.textContent = 'Needs On-Chain Session for 1,120 txs';
      verifyBadge.className = 'verify-badge';
    }
  } else if (st === 0xa1) {
    mStatus.textContent = 'SIGNED';
    mStatus.className = 'metric-v ok';
    sigBlock.hidden = false;
    sigHeadLabel.textContent = 'Ed25519 signature';
    verifyAndShowSignature(state.sig);
  } else if (st === 0xb0) {
    mStatus.textContent = 'REJECTED';
    mStatus.className = 'metric-v warn';
    sigBlock.hidden = false;
    sigHeadLabel.textContent = 'Result';
    sigHexEl.textContent = 'You rejected this transaction.';
    verifyBadge.textContent = 'Rejected';
    verifyBadge.className = 'verify-badge';
  } else {
    mStatus.textContent = 'BLOCKED';
    mStatus.className = 'metric-v danger';
    sigBlock.hidden = false;
    sigHeadLabel.textContent = 'Result';
    sigHexEl.textContent = 'The cartridge refused this transaction. Signing stays locked.';
    verifyBadge.textContent = 'Blocked on-chain';
    verifyBadge.className = 'verify-badge invalid';
  }
}

async function verifyAndShowSignature(sigBytes) {
  const hex = toHex(sigBytes);
  sigHexEl.textContent = hex;
  try {
    const romBytes = await fetchOnChainRom(activeRomPubkey);
    const txLen = romBytes[0x3ffe] | (romBytes[0x3fff] << 8);
    const txMsg = romBytes.subarray(0x4000, 0x4000 + txLen);
    const pub = romBytes.subarray(0x3fdc, 0x3ffc);
    const ok = await verifyEd25519WebCrypto(pub, txMsg, sigBytes);
    if (ok === true) {
      verifyBadge.textContent = 'WebCrypto Ed25519: VALID';
      verifyBadge.className = 'verify-badge valid';
    } else if (ok === false) {
      verifyBadge.textContent = 'WebCrypto Ed25519: INVALID';
      verifyBadge.className = 'verify-badge invalid';
    } else {
      verifyBadge.textContent = 'Signed on-chain';
      verifyBadge.className = 'verify-badge valid';
    }
  } catch {
    verifyBadge.textContent = 'Signed on-chain';
    verifyBadge.className = 'verify-badge valid';
  }
}

// ---------------------------------------------------------------------------
// Mode 1: Instant Zero-Wallet Solana Execution (`simulateTransaction`)
// ---------------------------------------------------------------------------
async function runSolanaSimulation(history) {
  const prog = deployment.programId;
  const rom = activeRomPubkey;
  const stateAcct = deployment.templateStateAcct;

  const ixs = [initIx(prog, rom, stateAcct)];
  if (activeCart.mode === 'game') {
    // Boot Space Invaders + step each queued player frame live inside Solana's VM
    ixs.push(stepFrameIx(prog, rom, stateAcct, 0, 25000, history.length === 0 ? 1 : 0));
    for (let i = 0; i < history.length; i++) {
      const isLast = i === history.length - 1;
      ixs.push(stepFrameIx(prog, rom, stateAcct, history[i], 15000, isLast ? 1 : 0));
    }
  } else {
    // Boot signer ROM + replay press/release sequence (render PPU only on final frame to save CU)
    ixs.push(stepFrameIx(prog, rom, stateAcct, 0, 25000, history.length === 0 ? 1 : 0));
    for (let i = 0; i < history.length; i++) {
      const isLast = i === history.length - 1;
      const btn = history[i];
      if (btn === BTN_A && isLast) {
        // Keep press frame visible so 0x51 SIGNING screen renders immediately
        ixs.push(stepFrameIx(prog, rom, stateAcct, btn, 25000, 1));
      } else {
        ixs.push(stepFrameIx(prog, rom, stateAcct, btn, 18000, 0));
        ixs.push(stepFrameIx(prog, rom, stateAcct, 0, 12000, isLast ? 1 : 0));
      }
    }
  }

  const SIM_FEE_PAYER = '11111111111111111111111111111112';
  setChainDot('busy');
  setReceipt(`Executing ${ixs.length} ix on Solana ${deployment.cluster}…`);
  const res = await rpc.simulateState(SIM_FEE_PAYER, stateAcct, ixs, 1_400_000);
  setChainDot('live');
  renderSolanaState(res.state, { cu: res.unitsConsumed });
  setReceipt(
    `Simulated on Solana · ${res.state.totalInsns.toLocaleString()} Game Boy instructions`,
    null,
    rom,
  );
  return res;
}

// ---------------------------------------------------------------------------
// Mode 2: Full On-Chain Session (Real `sendTransaction` + Personal StateAcct)
// ---------------------------------------------------------------------------
async function ensureSessionKeypairs() {
  if (!sessionKp) {
    const saved = localStorage.getItem(STORAGE_KP_KEY);
    if (saved) {
      try { sessionKp = await importKeypairFromJwk(JSON.parse(saved)); } catch { sessionKp = null; }
    }
    if (!sessionKp) {
      sessionKp = await generateKeypair();
      localStorage.setItem(STORAGE_KP_KEY, JSON.stringify(sessionKp.jwk));
    }
  }
  if (!stateKp) {
    const savedSt = localStorage.getItem(STORAGE_STATE_KEY);
    if (savedSt) {
      try { stateKp = await importKeypairFromJwk(JSON.parse(savedSt)); } catch { stateKp = null; }
    }
    if (!stateKp) {
      stateKp = await generateKeypair();
      localStorage.setItem(STORAGE_STATE_KEY, JSON.stringify(stateKp.jwk));
    }
  }
  sessionPubkeyEl.textContent = sessionKp.pubkey;
  if (faucetLink) {
    faucetLink.href = `https://faucet.solana.com/?walletAddress=${sessionKp.pubkey}&cluster=${deployment.cluster}`;
  }
}

async function refreshSessionBalance() {
  await ensureSessionKeypairs();
  const lamports = await rpc.getBalance(sessionKp.pubkey);
  const sol = lamports / 1e9;
  sessionBalanceEl.textContent = `${sol.toFixed(4)} SOL`;
  sessionBalanceEl.className = sol >= 0.07 ? 'tag tag-ok' : 'tag';
  return lamports;
}

async function ensureOnChainStateAccount() {
  const existing = await rpc.getAccountBytes(stateKp.pubkey);
  if (existing && existing.length >= STATE_SIZE) return false;
  const rent = await rpc.getMinimumBalanceForRentExemption(STATE_SIZE);
  const bal = await rpc.getBalance(sessionKp.pubkey);
  if (bal < rent + 500_000) {
    throw new Error(`Need at least ${((rent + 500_000) / 1e9).toFixed(4)} SOL in session wallet (have ${(bal / 1e9).toFixed(4)} SOL)`);
  }
  sessionMsg.textContent = 'Creating personal StateAcct on Solana…';
  await rpc.sendAndConfirm(
    sessionKp,
    [stateKp],
    [createAccountIx(sessionKp.pubkey, stateKp.pubkey, rent, STATE_SIZE, deployment.programId)],
    { cuLimit: 100_000 },
  );
  return true;
}

async function activateLiveSession() {
  try {
    busy = true;
    setChainDot('busy');
    await ensureSessionKeypairs();
    const bal = await refreshSessionBalance();
    const rent = await rpc.getMinimumBalanceForRentExemption(STATE_SIZE);
    const existing = await rpc.getAccountBytes(stateKp.pubkey);
    if (!existing && bal < rent + 500_000) {
      sessionMsg.textContent = `Fund ${shortPk(sessionKp.pubkey)} with ≥0.08 ${deployment.cluster} SOL, then click "Refresh & Boot On-Chain".`;
      setChainDot('live');
      return;
    }

    await ensureOnChainStateAccount();
    liveSessionActive = true;
    execModePill.textContent = 'LIVE TRANSACTIONS';
    execModePill.className = 'tag tag-game';
    startSessionBtn.hidden = true;
    closeSessionBtn.hidden = false;
    sessionDrawer.hidden = true;
    sessionMsg.textContent = '';

    await bootCurrentCartridgeOnChain();
  } catch (err) {
    setChainDot('err');
    sessionMsg.textContent = err.message || String(err);
  } finally {
    busy = false;
  }
}

async function bootCurrentCartridgeOnChain() {
  const prog = deployment.programId;
  const rom = activeRomPubkey;
  setChainDot('busy');
  setReceipt(`Sending Init + Frame 0 tx to Solana ${deployment.cluster}…`);
  const sig = await rpc.sendAndConfirm(
    sessionKp,
    [],
    [
      initIx(prog, rom, stateKp.pubkey),
      stepFrameIx(prog, rom, stateKp.pubkey, 0, 25000, 1),
    ],
    { cuLimit: 1_200_000 },
  );
  const raw = await rpc.getAccountBytes(stateKp.pubkey);
  const st = parseStateAccount(raw);
  setChainDot('live');
  renderSolanaState(st, { cu: deployment.roms[activeCart.id]?.bootCu ?? null });
  setReceipt(`Confirmed on-chain boot · ${st.totalInsns.toLocaleString()} Game Boy instructions`, sig);
  await refreshSessionBalance();
}

async function sendOnChainButton(bit) {
  const prog = deployment.programId;
  const rom = activeRomPubkey;
  setChainDot('busy');
  setReceipt(`Sending StepFrame tx (btn=0x${bit.toString(16)})…`);

  if (activeCart.mode === 'game') {
    const sig = await rpc.sendAndConfirm(
      sessionKp,
      [],
      [stepFrameIx(prog, rom, stateKp.pubkey, bit, 25000, 1)],
      { cuLimit: 400_000 },
    );
    const st = parseStateAccount(await rpc.getAccountBytes(stateKp.pubkey));
    setChainDot('live');
    renderSolanaState(st);
    setReceipt(`On-chain frame #${st.frameCount} confirmed`, sig);
    return;
  }

  // Signer button press (press + release if not signing)
  const sig = await rpc.sendAndConfirm(
    sessionKp,
    [],
    [stepFrameIx(prog, rom, stateKp.pubkey, bit, 30000, 1)],
    { cuLimit: 1_400_000 },
  );
  let st = parseStateAccount(await rpc.getAccountBytes(stateKp.pubkey));
  renderSolanaState(st);
  setReceipt(`Confirmed StepFrame on Solana`, sig);

  if (st.wram[0] === 0x51) {
    await runOnChainEd25519Signing(st.totalInsns);
    return;
  }

  // Release button frame so rising-edge debounce resets cleanly
  const relSig = await rpc.sendAndConfirm(
    sessionKp,
    [],
    [stepFrameIx(prog, rom, stateKp.pubkey, 0, 20000, 1)],
    { cuLimit: 400_000 },
  );
  st = parseStateAccount(await rpc.getAccountBytes(stateKp.pubkey));
  setChainDot('live');
  renderSolanaState(st);
  setReceipt(`Confirmed on-chain · ${st.totalInsns.toLocaleString()} Game Boy instructions`, relSig);
}

async function runOnChainEd25519Signing(insnsStart) {
  signingAbort = false;
  setSigningVisual(true);
  signProgress.classList.add('active');
  signProgressFill.style.width = '1%';
  verifyBadge.textContent = 'Running ~1,120 live Solana txs (8-bit SHA-512 + Ed25519)…';
  verifyBadge.className = 'verify-badge';
  sigHexEl.textContent = 'Computing RFC 8032 Ed25519 completely on-chain inside Solana StateAcct…';

  const prog = deployment.programId;
  const rom = activeRomPubkey;
  const isPublicDevnet = rpc.url.includes('api.devnet.solana.com');
  const paceMs = isPublicDevnet ? 560 : 40; // stay under public devnet 20/10s limit; blast on custom RPC
  const batchSize = isPublicDevnet ? 6 : 24;

  let sentTxs = 1;
  let nonce = 1;
  let lastSig = null;

  try {
    while (!signingAbort) {
      const cur = parseStateAccount(await rpc.getAccountBytes(stateKp.pubkey));
      const doneInsns = cur.totalInsns - insnsStart;
      const pct = Math.min(99, Math.round((doneInsns / 39_800_000) * 100));
      signProgressFill.style.width = `${pct}%`;
      if (cur.wram[0] === 0xa1) break;
      if (sentTxs > 1600) throw new Error('Signing exceeded 1,600 txs');

      const remEst = Math.max(1, Math.ceil((39_800_000 - doneInsns) / 35000));
      const count = Math.min(batchSize, remEst);
      const bh = await rpc.getLatestBlockhash();
      const sigs = [];
      for (let i = 0; i < count; i++) {
        const maxInsns = 35000 + ((nonce + i) & 0xff);
        const ixs = [
          setComputeUnitLimitIx(1_400_000),
          stepFrameIx(prog, rom, stateKp.pubkey, 0, maxInsns, 0),
        ];
        const { b64 } = await signLegacyTx(sessionKp, [], bh, ixs);
        const s = await rpc.call('sendTransaction', [b64, { encoding: 'base64', skipPreflight: true }]);
        sigs.push(s);
        lastSig = s;
        if (paceMs > 0) await new Promise((r) => setTimeout(r, paceMs));
      }
      await rpc.confirmSignatures(sigs);
      sentTxs += sigs.length;
      nonce += sigs.length;
      setReceipt(`On-chain Ed25519: ${sentTxs} txs confirmed (${pct}%)`, lastSig);
      mStatus.textContent = `SIGNING ${pct}%`;
    }

    if (!signingAbort) {
      // Final render_ppu=1 frame on-chain
      const finalSig = await rpc.sendAndConfirm(
        sessionKp,
        [],
        [stepFrameIx(prog, rom, stateKp.pubkey, 0, 25000, 1)],
        { cuLimit: 400_000 },
      );
      const finalState = parseStateAccount(await rpc.getAccountBytes(stateKp.pubkey));
      signProgressFill.style.width = '100%';
      setChainDot('live');
      renderSolanaState(finalState);
      setReceipt(`SIGNED ON SOLANA (${sentTxs + 1} txs total)`, finalSig);
    }
  } finally {
    setSigningVisual(false);
    setTimeout(() => signProgress.classList.remove('active'), 400);
    await refreshSessionBalance();
  }
}

// ---------------------------------------------------------------------------
// Cartridge Selection & Unified Button Handling (100% Solana)
// ---------------------------------------------------------------------------
async function selectCartridge(cart) {
  if (busy) return;
  signingAbort = true;
  activeCart = cart;
  activeRomPubkey = deployment.roms[cart.id]?.pubkey;
  simInputHistory = [];
  applyCartridgeModeUI(cart);
  syncCartSelection();

  busy = true;
  try {
    if (liveSessionActive) {
      await bootCurrentCartridgeOnChain();
    } else {
      await runSolanaSimulation([]);
    }
  } catch (err) {
    setChainDot('err');
    mStatus.textContent = 'RPC ERROR';
    mStatus.className = 'metric-v danger';
    setReceipt(err.message || String(err));
  } finally {
    busy = false;
  }
}

async function handleButtonPress(name) {
  const bit = BTN_MAP[name];
  if (!bit || !deployment || !activeRomPubkey || busy) return;
  busy = true;
  try {
    if (liveSessionActive) {
      await sendOnChainButton(bit);
    } else {
      const limit = activeCart.mode === 'game' ? 6 : 7;
      if (simInputHistory.length >= limit) {
        if (activeCart.mode === 'game') {
          setReceipt('Single-tx simulation limit reached. Click "Start On-Chain Session" for continuous play.', null, activeRomPubkey);
          return;
        }
        simInputHistory = [];
      }
      simInputHistory.push(bit);
      await runSolanaSimulation(simInputHistory);
    }
  } catch (err) {
    setChainDot('err');
    setReceipt(err.message || String(err));
  } finally {
    busy = false;
  }
}

// ---------------------------------------------------------------------------
// UI Wiring: Cartridges, Proofs, Session Drawer
// ---------------------------------------------------------------------------
const cartGrid = document.getElementById('cartGrid');

function makeCartButton(cart) {
  const btn = document.createElement('button');
  btn.type = 'button';
  btn.className = 'cart-btn';
  btn.dataset.id = cart.id;
  const tagHtml = cart.tag ? `<span class="tag ${cart.tagCls}">${cart.tag}</span>` : '';
  btn.innerHTML = `<span class="cart-title">${cart.title}${tagHtml}</span><span class="cart-desc">${cart.desc}</span>`;
  btn.addEventListener('click', () => selectCartridge(cart));
  return btn;
}

for (const c of CARTRIDGES.slice(0, 4)) {
  cartGrid.appendChild(makeCartButton(c));
}

const attackTile = document.createElement('div');
attackTile.className = 'cart-btn cart-attacks';
attackTile.innerHTML = `<span class="cart-title">Attack cartridges<span class="tag tag-danger">DENY</span></span><span class="cart-desc">Each one should be refused</span>`;
const chipRow = document.createElement('div');
chipRow.className = 'cart-chips';
for (const a of ATTACKS) {
  const chip = document.createElement('button');
  chip.type = 'button';
  chip.className = 'cart-chip';
  chip.dataset.id = a.id;
  chip.textContent = a.label;
  chip.addEventListener('click', (e) => {
    e.stopPropagation();
    selectCartridge({ id: a.id, title: a.label, desc: a.desc, tag: a.tag, tagCls: 'tag-danger', mode: 'signer' });
  });
  chipRow.appendChild(chip);
}
attackTile.appendChild(chipRow);
cartGrid.appendChild(attackTile);

cartGrid.appendChild(makeCartButton(CARTRIDGES[4]));

const proofsBody = document.getElementById('proofsBody');
for (const [name, desc, file] of PROOFS) {
  const tr = document.createElement('tr');
  tr.innerHTML = `<td><code>${name}</code></td><td>${desc}</td><td><a href="${REPO}${file}" target="_blank" rel="noopener"><code>${file.replace('LeanGB/', '')}</code></a></td>`;
  proofsBody.appendChild(tr);
}

document.querySelectorAll('[data-btn]').forEach((btn) => {
  const name = btn.dataset.btn;
  btn.addEventListener('pointerdown', (e) => {
    e.preventDefault();
    btn.classList.add('pressed');
    if (viewer) viewer.pressVisual(name, true);
    handleButtonPress(name);
  });
  const up = () => {
    btn.classList.remove('pressed');
    if (viewer) viewer.pressVisual(name, false);
  };
  btn.addEventListener('pointerup', up);
  btn.addEventListener('pointerleave', up);
  btn.addEventListener('pointercancel', up);
});

const KEY_MAP = {
  ArrowRight: 'right', KeyD: 'right',
  ArrowLeft: 'left', KeyA: 'left',
  ArrowUp: 'up', KeyW: 'up',
  ArrowDown: 'down', KeyS: 'down',
  Enter: 'a', KeyZ: 'a', Space: 'a',
  Escape: 'b', KeyX: 'b',
};

window.addEventListener('keydown', (e) => {
  const name = KEY_MAP[e.code];
  if (!name || e.repeat) return;
  e.preventDefault();
  if (viewer) viewer.pressVisual(name, true);
  handleButtonPress(name);
});

window.addEventListener('keyup', (e) => {
  const name = KEY_MAP[e.code];
  if (!name) return;
  if (viewer) viewer.pressVisual(name, false);
});

startSessionBtn.addEventListener('click', async () => {
  sessionDrawer.hidden = !sessionDrawer.hidden;
  if (!sessionDrawer.hidden) {
    await ensureSessionKeypairs();
    const detected = detectBrowserWallet();
    fundWalletBtn.textContent = detected ? `Fund 0.15 SOL via ${detected.name}` : 'Connect Solana Wallet';
    try { await refreshSessionBalance(); } catch { /* ignore */ }
  }
});

fundWalletBtn.addEventListener('click', async () => {
  try {
    await ensureSessionKeypairs();
    const detected = detectBrowserWallet();
    if (!detected) {
      sessionMsg.textContent = 'No Solana wallet extension found. Fund the session address above from another wallet.';
      return;
    }
    sessionMsg.textContent = `Connecting to ${detected.name}…`;
    const resp = await detected.provider.connect();
    const walletPk = resp.publicKey.toBase58();
    connectedWalletPubkey = walletPk;

    // Build unsigned SystemProgram.transfer (0.15 SOL) and ask wallet to sign & send
    const bh = await rpc.getLatestBlockhash();
    const ix = transferSolIx(walletPk, sessionKp.pubkey, 150_000_000);
    // Use @solana/web3.js-free Transaction serialization via legacy message + wallet.signAndSendTransaction if available
    sessionMsg.textContent = `Approve 0.15 SOL transfer to session wallet in ${detected.name}…`;
    const { compileLegacyMessage, concat } = await import('./solana_gb.js?v=2');
    const { messageBytes } = compileLegacyMessage(walletPk, bh, [ix]);
    const unsignedWire = concat(new Uint8Array([1]), new Uint8Array(64), messageBytes);
    const txObj = { serialize: () => unsignedWire, serializeMessage: () => messageBytes };
    let sig;
    if (typeof detected.provider.signAndSendTransaction === 'function') {
      const sent = await detected.provider.signAndSendTransaction(txObj);
      sig = sent.signature || sent;
    } else {
      throw new Error(`${detected.name} does not support raw signAndSendTransaction. Fund the session address from another wallet.`);
    }
    sessionMsg.textContent = `Confirming funding tx ${shortPk(sig)}…`;
    await rpc.confirmSignatures([sig]);
    await activateLiveSession();
  } catch (err) {
    sessionMsg.textContent = err.message || String(err);
  }
});

if (airdropBtn) {
  airdropBtn.addEventListener('click', async () => {
    try {
      await ensureSessionKeypairs();
      sessionMsg.textContent = 'Requesting 1 SOL Devnet airdrop…';
      const sig = await rpc.requestAirdrop(sessionKp.pubkey, 1_000_000_000);
      await rpc.confirmSignatures([sig]);
      sessionMsg.textContent = 'Airdrop confirmed! Booting on-chain…';
      await activateLiveSession();
    } catch (err) {
      sessionMsg.textContent = `RPC airdrop rate-limited. Fund ${shortPk(sessionKp.pubkey)} from another wallet, then click Refresh.`;
    }
  });
}

refreshBalBtn.addEventListener('click', () => activateLiveSession());

closeSessionBtn.addEventListener('click', async () => {
  if (!liveSessionActive || busy) return;
  busy = true;
  try {
    setChainDot('busy');
    const dest = connectedWalletPubkey || sessionKp.pubkey;
    setReceipt('Closing on-chain StateAcct and reclaiming rent…');
    const sig = await rpc.sendAndConfirm(
      sessionKp,
      [stateKp],
      [closeAcctIx(deployment.programId, stateKp.pubkey, dest)],
      { cuLimit: 50_000 },
    );
    liveSessionActive = false;
    // Rotate stateKp so a fresh session creates a brand-new StateAcct
    stateKp = await generateKeypair();
    localStorage.setItem(STORAGE_STATE_KEY, JSON.stringify(stateKp.jwk));

    execModePill.textContent = 'FREE SIMULATION';
    execModePill.className = 'tag tag-ok';
    startSessionBtn.hidden = false;
    closeSessionBtn.hidden = true;
    setChainDot('live');
    setReceipt(`Closed StateAcct & reclaimed rent`, sig);
    await refreshSessionBalance();
  } catch (err) {
    setChainDot('err');
    setReceipt(err.message || String(err));
  } finally {
    busy = false;
  }
});

// Download active 32 KB .gb straight from Solana on-chain RomAcct
document.getElementById('downloadRomBtn').addEventListener('click', async () => {
  if (!activeRomPubkey) return;
  try {
    const bytes = await fetchOnChainRom(activeRomPubkey);
    const blob = new Blob([bytes], { type: 'application/octet-stream' });
    const url = URL.createObjectURL(blob);
    const a = document.createElement('a');
    a.href = url;
    a.download = deployment.roms[activeCart.id]?.file || 'lean_gb.gb';
    a.click();
    setTimeout(() => URL.revokeObjectURL(url), 1000);
  } catch (err) {
    setReceipt(err.message || String(err));
  }
});

// ---------------------------------------------------------------------------
// 3D ModRetro Chromatic Viewer (Cloud White + Violet)
// ---------------------------------------------------------------------------
async function initViewer3D() {
  if (viewer || viewerLoading) return;
  viewerLoading = true;
  try {
    const mod = await import('./viewer3d.js?v=2');
    const instance = await mod.createModRetroViewer(viewer3dMount, canvas, {
      onButtonDown: handleButtonPress,
      onButtonUp: () => {},
    });
    viewer = instance;
    viewerLoading = false;
    if (signingActive) viewer.setSigning(true);
    stage3d.classList.add('ready');
    stage3d.hidden = false;
    lcdFallback.hidden = true;
  } catch (err) {
    viewer = null;
    viewerLoading = false;
    stage3d.hidden = true;
    lcdFallback.hidden = false;
    console.warn('[modretro] 3D viewer unavailable, showing plain screen:', err && err.message ? err.message : err);
  }
}

resetViewBtn.addEventListener('click', () => {
  if (viewer) viewer.resetCamera();
});

// ---------------------------------------------------------------------------
// Bootstrap from docs/deployment.json -> Boot default cartridge LIVE on Solana
// ---------------------------------------------------------------------------
async function bootstrap() {
  initViewer3D();
  try {
    const res = await fetch('deployment.json', { cache: 'no-cache' });
    if (!res.ok) throw new Error(`Missing deployment.json (HTTP ${res.status})`);
    deployment = await res.json();

    rpc = new SolanaRpc(deployment.rpcUrl);
    const prettyCluster = deployment.cluster === 'mainnet-beta' ? 'Solana Mainnet' : 'Solana Devnet';
    chainLabel.textContent = prettyCluster;
    sessionCluster.textContent = prettyCluster;

    if (deployment.cluster === 'mainnet-beta') {
      if (airdropBtn) { airdropBtn.remove(); airdropBtn = null; }
      if (faucetLink) { faucetLink.remove(); faucetLink = null; }
    }

    explorerProgramLink.href = explorerAddress(deployment.programId);

    await selectCartridge(CARTRIDGES[0]);
  } catch (err) {
    setChainDot('err');
    mStatus.textContent = 'OFFLINE';
    mStatus.className = 'metric-v danger';
    setReceipt(err.message || String(err));
  }
}

bootstrap();
