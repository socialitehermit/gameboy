import {
  SolanaRpc,
  STATE_SIZE,
  BTN_RIGHT, BTN_LEFT, BTN_UP, BTN_DOWN, BTN_A, BTN_B, BTN_SELECT, BTN_START,
  initIx, stepFrameIx, createAccountIx, writeRomChunkIx, closeAcctIx, transferSolIx,
  parseStateAccount, renderFbToRgba, patchSignerRom,
  generateKeypair, importKeypairFromJwk, signLegacyTx, detectBrowserWallet,
  setComputeUnitLimitIx,
} from './solana_gb.js';

const REPO = 'https://github.com/socialitehermit/gameboy/blob/main/';
const STORAGE_KP_KEY = 'leangb_solana_session_jwk_v1';
const STORAGE_STATE_KEY = 'leangb_solana_state_jwk_v1';

const CARTRIDGES = [
  { id: 'v2_pq', title: 'V2 PQ (SIMD-0759)', desc: '1.5 SOL transfer · 1 page · ready to sign', tag: 'V2 PQ', tagCls: 'tag-ok', mode: 'signer' },
  { id: 'legacy_multi_danger', title: 'Legacy 3-ix (!DANGER!)', desc: 'ComputeBudget + SPL Approve + Transfer', tag: 'DANGER', tagCls: 'tag-danger', mode: 'signer' },
  { id: 'v0_alt', title: 'V0 + Lookup Table', desc: '2 instructions · unresolved ALT#04', tag: 'V0 ALT', tagCls: '', mode: 'signer' },
  { id: 'v1', title: 'V1 (0x81) Transfer', desc: '0.25 SOL · test B reject or A sign', tag: 'V1', tagCls: '', mode: 'signer' },
  { id: 'attack_notsigner', title: 'Attack: not a signer', desc: 'Wallet absent from signers · A locked', tag: 'DENY', tagCls: 'tag-danger', mode: 'signer' },
  { id: 'attack_trailing', title: 'Attack: trailing byte', desc: '1 extra byte appended · rejected', tag: 'DENY', tagCls: 'tag-danger', mode: 'signer' },
  { id: 'attack_badmask', title: 'Attack: illegal mask', desc: 'Invalid V2 configMask=0x01 · rejected', tag: 'DENY', tagCls: 'tag-danger', mode: 'signer' },
  { id: 'invaders', title: 'Space Invaders', desc: 'Bonus 32 KB DMG game on the same CPU', tag: 'GAME', tagCls: 'tag-game', mode: 'game' },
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
];

const BTN_MAP = {
  right: BTN_RIGHT, left: BTN_LEFT, up: BTN_UP, down: BTN_DOWN,
  a: BTN_A, b: BTN_B, select: BTN_SELECT, start: BTN_START,
};

// DOM elements
const canvas = document.getElementById('lcd');
const ctx = canvas.getContext('2d');
const imgData = ctx.createImageData(160, 144);
const powerLed = document.getElementById('powerLed');
const mStatus = document.getElementById('mStatus');
const mPage = document.getElementById('mPage');
const mCu = document.getElementById('mCu');
const mSlot = document.getElementById('mSlot');
const receiptText = document.getElementById('receiptText');
const receiptLink = document.getElementById('receiptLink');
const sigBlock = document.getElementById('sigBlock');
const sigHexEl = document.getElementById('sigHex');
const verifyBadge = document.getElementById('verifyBadge');
const signProgress = document.getElementById('signProgress');
const signProgressFill = document.getElementById('signProgressFill');
const handheldCol = document.getElementById('handheldCol');
const stage3d = document.getElementById('stage3d');
const viewer3dMount = document.getElementById('viewer3dMount');
const dmgShell = document.getElementById('dmgShell');
const colorwaySwatches = document.getElementById('colorwaySwatches');
const resetViewBtn = document.getElementById('resetViewBtn');
const mode2dBtn = document.getElementById('mode2dBtn');
const mode3dBtn = document.getElementById('mode3dBtn');

const chainDot = document.getElementById('chainDot');
const chainLabel = document.getElementById('chainLabel');
const execModePill = document.getElementById('execModePill');
const startSessionBtn = document.getElementById('startSessionBtn');
const closeSessionBtn = document.getElementById('closeSessionBtn');
const rpcSettingsToggle = document.getElementById('rpcSettingsToggle');
const sessionDrawer = document.getElementById('sessionDrawer');
const rpcDrawer = document.getElementById('rpcDrawer');
const rpcUrlInput = document.getElementById('rpcUrlInput');
const applyRpcBtn = document.getElementById('applyRpcBtn');
const explorerProgramLink = document.getElementById('explorerProgramLink');
const metaProgram = document.getElementById('metaProgram');
const metaProgramLink = document.getElementById('metaProgramLink');
const metaRom = document.getElementById('metaRom');
const metaRomLink = document.getElementById('metaRomLink');
const metaStateWrap = document.getElementById('metaStateWrap');
const metaState = document.getElementById('metaState');
const metaStateLink = document.getElementById('metaStateLink');
const sessionPubkeyEl = document.getElementById('sessionPubkey');
const sessionBalanceEl = document.getElementById('sessionBalance');
const fundWalletBtn = document.getElementById('fundWalletBtn');
const airdropBtn = document.getElementById('airdropBtn');
const faucetLink = document.getElementById('faucetLink');
const refreshBalBtn = document.getElementById('refreshBalBtn');
const sessionMsg = document.getElementById('sessionMsg');

// Runtime state
let deployment = null;
let rpc = null;
let activeCart = CARTRIDGES[0];
let activeRomPubkey = null;
let customRomCache = new Map(); // pubkey -> Uint8Array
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
let viewerMode = '3d';
let activeColorway = null;
let signingActive = false;

function shortPk(pk) {
  if (!pk || pk.length < 12) return pk || '—';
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

function fromHex(str) {
  const clean = str.replace(/[^0-9a-fA-F]/g, '');
  if (clean.length % 2 !== 0) throw new Error('Hex length must be even');
  const out = new Uint8Array(clean.length / 2);
  for (let i = 0; i < out.length; i++) out[i] = parseInt(clean.slice(i * 2, i * 2 + 2), 16);
  return out;
}

function setChainDot(state) {
  chainDot.className = `chain-dot ${state}`;
}

function setSigningVisual(on) {
  signingActive = on;
  powerLed.classList.toggle('signing', on);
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

async function derivePubkeyWebCrypto(seedBytes) {
  const pkcs8Prefix = new Uint8Array([
    0x30, 0x2e, 0x02, 0x01, 0x00, 0x30, 0x05, 0x06,
    0x03, 0x2b, 0x65, 0x70, 0x04, 0x22, 0x04, 0x20,
  ]);
  const pkcs8 = new Uint8Array(pkcs8Prefix.length + 32);
  pkcs8.set(pkcs8Prefix, 0);
  pkcs8.set(seedBytes, pkcs8Prefix.length);
  const priv = await crypto.subtle.importKey('pkcs8', pkcs8, { name: 'Ed25519' }, true, ['sign']);
  const jwk = await crypto.subtle.exportKey('jwk', priv);
  let b64 = jwk.x.replace(/-/g, '+').replace(/_/g, '/');
  while (b64.length % 4 !== 0) b64 += '=';
  const bin = atob(b64);
  const pub = new Uint8Array(bin.length);
  for (let i = 0; i < bin.length; i++) pub[i] = bin.charCodeAt(i);
  if (pub.length !== 32) throw new Error('Could not derive 32-byte pubkey');
  return pub;
}

async function fetchOnChainRom(romPubkey) {
  if (customRomCache.has(romPubkey)) return customRomCache.get(romPubkey);
  const bytes = await rpc.getAccountBytes(romPubkey);
  if (!bytes || bytes.length < 32768) throw new Error(`On-chain RomAcct ${romPubkey} not found`);
  customRomCache.set(romPubkey, bytes);
  return bytes;
}

function renderSolanaState(state, { cu = null, slot = null } = {}) {
  lastState = state;
  renderFbToRgba(state.fb, imgData.data);
  ctx.putImageData(imgData, 0, 0);
  if (viewer) viewer.updateScreen();

  if (cu !== null) mCu.textContent = `${cu.toLocaleString()} CU`;
  if (slot !== null && slot > 0) mSlot.textContent = slot.toLocaleString();

  if (activeCart.mode === 'game') {
    mStatus.textContent = liveSessionActive ? 'LIVE ON-CHAIN' : 'RPC SIM';
    mStatus.className = 'metric-v ok';
    mPage.textContent = `Frame ${state.frameCount}`;
    sigBlock.style.display = 'none';
    return;
  }

  sigBlock.style.display = 'flex';
  const w = state.wram;
  const st = w[0];
  const numIx = w[4];
  const curPage = w[0x49];
  const hasDanger = w[0x4b];

  mPage.textContent = numIx > 0 ? `${curPage + 1} / ${numIx}` : '—';

  if (st === 0x01) {
    mStatus.textContent = hasDanger ? 'READY (!DANGER!)' : 'READY';
    mStatus.className = hasDanger ? 'metric-v danger' : 'metric-v';
    sigHexEl.textContent = 'Waiting for approval…';
    verifyBadge.textContent = 'Press A on final page to sign';
    verifyBadge.className = 'verify-badge';
  } else if (st === 0x51) {
    mStatus.textContent = 'SIGNING (0x51)';
    mStatus.className = 'metric-v warn';
    if (!liveSessionActive) {
      sigHexEl.textContent =
        '8-bit Ed25519 signing started inside Solana VM (status 0x51).\n' +
        'Full RFC 8032 signing runs ~40M LR35902 insns (~1,120 chained Solana txs).\n' +
        'Click "Start On-Chain Session" above to execute all ~1,120 live txs on Solana Devnet.';
      verifyBadge.textContent = 'Needs On-Chain Session for 1,120 txs';
      verifyBadge.className = 'verify-badge';
    }
  } else if (st === 0xa1) {
    mStatus.textContent = 'SIGNED (0xA1)';
    mStatus.className = 'metric-v ok';
    verifyAndShowSignature(state.sig);
  } else if (st === 0xb0) {
    mStatus.textContent = 'REJECTED (0xB0)';
    mStatus.className = 'metric-v warn';
    sigHexEl.textContent = 'Transaction rejected by user on Solana (status 0xB0).';
    verifyBadge.textContent = 'Rejected';
    verifyBadge.className = 'verify-badge';
  } else {
    mStatus.textContent = 'BLOCKED (0xEE)';
    mStatus.className = 'metric-v danger';
    sigHexEl.textContent = 'Invalid or unauthorized transaction rejected by Lean-verified parser (status 0xEE).';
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
      verifyBadge.textContent = 'Signed on-chain (WRAM 0xC100..0xC13F)';
      verifyBadge.className = 'verify-badge valid';
    }
  } catch {
    verifyBadge.textContent = 'Signed on-chain (WRAM 0xC100..0xC13F)';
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
  renderSolanaState(res.state, { cu: res.unitsConsumed, slot: res.slot });
  setReceipt(
    `Solana simulateTransaction · ${res.state.totalInsns.toLocaleString()} LR35902 insns`,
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
  faucetLink.href = `https://faucet.solana.com/?walletAddress=${sessionKp.pubkey}&cluster=devnet`;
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
      sessionMsg.textContent = `Fund ${shortPk(sessionKp.pubkey)} with ≥0.08 Devnet SOL (via Wallet or Faucet), then click "Refresh & Boot On-Chain".`;
      setChainDot('live');
      return;
    }

    await ensureOnChainStateAccount();
    liveSessionActive = true;
    execModePill.textContent = 'LIVE ON-CHAIN TXS';
    execModePill.className = 'tag tag-game';
    startSessionBtn.hidden = true;
    closeSessionBtn.hidden = false;
    metaStateWrap.hidden = false;
    metaState.textContent = shortPk(stateKp.pubkey);
    metaStateLink.href = explorerAddress(stateKp.pubkey);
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
  const slot = await rpc.getSlot();
  const st = parseStateAccount(raw);
  setChainDot('live');
  renderSolanaState(st, { cu: deployment.roms[activeCart.id]?.bootCu ?? null, slot });
  setReceipt(`Confirmed on-chain boot · ${st.totalInsns.toLocaleString()} LR35902 insns`, sig);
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
    const slot = await rpc.getSlot();
    setChainDot('live');
    renderSolanaState(st, { slot });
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
  let slot = await rpc.getSlot();
  renderSolanaState(st, { slot });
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
  slot = await rpc.getSlot();
  setChainDot('live');
  renderSolanaState(st, { slot });
  setReceipt(`Confirmed on-chain · ${st.totalInsns.toLocaleString()} insns`, relSig);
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
      const slot = await rpc.getSlot();
      signProgressFill.style.width = '100%';
      setChainDot('live');
      renderSolanaState(finalState, { slot });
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
async function selectCartridge(cart, overrideRomPubkey = null) {
  if (busy) return;
  signingAbort = true;
  activeCart = cart;
  activeRomPubkey = overrideRomPubkey || deployment.roms[cart.id]?.pubkey;
  simInputHistory = [];

  document.querySelectorAll('.cart-btn').forEach((el) => {
    el.classList.toggle('active', el.dataset.id === cart.id);
  });
  metaRom.textContent = shortPk(activeRomPubkey);
  metaRomLink.href = explorerAddress(activeRomPubkey);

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
          setReceipt('Single-tx 1.4M CU simulate cap reached — click "Start On-Chain Session" for continuous play!', null, activeRomPubkey);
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
// UI Wiring: Cartridges, Proofs, Tabs, Session Drawer, RPC Settings, Patcher
// ---------------------------------------------------------------------------
const cartGrid = document.getElementById('cartGrid');
for (const c of CARTRIDGES) {
  const btn = document.createElement('button');
  btn.type = 'button';
  btn.className = 'cart-btn';
  btn.dataset.id = c.id;
  btn.innerHTML = `<span class="cart-title">${c.title}<span class="tag ${c.tagCls}">${c.tag}</span></span><span class="cart-desc">${c.desc}</span>`;
  btn.addEventListener('click', () => selectCartridge(c));
  cartGrid.appendChild(btn);
}

const proofsBody = document.getElementById('proofsBody');
for (const [name, desc, file] of PROOFS) {
  const tr = document.createElement('tr');
  tr.innerHTML = `<td><code>${name}</code></td><td>${desc}</td><td><a href="${REPO}${file}" target="_blank" rel="noopener"><code>${file.replace('LeanGB/', '')}</code></a></td>`;
  proofsBody.appendChild(tr);
}

document.querySelectorAll('.tab-btn').forEach((btn) => {
  btn.addEventListener('click', () => {
    const id = btn.dataset.tab;
    document.querySelectorAll('.tab-btn').forEach((b) => {
      const on = b.dataset.tab === id;
      b.classList.toggle('active', on);
      b.setAttribute('aria-selected', String(on));
    });
    document.querySelectorAll('.tab-pane').forEach((p) => {
      p.classList.toggle('active', p.id === `tab-${id}`);
    });
  });
});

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
  if (e.target.matches('input, textarea')) return;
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

// Session & RPC drawers
startSessionBtn.addEventListener('click', async () => {
  rpcDrawer.hidden = true;
  sessionDrawer.hidden = !sessionDrawer.hidden;
  if (!sessionDrawer.hidden) {
    await ensureSessionKeypairs();
    const detected = detectBrowserWallet();
    fundWalletBtn.textContent = detected ? `Fund 0.15 SOL via ${detected.name}` : 'Connect Solana Wallet';
    try { await refreshSessionBalance(); } catch { /* ignore */ }
  }
});

rpcSettingsToggle.addEventListener('click', () => {
  sessionDrawer.hidden = true;
  rpcDrawer.hidden = !rpcDrawer.hidden;
});

applyRpcBtn.addEventListener('click', async () => {
  const nextUrl = rpcUrlInput.value.trim();
  if (!nextUrl) return;
  rpc = new SolanaRpc(nextUrl);
  rpcDrawer.hidden = true;
  await selectCartridge(activeCart, activeRomPubkey);
});

fundWalletBtn.addEventListener('click', async () => {
  try {
    await ensureSessionKeypairs();
    const detected = detectBrowserWallet();
    if (!detected) {
      sessionMsg.textContent = 'No Solana wallet extension found. Use the Devnet Faucet button to fund the session address above.';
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
    const { compileLegacyMessage, concat } = await import('./solana_gb.js');
    const { messageBytes } = compileLegacyMessage(walletPk, bh, [ix]);
    const unsignedWire = concat(new Uint8Array([1]), new Uint8Array(64), messageBytes);
    const txObj = { serialize: () => unsignedWire, serializeMessage: () => messageBytes };
    let sig;
    if (typeof detected.provider.signAndSendTransaction === 'function') {
      const sent = await detected.provider.signAndSendTransaction(txObj);
      sig = sent.signature || sent;
    } else {
      throw new Error(`${detected.name} does not support raw signAndSendTransaction — copy session address and fund via faucet.`);
    }
    sessionMsg.textContent = `Confirming funding tx ${shortPk(sig)}…`;
    await rpc.confirmSignatures([sig]);
    await activateLiveSession();
  } catch (err) {
    sessionMsg.textContent = err.message || String(err);
  }
});

airdropBtn.addEventListener('click', async () => {
  try {
    await ensureSessionKeypairs();
    sessionMsg.textContent = 'Requesting 1 SOL Devnet airdrop…';
    const sig = await rpc.requestAirdrop(sessionKp.pubkey, 1_000_000_000);
    await rpc.confirmSignatures([sig]);
    sessionMsg.textContent = 'Airdrop confirmed! Booting on-chain…';
    await activateLiveSession();
  } catch (err) {
    sessionMsg.textContent = `RPC airdrop rate-limited — click "Open Devnet Faucet ↗" for ${shortPk(sessionKp.pubkey)}, then click Refresh.`;
  }
});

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

    execModePill.textContent = 'RPC SIMULATE (0 SOL)';
    execModePill.className = 'tag tag-ok';
    startSessionBtn.hidden = false;
    closeSessionBtn.hidden = true;
    metaStateWrap.hidden = true;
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

// Download active 32 KB .gb straight from Solana on-chain RomAcct!
document.getElementById('downloadRomBtn').addEventListener('click', async () => {
  if (!activeRomPubkey) return;
  try {
    const bytes = await fetchOnChainRom(activeRomPubkey);
    const blob = new Blob([bytes], { type: 'application/octet-stream' });
    const url = URL.createObjectURL(blob);
    const a = document.createElement('a');
    a.href = url;
    a.download = deployment.roms[activeCart.id]?.file || 'lean_gb_custom.gb';
    a.click();
    setTimeout(() => URL.revokeObjectURL(url), 1000);
  } catch (err) {
    setReceipt(err.message || String(err));
  }
});

document.getElementById('resetBtn').addEventListener('click', () => {
  if (activeCart) selectCartridge(activeCart, activeRomPubkey);
});

// Custom Cartridge Patcher (reads base ROM from Solana, downloads or uploads to Solana)
const inSeed = document.getElementById('inSeed');
const inPub = document.getElementById('inPub');
const inTx = document.getElementById('inTx');
const patchMsg = document.getElementById('patchMsg');

async function buildPatchedRomFromForm() {
  const seedBytes = fromHex(inSeed.value.trim());
  if (seedBytes.length !== 32) throw new Error('Seed must be 32 bytes (64 hex chars)');
  let pubBytes;
  if (inPub.value.trim()) {
    pubBytes = fromHex(inPub.value.trim());
    if (pubBytes.length !== 32) throw new Error('Pubkey must be 32 bytes (64 hex chars)');
  } else {
    pubBytes = await derivePubkeyWebCrypto(seedBytes);
    inPub.value = toHex(pubBytes);
  }
  const txBytes = fromHex(inTx.value.trim());
  if (txBytes.length < 4 || txBytes.length > 4096) throw new Error('Transaction must be 4..4,096 bytes');
  const template = await fetchOnChainRom(deployment.roms.v2_pq.pubkey);
  return patchSignerRom(template, { txBytes, walletPubkey: pubBytes, walletSeed: seedBytes });
}

document.getElementById('fillCurrentBtn').addEventListener('click', async () => {
  if (!activeRomPubkey || activeCart.mode !== 'signer') {
    patchMsg.textContent = 'Select a signer cartridge first.';
    return;
  }
  try {
    patchMsg.textContent = 'Fetching ROM from Solana…';
    const bytes = await fetchOnChainRom(activeRomPubkey);
    const len = bytes[0x3ffe] | (bytes[0x3fff] << 8);
    inSeed.value = toHex(bytes.subarray(0x3fbc, 0x3fdc));
    inPub.value = toHex(bytes.subarray(0x3fdc, 0x3ffc));
    inTx.value = toHex(bytes.subarray(0x4000, 0x4000 + len));
    patchMsg.textContent = `Loaded ${len} B tx from on-chain RomAcct ${shortPk(activeRomPubkey)}.`;
  } catch (err) {
    patchMsg.textContent = err.message || String(err);
  }
});

document.getElementById('downloadCustomBtn').addEventListener('click', async () => {
  try {
    patchMsg.textContent = 'Patching 32 KB ROM…';
    const patched = await buildPatchedRomFromForm();
    const blob = new Blob([patched], { type: 'application/octet-stream' });
    const url = URL.createObjectURL(blob);
    const a = document.createElement('a');
    a.href = url;
    a.download = 'lean_gb_custom.gb';
    a.click();
    setTimeout(() => URL.revokeObjectURL(url), 1000);
    patchMsg.textContent = 'Downloaded patched 32 KB .gb (valid Nintendo checksum).';
  } catch (err) {
    patchMsg.textContent = err.message || String(err);
  }
});

document.getElementById('uploadCustomBtn').addEventListener('click', async () => {
  if (!liveSessionActive) {
    sessionDrawer.hidden = false;
    patchMsg.textContent = 'Start a funded On-Chain Session above first to upload a custom RomAcct to Solana.';
    return;
  }
  if (busy) return;
  busy = true;
  try {
    patchMsg.textContent = 'Patching 32 KB ROM…';
    const patched = await buildPatchedRomFromForm();
    const romKp = await generateKeypair();
    const rent = await rpc.getMinimumBalanceForRentExemption(patched.length);
    patchMsg.textContent = `Creating RomAcct ${shortPk(romKp.pubkey)} (${(rent / 1e9).toFixed(4)} SOL)…`;
    await rpc.sendAndConfirm(
      sessionKp,
      [romKp],
      [createAccountIx(sessionKp.pubkey, romKp.pubkey, rent, patched.length, deployment.programId)],
      { cuLimit: 100_000 },
    );

    const chunkSize = 860;
    const chunks = [];
    for (let off = 0; off < patched.length; off += chunkSize) {
      const slice = patched.subarray(off, Math.min(patched.length, off + chunkSize));
      if (slice.some((b) => b !== 0)) chunks.push([off, slice]);
    }
    const paceMs = rpc.url.includes('api.devnet.solana.com') ? 560 : 40;
    for (let i = 0; i < chunks.length; i += 5) {
      const batch = chunks.slice(i, i + 5);
      const bh = await rpc.getLatestBlockhash();
      const sigs = [];
      for (const [off, bytes] of batch) {
        const ixs = [
          setComputeUnitLimitIx(50_000),
          writeRomChunkIx(deployment.programId, romKp.pubkey, off, bytes),
        ];
        const { b64 } = await signLegacyTx(sessionKp, [romKp], bh, ixs);
        sigs.push(await rpc.call('sendTransaction', [b64, { encoding: 'base64', skipPreflight: true }]));
        if (paceMs > 0) await new Promise((r) => setTimeout(r, paceMs));
      }
      await rpc.confirmSignatures(sigs);
      patchMsg.textContent = `Uploading custom ROM to Solana (${Math.min(i + batch.length, chunks.length)}/${chunks.length} chunks)…`;
    }

    customRomCache.set(romKp.pubkey, patched);
    patchMsg.textContent = `Uploaded immutable RomAcct ${shortPk(romKp.pubkey)}! Booting on Solana…`;
    busy = false;
    await selectCartridge({ id: 'custom', title: 'Custom on-chain ROM', mode: 'signer' }, romKp.pubkey);
  } catch (err) {
    patchMsg.textContent = err.message || String(err);
    busy = false;
  }
});

// ---------------------------------------------------------------------------
// 3D ModRetro Chromatic Viewer
// ---------------------------------------------------------------------------
function buildColorwaySwatches(colorways) {
  colorwaySwatches.innerHTML = '';
  for (const cw of colorways) {
    const btn = document.createElement('button');
    btn.type = 'button';
    btn.className = 'swatch';
    btn.dataset.colorway = cw.id;
    btn.style.background = cw.hex;
    btn.title = cw.name;
    btn.setAttribute('aria-label', `Chromatic finish: ${cw.name}`);
    btn.setAttribute('aria-pressed', 'false');
    btn.addEventListener('click', () => {
      if (!viewer) return;
      viewer.setColorway(cw.id);
      activeColorway = cw.id;
      updateSwatchState();
    });
    colorwaySwatches.appendChild(btn);
  }
}

function updateSwatchState() {
  colorwaySwatches.querySelectorAll('.swatch').forEach((el) => {
    const on = el.dataset.colorway === activeColorway;
    el.classList.toggle('active', on);
    el.setAttribute('aria-pressed', String(on));
  });
}

function applyViewerMode(mode) {
  viewerMode = mode;
  const is3d = mode === '3d';
  handheldCol.classList.toggle('mode-3d', is3d);
  handheldCol.classList.toggle('mode-2d', !is3d);
  stage3d.hidden = !is3d;
  dmgShell.hidden = is3d;
  mode2dBtn.classList.toggle('active', !is3d);
  mode3dBtn.classList.toggle('active', is3d);
  mode2dBtn.setAttribute('aria-pressed', String(!is3d));
  mode3dBtn.setAttribute('aria-pressed', String(is3d));
  if (viewer) viewer.updateScreen();
}

function setViewerMode(mode) {
  if (mode === viewerMode) return;
  if (mode === '3d' && !viewer) return;
  applyViewerMode(mode);
}

async function initViewer3D() {
  if (viewer || viewerLoading) return;
  viewerLoading = true;
  try {
    const mod = await import('./viewer3d.js');
    const instance = await mod.createModRetroViewer(viewer3dMount, canvas, {
      onButtonDown: handleButtonPress,
      onButtonUp: () => {},
    });
    viewer = instance;
    viewerLoading = false;
    activeColorway = mod.COLORWAYS[0].id;
    viewer.setColorway(activeColorway);
    buildColorwaySwatches(mod.COLORWAYS);
    updateSwatchState();
    if (signingActive) viewer.setSigning(true);
    stage3d.classList.add('ready');
    mode3dBtn.disabled = false;
    mode3dBtn.title = 'Use the 3D ModRetro Chromatic viewer';
    applyViewerMode(viewerMode);
  } catch (err) {
    viewer = null;
    viewerLoading = false;
    handheldCol.classList.add('no-3d');
    mode3dBtn.disabled = true;
    mode3dBtn.title = '3D viewer unavailable in this browser session';
    applyViewerMode('2d');
    console.warn('[modretro] 3D viewer unavailable, using 2D DMG-01:', err && err.message ? err.message : err);
  }
}

mode2dBtn.addEventListener('click', () => setViewerMode('2d'));
mode3dBtn.addEventListener('click', () => setViewerMode('3d'));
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
    rpcUrlInput.value = deployment.rpcUrl;
    const prettyCluster = deployment.cluster === 'mainnet-beta' ? 'Solana Mainnet' : 'Solana Devnet';
    chainLabel.textContent = prettyCluster;

    explorerProgramLink.href = explorerAddress(deployment.programId);
    metaProgram.textContent = shortPk(deployment.programId);
    metaProgramLink.href = explorerAddress(deployment.programId);

    await selectCartridge(CARTRIDGES[0]);
  } catch (err) {
    setChainDot('err');
    mStatus.textContent = 'OFFLINE';
    mStatus.className = 'metric-v danger';
    setReceipt(err.message || String(err));
  }
}

bootstrap();
