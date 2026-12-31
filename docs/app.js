import {
  GameBoy,
  patchSignerRom,
  BTN_RIGHT, BTN_LEFT, BTN_UP, BTN_DOWN, BTN_A, BTN_B, BTN_SELECT, BTN_START,
  OFF_WRAM,
} from './gb.js';

const REPO = 'https://github.com/socialitehermit/gameboy/blob/main/';

const CARTRIDGES = [
  { id: 'v2_pq', file: 'roms/signer_v2_pq.gb', title: 'V2 PQ (SIMD-0759)', desc: '1.5 SOL transfer · 1 page · ready to sign', tag: 'V2 PQ', tagCls: 'tag-ok', mode: 'signer' },
  { id: 'legacy_multi_danger', file: 'roms/signer_legacy_multi_danger.gb', title: 'Legacy 3-ix (!DANGER!)', desc: 'ComputeBudget + SPL Approve + Transfer', tag: 'DANGER', tagCls: 'tag-danger', mode: 'signer' },
  { id: 'v0_alt', file: 'roms/signer_v0_alt.gb', title: 'V0 + Lookup Table', desc: '2 instructions · unresolved ALT#04', tag: 'V0 ALT', tagCls: '', mode: 'signer' },
  { id: 'v1', file: 'roms/signer_v1.gb', title: 'V1 (0x81) Transfer', desc: '0.25 SOL · test B reject or A sign', tag: 'V1', tagCls: '', mode: 'signer' },
  { id: 'attack_notsigner', file: 'roms/signer_attack_notsigner.gb', title: 'Attack: not a signer', desc: 'Wallet absent from signers · A locked', tag: 'DENY', tagCls: 'tag-danger', mode: 'signer' },
  { id: 'attack_trailing', file: 'roms/signer_attack_trailing.gb', title: 'Attack: trailing byte', desc: '1 extra byte appended · rejected', tag: 'DENY', tagCls: 'tag-danger', mode: 'signer' },
  { id: 'attack_badmask', file: 'roms/signer_attack_badmask.gb', title: 'Attack: illegal mask', desc: 'Invalid V2 configMask=0x01 · rejected', tag: 'DENY', tagCls: 'tag-danger', mode: 'signer' },
  { id: 'invaders', file: 'roms/gb_invaders.gb', title: 'Space Invaders', desc: 'Bonus 32 KB DMG game on the same CPU', tag: 'GAME', tagCls: 'tag-game', mode: 'game' },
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

const canvas = document.getElementById('lcd');
const ctx = canvas.getContext('2d');
const imgData = ctx.createImageData(160, 144);
const powerLed = document.getElementById('powerLed');
const mStatus = document.getElementById('mStatus');
const mPage = document.getElementById('mPage');
const mInsns = document.getElementById('mInsns');
const mCartSize = document.getElementById('mCartSize');
const sigBlock = document.getElementById('sigBlock');
const sigHexEl = document.getElementById('sigHex');
const verifyBadge = document.getElementById('verifyBadge');
const signProgress = document.getElementById('signProgress');
const signProgressFill = document.getElementById('signProgressFill');

const romCache = new Map();
let gb = null;
let activeCart = CARTRIDGES[0];
let activeRomBytes = null;
let heldMask = 0;
let signingLoopId = null;
let gameLoopId = null;
let lastSignedSig = null;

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

async function fetchRom(file) {
  if (romCache.has(file)) return romCache.get(file);
  const res = await fetch(file);
  if (!res.ok) throw new Error(`Failed to fetch ${file}: HTTP ${res.status}`);
  const bytes = new Uint8Array(await res.arrayBuffer());
  romCache.set(file, bytes);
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

async function derivePubkeyWebCrypto(seedBytes) {
  // PKCS#8 wrapper for raw 32-byte Ed25519 seed (RFC 8410)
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

function stopLoops() {
  if (signingLoopId) { clearTimeout(signingLoopId); signingLoopId = null; }
  if (gameLoopId) { cancelAnimationFrame(gameLoopId); gameLoopId = null; }
  powerLed.classList.remove('signing');
  signProgress.classList.remove('active');
}

function drawLcd() {
  gb.renderToRgba(imgData.data);
  ctx.putImageData(imgData, 0, 0);
}

function updateTelemetry() {
  if (!gb) return;
  mInsns.textContent = gb.getTotalInsns().toLocaleString();
  mCartSize.textContent = `${activeRomBytes.length.toLocaleString()} B`;

  if (activeCart.mode === 'game') {
    mStatus.textContent = 'RUNNING';
    mStatus.className = 'metric-v ok';
    mPage.textContent = '60 FPS';
    sigBlock.style.display = 'none';
    return;
  }

  sigBlock.style.display = 'flex';
  const w = gb.getWramSlice(0, 96);
  const st = w[0];
  const numIx = w[4];
  const curPage = w[0x49];
  const hasDanger = w[0x4b];

  mPage.textContent = numIx > 0 ? `${curPage + 1} / ${numIx}` : '—';

  if (st === 0x01) {
    mStatus.textContent = hasDanger ? 'READY (!DANGER!)' : 'READY';
    mStatus.className = hasDanger ? 'metric-v danger' : 'metric-v';
  } else if (st === 0x51) {
    mStatus.textContent = 'SIGNING…';
    mStatus.className = 'metric-v warn';
  } else if (st === 0xa1) {
    mStatus.textContent = 'SIGNED (0xA1)';
    mStatus.className = 'metric-v ok';
  } else if (st === 0xb0) {
    mStatus.textContent = 'REJECTED (0xB0)';
    mStatus.className = 'metric-v warn';
  } else {
    mStatus.textContent = 'BLOCKED (0xEE)';
    mStatus.className = 'metric-v danger';
  }
}

async function finishSigningDisplay() {
  const sig = gb.getWramSlice(0x100, 64);
  const hex = toHex(sig);
  if (hex === lastSignedSig) return;
  lastSignedSig = hex;
  sigHexEl.textContent = hex;

  const txLen = activeRomBytes[0x3ffe] | (activeRomBytes[0x3fff] << 8);
  const txMsg = activeRomBytes.subarray(0x4000, 0x4000 + txLen);
  const pub = activeRomBytes.subarray(0x3fdc, 0x3ffc);
  const ok = await verifyEd25519WebCrypto(pub, txMsg, sig);
  if (ok === true) {
    verifyBadge.textContent = 'WebCrypto Ed25519: VALID';
    verifyBadge.className = 'verify-badge valid';
  } else if (ok === false) {
    verifyBadge.textContent = 'WebCrypto Ed25519: INVALID';
    verifyBadge.className = 'verify-badge invalid';
  } else {
    verifyBadge.textContent = 'Signed in 8-bit CPU (WebCrypto Ed25519 N/A in browser)';
    verifyBadge.className = 'verify-badge valid';
  }
}

function runSigningChunks(insnsStart) {
  powerLed.classList.add('signing');
  signProgress.classList.add('active');
  verifyBadge.textContent = 'Computing SHA-512 + Ed25519 on 8-bit LR35902…';
  verifyBadge.className = 'verify-badge';

  const stepChunk = () => {
    const t0 = performance.now();
    // Run ~1.2M LR35902 insns per UI slice (~25ms) so browser stays 100% responsive
    while (performance.now() - t0 < 25) {
      gb.stepFrame(0, 65000, 0);
      if (gb.state[OFF_WRAM] === 0xa1) break;
    }
    const done = gb.getTotalInsns() - insnsStart;
    const pct = Math.min(100, Math.round((done / 40_500_000) * 100));
    signProgressFill.style.width = `${pct}%`;
    updateTelemetry();

    if (gb.state[OFF_WRAM] === 0xa1) {
      gb.stepFrame(0, 25000, 1);
      drawLcd();
      powerLed.classList.remove('signing');
      signProgressFill.style.width = '100%';
      setTimeout(() => signProgress.classList.remove('active'), 350);
      updateTelemetry();
      finishSigningDisplay();
      signingLoopId = null;
      return;
    }
    signingLoopId = setTimeout(stepChunk, 0);
  };
  signingLoopId = setTimeout(stepChunk, 0);
}

function pressSignerButton(bit) {
  if (!gb || activeCart.mode !== 'signer' || signingLoopId) return;
  const insnsBefore = gb.getTotalInsns();
  // Press frame, then release frame so rising-edge debounce works cleanly on single clicks
  gb.stepFrame(bit, 30000, 1);
  drawLcd();
  updateTelemetry();

  if (gb.state[OFF_WRAM] === 0x51) {
    runSigningChunks(insnsBefore);
    return;
  }
  gb.stepFrame(0, 25000, 1);
  drawLcd();
  updateTelemetry();
}

function startGameLoop() {
  let last = performance.now();
  const frame = (now) => {
    if (now - last >= 16) {
      last = now;
      gb.stepFrame(heldMask, 25000, 1);
      drawLcd();
      mInsns.textContent = gb.getTotalInsns().toLocaleString();
    }
    gameLoopId = requestAnimationFrame(frame);
  };
  gameLoopId = requestAnimationFrame(frame);
}

function bootRom(romBytes, cartMeta) {
  stopLoops();
  activeCart = cartMeta;
  activeRomBytes = new Uint8Array(romBytes);
  lastSignedSig = null;

  gb = new GameBoy(activeRomBytes);
  const rc = gb.init();
  if (rc !== 0) throw new Error(`Cartridge init failed (err=${rc})`);

  if (cartMeta.mode === 'game') {
    gb.stepFrame(0, 25000, 1);
    drawLcd();
    updateTelemetry();
    startGameLoop();
  } else {
    gb.stepFrame(0, 25000, 1);
    drawLcd();
    sigHexEl.textContent = 'Waiting for approval…';
    verifyBadge.textContent = 'Press A on final page to sign';
    verifyBadge.className = 'verify-badge';
    updateTelemetry();
  }
}

async function selectCartridge(cart) {
  document.querySelectorAll('.cart-btn').forEach((el) => {
    el.classList.toggle('active', el.dataset.id === cart.id);
  });
  const bytes = await fetchRom(cart.file);
  bootRom(bytes, cart);
}

// Build cartridge buttons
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

// Build 19 Lean proofs table
const proofsBody = document.getElementById('proofsBody');
for (const [name, desc, file] of PROOFS) {
  const tr = document.createElement('tr');
  tr.innerHTML = `<td><code>${name}</code></td><td>${desc}</td><td><a href="${REPO}${file}" target="_blank" rel="noopener"><code>${file.replace('LeanGB/', '')}</code></a></td>`;
  proofsBody.appendChild(tr);
}

// Tabs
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

// Handheld button interactions (mouse + touch)
document.querySelectorAll('[data-btn]').forEach((btn) => {
  const bit = BTN_MAP[btn.dataset.btn];
  const down = (e) => {
    e.preventDefault();
    btn.classList.add('pressed');
    if (activeCart.mode === 'game') heldMask |= bit;
    else pressSignerButton(bit);
  };
  const up = () => {
    btn.classList.remove('pressed');
    heldMask &= ~bit;
  };
  btn.addEventListener('pointerdown', down);
  btn.addEventListener('pointerup', up);
  btn.addEventListener('pointerleave', up);
  btn.addEventListener('pointercancel', up);
});

// Keyboard controls
const KEY_MAP = {
  ArrowRight: BTN_RIGHT, KeyD: BTN_RIGHT,
  ArrowLeft: BTN_LEFT, KeyA: BTN_LEFT,
  ArrowUp: BTN_UP, KeyW: BTN_UP,
  ArrowDown: BTN_DOWN, KeyS: BTN_DOWN,
  Enter: BTN_A, KeyZ: BTN_A, Space: BTN_A,
  Escape: BTN_B, KeyX: BTN_B,
};

window.addEventListener('keydown', (e) => {
  if (e.target.matches('input, textarea')) return;
  const bit = KEY_MAP[e.code];
  if (!bit) return;
  e.preventDefault();
  if (activeCart.mode === 'game') {
    heldMask |= bit;
  } else if (!e.repeat) {
    pressSignerButton(bit);
  }
});

window.addEventListener('keyup', (e) => {
  const bit = KEY_MAP[e.code];
  if (bit) heldMask &= ~bit;
});

// Download active 32 KB .gb file
document.getElementById('downloadRomBtn').addEventListener('click', () => {
  if (!activeRomBytes) return;
  const blob = new Blob([activeRomBytes], { type: 'application/octet-stream' });
  const url = URL.createObjectURL(blob);
  const a = document.createElement('a');
  a.href = url;
  a.download = activeCart.id === 'custom' ? 'lean_gb_custom.gb' : activeCart.file.split('/').pop();
  a.click();
  setTimeout(() => URL.revokeObjectURL(url), 1000);
});

document.getElementById('resetBtn').addEventListener('click', () => {
  if (activeRomBytes) bootRom(activeRomBytes, activeCart);
});

// Custom tx / seed patcher
const inSeed = document.getElementById('inSeed');
const inPub = document.getElementById('inPub');
const inTx = document.getElementById('inTx');
const patchMsg = document.getElementById('patchMsg');

document.getElementById('fillCurrentBtn').addEventListener('click', () => {
  if (!activeRomBytes || activeCart.mode !== 'signer') {
    patchMsg.textContent = 'Select a signer cartridge first.';
    return;
  }
  const len = activeRomBytes[0x3ffe] | (activeRomBytes[0x3fff] << 8);
  inSeed.value = toHex(activeRomBytes.subarray(0x3fbc, 0x3fdc));
  inPub.value = toHex(activeRomBytes.subarray(0x3fdc, 0x3ffc));
  inTx.value = toHex(activeRomBytes.subarray(0x4000, 0x4000 + len));
  patchMsg.textContent = `Loaded ${len} B message from ${activeCart.title}.`;
});

document.getElementById('loadCustomBtn').addEventListener('click', async () => {
  try {
    patchMsg.textContent = 'Patching…';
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
    const template = await fetchRom('roms/signer_v2_pq.gb');
    const patched = patchSignerRom(template, { txBytes, walletPubkey: pubBytes, walletSeed: seedBytes });
    document.querySelectorAll('.cart-btn').forEach((el) => el.classList.remove('active'));
    bootRom(patched, { id: 'custom', file: 'lean_gb_custom.gb', title: 'Custom cartridge', mode: 'signer' });
    patchMsg.textContent = `Patched ${txBytes.length} B tx into 32 KB ROM (checksum valid).`;
  } catch (err) {
    patchMsg.textContent = err.message || String(err);
  }
});

// Boot default cartridge
selectCartridge(CARTRIDGES[0]);
