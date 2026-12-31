/**
 * Pure zero-dependency Solana JSON-RPC + Legacy Transaction + WebCrypto Ed25519 client
 * for executing emulator/build/gameboy.so LIVE on Solana validators.
 *
 * ZERO local Game Boy CPU or PPU emulation lives in this file:
 * every pixel rendered on the 3D ModRetro Chromatic comes directly from
 * Solana `simulateTransaction` or on-chain `sendTransaction` + `getAccountInfo`.
 */

export const SYSTEM_PROGRAM_ID = '11111111111111111111111111111111';
export const COMPUTE_BUDGET_ID = 'ComputeBudget111111111111111111111111111111';

export const STATE_SIZE = 22560;
export const ROM_SIZE = 32768;

export const OFF_FRAME_COUNT = 48;
export const OFF_TOTAL_INSNS = 56;
export const OFF_LAST_INSNS = 72;
export const OFF_INITIALIZED = 77;
export const OFF_WRAM = 8320;
export const OFF_SIG = OFF_WRAM + 0x100; // 0xC100..0xC13F (64 B Ed25519 signature)
export const OFF_FB = 16800;
export const FB_SIZE = 5760;

export const IX_INIT = 0;
export const IX_WRITE_ROM_CHUNK = 1;
export const IX_STEP_FRAME = 2;
export const IX_CLOSE_ACCT = 3;

export const BTN_RIGHT = 0x01;
export const BTN_LEFT = 0x02;
export const BTN_UP = 0x04;
export const BTN_DOWN = 0x08;
export const BTN_A = 0x10;
export const BTN_B = 0x20;
export const BTN_SELECT = 0x40;
export const BTN_START = 0x80;

// ModRetro Chromatic backlit IPS 4-shade palettes (maps Solana's 2bpp framebuffer directly)
// Shade 0 = obsidian bg, Shade 1 = subtle hairline chrome, Shade 2 = solid accent pill/banner, Shade 3 = crisp IPS white
const CHROMATIC_PALETTES = {
  violet: [
    [0x11, 0x10, 0x18], // #111018 deep obsidian
    [0x3e, 0x37, 0x58], // #3e3758 muted slate-violet hairline
    [0x86, 0x62, 0xc0], // #8662c0 ModRetro lavender-violet banner/pill
    [0xf4, 0xf2, 0xfa], // #f4f2fa crisp backlit IPS white
  ],
  danger: [
    [0x15, 0x0f, 0x13], // #150f13 dark crimson-obsidian
    [0x4c, 0x2c, 0x38], // #4c2c38 muted rose hairline
    [0xc9, 0x33, 0x47], // #c93347 vivid alert crimson banner/pill
    [0xfa, 0xf2, 0xf4], // #faf2f4 crisp alert white
  ],
  signed: [
    [0x0e, 0x15, 0x13], // #0e1513 dark emerald-obsidian
    [0x28, 0x4a, 0x3d], // #284a3d muted emerald hairline
    [0x1f, 0x9d, 0x6b], // #1f9d6b verified emerald banner/pill
    [0xf1, 0xfa, 0xf6], // #f1faf6 crisp white
  ],
  game: [
    [0x10, 0x0f, 0x19], // #100f19 deep space
    [0x4b, 0x3d, 0x7a], // #4b3d7a nebula violet
    [0x9a, 0x78, 0xdf], // #9a78df bright ModRetro lavender
    [0xf5, 0xf3, 0xff], // #f5f3ff crisp phosphor white
  ],
};

// ---------------------------------------------------------------------------
// Base58 / Base64 / Binary helpers
// ---------------------------------------------------------------------------
const B58_ALPHABET = '123456789ABCDEFGHJKLMNPQRSTUVWXYZabcdefghijkmnopqrstuvwxyz';
const B58_MAP = new Int16Array(128).fill(-1);
for (let i = 0; i < B58_ALPHABET.length; i++) B58_MAP[B58_ALPHABET.charCodeAt(i)] = i;

export function b58encode(bytes) {
  if (!bytes.length) return '';
  const digits = [0];
  for (let i = 0; i < bytes.length; i++) {
    let carry = bytes[i];
    for (let j = 0; j < digits.length; j++) {
      carry += digits[j] << 8;
      digits[j] = carry % 58;
      carry = (carry / 58) | 0;
    }
    while (carry > 0) {
      digits.push(carry % 58);
      carry = (carry / 58) | 0;
    }
  }
  let out = '';
  for (let i = 0; i < bytes.length && bytes[i] === 0; i++) out += '1';
  for (let i = digits.length - 1; i >= 0; i--) out += B58_ALPHABET[digits[i]];
  return out;
}

export function b58decode(str) {
  if (!str) return new Uint8Array(0);
  const bytes = [];
  for (let i = 0; i < str.length; i++) {
    const c = str.charCodeAt(i);
    const val = c < 128 ? B58_MAP[c] : -1;
    if (val < 0) throw new Error(`Invalid base58 character: ${str[i]}`);
    let carry = val;
    for (let j = 0; j < bytes.length; j++) {
      carry += bytes[j] * 58;
      bytes[j] = carry & 0xff;
      carry >>= 8;
    }
    while (carry > 0) {
      bytes.push(carry & 0xff);
      carry >>= 8;
    }
  }
  let zeros = 0;
  while (zeros < str.length && str[zeros] === '1') zeros++;
  const out = new Uint8Array(zeros + bytes.length);
  for (let i = 0; i < bytes.length; i++) out[zeros + i] = bytes[bytes.length - 1 - i];
  return out;
}

export function toBase64(bytes) {
  let bin = '';
  const chunk = 0x8000;
  for (let i = 0; i < bytes.length; i += chunk) {
    bin += String.fromCharCode(...bytes.subarray(i, i + chunk));
  }
  return btoa(bin);
}

export function fromBase64(b64) {
  const bin = atob(b64);
  const out = new Uint8Array(bin.length);
  for (let i = 0; i < bin.length; i++) out[i] = bin.charCodeAt(i);
  return out;
}

export function concat(...parts) {
  let len = 0;
  for (const p of parts) len += p.length;
  const out = new Uint8Array(len);
  let o = 0;
  for (const p of parts) { out.set(p, o); o += p.length; }
  return out;
}

function u16le(n) {
  return new Uint8Array([n & 0xff, (n >> 8) & 0xff]);
}

function u32le(n) {
  const b = new Uint8Array(4);
  new DataView(b.buffer).setUint32(0, n >>> 0, true);
  return b;
}

function u64le(n) {
  const b = new Uint8Array(8);
  new DataView(b.buffer).setBigUint64(0, BigInt(n), true);
  return b;
}

function encodeShortVec(len) {
  const out = [];
  let rem = len;
  while (true) {
    let elem = rem & 0x7f;
    rem >>= 7;
    if (rem === 0) { out.push(elem); break; }
    out.push(elem | 0x80);
  }
  return new Uint8Array(out);
}

// ---------------------------------------------------------------------------
// StateAcct binary parser + 2bpp framebuffer unpacker (display only)
// ---------------------------------------------------------------------------
export function parseStateAccount(buf) {
  if (!buf || buf.length < STATE_SIZE) {
    throw new Error(`Invalid StateAcct length: ${buf ? buf.length : 0} (expected ${STATE_SIZE})`);
  }
  const dv = new DataView(buf.buffer, buf.byteOffset, buf.byteLength);
  return {
    raw: buf,
    frameCount: Number(dv.getBigUint64(OFF_FRAME_COUNT, true)),
    totalInsns: Number(dv.getBigUint64(OFF_TOTAL_INSNS, true)),
    lastInsns: dv.getUint32(OFF_LAST_INSNS, true),
    initialized: buf[OFF_INITIALIZED],
    wram: buf.subarray(OFF_WRAM, OFF_WRAM + 96),
    sig: buf.subarray(OFF_SIG, OFF_SIG + 64),
    fb: buf.subarray(OFF_FB, OFF_FB + FB_SIZE),
  };
}

/**
 * Render Solana's 160x144 2bpp framebuffer onto a 3x (480x432) ModRetro Chromatic IPS canvas
 * with an authentic subtle IPS pixel grid (display-only, zero local emulation).
 */
export function renderFbToRgba(fb, rgbaOut, { theme = 'violet', scale = 3 } = {}) {
  const pal = CHROMATIC_PALETTES[theme] || CHROMATIC_PALETTES.violet;
  const W = 160;
  const outW = W * scale;
  for (let y = 0; y < 144; y++) {
    const rowOff = y * 40;
    for (let bx = 0; bx < 40; bx++) {
      const byte = fb[rowOff + bx];
      const baseX = bx * 4;
      for (let bit = 0; bit < 4; bit++) {
        const shade = (byte >> (6 - bit * 2)) & 3;
        const c = pal[shade];
        const px = (baseX + bit) * scale;
        const py = y * scale;
        for (let dy = 0; dy < scale; dy++) {
          const dimY = scale >= 3 && dy === scale - 1 ? 0.88 : 1.0;
          const rowStart = ((py + dy) * outW + px) * 4;
          for (let dx = 0; dx < scale; dx++) {
            const dim = scale >= 3 && dx === scale - 1 ? dimY * 0.90 : dimY;
            const o = rowStart + dx * 4;
            rgbaOut[o] = (c[0] * dim) | 0;
            rgbaOut[o + 1] = (c[1] * dim) | 0;
            rgbaOut[o + 2] = (c[2] * dim) | 0;
            rgbaOut[o + 3] = 255;
          }
        }
      }
    }
  }
}

// ---------------------------------------------------------------------------
// Cartridge ROM patcher (only writes tx/seed/pubkey + Nintendo header checksum)
// ---------------------------------------------------------------------------
export function patchSignerRom(templateRom, { txBytes, walletPubkey, walletSeed }) {
  const rom = new Uint8Array(templateRom);
  if (rom.length !== ROM_SIZE) throw new Error('Expected 32,768 B ROM');
  if (txBytes.length === 0 || txBytes.length > 4096) throw new Error('Transaction must be 1..4096 bytes');
  if (walletPubkey.length !== 32) throw new Error('Wallet pubkey must be 32 bytes');
  if (walletSeed && walletSeed.length !== 32) throw new Error('Wallet seed must be 32 bytes');

  if (walletSeed) rom.set(walletSeed, 0x3fbc);
  rom.set(walletPubkey, 0x3fdc);
  rom[0x3ffe] = txBytes.length & 0xff;
  rom[0x3fff] = (txBytes.length >> 8) & 0xff;
  rom.fill(0, 0x4000, 0x5000);
  rom.set(txBytes, 0x4000);

  let chk = 0;
  for (let a = 0x0134; a < 0x014d; a++) chk = (chk - rom[a] - 1) & 0xff;
  rom[0x014d] = chk;

  let g = 0;
  for (let i = 0; i < rom.length; i++) {
    if (i !== 0x014e && i !== 0x014f) g = (g + rom[i]) & 0xffff;
  }
  rom[0x014e] = (g >> 8) & 0xff;
  rom[0x014f] = g & 0xff;
  return rom;
}

// ---------------------------------------------------------------------------
// Solana Instruction Builders
// ---------------------------------------------------------------------------
export function setComputeUnitLimitIx(units) {
  return {
    programId: COMPUTE_BUDGET_ID,
    keys: [],
    data: concat(new Uint8Array([2]), u32le(units)),
  };
}

export function createAccountIx(payerPubkey, newAcctPubkey, lamports, space, ownerPubkey) {
  return {
    programId: SYSTEM_PROGRAM_ID,
    keys: [
      { pubkey: payerPubkey, isSigner: true, isWritable: true },
      { pubkey: newAcctPubkey, isSigner: true, isWritable: true },
    ],
    data: concat(u32le(0), u64le(lamports), u64le(space), b58decode(ownerPubkey)),
  };
}

export function transferSolIx(fromPubkey, toPubkey, lamports) {
  return {
    programId: SYSTEM_PROGRAM_ID,
    keys: [
      { pubkey: fromPubkey, isSigner: true, isWritable: true },
      { pubkey: toPubkey, isSigner: false, isWritable: true },
    ],
    data: concat(u32le(2), u64le(lamports)),
  };
}

export function initIx(programId, romPubkey, statePubkey) {
  return {
    programId,
    keys: [
      { pubkey: romPubkey, isSigner: false, isWritable: false },
      { pubkey: statePubkey, isSigner: false, isWritable: true },
    ],
    data: new Uint8Array([IX_INIT]),
  };
}

export function writeRomChunkIx(programId, romPubkey, offset, chunkBytes) {
  return {
    programId,
    keys: [{ pubkey: romPubkey, isSigner: true, isWritable: true }],
    data: concat(new Uint8Array([IX_WRITE_ROM_CHUNK]), u32le(offset), chunkBytes),
  };
}

export function stepFrameIx(programId, romPubkey, statePubkey, joypadMask, maxInsns = 25000, renderPpu = 1) {
  return {
    programId,
    keys: [
      { pubkey: romPubkey, isSigner: false, isWritable: false },
      { pubkey: statePubkey, isSigner: false, isWritable: true },
    ],
    data: concat(
      new Uint8Array([IX_STEP_FRAME, joypadMask & 0xff]),
      u16le(maxInsns),
      new Uint8Array([renderPpu & 0xff]),
    ),
  };
}

export function closeAcctIx(programId, targetPubkey, destPubkey) {
  return {
    programId,
    keys: [
      { pubkey: targetPubkey, isSigner: true, isWritable: true },
      { pubkey: destPubkey, isSigner: false, isWritable: true },
    ],
    data: new Uint8Array([IX_CLOSE_ACCT]),
  };
}

// ---------------------------------------------------------------------------
// Solana Legacy Message Compiler & WebCrypto Ed25519 Keypairs
// ---------------------------------------------------------------------------
export function compileLegacyMessage(feePayerPubkey, recentBlockhashB58, instructions) {
  const metaMap = new Map();
  const touch = (pubkey, isSigner, isWritable) => {
    const cur = metaMap.get(pubkey);
    if (!cur) {
      metaMap.set(pubkey, { pubkey, isSigner: Boolean(isSigner), isWritable: Boolean(isWritable) });
    } else {
      cur.isSigner = cur.isSigner || Boolean(isSigner);
      cur.isWritable = cur.isWritable || Boolean(isWritable);
    }
  };

  touch(feePayerPubkey, true, true);
  for (const ix of instructions) {
    touch(ix.programId, false, false);
    for (const k of ix.keys) touch(k.pubkey, k.isSigner, k.isWritable);
  }

  const others = [...metaMap.values()].filter((m) => m.pubkey !== feePayerPubkey);
  const rank = (m) => (m.isSigner ? (m.isWritable ? 0 : 1) : (m.isWritable ? 2 : 3));
  others.sort((a, b) => rank(a) - rank(b) || (a.pubkey < b.pubkey ? -1 : a.pubkey > b.pubkey ? 1 : 0));

  const accounts = [metaMap.get(feePayerPubkey), ...others];
  const indexOf = new Map(accounts.map((a, idx) => [a.pubkey, idx]));

  let numRequiredSignatures = 0;
  let numReadonlySigned = 0;
  let numReadonlyUnsigned = 0;
  for (const a of accounts) {
    if (a.isSigner) {
      numRequiredSignatures++;
      if (!a.isWritable) numReadonlySigned++;
    } else if (!a.isWritable) {
      numReadonlyUnsigned++;
    }
  }

  const parts = [
    new Uint8Array([numRequiredSignatures, numReadonlySigned, numReadonlyUnsigned]),
    encodeShortVec(accounts.length),
    ...accounts.map((a) => {
      const raw = b58decode(a.pubkey);
      if (raw.length !== 32) throw new Error(`Bad pubkey length for ${a.pubkey}`);
      return raw;
    }),
    b58decode(recentBlockhashB58),
    encodeShortVec(instructions.length),
  ];

  for (const ix of instructions) {
    parts.push(new Uint8Array([indexOf.get(ix.programId)]));
    parts.push(encodeShortVec(ix.keys.length));
    parts.push(new Uint8Array(ix.keys.map((k) => indexOf.get(k.pubkey))));
    parts.push(encodeShortVec(ix.data.length));
    parts.push(ix.data);
  }

  return {
    messageBytes: concat(...parts),
    signerPubkeys: accounts.slice(0, numRequiredSignatures).map((a) => a.pubkey),
  };
}

function jwkXToPubkeyBytes(xB64Url) {
  let b64 = xB64Url.replace(/-/g, '+').replace(/_/g, '/');
  while (b64.length % 4 !== 0) b64 += '=';
  return fromBase64(b64);
}

export async function generateKeypair() {
  const kp = await crypto.subtle.generateKey({ name: 'Ed25519' }, true, ['sign', 'verify']);
  const jwk = await crypto.subtle.exportKey('jwk', kp.privateKey);
  const pubBytes = jwkXToPubkeyBytes(jwk.x);
  return {
    pubkey: b58encode(pubBytes),
    pubBytes,
    privateKey: kp.privateKey,
    jwk,
  };
}

export async function importKeypairFromJwk(jwk) {
  const privateKey = await crypto.subtle.importKey('jwk', jwk, { name: 'Ed25519' }, true, ['sign']);
  const pubBytes = jwkXToPubkeyBytes(jwk.x);
  return {
    pubkey: b58encode(pubBytes),
    pubBytes,
    privateKey,
    jwk,
  };
}

export async function signLegacyTx(feePayerKp, extraSignerKps, recentBlockhashB58, instructions) {
  const { messageBytes, signerPubkeys } = compileLegacyMessage(feePayerKp.pubkey, recentBlockhashB58, instructions);
  const kpMap = new Map([[feePayerKp.pubkey, feePayerKp]]);
  for (const kp of extraSignerKps) kpMap.set(kp.pubkey, kp);

  const sigParts = [encodeShortVec(signerPubkeys.length)];
  let firstSig = null;
  for (const pk of signerPubkeys) {
    const kp = kpMap.get(pk);
    if (!kp) throw new Error(`Missing signer keypair for ${pk}`);
    const sigBuf = new Uint8Array(await crypto.subtle.sign('Ed25519', kp.privateKey, messageBytes));
    if (!firstSig) firstSig = sigBuf;
    sigParts.push(sigBuf);
  }
  const wire = concat(...sigParts, messageBytes);
  return {
    wire,
    b64: toBase64(wire),
    signature: b58encode(firstSig),
  };
}

export function buildUnsignedSimTxB64(feePayerPubkey, instructions) {
  const dummyBh = '11111111111111111111111111111111';
  const { messageBytes, signerPubkeys } = compileLegacyMessage(feePayerPubkey, dummyBh, instructions);
  const sigParts = [encodeShortVec(signerPubkeys.length)];
  for (let i = 0; i < signerPubkeys.length; i++) sigParts.push(new Uint8Array(64));
  return toBase64(concat(...sigParts, messageBytes));
}

// ---------------------------------------------------------------------------
// Browser Wallet Discovery (Phantom / Solflare / Backpack)
// ---------------------------------------------------------------------------
export function detectBrowserWallet() {
  if (window.phantom?.solana?.isPhantom) return { name: 'Phantom', provider: window.phantom.solana };
  if (window.solflare?.isSolflare) return { name: 'Solflare', provider: window.solflare };
  if (window.backpack?.solana) return { name: 'Backpack', provider: window.backpack.solana };
  if (window.solana) return { name: window.solana.isPhantom ? 'Phantom' : 'Solana Wallet', provider: window.solana };
  return null;
}

// ---------------------------------------------------------------------------
// Solana JSON-RPC Client
// ---------------------------------------------------------------------------
export class SolanaRpc {
  constructor(url) {
    this.url = url;
    this._id = 1;
  }

  async call(method, params = []) {
    let lastErr;
    for (let attempt = 0; attempt < 3; attempt++) {
      try {
        const res = await fetch(this.url, {
          method: 'POST',
          headers: { 'Content-Type': 'application/json' },
          body: JSON.stringify({ jsonrpc: '2.0', id: this._id++, method, params }),
        });
        if (!res.ok) throw new Error(`RPC HTTP ${res.status}`);
        const json = await res.json();
        if (json.error) throw new Error(`RPC ${method}: ${json.error.message || JSON.stringify(json.error)}`);
        return json.result;
      } catch (err) {
        lastErr = err;
        if (attempt < 2) await new Promise((r) => setTimeout(r, 250 * (attempt + 1)));
      }
    }
    throw lastErr;
  }

  async getSlot() {
    return this.call('getSlot', [{ commitment: 'confirmed' }]);
  }

  async getBalance(pubkey) {
    const r = await this.call('getBalance', [pubkey, { commitment: 'confirmed' }]);
    return r.value;
  }

  async getMinimumBalanceForRentExemption(space) {
    return this.call('getMinimumBalanceForRentExemption', [space]);
  }

  async getLatestBlockhash() {
    const r = await this.call('getLatestBlockhash', [{ commitment: 'confirmed' }]);
    return r.value.blockhash;
  }

  async getAccountBytes(pubkey) {
    const r = await this.call('getAccountInfo', [pubkey, { encoding: 'base64', commitment: 'confirmed' }]);
    if (!r || !r.value) return null;
    return fromBase64(r.value.data[0]);
  }

  async requestAirdrop(pubkey, lamports) {
    return this.call('requestAirdrop', [pubkey, lamports]);
  }

  async simulateState(feePayerPubkey, statePubkey, instructions, cuLimit = 1_400_000) {
    const ixs = cuLimit ? [setComputeUnitLimitIx(cuLimit), ...instructions] : instructions;
    const b64 = buildUnsignedSimTxB64(feePayerPubkey, ixs);
    const res = await this.call('simulateTransaction', [
      b64,
      {
        encoding: 'base64',
        sigVerify: false,
        replaceRecentBlockhash: true,
        commitment: 'confirmed',
        accounts: { encoding: 'base64', addresses: [statePubkey] },
      },
    ]);
    const val = res.value;
    if (val.err) {
      const logTail = (val.logs || []).slice(-4).join(' | ');
      throw new Error(`Solana simulate error: ${JSON.stringify(val.err)}${logTail ? ` (${logTail})` : ''}`);
    }
    const acct = val.accounts && val.accounts[0];
    if (!acct || !acct.data) throw new Error('Solana RPC did not return post-simulation StateAcct');
    return {
      slot: res.context?.slot ?? 0,
      unitsConsumed: Number(val.unitsConsumed || 0),
      logs: val.logs || [],
      state: parseStateAccount(fromBase64(acct.data[0])),
    };
  }

  async sendAndConfirm(feePayerKp, extraSigners, instructions, { cuLimit = 400_000, skipPreflight = false } = {}) {
    const bh = await this.getLatestBlockhash();
    const ixs = cuLimit ? [setComputeUnitLimitIx(cuLimit), ...instructions] : instructions;
    const { b64, signature } = await signLegacyTx(feePayerKp, extraSigners, bh, ixs);
    const sig = await this.call('sendTransaction', [
      b64,
      { encoding: 'base64', skipPreflight, preflightCommitment: 'confirmed' },
    ]);
    await this.confirmSignatures([sig]);
    return sig || signature;
  }

  async confirmSignatures(sigs, timeoutMs = 45000) {
    const start = Date.now();
    while (Date.now() - start < timeoutMs) {
      const r = await this.call('getSignatureStatuses', [sigs]);
      let allDone = true;
      for (let i = 0; i < sigs.length; i++) {
        const v = r.value[i];
        if (!v || (v.confirmationStatus !== 'confirmed' && v.confirmationStatus !== 'finalized')) {
          allDone = false;
          break;
        }
        if (v.err) throw new Error(`Tx ${sigs[i]} failed: ${JSON.stringify(v.err)}`);
      }
      if (allDone) return;
      await new Promise((res) => setTimeout(res, 400));
    }
    throw new Error('Timed out waiting for Solana confirmation');
  }
}
