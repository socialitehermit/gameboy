#!/usr/bin/env node
/**
 * Provision persistent 8,192 B compact (Zero-RLE) StateAcct pool accounts for the
 * Competes... sponsored Mainnet arcade and print a ready-to-run D1 SQL seed for `pool_slots`.
 *
 * Env:
 *   RPC_URL                 Solana JSON-RPC URL (required)
 *   PAYER_PATH              Competes... sponsor keypair JSON; funds + owns every pool slot
 *                           (alias: SPONSOR_KEYPAIR_PATH) (required)
 *   PROGRAM_ID              gameboy.so program ID (default: GameBoyCabB2d46jYHJtLF9njCQjzHFNd2KDZzEXBTwv)
 *   TETRIS_ROM              pinned Tetris RomAcct pubkey (default: 5kXQHvdejMopY7P84RjdgZo8VdDCNPxZmCN8EWRqa1bu)
 *   POOL_SIZE               number of slots to provision (default: 6)
 *   SLOT_BYTES              StateAcct size for newly created slots: 8192 (default, compact
 *                           Zero-RLE, ~0.0216 SOL rent) or 22560 (full, ~0.0585 SOL rent).
 *                           Existing accounts of either size are accepted and reused.
 *   POOL_KEYPAIR_DIR        persistent directory for slot_0.keypair.json .. slot_{N-1}.keypair.json
 *                           (alias: POOL_DIR). REQUIRED for any non-local RPC so the rent
 *                           locked in every StateAcct stays recoverable. Defaults to
 *                           <repo>/.pool-keypairs for localhost/127.0.0.1 only.
 *   POOL_SEED_OUT           optional file path to also write the D1 SQL seed to
 *   SPONSOR_PUBKEY          expected payer address on non-local RPC
 *                           (default: Competes2zprAMzXTGK5m8UG7pC9Cx5pGUJTfHgUNhcA)
 *   ALLOW_NON_SPONSOR_PAYER set to 1 to permit a different payer on non-local RPC
 *
 * Each slot: System CreateAccount(SLOT_BYTES, owner = PROGRAM_ID) if missing, then the
 * 3-account IX_INIT(TETRIS_ROM, slot, sponsor) that pins the ROM pubkey and locks the
 * slot authority (OFF_AUTH_16) to the sponsor wallet. Re-running is safe: existing
 * 8,192 B or 22,560 B accounts are reused and re-initialized to a fresh Tetris boot state.
 */
import {
  createSolanaRpc, createKeyPairSignerFromBytes, pipe,
  createTransactionMessage, setTransactionMessageFeePayerSigner,
  setTransactionMessageLifetimeUsingBlockhash, appendTransactionMessageInstructions,
  getBase64EncodedWireTransaction, signTransactionMessageWithSigners,
  address, getAddressEncoder, AccountRole,
} from '@solana/kit';
import crypto from 'node:crypto';
import fs from 'node:fs';
import path from 'node:path';
import { fileURLToPath } from 'node:url';

const DEFAULT_PROGRAM_ID = 'GameBoyCabB2d46jYHJtLF9njCQjzHFNd2KDZzEXBTwv';
const DEFAULT_TETRIS_ROM = '5kXQHvdejMopY7P84RjdgZo8VdDCNPxZmCN8EWRqa1bu';
const DEFAULT_SPONSOR_PUBKEY = 'Competes2zprAMzXTGK5m8UG7pC9Cx5pGUJTfHgUNhcA';
const STATE_SIZE = 22560n;
const COMPACT_STATE_SIZE = 8192n;
const SLOT_BYTES = BigInt(process.env.SLOT_BYTES || '8192');
const IX_INIT = 0;
const SYSTEM = '11111111111111111111111111111111';
const COMPUTE_BUDGET = 'ComputeBudget111111111111111111111111111111';

const ROOT = path.resolve(path.dirname(fileURLToPath(import.meta.url)), '..');
const RPC_URL = (process.env.RPC_URL || '').trim();
const PAYER_PATH = (process.env.PAYER_PATH || process.env.SPONSOR_KEYPAIR_PATH || '').trim();
const PROGRAM_ID = (process.env.PROGRAM_ID || DEFAULT_PROGRAM_ID).trim();
const TETRIS_ROM = (process.env.TETRIS_ROM || process.env.TETRIS_ROM_PUBKEY || DEFAULT_TETRIS_ROM).trim();
const POOL_SIZE = Number(process.env.POOL_SIZE || '6');
const EXPECTED_SPONSOR = (process.env.SPONSOR_PUBKEY || DEFAULT_SPONSOR_PUBKEY).trim();
const IS_LOCAL = /^https?:\/\/(localhost|127\.0\.0\.1|\[::1\])(?::|\/|$)/.test(RPC_URL);
const POOL_DIR = (process.env.POOL_KEYPAIR_DIR || process.env.POOL_DIR || (IS_LOCAL ? path.join(ROOT, '.pool-keypairs') : '')).trim();
const POOL_SEED_OUT = (process.env.POOL_SEED_OUT || '').trim();

if (!RPC_URL) throw new Error('Set RPC_URL to a Solana JSON-RPC endpoint');
if (!PAYER_PATH) throw new Error('Set PAYER_PATH (or SPONSOR_KEYPAIR_PATH) to the sponsor keypair JSON');
if (!Number.isInteger(POOL_SIZE) || POOL_SIZE < 1 || POOL_SIZE > 64) {
  throw new Error(`POOL_SIZE must be an integer in 1..64 (got ${process.env.POOL_SIZE})`);
}
if (SLOT_BYTES !== COMPACT_STATE_SIZE && SLOT_BYTES !== STATE_SIZE) {
  throw new Error(`SLOT_BYTES must be 8192 (compact Zero-RLE) or 22560 (full), got ${SLOT_BYTES}`);
}
if (!POOL_DIR) {
  throw new Error(
    'Refusing to create unrecoverable rent-bearing pool keypairs: set POOL_KEYPAIR_DIR (or POOL_DIR) '
    + 'to a persistent directory outside the repository',
  );
}

const rpc = createSolanaRpc(RPC_URL);
const addrEnc = getAddressEncoder();
const programAddr = address(PROGRAM_ID);
const tetrisRomAddr = address(TETRIS_ROM);

const sleep = (ms) => new Promise((r) => setTimeout(r, ms));
const safeJson = (v) => JSON.stringify(v, (_, x) => (typeof x === 'bigint' ? x.toString() : x));

function concat(...parts) {
  const out = new Uint8Array(parts.reduce((a, b) => a + b.length, 0));
  let o = 0;
  for (const p of parts) { out.set(p, o); o += p.length; }
  return out;
}
function u32le(n) { const b = new Uint8Array(4); new DataView(b.buffer).setUint32(0, n >>> 0, true); return b; }
function u64le(n) { const b = new Uint8Array(8); new DataView(b.buffer).setBigUint64(0, BigInt(n), true); return b; }

function setComputeUnitLimitIx(units) {
  return { programAddress: address(COMPUTE_BUDGET), accounts: [], data: concat(new Uint8Array([2]), u32le(units)) };
}

function createAccountIx(payerSigner, newAcctSigner, lamports, space, ownerAddr) {
  return {
    programAddress: address(SYSTEM),
    accounts: [
      { address: payerSigner.address, role: AccountRole.WRITABLE_SIGNER, signer: payerSigner },
      { address: newAcctSigner.address, role: AccountRole.WRITABLE_SIGNER, signer: newAcctSigner },
    ],
    data: concat(u32le(0), u64le(lamports), u64le(space), addrEnc.encode(ownerAddr)),
  };
}

/** 3-account IX_INIT: [rom readonly, state writable, sponsor signer readonly]; data [0x00]. */
function initIx(progAddr, romAddr, stateAddr, sponsorSigner) {
  return {
    programAddress: progAddr,
    accounts: [
      { address: romAddr, role: AccountRole.READONLY },
      { address: stateAddr, role: AccountRole.WRITABLE },
      { address: sponsorSigner.address, role: AccountRole.READONLY_SIGNER, signer: sponsorSigner },
    ],
    data: new Uint8Array([IX_INIT]),
  };
}

async function sendTx(instructions, { cuLimit = 100_000 } = {}) {
  for (let attempt = 0; attempt < 5; attempt++) {
    let onChainFailure = false;
    try {
      const bh = (await rpc.getLatestBlockhash({ commitment: 'confirmed' }).send()).value;
      const msg = pipe(
        createTransactionMessage({ version: 'legacy' }),
        (m) => setTransactionMessageFeePayerSigner(sponsor, m),
        (m) => setTransactionMessageLifetimeUsingBlockhash(bh, m),
        (m) => appendTransactionMessageInstructions([setComputeUnitLimitIx(cuLimit), ...instructions], m),
      );
      const signed = await signTransactionMessageWithSigners(msg);
      const b64 = getBase64EncodedWireTransaction(signed);
      const sig = await rpc.sendTransaction(b64, {
        encoding: 'base64',
        skipPreflight: false,
        preflightCommitment: 'confirmed',
      }).send();

      const start = Date.now();
      let lastSend = start;
      while (Date.now() - start < 45_000) {
        const v = (await rpc.getSignatureStatuses([sig]).send()).value[0];
        if (v) {
          if (v.err) {
            onChainFailure = true;
            throw new Error(`tx ${sig} failed on-chain: ${safeJson(v.err)}`);
          }
          if (v.confirmationStatus === 'confirmed' || v.confirmationStatus === 'finalized') return sig;
        }
        if (Date.now() - lastSend >= 2000) {
          lastSend = Date.now();
          rpc.sendTransaction(b64, { encoding: 'base64', skipPreflight: true }).send().catch(() => {});
        }
        await sleep(500);
      }
      throw new Error(`timed out confirming ${sig}`);
    } catch (err) {
      if (onChainFailure || attempt === 4) throw err;
      const msg = String(err && err.message ? err.message : err);
      const waitMs = msg.includes('429') ? 11_000 : 1500 * (attempt + 1);
      console.warn(`  retry ${attempt + 1}/4 after ${waitMs}ms: ${msg}`);
      await sleep(waitMs);
    }
  }
  throw new Error('unreachable');
}

function loadOrCreateSlotKeypair(dir, slotId) {
  const file = path.join(dir, `slot_${slotId}.keypair.json`);
  if (fs.existsSync(file)) {
    const raw = new Uint8Array(JSON.parse(fs.readFileSync(file, 'utf8')));
    if (raw.length !== 64) throw new Error(`${file}: expected a 64-byte Solana keypair JSON array`);
    return { file, bytes: raw, created: false };
  }
  const { privateKey, publicKey } = crypto.generateKeyPairSync('ed25519');
  const pkcs8 = privateKey.export({ type: 'pkcs8', format: 'der' });
  const spki = publicKey.export({ type: 'spki', format: 'der' });
  const seed = new Uint8Array(pkcs8.subarray(pkcs8.length - 32));
  const pub = new Uint8Array(spki.subarray(spki.length - 32));
  const bytes = new Uint8Array(64);
  bytes.set(seed, 0);
  bytes.set(pub, 32);
  fs.mkdirSync(dir, { recursive: true, mode: 0o700 });
  fs.writeFileSync(file, JSON.stringify(Array.from(bytes)), { mode: 0o600, flag: 'wx' });
  fs.chmodSync(file, 0o600);
  return { file, bytes, created: true };
}

// ---------------------------------------------------------------------------
// Validate payer & keypairs before spending anything
// ---------------------------------------------------------------------------
const payerBytes = new Uint8Array(JSON.parse(fs.readFileSync(PAYER_PATH, 'utf8')));
if (payerBytes.length !== 64) throw new Error(`${PAYER_PATH}: expected a 64-byte Solana keypair JSON array`);
const sponsor = await createKeyPairSignerFromBytes(payerBytes);
if (!IS_LOCAL && process.env.ALLOW_NON_SPONSOR_PAYER !== '1' && sponsor.address !== EXPECTED_SPONSOR) {
  throw new Error(
    `Payer ${sponsor.address} is not the expected sponsor ${EXPECTED_SPONSOR}. `
    + 'Set SPONSOR_PUBKEY to override or ALLOW_NON_SPONSOR_PAYER=1 for a non-production run.',
  );
}

const slots = [];
for (let i = 0; i < POOL_SIZE; i++) {
  const kp = loadOrCreateSlotKeypair(POOL_DIR, i);
  const signer = await createKeyPairSignerFromBytes(kp.bytes);
  slots.push({ slotId: i, signer, file: kp.file, generated: kp.created });
}

console.log(`RPC        : ${RPC_URL}`);
console.log(`Program    : ${programAddr}`);
console.log(`Tetris ROM : ${tetrisRomAddr}`);
console.log(`Sponsor    : ${sponsor.address}`);
console.log(`Pool dir   : ${POOL_DIR} (${POOL_SIZE} slot keypair files)`);
console.log(`Sponsor is ${sponsor.address === DEFAULT_SPONSOR_PUBKEY ? 'the Competes... sponsor' : 'NOT the Competes... sponsor (local/dev run)'}`);

const balance = (await rpc.getBalance(sponsor.address, { commitment: 'confirmed' }).send()).value;
const stateRent = await rpc.getMinimumBalanceForRentExemption(SLOT_BYTES).send();

// Pre-pass: verify existing accounts and compute how much rent is needed before sending anything.
let missingCount = 0;
for (const slot of slots) {
  const info = (await rpc.getAccountInfo(slot.signer.address, { encoding: 'base64', commitment: 'confirmed' }).send()).value;
  if (!info) {
    missingCount++;
    slot.exists = false;
    continue;
  }
  if (String(info.owner) !== String(programAddr)) {
    throw new Error(`slot ${slot.slotId} ${slot.signer.address} exists but is owned by ${info.owner}, expected ${programAddr}`);
  }
  const dataLen = Buffer.from(info.data[0], 'base64').length;
  if (dataLen !== Number(COMPACT_STATE_SIZE) && dataLen !== Number(STATE_SIZE)) {
    throw new Error(
      `slot ${slot.slotId} ${slot.signer.address} exists with ${dataLen} B, expected ${Number(COMPACT_STATE_SIZE)} B (compact) or ${Number(STATE_SIZE)} B (full)`,
    );
  }
  slot.exists = true;
}

const estimatedFees = BigInt(missingCount + POOL_SIZE) * 10_000n;
const needed = stateRent * BigInt(missingCount) + estimatedFees;
console.log(`Balance    : ${Number(balance) / 1e9} SOL (${balance} lamports)`);
console.log(`State rent : ${Number(stateRent) / 1e9} SOL per ${Number(SLOT_BYTES)} B account (${missingCount} to create, ${POOL_SIZE - missingCount} existing)`);
if (balance < needed) {
  throw new Error(
    `Insufficient sponsor balance: need ~${Number(needed) / 1e9} SOL for ${missingCount} new slot(s) + fees, `
    + `have ${Number(balance) / 1e9} SOL`,
  );
}

// ---------------------------------------------------------------------------
// Create missing accounts, then lock every slot to the sponsor via 3-account IX_INIT
// ---------------------------------------------------------------------------
let createdCount = 0;
let initializedCount = 0;
for (const slot of slots) {
  if (!slot.exists) {
    console.log(`slot ${slot.slotId}: creating ${slot.signer.address} (${Number(SLOT_BYTES)} B)...`);
    const createSig = await sendTx(
      [createAccountIx(sponsor, slot.signer, stateRent, SLOT_BYTES, programAddr)],
      { cuLimit: 100_000 },
    );
    console.log(`slot ${slot.slotId}: created (tx ${createSig})`);
    createdCount++;
  } else {
    console.log(`slot ${slot.slotId}: exists (${slot.signer.address})`);
  }
  console.log(`slot ${slot.slotId}: IX_INIT locks authority to ${sponsor.address}...`);
  const initSig = await sendTx(
    [initIx(programAddr, tetrisRomAddr, slot.signer.address, sponsor)],
    { cuLimit: 100_000 },
  );
  console.log(`slot ${slot.slotId}: initialized (tx ${initSig})`);
  initializedCount++;
}

const seedRows = slots.map((s) => ({ slotId: s.slotId, statePubkey: s.signer.address }));
const sql = [
  '-- D1 seed for pool_slots (generated by scripts/setup_pool.mjs)',
  '-- Apply: wrangler d1 execute gameboy-arcade --remote --file=pool_seed.sql',
  'INSERT OR IGNORE INTO pool_slots (slot_id, state_pubkey, lease_expires_at) VALUES',
  seedRows.map((r) => `  (${r.slotId}, '${r.statePubkey}', 0)`).join(',\n') + ';',
].join('\n');

if (POOL_SEED_OUT) {
  fs.writeFileSync(POOL_SEED_OUT, sql + '\n');
  console.log(`\nWrote D1 seed SQL to ${POOL_SEED_OUT}`);
}

console.log(`\nProvisioned ${POOL_SIZE} slot(s): ${createdCount} created, ${initializedCount} initialized.`);
console.log('\n--- D1 SQL seed ---');
console.log(sql);
console.log('\n--- JSON ---');
console.log(JSON.stringify(seedRows, null, 2));
