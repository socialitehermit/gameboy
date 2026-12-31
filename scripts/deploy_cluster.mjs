#!/usr/bin/env node
/**
 * Deploy gameboy.so (sBPFv3) + all 8 immutable 32 KB .gb RomAccts + 1 public
 * template StateAcct to Solana Devnet or Mainnet, run live on-chain security &
 * simulateTransaction checks, and write docs/deployment.json.
 *
 * Usage:
 *   PAYER_PATH=/path/to/payer.json CLUSTER=devnet node scripts/deploy_cluster.mjs
 *
 * Optional env:
 *   RPC_URL      (defaults to https://api.devnet.solana.com for devnet)
 *   PUBLIC_RPC   (URL written into docs/deployment.json; defaults to RPC_URL)
 *   PROGRAM_ID   (reuse an already-deployed gameboy.so program ID)
 */
import {
  createSolanaRpc, createKeyPairSignerFromBytes, generateKeyPairSigner, pipe,
  createTransactionMessage, setTransactionMessageFeePayerSigner,
  setTransactionMessageLifetimeUsingBlockhash, appendTransactionMessageInstructions,
  getBase64EncodedWireTransaction, signTransactionMessageWithSigners,
  address, getAddressEncoder, AccountRole,
} from '@solana/kit';
import { execFileSync } from 'child_process';
import crypto from 'crypto';
import fs from 'fs';
import path from 'path';

const CLUSTER = process.env.CLUSTER || 'devnet';
const RPC_URL = process.env.RPC_URL || (CLUSTER === 'devnet' ? 'https://api.devnet.solana.com' : '');
const PUBLIC_RPC = process.env.PUBLIC_RPC || RPC_URL;
const PAYER_PATH = process.env.PAYER_PATH;
if (!RPC_URL) throw new Error('Set RPC_URL');
if (!PAYER_PATH) throw new Error('Set PAYER_PATH to a funded keypair JSON');

const SOLANA_BIN = process.env.SOLANA_BIN || `${process.env.HOME}/.local/share/solana/install/active_release/bin/solana`;
const ROOT = path.resolve(new URL('..', import.meta.url).pathname);
const SO_PATH = path.join(ROOT, 'emulator', 'build', 'gameboy.so');
const DOCS_DIR = path.join(ROOT, 'docs');
const ROMS_DIR = path.join(DOCS_DIR, 'roms');

const rpc = createSolanaRpc(RPC_URL);
const payer = await createKeyPairSignerFromBytes(new Uint8Array(JSON.parse(fs.readFileSync(PAYER_PATH, 'utf8'))));
const addrEnc = getAddressEncoder();

const SYSTEM = address('11111111111111111111111111111111');
const COMPUTE_BUDGET = address('ComputeBudget111111111111111111111111111111');

const STATE_SIZE = 22560;
const IX_INIT = 0;
const IX_WRITE_ROM_CHUNK = 1;
const IX_STEP_FRAME = 2;
const IX_CLOSE_ACCT = 3;

const ROM_MANIFEST = [
  { id: 'v2_pq', file: 'signer_v2_pq.gb' },
  { id: 'legacy_multi_danger', file: 'signer_legacy_multi_danger.gb' },
  { id: 'v0_alt', file: 'signer_v0_alt.gb' },
  { id: 'v1', file: 'signer_v1.gb' },
  { id: 'attack_notsigner', file: 'signer_attack_notsigner.gb' },
  { id: 'attack_trailing', file: 'signer_attack_trailing.gb' },
  { id: 'attack_badmask', file: 'signer_attack_badmask.gb' },
  { id: 'invaders', file: 'gb_invaders.gb' },
];

const sleep = (ms) => new Promise((r) => setTimeout(r, ms));
const safeJson = (v) => JSON.stringify(v, (_, x) => (typeof x === 'bigint' ? x.toString() : x));

function concat(...parts) {
  const out = new Uint8Array(parts.reduce((a, b) => a + b.length, 0));
  let o = 0;
  for (const p of parts) { out.set(p, o); o += p.length; }
  return out;
}
function u64le(n) { const b = new Uint8Array(8); new DataView(b.buffer).setBigUint64(0, BigInt(n), true); return b; }
function u32le(n) { const b = new Uint8Array(4); new DataView(b.buffer).setUint32(0, n >>> 0, true); return b; }
function u16le(n) { const b = new Uint8Array(2); new DataView(b.buffer).setUint16(0, n & 0xffff, true); return b; }

function setComputeUnitLimitIx(units) {
  return {
    programAddress: COMPUTE_BUDGET,
    accounts: [],
    data: concat(new Uint8Array([2]), u32le(units)),
  };
}

function createAccountIx(payerSigner, newAcctSigner, lamports, space, ownerAddr) {
  return {
    programAddress: SYSTEM,
    accounts: [
      { address: payerSigner.address, role: AccountRole.WRITABLE_SIGNER, signer: payerSigner },
      { address: newAcctSigner.address, role: AccountRole.WRITABLE_SIGNER, signer: newAcctSigner },
    ],
    data: concat(u32le(0), u64le(lamports), u64le(space), addrEnc.encode(ownerAddr)),
  };
}

function writeRomChunkIx(progAddr, romSigner, offset, bytes, sign = true) {
  return {
    programAddress: progAddr,
    accounts: [
      sign
        ? { address: romSigner.address, role: AccountRole.WRITABLE_SIGNER, signer: romSigner }
        : { address: typeof romSigner === 'string' ? romSigner : romSigner.address, role: AccountRole.WRITABLE },
    ],
    data: concat(new Uint8Array([IX_WRITE_ROM_CHUNK]), u32le(offset), bytes),
  };
}

function initIx(progAddr, romAddr, stateAddr) {
  return {
    programAddress: progAddr,
    accounts: [
      { address: romAddr, role: AccountRole.READONLY },
      { address: stateAddr, role: AccountRole.WRITABLE },
    ],
    data: new Uint8Array([IX_INIT]),
  };
}

function stepFrameIx(progAddr, romAddr, stateAddr, joypadMask, maxInsns = 25000, renderPpu = 1) {
  return {
    programAddress: progAddr,
    accounts: [
      { address: romAddr, role: AccountRole.READONLY },
      { address: stateAddr, role: AccountRole.WRITABLE },
    ],
    data: concat(new Uint8Array([IX_STEP_FRAME, joypadMask & 0xff]), u16le(maxInsns), new Uint8Array([renderPpu & 0xff])),
  };
}

function closeAcctIx(progAddr, targetSigner, destAddr) {
  return {
    programAddress: progAddr,
    accounts: [
      { address: targetSigner.address, role: AccountRole.WRITABLE_SIGNER, signer: targetSigner },
      { address: destAddr, role: AccountRole.WRITABLE },
    ],
    data: new Uint8Array([IX_CLOSE_ACCT]),
  };
}

async function buildSignedLegacyB64(instructions, cuLimit = 200_000, bhOverride = null) {
  const bh = bhOverride || (await rpc.getLatestBlockhash({ commitment: 'confirmed' }).send()).value;
  const allIxs = cuLimit ? [setComputeUnitLimitIx(cuLimit), ...instructions] : instructions;
  const msg = pipe(
    createTransactionMessage({ version: 'legacy' }),
    (m) => setTransactionMessageFeePayerSigner(payer, m),
    (m) => setTransactionMessageLifetimeUsingBlockhash(bh, m),
    (m) => appendTransactionMessageInstructions(allIxs, m),
  );
  const signed = await signTransactionMessageWithSigners(msg);
  return getBase64EncodedWireTransaction(signed);
}

async function sendTx(instructions, { cuLimit = 200_000, skipPreflight = false } = {}) {
  for (let attempt = 0; attempt < 6; attempt++) {
    try {
      const b64 = await buildSignedLegacyB64(instructions, cuLimit);
      const sig = await rpc.sendTransaction(b64, { encoding: 'base64', skipPreflight, preflightCommitment: 'confirmed' }).send();
      for (let i = 0; i < 60; i++) {
        const st = await rpc.getSignatureStatuses([sig]).send();
        const v = st.value[0];
        if (v && (v.confirmationStatus === 'confirmed' || v.confirmationStatus === 'finalized')) {
          if (v.err) throw new Error(`tx ${sig} failed: ${safeJson(v.err)}`);
          return sig;
        }
        await sleep(550);
      }
      throw new Error(`timeout confirming ${sig}`);
    } catch (err) {
      if (attempt === 5) throw err;
      const is429 = String(err.message || err).includes('429');
      const waitMs = is429 ? 11_000 : 1500 * (attempt + 1);
      console.warn(`  retry ${attempt + 1} (${is429 ? '429 backoff 11s' : err.message})`);
      await sleep(waitMs);
    }
  }
}

async function uploadRomPipelined(progAddr, romSigner, romBytes) {
  const chunkSize = 860; // safe under 1,232-byte legacy tx limit with 2 signers + ComputeBudget
  const chunks = [];
  for (let off = 0; off < romBytes.length; off += chunkSize) {
    const slice = romBytes.subarray(off, Math.min(romBytes.length, off + chunkSize));
    // CreateAccount zero-initializes the entire RomAcct, so skip all-zero chunks!
    let nonZero = false;
    for (let k = 0; k < slice.length; k++) { if (slice[k] !== 0) { nonZero = true; break; } }
    if (nonZero) chunks.push([off, slice]);
  }
  console.log(`  sending ${chunks.length} non-zero chunks (skipped ${Math.ceil(romBytes.length / chunkSize) - chunks.length} zero chunks)...`);
  const batchSize = 5;
  for (let i = 0; i < chunks.length; i += batchSize) {
    const slice = chunks.slice(i, i + batchSize);
    for (let attempt = 0; attempt < 6; attempt++) {
      try {
        const { value: bh } = await rpc.getLatestBlockhash({ commitment: 'confirmed' }).send();
        const sigs = [];
        for (const [off, bytes] of slice) {
          const b64 = await buildSignedLegacyB64([writeRomChunkIx(progAddr, romSigner, off, bytes)], 50_000, bh);
          const sig = await rpc.sendTransaction(b64, { encoding: 'base64', skipPreflight: true }).send();
          sigs.push(sig);
          await sleep(580); // stay cleanly under public devnet 20 sendTransaction / 10s limit
        }
        let ok = false;
        for (let poll = 0; poll < 50; poll++) {
          const st = await rpc.getSignatureStatuses(sigs).send();
          let pending = false;
          for (let j = 0; j < sigs.length; j++) {
            const v = st.value[j];
            if (!v || (v.confirmationStatus !== 'confirmed' && v.confirmationStatus !== 'finalized')) {
              pending = true;
              break;
            }
            if (v.err) throw new Error(`chunk tx ${sigs[j]} err: ${safeJson(v.err)}`);
          }
          if (!pending) { ok = true; break; }
          await sleep(600);
        }
        if (!ok) throw new Error(`batch ${i} timed out`);
        break;
      } catch (err) {
        if (attempt === 5) throw err;
        const is429 = String(err.message || err).includes('429');
        const waitMs = is429 ? 11_000 : 1800 * (attempt + 1);
        console.warn(`  chunk batch ${i} retry ${attempt + 1} (${is429 ? '429 backoff 11s' : err.message})`);
        await sleep(waitMs);
      }
    }
  }
}

async function main() {
  const soBytes = fs.statSync(SO_PATH).size;
  const bal = (await rpc.getBalance(payer.address, { commitment: 'confirmed' }).send()).value;
  console.log(`Cluster : ${CLUSTER} (${RPC_URL})`);
  console.log(`Payer   : ${payer.address} (${(Number(bal) / 1e9).toFixed(4)} SOL)`);
  console.log(`Program : ${SO_PATH} (${soBytes} bytes)`);

  let progAddr;
  if (process.env.PROGRAM_ID) {
    progAddr = address(process.env.PROGRAM_ID);
    console.log(`Reusing Program ID: ${progAddr}`);
  } else {
    console.log('Deploying gameboy.so...');
    const deployOut = execFileSync(SOLANA_BIN, [
      'program', 'deploy', SO_PATH,
      '--generate-ephemeral-program-id',
      '--url', RPC_URL,
      '--keypair', PAYER_PATH,
      '--commitment', 'confirmed',
      '--output', 'json',
    ], { encoding: 'utf8' });
    progAddr = address(JSON.parse(deployOut).programId);
    console.log(`Deployed Program ID: ${progAddr}`);
    await sleep(1500);
  }

  // Create or reuse public read-only template StateAcct (used by zero-wallet simulateTransaction)
  const stateRent = await rpc.getMinimumBalanceForRentExemption(BigInt(STATE_SIZE)).send();
  let templateStateAddr;
  if (process.env.TEMPLATE_STATE) {
    templateStateAddr = address(process.env.TEMPLATE_STATE);
    console.log(`Reusing templateStateAcct: ${templateStateAddr}`);
  } else {
    const templateState = await generateKeyPairSigner();
    console.log(`Creating template StateAcct (${STATE_SIZE} B, ${(Number(stateRent) / 1e9).toFixed(4)} SOL)...`);
    await sendTx([createAccountIx(payer, templateState, stateRent, STATE_SIZE, progAddr)], { cuLimit: 100_000 });
    templateStateAddr = templateState.address;
    console.log(`  templateStateAcct: ${templateStateAddr}`);
  }

  // Load existing deployment.json if present so unchanged ROMs (like Space Invaders) can be reused
  const outPath = path.join(DOCS_DIR, 'deployment.json');
  let prevDep = null;
  if (process.env.REUSE_UNCHANGED === '1' && fs.existsSync(outPath)) {
    try { prevDep = JSON.parse(fs.readFileSync(outPath, 'utf8')); } catch { prevDep = null; }
  }

  // Upload immutable ROM accounts (reusing unchanged SHA-256 ROMs when REUSE_UNCHANGED=1)
  const romsOut = {};
  for (const entry of ROM_MANIFEST) {
    const fullPath = path.join(ROMS_DIR, entry.file);
    const bytes = new Uint8Array(fs.readFileSync(fullPath));
    const sha256 = crypto.createHash('sha256').update(bytes).digest('hex');

    const prev = prevDep?.roms?.[entry.id];
    if (prev && prev.sha256 === sha256 && prev.pubkey) {
      console.log(`Reusing unchanged ${entry.id} (${prev.pubkey}, sha256 match)`);
      romsOut[entry.id] = prev;
      continue;
    }

    const romSigner = await generateKeyPairSigner();
    const romRent = await rpc.getMinimumBalanceForRentExemption(BigInt(bytes.length)).send();

    console.log(`Uploading ${entry.id} (${entry.file}, ${bytes.length} B -> ${romSigner.address})...`);
    await sendTx([createAccountIx(payer, romSigner, romRent, bytes.length, progAddr)], { cuLimit: 100_000 });
    await uploadRomPipelined(progAddr, romSigner, bytes);

    // Verify exact on-chain bytes match local ROM byte-for-byte
    const acct = await rpc.getAccountInfo(romSigner.address, { encoding: 'base64', commitment: 'confirmed' }).send();
    const onChain = Buffer.from(acct.value.data[0], 'base64');
    const onChainSha = crypto.createHash('sha256').update(onChain).digest('hex');
    if (onChainSha !== sha256) {
      throw new Error(`${entry.id} on-chain sha256 mismatch: ${onChainSha} != ${sha256}`);
    }

    // Verify live simulateTransaction([Init, StepFrame]) on Solana RPC!
    const simB64 = await buildSignedLegacyB64([
      initIx(progAddr, romSigner.address, templateStateAddr),
      stepFrameIx(progAddr, romSigner.address, templateStateAddr, 0, 25000, 1),
    ], 1_200_000);
    const sim = await rpc.simulateTransaction(simB64, {
      encoding: 'base64',
      sigVerify: false,
      replaceRecentBlockhash: true,
      commitment: 'confirmed',
      accounts: { encoding: 'base64', addresses: [templateStateAddr] },
    }).send();
    if (sim.value.err) {
      throw new Error(`${entry.id} live simulateTransaction failed: ${safeJson(sim.value.err)}\n${(sim.value.logs || []).join('\n')}`);
    }
    const simState = Buffer.from(sim.value.accounts[0].data[0], 'base64');
    const status = simState[8320]; // OFF_WRAM + 0
    console.log(`  [LIVE OK] ${entry.id.padEnd(20)} | ${romSigner.address} | sim CU=${Number(sim.value.unitsConsumed).toLocaleString()} | wram[0]=0x${status.toString(16).padStart(2, '0')} | sha256 OK`);

    romsOut[entry.id] = {
      pubkey: String(romSigner.address),
      file: entry.file,
      size: bytes.length,
      sha256,
      bootCu: Number(sim.value.unitsConsumed),
    };
  }

  // Initialize templateStateAcct once against v2_pq so getAccountInfo on it shows a real frame immediately
  await sendTx([
    initIx(progAddr, address(romsOut.v2_pq.pubkey), templateStateAddr),
    stepFrameIx(progAddr, address(romsOut.v2_pq.pubkey), templateStateAddr, 0, 25000, 1),
  ], { cuLimit: 1_200_000 });

  // Live security test 1: unsigned WriteRomChunk MUST fail on-chain
  console.log('Testing live on-chain WriteRomChunk signer lock...');
  const badWriteB64 = await buildSignedLegacyB64([
    writeRomChunkIx(progAddr, romsOut.v2_pq.pubkey, 0, new Uint8Array([0x00, 0x00]), false),
  ], 50_000);
  const badWriteSim = await rpc.simulateTransaction(badWriteB64, {
    encoding: 'base64', sigVerify: false, replaceRecentBlockhash: true, commitment: 'confirmed',
  }).send();
  if (!badWriteSim.value.err) throw new Error('SECURITY FAILURE: unsigned WriteRomChunk succeeded!');
  console.log(`  [SECURITY OK] unsigned WriteRomChunk rejected on-chain: ${safeJson(badWriteSim.value.err)}`);

  // Live security test 2: CloseAccount reclaims rent cleanly on Devnet
  console.log('Testing live on-chain CloseAccount rent reclaim...');
  const tmpState = await generateKeyPairSigner();
  await sendTx([createAccountIx(payer, tmpState, stateRent, STATE_SIZE, progAddr)], { cuLimit: 100_000 });
  await sendTx([initIx(progAddr, address(romsOut.v2_pq.pubkey), tmpState.address)], { cuLimit: 100_000 });
  const closeSig = await sendTx([closeAcctIx(progAddr, tmpState, payer.address)], { cuLimit: 50_000 });
  const closedInfo = await rpc.getAccountInfo(tmpState.address, { encoding: 'base64', commitment: 'confirmed' }).send();
  if (closedInfo.value !== null) throw new Error('CloseAccount did not reap account!');
  console.log(`  [CLOSE OK] tmpState closed & rent reclaimed (tx: ${closeSig})`);

  const deployment = {
    cluster: CLUSTER,
    rpcUrl: PUBLIC_RPC,
    explorerCluster: CLUSTER === 'mainnet-beta' ? '' : `?cluster=${CLUSTER}`,
    deployedAt: new Date().toISOString(),
    programId: String(progAddr),
    elfBytes: soBytes,
    templateStateAcct: String(templateStateAddr),
    roms: romsOut,
  };

  fs.writeFileSync(outPath, JSON.stringify(deployment, null, 2) + '\n');
  const endBal = (await rpc.getBalance(payer.address, { commitment: 'confirmed' }).send()).value;
  console.log(`\nWrote ${outPath}`);
  console.log(`Remaining balance: ${(Number(endBal) / 1e9).toFixed(4)} SOL (spent ${((Number(bal) - Number(endBal)) / 1e9).toFixed(4)} SOL)`);
}

main().catch((err) => {
  console.error(err);
  process.exit(1);
});
