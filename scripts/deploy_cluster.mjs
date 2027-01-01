#!/usr/bin/env node
/**
 * Compact 2-ROM deployment for gameboy.so (sBPFv3) on Solana Devnet or Mainnet.
 * Exact rent figures from getMinimumBalanceForRentExemption:
 *   - 1x gameboy.so programdata (21,445 B = 21,400 B ELF + 45 B header -> 55,550,475 lamports = 0.055550 SOL;
 *     plus the 36 B program account at 422,300 lamports = 0.000422 SOL if not reused)
 *   - 1x 4-in-1 Signer RomAcct (32,768 B -> 84,707,200 lamports = 0.084707 SOL)
 *   - 1x Compact Space Invaders RomAcct (2,048 B -> 5,603,200 lamports = 0.005603 SOL)
 *   Total Mainnet rent: 0.145860 SOL (0.146282 SOL including the 36 B program account).
 *
 * Optional env:
 *   CLUSTER              devnet (default) or mainnet-beta
 *   RPC_URL              defaults to https://api.devnet.solana.com for devnet
 *   PUBLIC_RPC           RPC URL written into the deployment JSON (defaults to RPC_URL)
 *   PAYER_PATH           funded deployer keypair JSON (required)
 *   PROGRAM_ID           reuse an already-deployed gameboy.so program ID
 *   DEPLOYMENT_OUT       output JSON path (default docs/deployment.json)
 *   SIGNER_ROM_KEYPAIR   keypair JSON for the 4-in-1 Signer RomAcct (required on mainnet-beta;
 *                        auto-generated and saved with mode 600 on devnet if missing)
 *   INVADERS_ROM_KEYPAIR keypair JSON for the 2 KB Space Invaders RomAcct (required on mainnet-beta;
 *                        auto-generated and saved with mode 600 on devnet if missing)
 *   TETRIS_ROM_KEYPAIR   keypair JSON for the 32 KB Tetris RomAcct (required on mainnet-beta;
 *                        auto-generated and saved with mode 600 on devnet if missing)
 *   VANITY_PROGRAM_JSON  optional CreateAccountWithSeed vanity JSON (e.g. contract_GameBoy_hermit.json)
 *   VANITY_BASE_KEYPAIR  required with VANITY_PROGRAM_JSON (the base_pubkey signer keypair JSON)
 */
import {
  createSolanaRpc, createKeyPairSignerFromBytes, generateKeyPairSigner, pipe,
  createTransactionMessage, setTransactionMessageFeePayerSigner,
  setTransactionMessageLifetimeUsingBlockhash, appendTransactionMessageInstructions,
  getBase64EncodedWireTransaction, signTransactionMessageWithSigners,
  address, getAddressEncoder, getAddressDecoder, getProgramDerivedAddress, AccountRole,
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
const DEPLOYMENT_OUT = process.env.DEPLOYMENT_OUT || path.join(DOCS_DIR, 'deployment.json');

const rpc = createSolanaRpc(RPC_URL);
const payer = await createKeyPairSignerFromBytes(new Uint8Array(JSON.parse(fs.readFileSync(PAYER_PATH, 'utf8'))));
const addrEnc = getAddressEncoder();

const SYSTEM = address('11111111111111111111111111111111');
const COMPUTE_BUDGET = address('ComputeBudget111111111111111111111111111111');
const BPF_LOADER_UPGRADEABLE = address('BPFLoaderUpgradeab1e11111111111111111111111');
const SYSVAR_RENT = address('SysvarRent111111111111111111111111111111111');
const SYSVAR_CLOCK = address('SysvarC1ock11111111111111111111111111111111');

const STATE_SIZE = 22560;
const IX_INIT = 0;
const IX_WRITE_ROM_CHUNK = 1;
const IX_STEP_FRAME = 2;
const IX_CLOSE_ACCT = 3;

const SIGNER_SLOTS = [
  { id: 'v2_pq', slot: 0, bootJoy: 0x00, downloadFile: 'signer_v2_pq.gb', expVer: 3, expStatus: 0x01 },
  { id: 'legacy_multi_danger', slot: 1, bootJoy: 0x01, downloadFile: 'signer_legacy_multi_danger.gb', expVer: 0, expStatus: 0x01 },
  { id: 'v0_alt', slot: 2, bootJoy: 0x02, downloadFile: 'signer_v0_alt.gb', expVer: 1, expStatus: 0x01 },
  { id: 'v1', slot: 3, bootJoy: 0x04, downloadFile: 'signer_v1.gb', expVer: 2, expStatus: 0x01 },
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

async function loadOrGenerateSigner(keypairPathEnv, envVarName) {
  if (keypairPathEnv) {
    if (fs.existsSync(keypairPathEnv)) {
      const raw = new Uint8Array(JSON.parse(fs.readFileSync(keypairPathEnv, 'utf8')));
      return createKeyPairSignerFromBytes(raw);
    }
    const { privateKey, publicKey } = crypto.generateKeyPairSync('ed25519');
    const pkcs8 = privateKey.export({ type: 'pkcs8', format: 'der' });
    const spki = publicKey.export({ type: 'spki', format: 'der' });
    const seed = new Uint8Array(pkcs8.subarray(pkcs8.length - 32));
    const pub = new Uint8Array(spki.subarray(spki.length - 32));
    const bytes = new Uint8Array(64);
    bytes.set(seed, 0);
    bytes.set(pub, 32);
    fs.mkdirSync(path.dirname(keypairPathEnv), { recursive: true, mode: 0o700 });
    fs.writeFileSync(keypairPathEnv, JSON.stringify(Array.from(bytes)), { mode: 0o600, flag: 'wx' });
    console.log(`${envVarName} missing -> generated and saved keypair: ${keypairPathEnv}`);
    const signer = await createKeyPairSignerFromBytes(bytes);
    const expectedAddr = getAddressDecoder().decode(pub);
    if (signer.address !== expectedAddr) {
      throw new Error(`${envVarName} address mismatch for ${keypairPathEnv}: ${signer.address} != ${expectedAddr}`);
    }
    return signer;
  }
  if (CLUSTER === 'mainnet-beta') {
    throw new Error(`Refusing to create an unrecoverable rent-bearing keypair on mainnet-beta: set SIGNER_ROM_KEYPAIR and INVADERS_ROM_KEYPAIR to persistent keypair JSON paths (${envVarName || 'keypair'})`);
  }
  return generateKeyPairSigner();
}

function setComputeUnitLimitIx(units) {
  return { programAddress: COMPUTE_BUDGET, accounts: [], data: concat(new Uint8Array([2]), u32le(units)) };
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

function createAccountWithSeedIx(payerSigner, createdAddr, baseSigner, seedStr, lamports, space, ownerAddr) {
  const seedBytes = new TextEncoder().encode(seedStr);
  return {
    programAddress: SYSTEM,
    accounts: [
      { address: payerSigner.address, role: AccountRole.WRITABLE_SIGNER, signer: payerSigner },
      { address: createdAddr, role: AccountRole.WRITABLE },
      { address: baseSigner.address, role: AccountRole.READONLY_SIGNER, signer: baseSigner },
    ],
    data: concat(
      u32le(3), // SystemInstruction::CreateAccountWithSeed
      addrEnc.encode(baseSigner.address),
      u64le(seedBytes.length),
      seedBytes,
      u64le(lamports),
      u64le(space),
      addrEnc.encode(ownerAddr),
    ),
  };
}

function deployWithMaxDataLenIx(payerSigner, programDataAddr, programAddr, bufferAddr, authoritySigner, maxDataLen) {
  return {
    programAddress: BPF_LOADER_UPGRADEABLE,
    accounts: [
      { address: payerSigner.address, role: AccountRole.WRITABLE_SIGNER, signer: payerSigner },
      { address: programDataAddr, role: AccountRole.WRITABLE },
      { address: programAddr, role: AccountRole.WRITABLE },
      { address: bufferAddr, role: AccountRole.WRITABLE },
      { address: SYSVAR_RENT, role: AccountRole.READONLY },
      { address: SYSVAR_CLOCK, role: AccountRole.READONLY },
      { address: SYSTEM, role: AccountRole.READONLY },
      { address: authoritySigner.address, role: AccountRole.READONLY_SIGNER, signer: authoritySigner },
    ],
    data: concat(u32le(2), u64le(maxDataLen)), // UpgradeableLoaderInstruction::DeployWithMaxDataLen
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
      const waitMs = is429 ? 11_000 : 1800 * (attempt + 1);
      console.warn(`  retry ${attempt + 1} (${is429 ? '429 backoff 11s' : err.message})`);
      await sleep(waitMs);
    }
  }
}

async function uploadRomPipelined(progAddr, romSigner, romBytes) {
  const chunkSize = 860;
  const chunks = [];
  for (let off = 0; off < romBytes.length; off += chunkSize) {
    const slice = romBytes.subarray(off, Math.min(romBytes.length, off + chunkSize));
    if (slice.some((b) => b !== 0)) chunks.push([off, slice]);
  }
  const isPublicDevnet = RPC_URL.includes('api.devnet.solana.com');
  const paceMs = isPublicDevnet ? 580 : 60;
  const batchSize = isPublicDevnet ? 5 : 12;
  console.log(`  uploading ${chunks.length} non-zero chunks (skipped ${Math.ceil(romBytes.length / chunkSize) - chunks.length} zero chunks)...`);
  for (let i = 0; i < chunks.length; i += batchSize) {
    const slice = chunks.slice(i, i + batchSize);
    for (let attempt = 0; attempt < 6; attempt++) {
      try {
        const { value: bh } = await rpc.getLatestBlockhash({ commitment: 'confirmed' }).send();
        const sigs = [];
        for (const [off, bytes] of slice) {
          const b64 = await buildSignedLegacyB64([writeRomChunkIx(progAddr, romSigner, off, bytes)], 50_000, bh);
          sigs.push(await rpc.sendTransaction(b64, { encoding: 'base64', skipPreflight: true }).send());
          await sleep(paceMs);
        }
        let ok = false;
        for (let poll = 0; poll < 50; poll++) {
          const st = await rpc.getSignatureStatuses(sigs).send();
          let pending = false;
          for (let j = 0; j < sigs.length; j++) {
            const v = st.value[j];
            if (!v || (v.confirmationStatus !== 'confirmed' && v.confirmationStatus !== 'finalized')) { pending = true; break; }
            if (v.err) throw new Error(`chunk tx ${sigs[j]} err: ${safeJson(v.err)}`);
          }
          if (!pending) { ok = true; break; }
          await sleep(500);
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

async function deployVanityProgram(vanityJsonPath, baseKeypairPath, soBytes) {
  const meta = JSON.parse(fs.readFileSync(vanityJsonPath, 'utf8'));
  const baseSigner = await createKeyPairSignerFromBytes(new Uint8Array(JSON.parse(fs.readFileSync(baseKeypairPath, 'utf8'))));
  const progAddr = address(meta.program_id);
  console.log(`Writing ELF buffer for vanity program ${progAddr}...`);
  const bufOut = execFileSync(SOLANA_BIN, [
    'program', 'write-buffer', SO_PATH,
    '--url', RPC_URL,
    '--keypair', PAYER_PATH,
    '--commitment', 'confirmed',
    '--output', 'json',
  ], { encoding: 'utf8' });
  const bufferAddr = address(JSON.parse(bufOut).buffer);
  console.log(`  buffer: ${bufferAddr}`);
  const [programDataAddr] = await getProgramDerivedAddress({
    programAddress: BPF_LOADER_UPGRADEABLE,
    seeds: [addrEnc.encode(progAddr)],
  });
  const progRent = await rpc.getMinimumBalanceForRentExemption(36n).send();
  await sendTx([
    createAccountWithSeedIx(payer, progAddr, baseSigner, meta.seed, progRent, 36, BPF_LOADER_UPGRADEABLE),
    deployWithMaxDataLenIx(payer, programDataAddr, progAddr, bufferAddr, payer, soBytes),
  ], { cuLimit: 200_000 });
  console.log(`Deployed vanity Program ID: ${progAddr}`);
  return progAddr;
}

async function main() {
  if (CLUSTER === 'mainnet-beta') {
    const missing = ['SIGNER_ROM_KEYPAIR', 'INVADERS_ROM_KEYPAIR', 'TETRIS_ROM_KEYPAIR'].filter((k) => !process.env[k]);
    if (missing.length) {
      throw new Error(`Refusing mainnet-beta deploy before spending anything: set ${missing.join(' and ')} to persistent keypair JSON paths so ROM rent stays reclaimable`);
    }
  }
  const soBytes = fs.statSync(SO_PATH).size;
  const bal = (await rpc.getBalance(payer.address, { commitment: 'confirmed' }).send()).value;
  console.log(`Cluster : ${CLUSTER} (${RPC_URL})`);
  console.log(`Payer   : ${payer.address} (${(Number(bal) / 1e9).toFixed(4)} SOL)`);
  console.log(`Program : ${SO_PATH} (${soBytes} bytes)`);

  let progAddr;
  if (process.env.PROGRAM_ID) {
    progAddr = address(process.env.PROGRAM_ID);
    console.log(`Reusing Program ID: ${progAddr}`);
  } else if (process.env.VANITY_PROGRAM_JSON) {
    if (!process.env.VANITY_BASE_KEYPAIR) throw new Error('Set VANITY_BASE_KEYPAIR with VANITY_PROGRAM_JSON');
    progAddr = await deployVanityProgram(process.env.VANITY_PROGRAM_JSON, process.env.VANITY_BASE_KEYPAIR, soBytes);
    await sleep(1500);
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

  // Ephemeral state account used only inside simulateTransaction (created + init + stepped);
  // never sent for real, so no permanent template StateAcct rent is paid.
  const stateRent = await rpc.getMinimumBalanceForRentExemption(BigInt(STATE_SIZE)).send();
  async function simulateBoot(romAddr, bootJoy, label) {
    const ephemeralState = await generateKeyPairSigner();
    const simB64 = await buildSignedLegacyB64([
      createAccountIx(payer, ephemeralState, stateRent, STATE_SIZE, progAddr),
      initIx(progAddr, romAddr, ephemeralState.address),
      stepFrameIx(progAddr, romAddr, ephemeralState.address, bootJoy, 25000, 1),
    ], 1_200_000);
    const sim = await rpc.simulateTransaction(simB64, {
      encoding: 'base64', sigVerify: false, replaceRecentBlockhash: true, commitment: 'confirmed',
      accounts: { encoding: 'base64', addresses: [ephemeralState.address] },
    }).send();
    if (sim.value.err) throw new Error(`${label} sim err: ${safeJson(sim.value.err)}`);
    const logs = sim.value.logs || [];
    const re = new RegExp(`^Program ${progAddr} consumed (\\d+) of \\d+ compute units$`);
    let bootCu = 0;
    let found = false;
    for (const line of logs) {
      const m = re.exec(line);
      if (m) { bootCu += Number(m[1]); found = true; }
    }
    if (!found) throw new Error(`${label} sim missing compute log for ${progAddr}: ${safeJson(logs)}`);
    return {
      bootCu,
      st: Buffer.from(sim.value.accounts[0].data[0], 'base64'),
    };
  }

  // 1. Upload 1x 32 KB 4-in-1 Signer RomAcct (holds V2 PQ, Legacy 3-ix, V0+ALT, V1)
  const multiBytes = new Uint8Array(fs.readFileSync(path.join(ROMS_DIR, 'signer_multi4.gb')));
  const multiSha = crypto.createHash('sha256').update(multiBytes).digest('hex');
  const signerRomKp = await loadOrGenerateSigner(process.env.SIGNER_ROM_KEYPAIR, 'SIGNER_ROM_KEYPAIR');
  const signerRent = await rpc.getMinimumBalanceForRentExemption(BigInt(multiBytes.length)).send();
  console.log(`Uploading 4-in-1 Signer ROM (${multiBytes.length} B, ${(Number(signerRent) / 1e9).toFixed(4)} SOL -> ${signerRomKp.address})...`);
  await sendTx([createAccountIx(payer, signerRomKp, signerRent, multiBytes.length, progAddr)], { cuLimit: 100_000 });
  await uploadRomPipelined(progAddr, signerRomKp, multiBytes);

  const onChainMulti = Buffer.from((await rpc.getAccountInfo(signerRomKp.address, { encoding: 'base64', commitment: 'confirmed' }).send()).value.data[0], 'base64');
  if (crypto.createHash('sha256').update(onChainMulti).digest('hex') !== multiSha) {
    throw new Error('4-in-1 Signer ROM sha256 mismatch on-chain!');
  }

  const romsOut = {};
  for (const s of SIGNER_SLOTS) {
    const { bootCu, st } = await simulateBoot(signerRomKp.address, s.bootJoy, `slot ${s.id}`);
    const wramSt = st[8320];
    const wramVer = st[8321];
    if (wramSt !== s.expStatus || wramVer !== s.expVer) {
      throw new Error(`slot ${s.id} unexpected state: st=0x${wramSt.toString(16)} ver=${wramVer}`);
    }
    console.log(`  [LIVE OK] slot ${s.slot} ${s.id.padEnd(20)} | ${signerRomKp.address} | sim CU=${bootCu.toLocaleString()} | ver=${wramVer} st=0x0${wramSt}`);
    romsOut[s.id] = {
      pubkey: String(signerRomKp.address),
      file: 'signer_multi4.gb',
      downloadFile: s.downloadFile,
      slot: s.slot,
      bootJoy: s.bootJoy,
      size: multiBytes.length,
      sha256: multiSha,
      bootCu,
    };
  }

  // 2. Upload 1x 2 KB compact Space Invaders RomAcct (only 3 chunk txs, 0.0056 SOL!)
  const invBytes = new Uint8Array(fs.readFileSync(path.join(ROMS_DIR, 'gb_invaders_2kb.gb')));
  const invSha = crypto.createHash('sha256').update(invBytes).digest('hex');
  const invRomKp = await loadOrGenerateSigner(process.env.INVADERS_ROM_KEYPAIR, 'INVADERS_ROM_KEYPAIR');
  const invRent = await rpc.getMinimumBalanceForRentExemption(BigInt(invBytes.length)).send();
  console.log(`Uploading 2 KB Space Invaders ROM (${invBytes.length} B, ${(Number(invRent) / 1e9).toFixed(4)} SOL -> ${invRomKp.address})...`);
  await sendTx([createAccountIx(payer, invRomKp, invRent, invBytes.length, progAddr)], { cuLimit: 100_000 });
  await uploadRomPipelined(progAddr, invRomKp, invBytes);

  const onChainInv = Buffer.from((await rpc.getAccountInfo(invRomKp.address, { encoding: 'base64', commitment: 'confirmed' }).send()).value.data[0], 'base64');
  if (crypto.createHash('sha256').update(onChainInv).digest('hex') !== invSha) {
    throw new Error('Space Invaders 2 KB ROM sha256 mismatch on-chain!');
  }

  const { bootCu: invBootCu } = await simulateBoot(invRomKp.address, 0, 'invaders 2KB');
  console.log(`  [LIVE OK] invaders (2 KB)        | ${invRomKp.address} | sim CU=${invBootCu.toLocaleString()} | sha256 OK`);
  romsOut.invaders = {
    pubkey: String(invRomKp.address),
    file: 'gb_invaders_2kb.gb',
    downloadFile: 'gb_invaders.gb',
    bootJoy: 0,
    size: invBytes.length,
    sha256: invSha,
    bootCu: invBootCu,
  };

  // 3. Upload 1x 32 KB Tetris (World) (Rev A) RomAcct — busy-wait VBlank IRQ game
  const tetBytes = new Uint8Array(fs.readFileSync(path.join(ROMS_DIR, 'gb_tetris.gb')));
  const tetSha = crypto.createHash('sha256').update(tetBytes).digest('hex');
  const tetRomKp = await loadOrGenerateSigner(process.env.TETRIS_ROM_KEYPAIR, 'TETRIS_ROM_KEYPAIR');
  const tetRent = await rpc.getMinimumBalanceForRentExemption(BigInt(tetBytes.length)).send();
  console.log(`Uploading 32 KB Tetris ROM (${tetBytes.length} B, ${(Number(tetRent) / 1e9).toFixed(4)} SOL -> ${tetRomKp.address})...`);
  await sendTx([createAccountIx(payer, tetRomKp, tetRent, tetBytes.length, progAddr)], { cuLimit: 100_000 });
  await uploadRomPipelined(progAddr, tetRomKp, tetBytes);

  const onChainTet = Buffer.from((await rpc.getAccountInfo(tetRomKp.address, { encoding: 'base64', commitment: 'confirmed' }).send()).value.data[0], 'base64');
  if (crypto.createHash('sha256').update(onChainTet).digest('hex') !== tetSha) {
    throw new Error('Tetris 32 KB ROM sha256 mismatch on-chain!');
  }

  const { bootCu: tetBootCu } = await simulateBoot(tetRomKp.address, 0, 'tetris 32KB');
  console.log(`  [LIVE OK] tetris (32 KB)         | ${tetRomKp.address} | sim CU=${tetBootCu.toLocaleString()} | sha256 OK`);
  romsOut.tetris = {
    pubkey: String(tetRomKp.address),
    file: 'gb_tetris.gb',
    downloadFile: 'gb_tetris.gb',
    bootJoy: 0,
    size: tetBytes.length,
    sha256: tetSha,
    bootCu: tetBootCu,
  };

  // Security check: unsigned WriteRomChunk rejected
  const badWriteB64 = await buildSignedLegacyB64([
    writeRomChunkIx(progAddr, signerRomKp.address, 0, new Uint8Array([0x00, 0x00]), false),
  ], 50_000);
  const badWriteSim = await rpc.simulateTransaction(badWriteB64, {
    encoding: 'base64', sigVerify: false, replaceRecentBlockhash: true, commitment: 'confirmed',
  }).send();
  if (!badWriteSim.value.err) throw new Error('SECURITY FAILURE: unsigned WriteRomChunk succeeded!');
  console.log(`  [SECURITY OK] unsigned WriteRomChunk rejected on-chain: ${safeJson(badWriteSim.value.err)}`);

  const deployment = {
    cluster: CLUSTER,
    rpcUrl: PUBLIC_RPC,
    explorerCluster: CLUSTER === 'mainnet-beta' ? '' : `?cluster=${CLUSTER}`,
    deployedAt: new Date().toISOString(),
    programId: String(progAddr),
    elfBytes: soBytes,
    roms: romsOut,
  };

  const outPath = DEPLOYMENT_OUT;
  fs.mkdirSync(path.dirname(outPath), { recursive: true });
  fs.writeFileSync(outPath, JSON.stringify(deployment, null, 2) + '\n');
  const endBal = (await rpc.getBalance(payer.address, { commitment: 'confirmed' }).send()).value;
  console.log(`\nWrote ${outPath}`);
  console.log(`Total spent: ${((Number(bal) - Number(endBal)) / 1e9).toFixed(4)} SOL (remaining: ${(Number(endBal) / 1e9).toFixed(4)} SOL)`);
}

main().catch((err) => {
  console.error(err);
  process.exit(1);
});
