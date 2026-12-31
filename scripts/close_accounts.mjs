#!/usr/bin/env node
/**
 * Close ROM data accounts owned by the deployed gameboy.so program and reclaim their rent.
 *
 * Env:
 *   RPC_URL     Solana RPC URL (required)
 *   PAYER_PATH  funded keypair JSON that receives lamports and pays fees (required)
 *   PROGRAM_ID  deployed gameboy.so program ID (required)
 *   KEYPAIRS    comma-separated keypair JSON paths of the accounts to close (required;
 *               each account must sign its own close instruction)
 */
import {
  createSolanaRpc, createKeyPairSignerFromBytes, pipe,
  createTransactionMessage, setTransactionMessageFeePayerSigner,
  setTransactionMessageLifetimeUsingBlockhash, appendTransactionMessageInstructions,
  getBase64EncodedWireTransaction, signTransactionMessageWithSigners,
  address, AccountRole,
} from '@solana/kit';
import fs from 'fs';

const RPC_URL = process.env.RPC_URL;
const PAYER_PATH = process.env.PAYER_PATH;
const PROGRAM_ID = process.env.PROGRAM_ID;
const KEYPAIRS = (process.env.KEYPAIRS || '').split(',').map((s) => s.trim()).filter(Boolean);
if (!RPC_URL) throw new Error('Set RPC_URL');
if (!PAYER_PATH) throw new Error('Set PAYER_PATH to a funded keypair JSON');
if (!PROGRAM_ID) throw new Error('Set PROGRAM_ID');
if (!KEYPAIRS.length) throw new Error('Set KEYPAIRS to comma-separated keypair JSON paths');

const rpc = createSolanaRpc(RPC_URL);
const payer = await createKeyPairSignerFromBytes(new Uint8Array(JSON.parse(fs.readFileSync(PAYER_PATH, 'utf8'))));
const progAddr = address(PROGRAM_ID);

const COMPUTE_BUDGET = address('ComputeBudget111111111111111111111111111111');
const IX_CLOSE_ACCT = 3;

const sleep = (ms) => new Promise((r) => setTimeout(r, ms));
const safeJson = (v) => JSON.stringify(v, (_, x) => (typeof x === 'bigint' ? x.toString() : x));

function concat(...parts) {
  const out = new Uint8Array(parts.reduce((a, b) => a + b.length, 0));
  let o = 0;
  for (const p of parts) { out.set(p, o); o += p.length; }
  return out;
}
function u32le(n) { const b = new Uint8Array(4); new DataView(b.buffer).setUint32(0, n >>> 0, true); return b; }

function setComputeUnitLimitIx(units) {
  return { programAddress: COMPUTE_BUDGET, accounts: [], data: concat(new Uint8Array([2]), u32le(units)) };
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

async function sendTx(instructions, { cuLimit = 100_000 } = {}) {
  for (let attempt = 0; attempt < 6; attempt++) {
    try {
      const bh = (await rpc.getLatestBlockhash({ commitment: 'confirmed' }).send()).value;
      const msg = pipe(
        createTransactionMessage({ version: 'legacy' }),
        (m) => setTransactionMessageFeePayerSigner(payer, m),
        (m) => setTransactionMessageLifetimeUsingBlockhash(bh, m),
        (m) => appendTransactionMessageInstructions([setComputeUnitLimitIx(cuLimit), ...instructions], m),
      );
      const signed = await signTransactionMessageWithSigners(msg);
      const sig = await rpc.sendTransaction(getBase64EncodedWireTransaction(signed), {
        encoding: 'base64',
        preflightCommitment: 'confirmed',
      }).send();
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

const balBefore = (await rpc.getBalance(payer.address, { commitment: 'confirmed' }).send()).value;
console.log(`RPC     : ${RPC_URL}`);
console.log(`Program : ${progAddr}`);
console.log(`Payer   : ${payer.address} (${Number(balBefore) / 1e9} SOL before)`);

let totalReclaimed = 0n;
for (const kpPath of KEYPAIRS) {
  const target = await createKeyPairSignerFromBytes(new Uint8Array(JSON.parse(fs.readFileSync(kpPath, 'utf8'))));
  const info = (await rpc.getAccountInfo(target.address, { encoding: 'base64', commitment: 'confirmed' }).send()).value;
  if (!info) {
    console.log(`${target.address}: already closed`);
    continue;
  }
  const lamports = info.lamports;
  console.log(`Closing ${target.address} (${lamports} lamports)...`);
  await sendTx([closeAcctIx(progAddr, target, payer.address)]);
  let gone = false;
  for (let i = 0; i < 20; i++) {
    const after = (await rpc.getAccountInfo(target.address, { encoding: 'base64', commitment: 'confirmed' }).send()).value;
    if (!after) { gone = true; break; }
    await sleep(500);
  }
  if (!gone) throw new Error(`Account ${target.address} still exists after close tx`);
  totalReclaimed += lamports;
  console.log(`  closed ${target.address}; reclaimed ${lamports} lamports (${Number(lamports) / 1e9} SOL)`);
}

const balAfter = (await rpc.getBalance(payer.address, { commitment: 'confirmed' }).send()).value;
console.log(`\nTotal lamports reclaimed: ${totalReclaimed} (${Number(totalReclaimed) / 1e9} SOL)`);
console.log(`Payer balance: ${Number(balBefore) / 1e9} SOL before -> ${Number(balAfter) / 1e9} SOL after`);
console.log(`\nTo close the program itself (not run by this script):`);
console.log(`solana program close ${PROGRAM_ID} --bypass-warning --url ${RPC_URL} --keypair ${PAYER_PATH}`);
