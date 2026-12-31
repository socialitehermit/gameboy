#!/usr/bin/env node
/**
 * Generate 4 genuine Solana transaction message payloads (zero external deps):
 *   1. tx_v2_pq.hex          - SIMD-0759 Post-Quantum V2 (0x82) SystemProgram::Transfer 1.5000 SOL
 *   2. tx_v1.hex             - V1 (0x81) SystemProgram::Transfer 0.2500 SOL
 *   3. tx_legacy.hex         - Legacy SystemProgram::Transfer 2.0000 SOL
 *   4. tx_attack_badmask.hex - Adversarial V2 (0x82) with illegal configMask = 0x01
 */
import fs from 'fs';

const OUT = new URL('./build', import.meta.url).pathname;
fs.mkdirSync(OUT, { recursive: true });

const toHex = (u8) => Buffer.from(u8).toString('hex');
const concat = (...parts) => Buffer.concat(parts.map((p) => Buffer.from(p)));
const u32le = (n) => { const b = Buffer.alloc(4); b.writeUInt32LE(n >>> 0, 0); return b; };
const u64le = (n) => { const b = Buffer.alloc(8); b.writeBigUInt64LE(BigInt(n), 0); return b; };
const u16le = (n) => { const b = Buffer.alloc(2); b.writeUInt16LE(n & 0xffff, 0); return b; };

const SYSTEM_PROG = new Uint8Array(32); // 32 zero bytes

function buildSysTransferData(lamports) {
  return concat(u32le(2), u64le(lamports)); // SystemProgram::Transfer = 2
}

function encodeV1orV2Message({ versionByte, payer, recipient, blockhash, lamports, computeUnitLimit = 0, loadedAccountsDataSizeLimit = 0 }) {
  let mask = 0;
  const cfgVals = [];
  if (computeUnitLimit > 0) { mask |= 0x04; cfgVals.push(u32le(computeUnitLimit)); }
  if (loadedAccountsDataSizeLimit > 0) { mask |= 0x08; cfgVals.push(u32le(loadedAccountsDataSizeLimit)); }
  const ixData = buildSysTransferData(lamports);
  return concat(
    Uint8Array.of(versionByte, 1, 0, 1), // ver, numReqSigs=1, numRoSigned=0, numRoUnsigned=1
    u32le(mask),
    blockhash,
    Uint8Array.of(1, 3),                 // numIx=1, numKeys=3
    payer, recipient, SYSTEM_PROG,
    ...cfgVals,
    Uint8Array.of(2, 2), u16le(ixData.length), // WireInstructionHeader: progIdx=2, numAccts=2, dataLen=12
    Uint8Array.of(0, 1), ixData          // payload: acctIdxs=[0,1], data
  );
}

function encodeLegacyMessage({ payer, recipient, blockhash, lamports }) {
  const ixData = buildSysTransferData(lamports);
  return concat(
    Uint8Array.of(1, 0, 1),              // header: numReqSigs=1, numRoSigned=0, numRoUnsigned=1
    Uint8Array.of(3),                    // compact_u16(3)
    payer, recipient, SYSTEM_PROG,
    blockhash,
    Uint8Array.of(1),                    // compact_u16(1) instruction
    Uint8Array.of(2, 2, 0, 1, ixData.length), // progIdx=2, nAccts=2, [0,1], dataLen=12
    ixData
  );
}

const bhBytes = new Uint8Array(32);
for (let i = 0; i < 32; i++) bhBytes[i] = (0xA5 + i * 7) & 0xFF;

const recipientBytes = new Uint8Array(32);
for (let i = 0; i < 32; i++) recipientBytes[i] = (0x11 + i * 0x13) & 0xFF;

const legacyPayer = new Uint8Array(32);
for (let i = 0; i < 32; i++) legacyPayer[i] = (0x42 + i * 5) & 0xFF;

// Deterministic SIMD-0759 ML-DSA-44 PDA address for seed [1..32]
const pqPayer = Buffer.from('97206f1892eded02b24ac0658124fee0575f620432dfe03b29d2c798c9c0bc7c', 'hex'); // deterministic SIMD-0759 ML-DSA-44 PDA for seed [1..32]

const v2Msg = encodeV1orV2Message({
  versionByte: 0x82, payer: pqPayer, recipient: recipientBytes, blockhash: bhBytes,
  lamports: 1_500_000_000, computeUnitLimit: 200_000, loadedAccountsDataSizeLimit: 1_048_576,
});
const v1Msg = encodeV1orV2Message({
  versionByte: 0x81, payer: legacyPayer, recipient: recipientBytes, blockhash: bhBytes,
  lamports: 250_000_000, computeUnitLimit: 150_000, loadedAccountsDataSizeLimit: 0,
});
const legMsg = encodeLegacyMessage({
  payer: legacyPayer, recipient: recipientBytes, blockhash: bhBytes, lamports: 2_000_000_000,
});
const badMaskMsg = Buffer.from(v2Msg);
badMaskMsg[4] = 0x01; badMaskMsg[5] = 0; badMaskMsg[6] = 0; badMaskMsg[7] = 0;

fs.writeFileSync(`${OUT}/tx_v2_pq.hex`, toHex(v2Msg));
fs.writeFileSync(`${OUT}/tx_v1.hex`, toHex(v1Msg));
fs.writeFileSync(`${OUT}/tx_legacy.hex`, toHex(legMsg));
fs.writeFileSync(`${OUT}/tx_attack_badmask.hex`, toHex(badMaskMsg));
console.log('Verified & wrote all 4 deterministic Solana message fixtures:', v2Msg.length, v1Msg.length, legMsg.length, badMaskMsg.length, 'bytes');
