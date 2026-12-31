#!/usr/bin/env node
/**
 * Generate 7 deterministic Solana transaction message fixtures (zero external npm deps)
 * into build/*.hex plus build/tx_fixtures.json:
 *   tx_v2_pq.hex                - V2 PQ (0x82) System Transfer 1.5000 SOL, cfgMask=0x0C
 *   tx_v1.hex                   - V1 (0x81) System Transfer 0.2500 SOL, cfgMask=0x04
 *   tx_legacy_multi_danger.hex  - 3-ix Legacy: ComputeBudget + SPL Approve (DANGER) + System Transfer
 *   tx_v0_alt.hex               - 2-ix V0 (0x80) with 1 Address Lookup Table (1 writable + 1 readonly)
 *   tx_attack_badmask.hex       - V2 with illegal configMask = 0x01
 *   tx_attack_trailing.hex      - valid V2 + 1 sneaky trailing byte 0x00
 *   tx_attack_notsigner.hex     - valid V2 bytes, wallet is RFC 8032 test pubkey (not a signer)
 */
import fs from 'fs';

const OUT = new URL('./build', import.meta.url).pathname;
fs.mkdirSync(OUT, { recursive: true });

const toHex = (u8) => Buffer.from(u8).toString('hex');
const concat = (...parts) => Buffer.concat(parts.map((p) => Buffer.from(p)));
const u32le = (n) => { const b = Buffer.alloc(4); b.writeUInt32LE(n >>> 0, 0); return b; };
const u64le = (n) => { const b = Buffer.alloc(8); b.writeBigUInt64LE(BigInt(n), 0); return b; };
const u16le = (n) => { const b = Buffer.alloc(2); b.writeUInt16LE(n & 0xffff, 0); return b; };

const SYSTEM_PROG = new Uint8Array(32);
const COMPUTE_BUDGET = Buffer.from('0306466fe5211732ffecadba72c39be7bc8ce5bbc5f7126b2c439b3a40000000', 'hex');
const SPL_TOKEN = Buffer.from('06ddf6e1d765a193d9cbe146ceeb79ac1cb485ed5f5b37913a8cf5857eff00a9', 'hex');
const MEMO_V2 = Buffer.from('054a535a992921064d24e87160da387c7c35b5ddbc92bb81e41fa8404105448d', 'hex');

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

function encodeLegacyMessage({ payer, recipient, blockhash, instructions, extraKeys = [] }) {
  const keys = [payer, recipient, ...extraKeys];
  const numSigs = 1, numRoSigned = 0, numRoUnsigned = extraKeys.length;
  return concat(
    Uint8Array.of(numSigs, numRoSigned, numRoUnsigned),
    Uint8Array.of(keys.length), // compact_u16(numKeys) (< 128)
    ...keys,
    blockhash,
    Uint8Array.of(instructions.length),
    ...instructions.map((ix) => concat(
      Uint8Array.of(ix.progIdx, ix.accts.length), // compact_u16(<128) both
      Uint8Array.from(ix.accts),
      Uint8Array.of(ix.data.length),
      ix.data,
    )),
  );
}

const bhBytes = new Uint8Array(32);
for (let i = 0; i < 32; i++) bhBytes[i] = (0xA5 + i * 7) & 0xFF;

const recipientBytes = new Uint8Array(32);
for (let i = 0; i < 32; i++) recipientBytes[i] = (0x11 + i * 0x13) & 0xFF;

// RFC 8032 Ed25519 Test Vector 1 (legacyPayer)
const legacySeed = Buffer.from('9d61b19deffd5a60ba844af492ec2cc44449c5697b326919703bac031cae7f60', 'hex');
const legacyPayer = Buffer.from('d75a980182b10ab7d54bfed3c964073a0ee172f3daa62325af021a68f707511a', 'hex');

// RFC 8032 Ed25519 Test Vector 2 (pqPayer)
const pqSeed = Buffer.from('4ccd089b28ff96da9db6c346ec114e0f5b8a319f35aba624da8cf6ed4fb8a6fb', 'hex');
const pqPayer = Buffer.from('3d4017c3e843895a92b70aa74d1b7ebc9c982ccf2ec4968cc0cd55f12af4660c', 'hex');

// RFC 8032 Ed25519 Test Vector 3 (not a signer of our fixtures)
const notSignerSeed = Buffer.from('c5aa8df43f9f837bedb7442f31dcb7b166d38535076f094b85ce3a2e0b4458f7', 'hex');
const rfc8032Pubkey = Buffer.from('fc51cd8e6218a1a38da47ed00230f0580816ed13ba3303ac5deb911548908025', 'hex');

// 1. V2 PQ clear-sign approve
const v2Msg = encodeV1orV2Message({
  versionByte: 0x82, payer: pqPayer, recipient: recipientBytes, blockhash: bhBytes,
  lamports: 1_500_000_000, computeUnitLimit: 200_000, loadedAccountsDataSizeLimit: 1_048_576,
});

// 2. V1 reject
const v1Msg = encodeV1orV2Message({
  versionByte: 0x81, payer: legacyPayer, recipient: recipientBytes, blockhash: bhBytes,
  lamports: 250_000_000, computeUnitLimit: 150_000, loadedAccountsDataSizeLimit: 0,
});

// 3. Legacy 3-ix: ComputeBudget SetCU + SPL Approve (DANGER) + System Transfer
// keys: [payer(0), recipient(1), SYSTEM(2), COMPUTE_BUDGET(3), SPL_TOKEN(4)]
const multiLegacyMsg = encodeLegacyMessage({
  payer: legacyPayer, recipient: recipientBytes, blockhash: bhBytes,
  extraKeys: [SYSTEM_PROG, COMPUTE_BUDGET, SPL_TOKEN],
  instructions: [
    { progIdx: 3, accts: [], data: concat(Uint8Array.of(2), u32le(200_000)) },                    // SetComputeUnitLimit 5 B
    { progIdx: 4, accts: [0, 1], data: concat(Uint8Array.of(4), u64le(500_000_000)) },            // SPL Approve 9 B -> DANGER
    { progIdx: 2, accts: [0, 1], data: concat(u32le(2), u64le(500_000_000)) },                    // System Transfer 12 B
  ],
});

// 4. V0 (0x80) 2-ix with 1 ALT (1 writable index + 1 readonly index)
// static keys: [payer(0), recipient(1), MEMO_V2(2), SYSTEM(3)], totalKeys = 4 + 2 = 6
// ix 1 references ALT account index 4 (>= numStaticKeys=4) as its destination account
const memoText = Uint8Array.from(Buffer.from('SOLANA GB V0', 'ascii'));
const v0AltMsg = concat(
  Uint8Array.of(0x80, 1, 0, 2),        // ver V0, numReqSigs=1, numRoSigned=0, numRoUnsigned=2
  Uint8Array.of(4),                    // compact_u16(numStaticKeys=4)
  legacyPayer, recipientBytes, MEMO_V2, SYSTEM_PROG,
  bhBytes,
  Uint8Array.of(2),                    // compact_u16(numIx=2)
  // ix 0: Memo v2 "SOLANA GB V0"
  Uint8Array.of(2, 1, 0, memoText.length), Uint8Array.from(memoText),
  // ix 1: System transfer referencing ALT key index 4 (acct 4 >= numStaticKeys)
  Uint8Array.of(3, 2, 0, 4, 12), concat(u32le(2), u64le(500_000_000)),
  // ALT table: 1 table
  Uint8Array.of(1),
  SYSTEM_PROG,                         // 32-byte table key (deterministic)
  Uint8Array.of(1), Uint8Array.of(4),  // 1 writable index
  Uint8Array.of(1), Uint8Array.of(5),  // 1 readonly index
);

// 5. Adversarial: illegal configMask = 0x01
const badMaskMsg = Buffer.from(v2Msg);
badMaskMsg[4] = 0x01; badMaskMsg[5] = 0; badMaskMsg[6] = 0; badMaskMsg[7] = 0;

// 6. Adversarial: valid V2 + 1 trailing byte
const trailingMsg = concat(v2Msg, Uint8Array.of(0x00));

// 7. Adversarial: valid V2 bytes, wallet is RFC 8032 pubkey (not a signer)
const notSignerMsg = Buffer.from(v2Msg);

const fixtures = [
  { name: 'v2_pq', hexFile: 'tx_v2_pq.hex', romFile: 'signer_v2_pq.gb', msg: v2Msg,
    seedHex: toHex(pqSeed), walletHex: toHex(pqPayer), walletName: 'pqPayer', verTag: 3, progKind: 1, cfgMask: 0x0C, cfgLen: 8,
    lamports: '1500000000', action: 'approve',
    script: [{ joy: 0x00, expectStatus: 0x01 }, { joy: 0x10, expectStatus: 0xA1, signEd25519: true }] },
  { name: 'v1', hexFile: 'tx_v1.hex', romFile: 'signer_v1.gb', msg: v1Msg,
    seedHex: toHex(legacySeed), walletHex: toHex(legacyPayer), walletName: 'legacyPayer', verTag: 2, progKind: 1, cfgMask: 0x04, cfgLen: 4,
    lamports: '250000000', action: 'reject',
    script: [{ joy: 0x00, expectStatus: 0x01 }, { joy: 0x20, expectStatus: 0xB0 }] },
  { name: 'legacy_multi_danger', hexFile: 'tx_legacy_multi_danger.hex', romFile: 'signer_legacy_multi_danger.gb',
    msg: multiLegacyMsg, seedHex: toHex(legacySeed), walletHex: toHex(legacyPayer), walletName: 'legacyPayer', verTag: 0, progKind: 13,
    cfgMask: 0, cfgLen: 0, lamports: '500000000', action: 'multi_approve',
    script: [
      { joy: 0x00, expectStatus: 0x01, expectPage: 0, expectMaxViewed: 0, expectDanger: 1 },
      { joy: 0x10, expectStatus: 0x01, expectPage: 0, expectMaxViewed: 0, expectDanger: 1 }, // premature BTN_A blocked
      { joy: 0x01, expectStatus: 0x01, expectPage: 1, expectMaxViewed: 1, expectDanger: 1, expectAmount: '500000000', expectTo: true }, // Right -> page 1 (DANGER)
      { joy: 0x00, expectStatus: 0x01, expectPage: 1, expectMaxViewed: 1, expectDanger: 1 }, // release D-pad (tests rising-edge debounce)
      { joy: 0x01, expectStatus: 0x01, expectPage: 2, expectMaxViewed: 2, expectDanger: 1, expectAmount: '500000000', expectTo: true }, // Right -> page 2 (sticky DANGER)
      { joy: 0x10, expectStatus: 0xA1, expectPage: 2, expectMaxViewed: 2, expectDanger: 1, signEd25519: true }, // BTN_A signs Ed25519!
    ] },
  { name: 'v0_alt', hexFile: 'tx_v0_alt.hex', romFile: 'signer_v0_alt.gb', msg: v0AltMsg,
    seedHex: toHex(legacySeed), walletHex: toHex(legacyPayer), walletName: 'legacyPayer', verTag: 1, progKind: 16, cfgMask: 0, cfgLen: 0,
    lamports: '500000000', action: 'multi_approve',
    script: [
      { joy: 0x00, expectStatus: 0x01, expectPage: 0, expectMaxViewed: 0 },
      { joy: 0x01, expectStatus: 0x01, expectPage: 1, expectMaxViewed: 1, expectAmount: '500000000', expectAltBadge: 1 },
      { joy: 0x10, expectStatus: 0xA1, expectPage: 1, expectMaxViewed: 1, signEd25519: true },
    ] },
  { name: 'attack_badmask', hexFile: 'tx_attack_badmask.hex', romFile: 'signer_attack_badmask.gb', msg: badMaskMsg,
    seedHex: toHex(pqSeed), walletHex: toHex(pqPayer), walletName: 'pqPayer', verTag: 3, progKind: 0xFF, cfgMask: 0x01, cfgLen: 0,
    lamports: '0', action: 'blocked',
    script: [{ joy: 0x00, expectStatus: 0xEE }, { joy: 0x10, expectStatus: 0xEE }] },
  { name: 'attack_trailing', hexFile: 'tx_attack_trailing.hex', romFile: 'signer_attack_trailing.gb', msg: trailingMsg,
    seedHex: toHex(pqSeed), walletHex: toHex(pqPayer), walletName: 'pqPayer', verTag: 3, progKind: 0xFF, cfgMask: 0x0C, cfgLen: 8,
    lamports: '0', action: 'blocked',
    script: [{ joy: 0x00, expectStatus: 0xEE }, { joy: 0x10, expectStatus: 0xEE }] },
  { name: 'attack_notsigner', hexFile: 'tx_attack_notsigner.hex', romFile: 'signer_attack_notsigner.gb', msg: notSignerMsg,
    seedHex: toHex(notSignerSeed), walletHex: toHex(rfc8032Pubkey), walletName: 'rfc8032Pubkey', verTag: 3, progKind: 1, cfgMask: 0x0C, cfgLen: 8,
    lamports: '1500000000', action: 'not_signer',
    script: [
      { joy: 0x00, expectStatus: 0xEE, expectWalletIsSigner: 0 },
      { joy: 0x10, expectStatus: 0xEE, expectWalletIsSigner: 0 },
    ] },
];

for (const f of fixtures) {
  fs.writeFileSync(`${OUT}/${f.hexFile}`, toHex(f.msg));
}

const meta = {
  recipientHex8: toHex(recipientBytes.subarray(0, 8)),
  blockhashHex8: toHex(bhBytes.subarray(0, 8)),
  pqAddress: 'BAwFLLhTTUFeGyrAGQmE9BFvyT3yRrabvfLXA8hZk3Kh',
  cases: fixtures.map((f) => ({
    name: f.name,
    hexFile: f.hexFile,
    romFile: f.romFile,
    msgLen: f.msg.length,
    seedHex: f.seedHex,
    walletHex: f.walletHex,
    walletName: f.walletName,
    verTag: f.verTag,
    progKind: f.progKind,
    cfgMask: f.cfgMask,
    cfgLen: f.cfgLen,
    lamports: f.lamports,
    action: f.action,
    script: f.script,
  })),
};
fs.writeFileSync(`${OUT}/tx_fixtures.json`, JSON.stringify(meta, null, 2));
console.log(`Wrote ${fixtures.length} deterministic Solana message fixtures + tx_fixtures.json:`);
for (const f of fixtures) console.log(`  ${f.hexFile.padEnd(28)} ${String(f.msg.length).padStart(4)} B | action=${f.action}`);
