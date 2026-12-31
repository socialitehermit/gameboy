#!/usr/bin/env node
/**
 * Pack all 4 Solana signer transactions (V2 PQ, Legacy 3-ix !DANGER!, V0 + ALT, V1 TX)
 * into a single 32 KB MBC0 Lean 4 cartridge (`docs/roms/signer_multi4.gb`), and emit
 * the 2,048-byte compact Space Invaders ROM (`docs/roms/gb_invaders_2kb.gb`).
 *
 * Slot layout inside 0x4000..0x4FFF (selected by Frame-0 D-pad mask when "M4" is at 0x3FB8):
 *   slot 0 (joy 0x00) -> 0x4000 : V2 PQ (SIMD-0759)
 *   slot 1 (joy 0x01) -> 0x4400 : Legacy 3-ix (!DANGER!)
 *   slot 2 (joy 0x02) -> 0x4800 : V0 + ALT
 *   slot 3 (joy 0x04) -> 0x4C00 : V1 (0x81) Transfer
 */
import fs from 'fs';
import path from 'path';

const ROOT = path.resolve(new URL('..', import.meta.url).pathname);
const BUILD = path.join(ROOT, 'build');
const DOCS_ROMS = path.join(ROOT, 'docs', 'roms');

// Base ROM emitted by Lean 4 using RFC 8032 test vector 1 seed/pubkey
const baseRom = new Uint8Array(fs.readFileSync(path.join(BUILD, 'signer_v1.gb')));
if (baseRom.length !== 32768) throw new Error(`Unexpected ROM size: ${baseRom.length}`);
const walletPub = baseRom.subarray(0x3fdc, 0x3ffc); // d75a980182b10ab7...

function readHex(file) {
  const hex = fs.readFileSync(path.join(BUILD, file), 'utf8').trim();
  const out = new Uint8Array(hex.length / 2);
  for (let i = 0; i < out.length; i++) out[i] = parseInt(hex.slice(i * 2, i * 2 + 2), 16);
  return out;
}

const txV2 = readHex('tx_v2_pq.hex');
// Align V2 PQ payer pubkey (offset 42..73) with the shared RFC 8032 test vector 1 wallet
txV2.set(walletPub, 42);
const txLegacy = readHex('tx_legacy_multi_danger.hex');
const txV0Alt = readHex('tx_v0_alt.hex');
const txV1 = readHex('tx_v1.hex');

const slots = [
  { id: 'v2_pq', bootJoy: 0x00, bytes: txV2 },
  { id: 'legacy_multi_danger', bootJoy: 0x01, bytes: txLegacy },
  { id: 'v0_alt', bootJoy: 0x02, bytes: txV0Alt },
  { id: 'v1', bootJoy: 0x04, bytes: txV1 },
];

const rom = new Uint8Array(baseRom);
rom.fill(0, 0x4000, 0x5000);

// Write "M4" magic at 0x3FB8 and 4 x u16 LE slot lengths at 0x3FB0..0x3FB7
rom[0x3fb8] = 0x4d; // 'M'
rom[0x3fb9] = 0x34; // '4'
for (let i = 0; i < 4; i++) {
  const s = slots[i];
  if (s.bytes.length < 4 || s.bytes.length > 1024) {
    throw new Error(`Slot ${i} (${s.id}) len ${s.bytes.length} out of 1 KB slot`);
  }
  rom[0x3fb0 + i * 2] = s.bytes.length & 0xff;
  rom[0x3fb0 + i * 2 + 1] = (s.bytes.length >> 8) & 0xff;
  rom.set(s.bytes, 0x4000 + i * 0x400);
}
// Also mirror slot 0 length at 0x3FFE for single-tx tooling compatibility
rom[0x3ffe] = slots[0].bytes.length & 0xff;
rom[0x3fff] = (slots[0].bytes.length >> 8) & 0xff;

// Recompute Nintendo header checksum (0x014D) and global checksum (0x014E..0x014F)
let chk = 0;
for (let a = 0x0134; a < 0x014d; a++) chk = (chk - rom[a] - 1) & 0xff;
rom[0x014d] = chk;
let g = 0;
for (let i = 0; i < rom.length; i++) {
  if (i !== 0x014e && i !== 0x014f) g = (g + rom[i]) & 0xffff;
}
rom[0x014e] = (g >> 8) & 0xff;
rom[0x014f] = g & 0xff;

const multiPath = path.join(DOCS_ROMS, 'signer_multi4.gb');
fs.writeFileSync(multiPath, rom);
console.log(`Wrote ${multiPath} (32,768 B, M4 4-in-1, hdrChk=0x${chk.toString(16).padStart(2, '0')})`);
for (let i = 0; i < 4; i++) {
  console.log(`  slot ${i} (bootJoy=0x${slots[i].bootJoy.toString(16).padStart(2, '0')}): ${slots[i].id.padEnd(20)} ${slots[i].bytes.length} B @ 0x${(0x4000 + i * 0x400).toString(16)}`);
}

// Emit 2,048-byte compact Space Invaders ROM (all bytes >= 2048 are verified 0x00)
const fullInv = new Uint8Array(fs.readFileSync(path.join(DOCS_ROMS, 'gb_invaders.gb')));
for (let i = 2048; i < fullInv.length; i++) {
  if (fullInv[i] !== 0) throw new Error(`gb_invaders.gb has non-zero byte at 0x${i.toString(16)}`);
}
const inv2kPath = path.join(DOCS_ROMS, 'gb_invaders_2kb.gb');
fs.writeFileSync(inv2kPath, fullInv.subarray(0, 2048));
console.log(`Wrote ${inv2kPath} (2,048 B compact Space Invaders)`);
