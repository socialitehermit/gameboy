#!/usr/bin/env python3
"""End-to-end RFC 8032 Ed25519 signing test for LeanGB/Ed25519SignRom.lean in ref_gameboy.py."""
import os
import subprocess
import sys
import time
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT / "emulator"))
from constants import OFF_WRAM, OFF_HRAM, OFF_TOTAL_INSNS, OFF_HALTED, calc_header_checksum, calc_global_checksum, NINTENDO_LOGO
from ref_gameboy import RefGameBoy

LEAN_DUMP = r"""
import LeanGB.Lr35902
import LeanGB.Sha512Rom
import LeanGB.Field25519Rom
import LeanGB.Ed25519SignRom
import LeanGB.Ed25519Tables
import LeanGB.ScrubRom
open LeanGB.Lr35902
open LeanGB.Sha512Rom
open LeanGB.Field25519Rom
open LeanGB.Ed25519SignRom
open LeanGB.Ed25519Tables
open LeanGB.ScrubRom

def toHex (bs : List UInt8) : String := Id.run do
  let mut s := ""
  for x in bs do
    let hi := "0123456789abcdef".toList.getD (x.toNat / 16) '0'
    let lo := "0123456789abcdef".toList.getD (x.toNat % 16) '0'
    s := s.push hi |>.push lo
  return s

#eval show IO Unit from do
  let b0 : Builder := { base := 0x0300 }
  let b1 := emitSha512 b0
  let b2 := emitField25519 b1
  let b3 := emitEd25519Sign b2
  let code := b3.resolve
  IO.println s!"SIZE {code.length}"
  IO.println s!"SIGN {b3.lookup "ed25519_sign"}"
  IO.println s!"CODE {toHex code}"
  IO.println s!"QS {toHex quarterSquareTable}"
  IO.println s!"COMB {toHex ed25519CombTable.toList}"
  IO.println s!"SCRUB {toHex emitScrubSigningRam}"
  IO.println s!"SCRUBADDR {addrScrubRam}"
"""

def load_blobs():
    env = os.environ.copy()
    env["PATH"] = f"{os.path.expanduser('~')}/.elan/bin:" + env.get("PATH", "")
    proc = subprocess.run(
        ["lake", "env", "lean", "--stdin"],
        input=LEAN_DUMP, text=True, capture_output=True, cwd=str(ROOT), env=env, check=True,
    )
    code = qs = comb = scrub = None
    a_sign = scrub_addr = None
    for line in proc.stdout.splitlines():
        parts = line.split()
        if parts[0] == "SIGN":
            a_sign = int(parts[1])
        elif parts[0] == "CODE":
            code = bytes.fromhex(parts[1])
        elif parts[0] == "QS":
            qs = bytes.fromhex(parts[1])
        elif parts[0] == "COMB":
            comb = bytes.fromhex(parts[1])
        elif parts[0] == "SCRUB":
            scrub = bytes.fromhex(parts[1])
        elif parts[0] == "SCRUBADDR":
            scrub_addr = int(parts[1])
    assert code and qs and comb and scrub and len(qs) == 1024 and len(comb) == 12288
    assert scrub_addr == 0x02A0, f"scrub addr 0x{scrub_addr:04x} != 0x02A0"
    assert len(scrub) <= 96, f"scrub routine too big: {len(scrub)} B (limit 96)"
    assert 0x0300 + len(code) < 0x3A00, f"crypto code overruns quarter-square table: {0x0300 + len(code):#x}"
    return code, qs, comb, a_sign, scrub


RFC_VECTORS = [
    (
        "RFC8032_vec1_empty",
        bytes.fromhex("9d61b19deffd5a60ba844af492ec2cc44449c5697b326919703bac031cae7f60"),
        bytes.fromhex("d75a980182b10ab7d54bfed3c964073a0ee172f3daa62325af021a68f707511a"),
        b"",
        bytes.fromhex("e5564300c360ac729086e2cc806e828a84877f1eb8e5d974d873e065224901555fb8821590a33bacc61e39701cf9b46bd25bf5f0595bbe24655141438e7a100b"),
    ),
    (
        "RFC8032_vec2_1B",
        bytes.fromhex("4ccd089b28ff96da9db6c346ec114e0f5b8a319f35aba624da8cf6ed4fb8a6fb"),
        bytes.fromhex("3d4017c3e843895a92b70aa74d1b7ebc9c982ccf2ec4968cc0cd55f12af4660c"),
        bytes.fromhex("72"),
        bytes.fromhex("92a009a9f0d4cab8720e820b5f642540a2b27b5416503f8fb3762223ebdb69da085ac1e43e15996e458f3613d0f11d8c387b2eaeb4302aeeb00d291612bb0c00"),
    ),
    (
        "RFC8032_vec3_2B",
        bytes.fromhex("c5aa8df43f9f837bedb7442f31dcb7b166d38535076f094b85ce3a2e0b4458f7"),
        bytes.fromhex("fc51cd8e6218a1a38da47ed00230f0580816ed13ba3303ac5deb911548908025"),
        bytes.fromhex("af82"),
        bytes.fromhex("6291d657deec24024827e69c3abe01a30ce548a284743a445e3680d7db5ac3ac18ff9b538d16f290ae67f760984dc6594a7c15e9716ed28dc027beceea1ec40a"),
    ),
]


def run_sign(code, qs, comb, a_sign, scrub, seed: bytes, pub: bytes, msg: bytes):
    rom = bytearray(32768)
    rom[0x0040] = 0xD9
    rom[0x0104:0x0134] = NINTENDO_LOGO
    rom[0x0100:0x0104] = bytes([0x00, 0xC3, 0x50, 0x01])
    rom[0x02A0:0x02A0 + len(scrub)] = scrub
    rom[0x0300:0x0300 + len(code)] = code
    rom[0x3A00:0x3E00] = qs
    rom[0x3FBC:0x3FDC] = seed
    rom[0x3FDC:0x3FFC] = pub
    rom[0x4000:0x4000 + len(msg)] = msg
    rom[0x5000:0x8000] = comb

    h = bytearray([0x31, 0xFE, 0xDF])  # LD SP, 0xDFFE
    h += bytes([0x21, 0x00, 0x40])     # LD HL, 0x4000
    h += bytes([0x01, len(msg) & 0xFF, len(msg) >> 8])
    h += bytes([0xCD, a_sign & 0xFF, a_sign >> 8])
    h += bytes([0xF3, 0x76])           # DI; HALT
    rom[0x0150:0x0150 + len(h)] = h
    rom[0x014D] = calc_header_checksum(rom)
    gchk = calc_global_checksum(rom)
    rom[0x014E] = (gchk >> 8) & 0xFF
    rom[0x014F] = gchk & 0xFF

    gb = RefGameBoy(rom)
    assert gb.init() == 0
    t0 = time.time()
    chunks = 0
    for _ in range(1200):
        gb.step_frame(0, 65000, 0)
        chunks += 1
        if gb.state[OFF_HALTED] == 1:
            break
    elapsed = time.time() - t0
    assert gb.state[OFF_HALTED] == 1, f"ed25519_sign did not halt after {chunks} chunks"
    sig = bytes(gb.state[OFF_WRAM + 0x100 : OFF_WRAM + 0x140])
    insns = int.from_bytes(gb.state[OFF_TOTAL_INSNS : OFF_TOTAL_INSNS + 8], "little")
    wram = bytes(gb.state[OFF_WRAM : OFF_WRAM + 0x1000])
    hram = bytes(gb.state[OFF_HRAM : OFF_HRAM + 0x80])
    assert wram[0x600:0xF00] == bytes(0x900), "scrub failed: WRAM 0xC600..0xCEFF not all zero"
    assert hram[0x00:0x20] == bytes(0x20), "scrub failed: HRAM 0xFF80..0xFF9F not all zero"
    assert wram[0x51] == 8, f"wramScrubRounds {wram[0x51]} != 8"
    return sig, insns, chunks, elapsed


def main():
    code, qs, comb, a_sign, scrub = load_blobs()
    print(f"Total crypto code (SHA-512 + Field25519 + Ed25519Sign): {len(code)} bytes (ed25519_sign @ 0x{a_sign:04x})")
    print(f"Tables: 1,024 B quarter-square + 12,288 B 16-table comb; scrub {len(scrub)} B @ 0x02A0")

    passed = 0
    for name, seed, pub, msg, exp_sig in RFC_VECTORS:
        sig, insns, chunks, dt = run_sign(code, qs, comb, a_sign, scrub, seed, pub, msg)
        if sig != exp_sig:
            print(f"  FAIL {name}:")
            print(f"    got R={sig[:32].hex()}")
            print(f"    exp R={exp_sig[:32].hex()}")
            print(f"    got S={sig[32:].hex()}")
            print(f"    exp S={exp_sig[32:].hex()}")
            sys.exit(1)
        print(f"  PASS {name:20s} | insns={insns:,} | chunks={chunks} | wall={dt:.2f}s | sig={sig.hex()[:24]}...")
        passed += 1
    print(f"\nEd25519 RFC 8032 suite: {passed}/{len(RFC_VECTORS)} PASSED (0 failed)")


if __name__ == "__main__":
    main()
