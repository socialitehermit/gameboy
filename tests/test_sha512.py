#!/usr/bin/env python3
"""Bit-exact test harness for LeanGB/Sha512Rom.lean against hashlib.sha512 in ref_gameboy.py."""
import hashlib
import os
import subprocess
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT / "emulator"))
from constants import OFF_WRAM, OFF_TOTAL_INSNS, calc_header_checksum, calc_global_checksum, NINTENDO_LOGO
from ref_gameboy import RefGameBoy

LEAN_DUMP = r"""
import LeanGB.Lr35902
import LeanGB.Sha512Rom
open LeanGB.Lr35902
open LeanGB.Sha512Rom

#eval show IO Unit from do
  let b0 : Builder := { base := 0x0200 }
  let b := emitSha512 b0
  let code := b.resolve
  let aInit := b.lookup "sha512_init"
  let aUpd  := b.lookup "sha512_update"
  let aFin  := b.lookup "sha512_final"
  IO.println s!"SIZE {code.length}"
  IO.println s!"ADDR {aInit} {aUpd} {aFin}"
  let mut hex := ""
  for x in code do
    let hi := "0123456789abcdef".toList.getD (x.toNat / 16) '0'
    let lo := "0123456789abcdef".toList.getD (x.toNat % 16) '0'
    hex := hex.push hi |>.push lo
  IO.println s!"HEX {hex}"
"""

def build_sha512_blob():
    env = os.environ.copy()
    env["PATH"] = f"{os.path.expanduser('~')}/.elan/bin:" + env.get("PATH", "")
    proc = subprocess.run(
        ["lake", "env", "lean", "--stdin"],
        input=LEAN_DUMP,
        text=True,
        capture_output=True,
        cwd=str(ROOT),
        env=env,
        check=True,
    )
    size = a_init = a_upd = a_fin = None
    code = None
    for line in proc.stdout.splitlines():
        if line.startswith("SIZE "):
            size = int(line.split()[1])
        elif line.startswith("ADDR "):
            _, a_init, a_upd, a_fin = line.split()
            a_init, a_upd, a_fin = int(a_init), int(a_upd), int(a_fin)
        elif line.startswith("HEX "):
            code = bytes.fromhex(line.split()[1])
    assert code is not None and len(code) == size
    return code, a_init, a_upd, a_fin


def run_sha_case(code, a_init, a_upd, a_fin, chunks: list[bytes]):
    rom = bytearray(32768)
    rom[0x0040] = 0xD9  # RETI
    rom[0x0104:0x0134] = NINTENDO_LOGO
    rom[0x0100:0x0104] = bytes([0x00, 0xC3, 0x50, 0x01])  # JP 0x0150
    rom[0x0200:0x0200 + len(code)] = code

    # Place chunks sequentially starting at 0x4000
    cur = 0x4000
    spans = []
    for ch in chunks:
        rom[cur:cur + len(ch)] = ch
        spans.append((cur, len(ch)))
        cur += len(ch)

    # Tiny harness at 0x0150:
    # LD SP, 0xDFFE; CALL sha512_init; for each span: LD HL, addr; LD BC, len; CALL sha512_update;
    # LD DE, 0xC100; CALL sha512_final; LD A, 1; LDH (0xFF), A; EI; HALT; JR -2
    h = bytearray()
    h += bytes([0x31, 0xFE, 0xDF])  # LD SP, 0xDFFE
    h += bytes([0xCD, a_init & 0xFF, a_init >> 8])
    for addr, ln in spans:
        h += bytes([0x21, addr & 0xFF, addr >> 8])
        h += bytes([0x01, ln & 0xFF, ln >> 8])
        h += bytes([0xCD, a_upd & 0xFF, a_upd >> 8])
    h += bytes([0x11, 0x00, 0xC1])  # LD DE, 0xC100
    h += bytes([0xCD, a_fin & 0xFF, a_fin >> 8])
    h += bytes([0xF3, 0x76])
    assert len(h) <= 0xB0
    rom[0x0150:0x0150 + len(h)] = h
    rom[0x014D] = calc_header_checksum(rom)
    gchk = calc_global_checksum(rom)
    rom[0x014E] = (gchk >> 8) & 0xFF
    rom[0x014F] = gchk & 0xFF

    gb = RefGameBoy(rom)
    assert gb.init() == 0
    for _ in range(60):
        gb.step_frame(0, 60000, 0)
        if gb.state[21] == 1:  # OFF_HALTED
            break
    assert gb.state[21] == 1, "SHA-512 did not halt within budget"
    digest = bytes(gb.state[OFF_WRAM + 0x100 : OFF_WRAM + 0x140])
    insns = int.from_bytes(gb.state[OFF_TOTAL_INSNS : OFF_TOTAL_INSNS + 8], "little")
    return digest, insns


def main():
    code, a_init, a_upd, a_fin = build_sha512_blob()
    print(f"Sha512Rom emitted size: {len(code)} bytes (init=0x{a_init:04x}, upd=0x{a_upd:04x}, fin=0x{a_fin:04x})")

    seed = bytes.fromhex("9d61b19deffd5a60ba844af492ec2cc44449c5697b326919703bac031cae7f60")
    cases = [
        ("empty", [b""]),
        ("abc", [b"abc"]),
        ("rfc8032_seed_32B", [seed]),
        ("len_111", [bytes((i * 7 + 3) & 0xFF for i in range(111))]),
        ("len_112", [bytes((i * 11 + 5) & 0xFF for i in range(112))]),
        ("len_127", [bytes((i * 13 + 1) & 0xFF for i in range(127))]),
        ("len_128", [bytes((i * 17 + 9) & 0xFF for i in range(128))]),
        ("len_129", [bytes((i * 19 + 2) & 0xFF for i in range(129))]),
        ("len_164", [bytes((i * 23 + 4) & 0xFF for i in range(164))]),
        ("stream_32_164", [bytes(range(32)), bytes((i * 29) & 0xFF for i in range(164))]),
        ("stream_32_32_236", [bytes(range(32)), bytes(range(32, 64)), bytes((i * 31 + 7) & 0xFF for i in range(236))]),
        ("stream_with_empty", [b"", b"hello ", b"", b"world"]),
    ]

    passed = 0
    for name, chunks in cases:
        got, insns = run_sha_case(code, a_init, a_upd, a_fin, chunks)
        exp = hashlib.sha512(b"".join(chunks)).digest()
        if got != exp:
            print(f"  FAIL {name}: got={got.hex()} exp={exp.hex()}")
            sys.exit(1)
        print(f"  PASS {name:20s} | insns={insns:7d} | sha512={got.hex()[:24]}...")
        passed += 1
    print(f"\nSHA-512 suite: {passed}/{len(cases)} PASSED (0 failed)")


if __name__ == "__main__":
    main()
