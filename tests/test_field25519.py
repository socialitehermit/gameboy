#!/usr/bin/env python3
"""Bit-exact test harness for LeanGB/Field25519Rom.lean in ref_gameboy.py."""
import os
import random
import subprocess
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT / "emulator"))
from constants import OFF_WRAM, OFF_TOTAL_INSNS, calc_header_checksum, calc_global_checksum, NINTENDO_LOGO
from ref_gameboy import RefGameBoy

P = (1 << 255) - 19
D_ED = (-121665 * pow(121666, P - 2, P)) % P
BASE_X = 15112221349535400772501151409588531511454012693041857206046113283949847762202
BASE_Y = 46316835694926478169428394003475163141307993866256225615783033603165251855960

LEAN_DUMP = r"""
import LeanGB.Lr35902
import LeanGB.Field25519Rom
open LeanGB.Lr35902
open LeanGB.Field25519Rom

def toHex (bs : List UInt8) : String := Id.run do
  let mut s := ""
  for x in bs do
    let hi := "0123456789abcdef".toList.getD (x.toNat / 16) '0'
    let lo := "0123456789abcdef".toList.getD (x.toNat % 16) '0'
    s := s.push hi |>.push lo
  return s

#eval show IO Unit from do
  let b0 : Builder := { base := 0x0200 }
  let b := emitField25519 b0
  let code := b.resolve
  IO.println s!"SIZE {code.length}"
  for lbl in ["fe_copy","fe_add","fe_sub","fe_neg","fe_mul","fe_sq","fe_inv","fe_canon","fe_cmov","fe_cswap"] do
    IO.println s!"LBL {lbl} {b.lookup lbl}"
  IO.println s!"CODE {toHex code}"
  IO.println s!"QS {toHex quarterSquareTable}"
"""

def load_field_blobs():
    env = os.environ.copy()
    env["PATH"] = f"{os.path.expanduser('~')}/.elan/bin:" + env.get("PATH", "")
    proc = subprocess.run(
        ["lake", "env", "lean", "--stdin"],
        input=LEAN_DUMP, text=True, capture_output=True, cwd=str(ROOT), env=env, check=True,
    )
    lbls = {}
    code = qs = None
    for line in proc.stdout.splitlines():
        parts = line.split()
        if parts[0] == "LBL":
            lbls[parts[1]] = int(parts[2])
        elif parts[0] == "CODE":
            code = bytes.fromhex(parts[1])
        elif parts[0] == "QS":
            qs = bytes.fromhex(parts[1])
    assert code is not None and qs is not None and len(qs) == 1024
    return code, qs, lbls


def n2b(x: int) -> bytes:
    return (x & ((1 << 256) - 1)).to_bytes(32, "little")


def b2n(b: bytes) -> int:
    return int.from_bytes(b, "little")


def make_rom(code, qs, harness: bytes, init_wram: dict[int, bytes]):
    rom = bytearray(32768)
    rom[0x0040] = 0xD9
    rom[0x0104:0x0134] = NINTENDO_LOGO
    rom[0x0100:0x0104] = bytes([0x00, 0xC3, 0x50, 0x01])
    rom[0x0200:0x0200 + len(code)] = code
    rom[0x3A00:0x3E00] = qs
    rom[0x0150:0x0150 + len(harness)] = harness
    rom[0x014D] = calc_header_checksum(rom)
    gchk = calc_global_checksum(rom)
    rom[0x014E] = (gchk >> 8) & 0xFF
    rom[0x014F] = gchk & 0xFF
    gb = RefGameBoy(rom)
    assert gb.init() == 0
    for addr, data in init_wram.items():
        off = OFF_WRAM + (addr - 0xC000)
        gb.state[off:off + len(data)] = data
    return gb


def run_until_halt(gb, max_frames=400):
    for _ in range(max_frames):
        gb.step_frame(0, 60000, 0)
        if gb.state[21] == 1:
            break
    assert gb.state[21] == 1, "Field25519 op did not halt"
    return int.from_bytes(gb.state[OFF_TOTAL_INSNS : OFF_TOTAL_INSNS + 8], "little")


def wram_get(gb, addr, n=32):
    off = OFF_WRAM + (addr - 0xC000)
    return bytes(gb.state[off:off + n])


def call_binop(code, qs, fn_addr, a_int, b_int, dst_addr=0xC200, a_addr=0xC100, b_addr=0xC140):
    h = bytearray([0x31, 0xFE, 0xDF])
    h += bytes([0x21, a_addr & 0xFF, a_addr >> 8])
    h += bytes([0x11, b_addr & 0xFF, b_addr >> 8])
    h += bytes([0x01, dst_addr & 0xFF, dst_addr >> 8])
    h += bytes([0xCD, fn_addr & 0xFF, fn_addr >> 8])
    h += bytes([0xF3, 0x76])
    init = {a_addr: n2b(a_int)}
    if b_addr != a_addr:
        init[b_addr] = n2b(b_int)
    gb = make_rom(code, qs, bytes(h), init)
    insns = run_until_halt(gb)
    return b2n(wram_get(gb, dst_addr)), insns


def call_unop(code, qs, fn_addr, a_int, dst_addr=0xC200, a_addr=0xC100, max_frames=400):
    h = bytearray([0x31, 0xFE, 0xDF])
    h += bytes([0x21, a_addr & 0xFF, a_addr >> 8])
    h += bytes([0x11, dst_addr & 0xFF, dst_addr >> 8])
    h += bytes([0xCD, fn_addr & 0xFF, fn_addr >> 8])
    h += bytes([0xF3, 0x76])
    gb = make_rom(code, qs, bytes(h), {a_addr: n2b(a_int)})
    insns = run_until_halt(gb, max_frames=max_frames)
    return b2n(wram_get(gb, dst_addr)), insns


def main():
    code, qs, lbls = load_field_blobs()
    print(f"Field25519Rom emitted size: {len(code)} bytes + 1,024 B quarter-square table")
    rng = random.Random(20261231)
    edges = [0, 1, 2, 19, 38, P - 1, P, P + 1, 2 * P - 1, (1 << 256) - 1, D_ED, BASE_X, BASE_Y]

    # 1. fe_add / fe_sub / fe_neg
    n_add = 0
    for a in edges:
        for b in [0, 1, P - 1, (1 << 256) - 1, D_ED]:
            got, _ = call_binop(code, qs, lbls["fe_add"], a, b)
            assert got % P == (a + b) % P, f"fe_add fail {a} {b}"
            got_s, _ = call_binop(code, qs, lbls["fe_sub"], a, b)
            assert got_s % P == (a - b) % P, f"fe_sub fail {a} {b}: got={got_s%P} exp={(a-b)%P}"
            n_add += 2
    for _ in range(60):
        a, b = rng.randrange(1 << 256), rng.randrange(1 << 256)
        got, _ = call_binop(code, qs, lbls["fe_add"], a, b, dst_addr=0xC100)  # alias dst==a
        assert got % P == (a + b) % P
        got_s, _ = call_binop(code, qs, lbls["fe_sub"], a, b, dst_addr=0xC140)  # alias dst==b
        assert got_s % P == (a - b) % P
        got_n, _ = call_unop(code, qs, lbls["fe_neg"], a, dst_addr=0xC100)  # alias dst==a
        assert got_n % P == (-a) % P
        n_add += 3
    print(f"  PASS fe_add/fe_sub/fe_neg: {n_add} cases")

    # 2. fe_mul
    mul_insns = []
    mul_cases = [(a, b) for a in [0, 1, P - 1, (1 << 256) - 1, D_ED, BASE_X] for b in [0, 1, P - 1, (1 << 256) - 1, BASE_Y]]
    mul_cases += [(rng.randrange(1 << 256), rng.randrange(1 << 256)) for _ in range(20)]
    for i, (a, b) in enumerate(mul_cases):
        dst = 0xC100 if i % 3 == 0 else 0xC200
        got, insns = call_binop(code, qs, lbls["fe_mul"], a, b, dst_addr=dst)
        assert got % P == (a * b) % P, f"fe_mul fail case {i}: got={got%P} exp={(a*b)%P}"
        mul_insns.append(insns)
    print(f"  PASS fe_mul: {len(mul_cases)} cases | avg={sum(mul_insns)//len(mul_insns):,} insns (max={max(mul_insns):,})")

    # 3. fe_sq
    sq_insns = []
    sq_cases = edges + [rng.randrange(1 << 256) for _ in range(20)]
    for i, a in enumerate(sq_cases):
        dst = 0xC100 if i % 2 == 0 else 0xC200
        got, insns = call_unop(code, qs, lbls["fe_sq"], a, dst_addr=dst)
        assert got % P == (a * a) % P, f"fe_sq fail case {i}: got={got%P} exp={(a*a)%P}"
        sq_insns.append(insns)
    print(f"  PASS fe_sq:  {len(sq_cases)} cases | avg={sum(sq_insns)//len(sq_insns):,} insns (max={max(sq_insns):,})")

    # 4. fe_canon
    canon_cases = [0, 1, P - 2, P - 1, P, P + 1, 2 * P - 1, 2 * P, (1 << 255) - 1, (1 << 255), (1 << 256) - 1]
    for a in canon_cases:
        h = bytearray([0x31, 0xFE, 0xDF, 0x21, 0x00, 0xC1])
        fn = lbls["fe_canon"]
        h += bytes([0xCD, fn & 0xFF, fn >> 8, 0xF3, 0x76])
        gb = make_rom(code, qs, bytes(h), {0xC100: n2b(a)})
        run_until_halt(gb)
        got = b2n(wram_get(gb, 0xC100))
        assert got == a % P and 0 <= got < P, f"fe_canon fail {a}: got={got} exp={a%P}"
    print(f"  PASS fe_canon: {len(canon_cases)} cases (strictly in [0, p-1])")

    # 5. fe_cmov & fe_cswap (including constant-time instruction count check!)
    ct_counts = {}
    for name in ["fe_cmov", "fe_cswap"]:
        fn = lbls[name]
        counts = set()
        for cond in [0, 1, 0x42, 0x80, 0xFF]:
            a = rng.randrange(1 << 256)
            b = rng.randrange(1 << 256)
            h = bytearray([0x31, 0xFE, 0xDF, 0x21, 0x00, 0xC1, 0x11, 0x40, 0xC1, 0x3E, cond])
            h += bytes([0xCD, fn & 0xFF, fn >> 8, 0xF3, 0x76])
            gb = make_rom(code, qs, bytes(h), {0xC100: n2b(a), 0xC140: n2b(b)})
            insns = run_until_halt(gb)
            counts.add(insns)
            got_a = b2n(wram_get(gb, 0xC100))
            got_b = b2n(wram_get(gb, 0xC140))
            if name == "fe_cmov":
                assert got_a == a
                assert got_b == (a if cond else b)
            else:
                assert got_a == (b if cond else a)
                assert got_b == (a if cond else b)
        assert len(counts) == 1, f"{name} is NOT constant-time! counts={counts}"
        ct_counts[name] = next(iter(counts))
    print(f"  PASS fe_cmov & fe_cswap: constant-time verified ({ct_counts})")

    # 6. fe_inv
    inv_cases = [0, 1, 2, P - 1, D_ED, BASE_X] + [rng.randrange(1, P) for _ in range(3)]
    inv_insns = []
    for i, a in enumerate(inv_cases):
        dst = 0xC100 if i == 0 else 0xC200
        got, insns = call_unop(code, qs, lbls["fe_inv"], a, dst_addr=dst, max_frames=300)
        exp = pow(a % P, P - 2, P)
        assert got % P == exp, f"fe_inv fail {i}: got={got%P} exp={exp}"
        inv_insns.append(insns)
    print(f"  PASS fe_inv: {len(inv_cases)} cases | avg={sum(inv_insns)//len(inv_insns):,} insns")
    print("\nField25519 suite: ALL PASSED (0 failed)")


if __name__ == "__main__":
    main()
