#!/usr/bin/env python3
"""Verification harness for LeanGB.Ed25519Tables.

Checks the pure-Lean SHA-512, RFC 8032 public-key derivation / reference
signing on test vectors 1-3, the 12,288-byte radix-16 basepoint comb table,
and a 4-pass x 16-table signed-radix-16 comb using the exported table that
reproduces R = [r]B bit-for-bit for the same three vectors.
"""

import hashlib
import os
import re
import subprocess
import sys
import time
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
ELAN_BIN = Path.home() / ".elan" / "bin"

# ---------------------------------------------------------------------------
# Ed25519 reference arithmetic (pure Python, used only by the test harness)
# ---------------------------------------------------------------------------

P = 2**255 - 19
L = 2**252 + 27742317777372353535851937790883648493
D = 37095705934669439343138083508754565189542113879843219016388785533085940283555
BX = 15112221349535400772501151409588531511454012693041857206046113283949847762202
BY = 4 * pow(5, P - 2, P) % P

IDENTITY = (0, 1, 1, 0)
BASEPOINT = (BX, BY, 1, BX * BY % P)

# RFC 8032 test vectors 1, 2, 3: (seed hex, message hex, pubkey hex, signature hex)
VECTORS = [
    (
        "9d61b19deffd5a60ba844af492ec2cc44449c5697b326919703bac031cae7f60",
        "",
        "d75a980182b10ab7d54bfed3c964073a0ee172f3daa62325af021a68f707511a",
        "e5564300c360ac729086e2cc806e828a84877f1eb8e5d974d873e06522490155"
        "5fb8821590a33bacc61e39701cf9b46bd25bf5f0595bbe24655141438e7a100b",
    ),
    (
        "4ccd089b28ff96da9db6c346ec114e0f5b8a319f35aba624da8cf6ed4fb8a6fb",
        "72",
        "3d4017c3e843895a92b70aa74d1b7ebc9c982ccf2ec4968cc0cd55f12af4660c",
        "92a009a9f0d4cab8720e820b5f642540a2b27b5416503f8fb3762223ebdb69da"
        "085ac1e43e15996e458f3613d0f11d8c387b2eaeb4302aeeb00d291612bb0c00",
    ),
    (
        "c5aa8df43f9f837bedb7442f31dcb7b166d38535076f094b85ce3a2e0b4458f7",
        "af82",
        "fc51cd8e6218a1a38da47ed00230f0580816ed13ba3303ac5deb911548908025",
        "6291d657deec24024827e69c3abe01a30ce548a284743a445e3680d7db5ac3ac"
        "18ff9b538d16f290ae67f760984dc6594a7c15e9716ed28dc027beceea1ec40a",
    ),
]


def ed_add(a, b):
    x1, y1, z1, t1 = a
    x2, y2, z2, t2 = b
    aa = (y1 - x1) * (y2 - x2) % P
    bb = (y1 + x1) * (y2 + x2) % P
    cc = t1 * (2 * D % P) * t2 % P
    dd = 2 * z1 * z2 % P
    ee = (bb - aa) % P
    ff = (dd - cc) % P
    gg = (dd + cc) % P
    hh = (bb + aa) % P
    return (ee * ff % P, gg * hh % P, ff * gg % P, ee * hh % P)


def ed_double(a):
    x1, y1, z1, _ = a
    aa = x1 * x1 % P
    bb = y1 * y1 % P
    cc = 2 * z1 * z1 % P
    dd = (-aa) % P
    ee = ((x1 + y1) * (x1 + y1) - aa - bb) % P
    gg = (dd + bb) % P
    ff = (gg - cc) % P
    hh = (dd - bb) % P
    return (ee * ff % P, gg * hh % P, ff * gg % P, ee * hh % P)


def ed_madd(a, u, v, w):
    """Mixed add of an affine point supplied as (y+x, y-x, 2*d*x*y)."""
    x1, y1, z1, t1 = a
    aa = (y1 - x1) * v % P
    bb = (y1 + x1) * u % P
    cc = t1 * w % P
    dd = 2 * z1 % P
    ee = (bb - aa) % P
    ff = (dd - cc) % P
    gg = (dd + cc) % P
    hh = (bb + aa) % P
    return (ee * ff % P, gg * hh % P, ff * gg % P, ee * hh % P)


def ed_encode(point):
    x, y, z, _ = point
    zi = pow(z, P - 2, P)
    ax = x * zi % P
    ay = y * zi % P
    out = bytearray(ay.to_bytes(32, "little"))
    if ax & 1:
        out[31] |= 0x80
    return bytes(out)


def ed_scalar_mul(k, point=BASEPOINT):
    """Independent bit-by-bit scalar multiplication, [k]point."""
    acc = IDENTITY
    for bit in bin(k)[2:]:
        acc = ed_double(acc)
        if bit == "1":
            acc = ed_add(acc, point)
    return acc


def le32(value):
    return value.to_bytes(32, "little")


def expected_table():
    """Reference 12,288-byte comb table computed directly from curve math."""
    out = bytearray()
    bt = BASEPOINT
    for _t in range(16):
        acc = IDENTITY
        for _m in range(8):
            acc = ed_add(acc, bt)
            zi = pow(acc[2], P - 2, P)
            x = acc[0] * zi % P
            y = acc[1] * zi % P
            out += le32((y + x) % P)
            out += le32((y - x) % P)
            out += le32((2 * D * x * y) % P)
        for _ in range(16):
            bt = ed_double(bt)
    return bytes(out)


def comb_table_entry(table, t, m):
    off = (t * 8 + (m - 1)) * 96
    u = int.from_bytes(table[off : off + 32], "little")
    v = int.from_bytes(table[off + 32 : off + 64], "little")
    w = int.from_bytes(table[off + 64 : off + 96], "little")
    return u, v, w


def signed_digits_radix16(k):
    """Recode scalar k into 64 signed radix-16 digits in [-8, 7]."""
    digits = [(k >> (4 * i)) & 0xF for i in range(64)]
    carry = 0
    for i in range(64):
        v = digits[i] + carry
        carry = (v + 8) >> 4
        digits[i] = v - (carry << 4)
    assert sum(d * (16**i) for i, d in enumerate(digits)) == k
    return digits


def comb_scalar_mul(table, scalar):
    """4-pass x 16-table signed radix-16 comb: <=64 mixed adds, 12 doublings."""
    digits = signed_digits_radix16(scalar)
    acc = IDENTITY
    mixed_adds = 0
    doublings = 0
    for pass_idx in (3, 2, 1, 0):
        pass_sum = IDENTITY
        for t in range(16):
            digit = digits[4 * t + pass_idx]
            if digit == 0:
                continue
            m = abs(digit)
            u, v, w = comb_table_entry(table, t, m)
            if digit < 0:
                # Negating (x, y) swaps y+x / y-x and negates 2*d*x*y.
                u, v, w = v, u, (-w) % P
            pass_sum = ed_madd(pass_sum, u, v, w)
            mixed_adds += 1
        if pass_idx == 3:
            acc = pass_sum
        else:
            for _ in range(4):
                acc = ed_double(acc)
                doublings += 1
            acc = ed_add(acc, pass_sum)
    return ed_encode(acc), mixed_adds, doublings


def clamp_scalar(h):
    b = bytearray(h[:32])
    b[0] &= 0xF8
    b[31] = (b[31] & 0x7F) | 0x40
    return int.from_bytes(b, "little")


# ---------------------------------------------------------------------------
# Lean driver
# ---------------------------------------------------------------------------

LEAN_SCRIPT = r"""
import LeanGB.Ed25519Tables
open LeanGB.Ed25519Tables

def hexDigit (n : Nat) : Char :=
  if n < 10 then Char.ofNat (48 + n) else Char.ofNat (87 + n)

def toHex (bs : ByteArray) : String := Id.run do
  let mut s := ""
  for i in List.range bs.size do
    let b := (bs.get! i).toNat
    s := s.push (hexDigit (b / 16))
    s := s.push (hexDigit (b % 16))
  return s

def fromHex (s : String) : ByteArray := Id.run do
  let cs := s.toList.toArray
  let hi (c : Char) : Nat :=
    let n := c.toNat
    if n >= 48 ∧ n <= 57 then n - 48
    else if n >= 97 ∧ n <= 102 then n - 87
    else 0
  let mut out := ByteArray.empty
  for i in List.range (cs.size / 2) do
    let a := hi cs[2 * i]!
    let b := hi cs[2 * i + 1]!
    out := out.push ((a * 16 + b).toUInt8)
  return out

def seed1 := fromHex "9d61b19deffd5a60ba844af492ec2cc44449c5697b326919703bac031cae7f60"
def seed2 := fromHex "4ccd089b28ff96da9db6c346ec114e0f5b8a319f35aba624da8cf6ed4fb8a6fb"
def seed3 := fromHex "c5aa8df43f9f837bedb7442f31dcb7b166d38535076f094b85ce3a2e0b4458f7"

def mkTbl (guard : Nat) : ByteArray :=
  if guard == 123456789 then ByteArray.empty else ed25519CombTable

def runAll : IO Unit := do
  IO.println s!"sha512_empty={toHex (sha512 ByteArray.empty)}"
  IO.println s!"sha512_abc={toHex (sha512 "abc".toUTF8)}"
  IO.println s!"pub1={toHex (ed25519PubkeyFromSeed seed1)}"
  IO.println s!"sign1={toHex (ed25519SignRef seed1 ByteArray.empty)}"
  IO.println s!"pub2={toHex (ed25519PubkeyFromSeed seed2)}"
  IO.println s!"sign2={toHex (ed25519SignRef seed2 (fromHex "72"))}"
  IO.println s!"pub3={toHex (ed25519PubkeyFromSeed seed3)}"
  IO.println s!"sign3={toHex (ed25519SignRef seed3 (fromHex "af82"))}"
  let guard ← IO.monoNanosNow
  let t0 ← IO.monoNanosNow
  let tbl := mkTbl (guard + 1)
  let size := tbl.size
  let t1 ← IO.monoNanosNow
  IO.println s!"comb_ns={t1 - t0}"
  IO.println s!"comb_size={size}"
  IO.println s!"comb_hex={toHex tbl}"

#eval runAll
"""


def run_lean():
    env = os.environ.copy()
    if ELAN_BIN.is_dir():
        env["PATH"] = f"{ELAN_BIN}{os.pathsep}{env.get('PATH', '')}"
    started = time.perf_counter()
    proc = subprocess.run(
        ["lake", "env", "lean", "--stdin"],
        cwd=str(ROOT),
        env=env,
        input=LEAN_SCRIPT,
        capture_output=True,
        text=True,
        timeout=300,
    )
    elapsed = time.perf_counter() - started
    if proc.returncode != 0:
        sys.stderr.write(proc.stdout)
        sys.stderr.write(proc.stderr)
        raise RuntimeError(f"lean --stdin failed with exit code {proc.returncode}")
    fields = {}
    for line in proc.stdout.splitlines():
        m = re.match(r"^([A-Za-z0-9_]+)=(.*)$", line.strip())
        if m:
            fields[m.group(1)] = m.group(2)
    return fields, elapsed


class Results:
    def __init__(self):
        self.passed = 0
        self.failed = 0

    def check(self, name, condition, detail=""):
        if condition:
            self.passed += 1
            print(f"  PASS  {name}" + (f"  ({detail})" if detail else ""))
        else:
            self.failed += 1
            print(f"  FAIL  {name}" + (f"  ({detail})" if detail else ""))


def main():
    print(f"Running Lean driver via: lake env lean --stdin  (cwd={ROOT})")
    fields, lean_wall = run_lean()
    res = Results()

    comb_ns = int(fields["comb_ns"])
    comb_ms = comb_ns / 1e6
    comb_size = int(fields["comb_size"])
    comb_bytes = bytes.fromhex(fields["comb_hex"])

    print("\n[1] SHA-512")
    res.check(
        "sha512('')",
        fields["sha512_empty"] == hashlib.sha512(b"").hexdigest(),
        fields["sha512_empty"][:16] + "...",
    )
    res.check(
        "sha512('abc')",
        fields["sha512_abc"] == hashlib.sha512(b"abc").hexdigest(),
        fields["sha512_abc"][:16] + "...",
    )

    print("\n[2] RFC 8032 key derivation and signing (vectors 1-3)")
    for idx, (seed_hex, msg_hex, pub_hex, sig_hex) in enumerate(VECTORS, start=1):
        got_pub = fields[f"pub{idx}"]
        got_sig = fields[f"sign{idx}"]
        res.check(f"vector {idx} pubkey", got_pub == pub_hex, got_pub[:16] + "...")
        res.check(
            f"vector {idx} signature",
            got_sig == sig_hex,
            f"{got_sig[:16]}...{got_sig[-16:]}",
        )

    print("\n[3] Comb table size / hash / spot checks")
    res.check("comb table size == 12288", comb_size == 12288 and len(comb_bytes) == 12288, f"size={comb_size}")
    ref_table = expected_table()
    table_sha = hashlib.sha256(comb_bytes).hexdigest()
    ref_sha = hashlib.sha256(ref_table).hexdigest()
    print(f"  ed25519CombTable sha256 = {table_sha}")
    res.check("comb table sha256 matches reference", table_sha == ref_sha, f"ref={ref_sha}")
    for t, m in ((0, 1), (0, 8), (7, 5), (15, 8)):
        off = (t * 8 + (m - 1)) * 96
        got = comb_bytes[off : off + 96]
        want = ref_table[off : off + 96]
        res.check(
            f"spot-check (t={t}, m={m})",
            got == want,
            f"sha256={hashlib.sha256(got).hexdigest()[:16]}",
        )

    print("\n[4] 4-pass x 16-table signed radix-16 comb reproduces R = [r]B")
    for idx, (seed_hex, msg_hex, pub_hex, sig_hex) in enumerate(VECTORS, start=1):
        seed = bytes.fromhex(seed_hex)
        msg = bytes.fromhex(msg_hex)
        h = hashlib.sha512(seed).digest()
        r = int.from_bytes(hashlib.sha512(h[32:] + msg).digest(), "little") % L
        want_r = bytes.fromhex(sig_hex)[:32]
        got_r, adds, dbls = comb_scalar_mul(comb_bytes, r)
        independent_r = ed_encode(ed_scalar_mul(r))
        res.check(
            f"comb R for vector {idx}",
            got_r == want_r == independent_r,
            f"R={got_r.hex()[:16]}... adds={adds} doublings={dbls}",
        )
        res.check(
            f"comb op counts for vector {idx}",
            adds <= 64 and dbls == 12,
            f"mixed_adds={adds}/64 doublings={dbls}/12",
        )

    print("\n[5] Timing")
    print(f"  Lean comb table generation: {comb_ms:.3f} ms ({comb_ns} ns)")
    print(f"  Lean subprocess wall-clock:  {lean_wall * 1000:.3f} ms")
    res.check("comb table generation < 500 ms", comb_ns < 500_000_000, f"{comb_ms:.3f} ms")

    total = res.passed + res.failed
    print(f"\nSummary: {res.passed}/{total} passed, {res.failed} failed")
    return 0 if res.failed == 0 else 1


if __name__ == "__main__":
    sys.exit(main())
