import LeanGB.Lr35902

namespace LeanGB.Field25519Rom

open LeanGB.Lr35902

/-!
## Clean-Room 8-Bit Sharp LR35902 Curve25519 Field Arithmetic (`GF(2^255 - 19)`)

Optimizations:
- 3-level Abs-Diff Karatsuba (`32 -> 16 -> 8 -> 4` bytes) for `fe_mul` / `fe_mul32_raw`
  with 100% straight-line unrolled `fe_mul4` (`C:D:E` 24-bit register Comba accumulator,
  HRAM `0xFF80..0xFF8D` staging, and dedicated unrolled `fe_kara_combine4`), plus
  2-level symmetric Karatsuba (`32 -> 16 -> 8` bytes) for `fe_sq` with 100% straight-line
  unrolled symmetric `fe_sq8` (28 off-diagonal pairs + 8 diagonals).
- Branchless quarter-square page selection (`ADC A, 0` on `0x3A00..0x3DFF` for `x + y`
  and `ADC A, 0` on embedded 1 KB `diffQsTable` for `x - y`).
- Embedded 256-byte-aligned 512-byte `mul38Table` for single-pass `fe_reduce_prod`.
- Direct single-pass aliasing-safe `fe_add` and `fe_sub` (zero intermediate copies).
- Bernstein's 11-mul + 254-sq addition chain for `fe_inv` (`z^(p-2)`).
- Strictly constant-time `fe_cmov`, `fe_cswap`, and `fe_canon`.

WRAM workspace: `0xC600..0xC8FF` (768 bytes, 100% wiped by 8-round `emitScrubSigningRam`).
HRAM workspace: `0xFF80..0xFF9F` (100% wiped by 8-round `emitScrubSigningRam`).
-/

def addrQuarterSquare : Nat := 0x3A00

/-- Exact 1,024-byte quarter-square sum table at `0x3A00..0x3DFF`
(`sq0_lo[256] ++ sq1_lo[256] ++ sq0_hi[256] ++ sq1_hi[256]` for branchless `ADC A, 0` page select). -/
def quarterSquareTable : List UInt8 :=
  let sq0Lo := (List.range 256).map (fun x => UInt8.ofNat (((x * x) / 4) % 256))
  let sq1Lo := (List.range 256).map (fun x => let s := x + 256; UInt8.ofNat (((s * s) / 4) % 256))
  let sq0Hi := (List.range 256).map (fun x => UInt8.ofNat ((((x * x) / 4) / 256) % 256))
  let sq1Hi := (List.range 256).map (fun x => let s := x + 256; UInt8.ofNat ((((s * s) / 4) / 256) % 256))
  sq0Lo ++ sq1Lo ++ sq0Hi ++ sq1Hi

/-- 512-byte `* 38` lookup table (`mul38_lo[256] ++ mul38_hi[256]`) for fast `mod (2^255 - 19)` reduction. -/
def mul38Table : List UInt8 :=
  let lo := (List.range 256).map (fun x => UInt8.ofNat ((x * 38) % 256))
  let hi := (List.range 256).map (fun x => UInt8.ofNat (((x * 38) / 256) % 256))
  lo ++ hi

-- Page 0xC6: Karatsuba inputs & recursion state (all inside scrubbed 0xC600..0xC8FF)
def wramFeOpA    : Nat := 0xC600  -- 32 B (0x00..0x1F)
def wramFeOpB    : Nat := 0xC620  -- 32 B (0x20..0x3F)
private def offOpA  : UInt8 := 0x00
private def offOpB  : UInt8 := 0x20
private def offDX16 : UInt8 := 0x40  -- 16 B (0x40..0x4F)
private def offDY16 : UInt8 := 0x50  -- 16 B (0x50..0x5F)
private def offDX8  : UInt8 := 0x60  -- 8 B  (0x60..0x67)
private def offDY8  : UInt8 := 0x68  -- 8 B  (0x68..0x6F)
private def offDX4  : UInt8 := 0x70  -- 4 B  (0x70..0x73)
private def offDY4  : UInt8 := 0x74  -- 4 B  (0x74..0x77)
-- 0xC690..0xC6A7: per-level Karatsuba state

-- Page 0xC7: Karatsuba M & T buffers
private def wramM32 : Nat := 0xC700  -- 32 B (0x00..0x1F)
private def wramT32 : Nat := 0xC720  -- 32 B (0x20..0x3F)
private def wramM16 : Nat := 0xC740  -- 16 B (0x40..0x4F)
private def wramT16 : Nat := 0xC750  -- 16 B (0x50..0x5F)
private def wramM8  : Nat := 0xC760  -- 8 B  (0x60..0x67)
private def wramT8  : Nat := 0xC768  -- 8 B  (0x68..0x6F)

-- Page 0xC8: 64 B product & fe_inv / fe_canon temporaries
def wramFeProd   : Nat := 0xC800  -- 64 B (0x00..0x3F)
def wramFeTmp0   : Nat := 0xC840  -- 32 B
def wramFeTmp1   : Nat := 0xC860  -- 32 B
def wramFeTmp2   : Nat := 0xC880  -- 32 B
def wramFeTmp3   : Nat := 0xC8A0  -- 32 B
def wramFeTmp4   : Nat := 0xC8C0  -- 32 B
def wramFeOut    : Nat := 0xC8E0  -- 2 B saved output ptr
def wramFeInvIn  : Nat := 0xC8E2  -- 2 B saved fe_inv input ptr
def wramFeInvOut : Nat := 0xC8E4  -- 2 B saved fe_inv output ptr

-- HRAM scratch (0xFF80..0xFF9F, 100% wiped by emitScrubSigningRam):
-- 0x80..0x87: staged x0..x7 (fe_sq8) or x0..x3 (0x80..0x83) + y0..y3 (0x84..0x87) (fe_mul4)
-- 0x88..0x95: staged out0..out13
-- 0x96..0x97: fe_sq8 16-bit column carry
-- 0x98..0x99: leaf pOut_lo, pOut_hi
private def hrCyLo  : UInt8 := 0x96
private def hrCyHi  : UInt8 := 0x97
private def hrOutLo : UInt8 := 0x98
private def hrOutHi : UInt8 := 0x99
private def hrCnt   : UInt8 := 0x9A
private def hrMask  : UInt8 := 0x9B
private def hrSqCnt : UInt8 := 0x9C

private def emitRep (n : Nat) (step : Builder → Builder) (b : Builder) : Builder :=
  (List.range n).foldl (fun acc _ => step acc) b

/-- HRAM-staged quarter-square multiply-accumulate `C:D:E += HRAM[xHr] * HRAM[yHr]` using `0x3A00..0x3DFF`.
`B` holds `HRAM[yHr]` at exit (skips reloading `B` when `loadB = false`). -/
private def emitHrMulAcc (xHr yHr : Nat) (loadB : Bool) (b : Builder) : Builder :=
  let b := if loadB then b.emit [0xF0, UInt8.ofNat yHr, 0x47] else b
  b
    -- s = x + B -> 0x3A00..0x3DFF (`(0x1D << 1) | Carry = 0x3A + Carry` via 1B RLA!)
    |>.emit [0xF0, UInt8.ofNat xHr, 0x80, 0x6F, 0x3E, 0x1D, 0x17, 0x67]
    |>.emit [0x7B, 0x86, 0x5F, 0x24, 0x24, 0x7A, 0x8E, 0x57, 0x30, 0x01, 0x0C]
    -- d = |x - B| -> 0x3A00 (`sq0_lo`) and 0x3C00 (`sq0_hi`)
    |>.emit [0xF0, UInt8.ofNat xHr, 0x90, 0x30, 0x02, 0x2F, 0x3C, 0x6F, 0x26, 0x3A]
    |>.emit [0x7B, 0x96, 0x5F, 0x26, 0x3C, 0x7A, 0x9E, 0x57, 0x30, 0x01, 0x0D]

/-- Store low byte `E` of `C:D:E` to `HRAM[0x88 + col]` and shift `C:D:E >>= 8`. -/
private def emitHrColShift (col : Nat) (b : Builder) : Builder :=
  b.emit [0x7B, 0xE0, UInt8.ofNat (0x88 + col), 0x5A, 0x51, 0x0E, 0x00]

/-- Add diagonal square `HRAM[0x80 + i]^2 = sq[2 * x_i]` into `C:D:E` branchlessly via `0x3A00`. -/
private def emitSq8DiagAcc (i : Nat) (b : Builder) : Builder :=
  b
    |>.emit [0xF0, UInt8.ofNat (0x80 + i), 0x87, 0x6F, 0x3E, 0x1D, 0x17, 0x67]
    |>.emit [0x7B, 0x86, 0x5F, 0x24, 0x24, 0x7A, 0x8E, 0x57, 0x30, 0x01, 0x0C]

private def emitSq8StartCol (b : Builder) : Builder :=
  b.emit [0x7B, 0xE0, hrCyLo, 0x7A, 0xE0, hrCyHi, 0x0E, 0x00, 0x16, 0x00, 0x1E, 0x00]

private def emitSq8DoubleCDE (b : Builder) : Builder :=
  b.emit [0xCB, 0x23, 0xCB, 0x12, 0xCB, 0x11]

private def emitSq8FinishCol (col : Nat) (b : Builder) : Builder :=
  b
    |>.emit [0xF0, hrCyLo, 0x83, 0xE0, UInt8.ofNat (0x88 + col)]
    |>.emit [0xF0, hrCyHi, 0x8A, 0x5F, 0x79, 0xCE, 0x00, 0x57]

/-- Emit one complete column `col` (`1..13`) of 100% unrolled symmetric `fe_sq8`. -/
private def emitSq8Col (col : Nat) (pairs : List (Nat × Nat × Bool)) (b : Builder) : Builder :=
  let b := emitSq8StartCol b
  let b := pairs.foldl (fun acc (i, j, ldB) => emitHrMulAcc (0x80 + i) (0x80 + j) ldB acc) b
  let b := emitSq8DoubleCDE b
  let b := if col % 2 == 0 then emitSq8DiagAcc (col / 2) b else b
  emitSq8FinishCol col b

private def emitCallFeMul (b : Builder) (srcA srcB dst : Nat) : Builder :=
  b |>.emit (0x21 :: u16le srcA)
    |>.emit (0x11 :: u16le srcB)
    |>.emit (0x01 :: u16le dst)
    |>.callLbl "fe_mul"

private def emitCallFeSq (b : Builder) (src dst : Nat) : Builder :=
  b |>.emit (0x21 :: u16le src)
    |>.emit (0x11 :: u16le dst)
    |>.callLbl "fe_sq"

private def emitCallFeSqN (b : Builder) (src dst : Nat) (n : Nat) : Builder :=
  b |>.emit (0x21 :: u16le src)
    |>.emit (0x11 :: u16le dst)
    |>.emit [0x3E, UInt8.ofNat n]
    |>.callLbl "fe_sq_n"

/-- Emit all `GF(2^255 - 19)` routines into `Builder`.
Defines labels: `fe_copy`, `fe_add`, `fe_sub`, `fe_neg`, `fe_mul`, `fe_mul32_raw`,
`fe_sq`, `fe_inv`, `fe_canon`, `fe_cmov`, `fe_cswap`. -/
def emitField25519 (b0 : Builder) : Builder :=
  let pad := (256 - (b0.pc % 256)) % 256
  let b1 := b0.emit (List.replicate pad 0x00)
  let mul38Page : UInt8 := UInt8.ofNat (b1.pc / 256)
  let b2 := b1.emit mul38Table

  let b := b2
    -- =========================================================================
    -- fe_copy: copy 32 B (HL) -> (DE) (4x unrolled)
    -- =========================================================================
    |>.lbl "fe_copy"
    |>.emit [0x06, 8]
    |>.lbl "fe_cp_lp"
    |>.emit [0x2A, 0x12, 0x13, 0x2A, 0x12, 0x13, 0x2A, 0x12, 0x13, 0x2A, 0x12, 0x13, 0x05]
    |>.jrNZ "fe_cp_lp"
    |>.emit [0xC9]

    -- =========================================================================
    -- fe_add: (BC) = (HL) + (DE) mod p (direct single-pass, aliasing-safe)
    -- =========================================================================
    |>.lbl "fe_add"
    |>.emit [0xC5]
    |>.emit [0x3E, 8, 0xE0, hrCnt, 0xB7]
    |>.lbl "fe_add_lp"
    |> emitRep 4 (fun b => b.emit [0x1A, 0x8E, 0x02, 0x13, 0x23, 0x03])
    |>.emit [0xF0, hrCnt, 0x3D, 0xE0, hrCnt]
    |>.jrNZ "fe_add_lp"
    |>.emit [0xE1, 0xD0]

    |>.lbl "fe_fold38_add_hl"
    |>.emit [0xE5]
    |>.emit [0x7E, 0xC6, 38, 0x22]
    |>.jrNC "fe_f38a_pop_ret"
    |>.emit [0x06, 31]
    |>.lbl "fe_f38a_lp1"
    |>.emit [0x7E, 0xCE, 0x00, 0x22, 0x05]
    |>.jrNZ "fe_f38a_lp1"
    |>.jrNC "fe_f38a_pop_ret"
    |>.emit [0xE1]
    |>.emit [0x7E, 0xC6, 38, 0x22, 0xD0]
    |>.emit [0x06, 31]
    |>.lbl "fe_f38a_lp2"
    |>.emit [0x7E, 0xCE, 0x00, 0x22, 0x05]
    |>.jrNZ "fe_f38a_lp2"
    |>.emit [0xC9]
    |>.lbl "fe_f38a_pop_ret"
    |>.emit [0xE1, 0xC9]

    -- =========================================================================
    -- fe_sub: (BC) = (HL) - (DE) mod p (direct single-pass, aliasing-safe)
    -- =========================================================================
    |>.lbl "fe_sub"
    |>.emit [0x7A, 0x54, 0x67, 0x7B, 0x5D, 0x6F]
    |>.emit [0xC5]
    |>.emit [0x3E, 8, 0xE0, hrCnt, 0xB7]
    |>.lbl "fe_sub_lp"
    |> emitRep 4 (fun b => b.emit [0x1A, 0x9E, 0x02, 0x13, 0x23, 0x03])
    |>.emit [0xF0, hrCnt, 0x3D, 0xE0, hrCnt]
    |>.jrNZ "fe_sub_lp"
    |>.emit [0xE1, 0xD0]

    |>.lbl "fe_fold38_sub_hl"
    |>.emit [0xE5]
    |>.emit [0x7E, 0xD6, 38, 0x22]
    |>.jrNC "fe_f38s_pop_ret"
    |>.emit [0x06, 31]
    |>.lbl "fe_f38s_lp1"
    |>.emit [0x7E, 0xDE, 0x00, 0x22, 0x05]
    |>.jrNZ "fe_f38s_lp1"
    |>.jrNC "fe_f38s_pop_ret"
    |>.emit [0xE1]
    |>.emit [0x7E, 0xD6, 38, 0x22, 0xD0]
    |>.emit [0x06, 31]
    |>.lbl "fe_f38s_lp2"
    |>.emit [0x7E, 0xDE, 0x00, 0x22, 0x05]
    |>.jrNZ "fe_f38s_lp2"
    |>.emit [0xC9]
    |>.lbl "fe_f38s_pop_ret"
    |>.emit [0xE1, 0xC9]

    -- =========================================================================
    -- fe_neg: (DE) = (0 - (HL)) mod p (aliasing-safe)
    -- =========================================================================
    |>.lbl "fe_neg"
    |>.emit [0x42, 0x4B, 0x54, 0x5D]
    |>.emit (0x21 :: u16le wramFeOpA)
    |>.emit [0xAF]
    |> emitRep 32 (fun b => b.emit [0x22])
    |>.emit (0x21 :: u16le wramFeOpA)
    |>.jr "fe_sub"

  let b := b
    -- =========================================================================
    -- fe_mul4: 100% unrolled 4B x 4B -> 8B HRAM-staged Comba kernel
    -- Inputs: L = offX in 0xC6, E = offY in 0xC6, BC = 8B pOut
    -- =========================================================================
    |>.lbl "fe_mul4"
    |>.emit [0x79, 0xE0, hrOutLo, 0x78, 0xE0, hrOutHi]
    |>.emit [0x26, 0xC6, 0x2A, 0xE0, 0x80, 0x2A, 0xE0, 0x81, 0x2A, 0xE0, 0x82, 0x7E, 0xE0, 0x83]
    |>.emit [0x6B, 0x2A, 0xE0, 0x84, 0x2A, 0xE0, 0x85, 0x2A, 0xE0, 0x86, 0x7E, 0xE0, 0x87]
    |>.emit [0x0E, 0x00, 0x16, 0x00, 0x1E, 0x00]
    -- Col 0..6 Hamiltonian y-reuse path
    |> emitHrMulAcc 0x80 0x84 true
    |> emitHrColShift 0
    |> emitHrMulAcc 0x81 0x84 false
    |> emitHrMulAcc 0x80 0x85 true
    |> emitHrColShift 1
    |> emitHrMulAcc 0x81 0x85 false
    |> emitHrMulAcc 0x82 0x84 true
    |> emitHrMulAcc 0x80 0x86 true
    |> emitHrColShift 2
    |> emitHrMulAcc 0x81 0x86 false
    |> emitHrMulAcc 0x82 0x85 true
    |> emitHrMulAcc 0x83 0x84 true
    |> emitHrMulAcc 0x80 0x87 true
    |> emitHrColShift 3
    |> emitHrMulAcc 0x81 0x87 false
    |> emitHrMulAcc 0x83 0x85 true
    |> emitHrMulAcc 0x82 0x86 true
    |> emitHrColShift 4
    |> emitHrMulAcc 0x83 0x86 false
    |> emitHrMulAcc 0x82 0x87 true
    |> emitHrColShift 5
    |> emitHrMulAcc 0x83 0x87 false
    |>.emit [0xF0, hrOutLo, 0x6F, 0xF0, hrOutHi, 0x67]
    |>.emit [0xF0, 0x88, 0x22, 0xF0, 0x89, 0x22, 0xF0, 0x8A, 0x22]
    |>.emit [0xF0, 0x8B, 0x22, 0xF0, 0x8C, 0x22, 0xF0, 0x8D, 0x22]
    |>.emit [0x73, 0x23, 0x72, 0xC9]

  let b := b
    -- =========================================================================
    -- fe_sq8: 100% unrolled symmetric 8B^2 -> 16B HRAM-staged kernel (28 pairs + 8 diags)
    -- Inputs: L = offX in 0xC6, BC = 16B pOut
    -- =========================================================================
    |>.lbl "fe_sq8"
    |>.emit [0x79, 0xE0, hrOutLo, 0x78, 0xE0, hrOutHi, 0x26, 0xC6]
    |>.emit [0x2A, 0xE0, 0x80, 0x2A, 0xE0, 0x81, 0x2A, 0xE0, 0x82, 0x2A, 0xE0, 0x83]
    |>.emit [0x2A, 0xE0, 0x84, 0x2A, 0xE0, 0x85, 0x2A, 0xE0, 0x86, 0x7E, 0xE0, 0x87]
    -- Col 0: x0^2
    |>.emit [0xF0, 0x80, 0x87, 0x6F, 0x3E, 0x1D, 0x17, 0x67]
    |>.emit [0x7E, 0xE0, 0x88, 0x24, 0x24, 0x5E, 0x16, 0x00]
    -- Cols 1..13 (with adjacent-column B reuse where y matches!)
    |> emitSq8Col 1  [(0, 1, true)]
    |> emitSq8Col 2  [(0, 2, true)]
    |> emitSq8Col 3  [(1, 2, false), (0, 3, true)]
    |> emitSq8Col 4  [(1, 3, false), (0, 4, true)]
    |> emitSq8Col 5  [(1, 4, false), (2, 3, true), (0, 5, true)]
    |> emitSq8Col 6  [(1, 5, false), (2, 4, true), (0, 6, true)]
    |> emitSq8Col 7  [(1, 6, false), (3, 4, true), (2, 5, true), (0, 7, true)]
    |> emitSq8Col 8  [(1, 7, false), (3, 5, true), (2, 6, true)]
    |> emitSq8Col 9  [(3, 6, false), (4, 5, true), (2, 7, true)]
    |> emitSq8Col 10 [(3, 7, false), (4, 6, true)]
    |> emitSq8Col 11 [(5, 6, false), (4, 7, true)]
    |> emitSq8Col 12 [(5, 7, false)]
    |> emitSq8Col 13 [(6, 7, false)]
    -- Col 14 & 15: carry D:E + x7^2 -> E, D
    |>.emit [0xF0, 0x87, 0x87, 0x6F, 0x3E, 0x1D, 0x17, 0x67]
    |>.emit [0x7B, 0x86, 0x5F, 0x24, 0x24, 0x7A, 0x8E, 0x57]
    -- Write 16 bytes (0x88..0x95, E, D) -> (pOut)
    |>.emit [0xF0, hrOutLo, 0x6F, 0xF0, hrOutHi, 0x67]
    |> emitRep 14 (fun b => b) -- explicit unrolled HRAM loads 0x88..0x95:
    |>.emit [0xF0, 0x88, 0x22, 0xF0, 0x89, 0x22, 0xF0, 0x8A, 0x22, 0xF0, 0x8B, 0x22]
    |>.emit [0xF0, 0x8C, 0x22, 0xF0, 0x8D, 0x22, 0xF0, 0x8E, 0x22, 0xF0, 0x8F, 0x22]
    |>.emit [0xF0, 0x90, 0x22, 0xF0, 0x91, 0x22, 0xF0, 0x92, 0x22, 0xF0, 0x93, 0x22]
    |>.emit [0xF0, 0x94, 0x22, 0xF0, 0x95, 0x22]
    |>.emit [0x73, 0x23, 0x72, 0xC9]

  let b := b
    -- =========================================================================
    -- Karatsuba helpers: fe_abs_diff, fe_kara_combine4 (unrolled n=4), fe_kara_combine
    -- =========================================================================
    -- Dedicated zero-loop 4-byte abs_diff for fe_mul8 (E = minuend, L = subtrahend, C = dst in 0xC6)
    |>.lbl "fe_abs_diff4"
    |>.emit [0x79, 0xE0, hrMask]               -- save offDst in HRAM
    |>.emit [0x16, 0xC6, 0x26, 0xC6, 0x06, 0xC6, 0xB7]
    |> emitRep 4 (fun b => b.emit [0x1A, 0x9E, 0x02, 0x1C, 0x2C, 0x0C])
    |>.jrC "fe_ad4_neg"
    |>.emit [0xAF, 0xC9]
    |>.lbl "fe_ad4_neg"
    |>.emit [0xF0, hrMask, 0x6F, 0x37]         -- H is already 0xC6, SCF!
    |> emitRep 4 (fun b => b.emit [0x7E, 0x2F, 0xCE, 0x00, 0x22])
    |>.emit [0x3E, 0x01, 0xC9]

    |>.lbl "fe_abs_diff"
    |>.emit [0xE0, hrCnt, 0xEA, 0x9F, 0xC6]
    |>.emit [0x79, 0xEA, 0x9E, 0xC6]
    |>.emit [0x16, 0xC6, 0x26, 0xC6, 0x06, 0xC6, 0xB7]
    |>.lbl "fe_ad_lp"
    |> emitRep 4 (fun b => b.emit [0x1A, 0x9E, 0x02, 0x1C, 0x2C, 0x0C])
    |>.emit [0xF0, hrCnt, 0x3D, 0xE0, hrCnt]
    |>.jrNZ "fe_ad_lp"
    |>.jrC "fe_ad_neg"
    |>.emit [0xAF, 0xC9]
    |>.lbl "fe_ad_neg"
    |>.emit [0xFA, 0x9F, 0xC6, 0xE0, hrCnt]
    |>.emit [0xFA, 0x9E, 0xC6, 0x6F, 0x26, 0xC6, 0x37]
    |>.lbl "fe_ad_nlp"
    |> emitRep 4 (fun b => b.emit [0x7E, 0x2F, 0xCE, 0x00, 0x22])
    |>.emit [0xF0, hrCnt, 0x3D, 0xE0, hrCnt]
    |>.jrNZ "fe_ad_nlp"
    |>.emit [0x3E, 0x01, 0xC9]

    -- Dedicated zero-loop combine for n = 4 (M8 = 0xC760, T8 = 0xC768, HL = pOut, A = add_M)
    |>.lbl "fe_kara_combine4"
    |>.emit [0xE0, hrMask]                     -- save add_M
    |>.emit [0x7D, 0xEA, 0xA5, 0xC6, 0x7C, 0xEA, 0xA6, 0xC6]
    |>.emit [0x54, 0x5D]                       -- DE = pOut
    |>.emit [0x7D, 0xC6, 8, 0x6F, 0xB7]        -- HL = pOut + 8, Carry = 0
    |>.emit (0x01 :: u16le wramT8)
    |> emitRep 8 (fun b => b.emit [0x1A, 0x8E, 0x02, 0x1C, 0x2C, 0x0C])
    |>.emit [0x3E, 0x00, 0x17, 0x47]           -- B = c_top (0 or 1)
    |>.emit (0x11 :: u16le wramT8)
    |>.emit (0x21 :: u16le wramM8)
    |>.emit [0xF0, hrMask, 0xB7]               -- Z = (add_M == 0), Carry = 0
    |>.jrZ "fe_kc4_sub"
    |> emitRep 8 (fun b => b.emit [0x1A, 0x8E, 0x12, 0x1C, 0x2C])
    |>.emit [0x78, 0xCE, 0x00, 0x47]
    |>.jr "fe_kc4_s3"
    |>.lbl "fe_kc4_sub"
    |> emitRep 8 (fun b => b.emit [0x1A, 0x9E, 0x12, 0x1C, 0x2C])
    |>.emit [0x78, 0xDE, 0x00, 0x47]
    |>.lbl "fe_kc4_s3"
    |>.emit [0xFA, 0xA6, 0xC6, 0x57, 0xFA, 0xA5, 0xC6, 0xC6, 4, 0x5F, 0xB7] -- DE = pOut + 4, Carry = 0
    |>.emit (0x21 :: u16le wramT8)
    |> emitRep 8 (fun b => b.emit [0x1A, 0x8E, 0x12, 0x1C, 0x2C])
    |>.emit [0x78, 0xCE, 0x00, 0xC8]           -- A = B + cy; RET Z
    |>.emit [0x62, 0x6B, 0x86, 0x22, 0xD0]     -- out[12] += A; RET NC
    |>.lbl "fe_kc4_p"
    |>.emit [0x7E, 0xCE, 0x00, 0x22]
    |>.jrC "fe_kc4_p"
    |>.emit [0xC9]

    -- Dedicated zero-loop combine for n = 8 (M16 = 0xC740, T16 = 0xC750, HL = pOut, A = add_M)
    |>.lbl "fe_kara_combine8"
    |>.emit [0xE0, hrMask]
    |>.emit [0x7D, 0xEA, 0xA5, 0xC6, 0x7C, 0xEA, 0xA6, 0xC6]
    |>.emit [0x54, 0x5D]
    |>.emit [0x7D, 0xC6, 16, 0x6F, 0xB7]
    |>.emit (0x01 :: u16le wramT16)
    |> emitRep 16 (fun b => b.emit [0x1A, 0x8E, 0x02, 0x1C, 0x2C, 0x0C])
    |>.emit [0x3E, 0x00, 0x17, 0x47]
    |>.emit (0x11 :: u16le wramT16)
    |>.emit (0x21 :: u16le wramM16)
    |>.emit [0xF0, hrMask, 0xB7]
    |>.jrZ "fe_kc8_sub"
    |> emitRep 16 (fun b => b.emit [0x1A, 0x8E, 0x12, 0x1C, 0x2C])
    |>.emit [0x78, 0xCE, 0x00, 0x47]
    |>.jr "fe_kc8_s3"
    |>.lbl "fe_kc8_sub"
    |> emitRep 16 (fun b => b.emit [0x1A, 0x9E, 0x12, 0x1C, 0x2C])
    |>.emit [0x78, 0xDE, 0x00, 0x47]
    |>.lbl "fe_kc8_s3"
    |>.emit [0xFA, 0xA6, 0xC6, 0x57, 0xFA, 0xA5, 0xC6, 0xC6, 8, 0x5F, 0xB7]
    |>.emit (0x21 :: u16le wramT16)
    |> emitRep 16 (fun b => b.emit [0x1A, 0x8E, 0x12, 0x1C, 0x2C])
    |>.emit [0x78, 0xCE, 0x00, 0xC8]
    |>.emit [0x62, 0x6B, 0x86, 0x22, 0xD0]
    |>.lbl "fe_kc8_p"
    |>.emit [0x7E, 0xCE, 0x00, 0x22]
    |>.jrC "fe_kc8_p"
    |>.emit [0xC9]

    -- General combine for n = 16
    |>.lbl "fe_kara_combine"
    |>.emit [0xEA, 0xA0, 0xC6]
    |>.emit [0x78, 0xEA, 0xA1, 0xC6]
    |>.emit [0xCB, 0x3F, 0xCB, 0x3F, 0xEA, 0xA2, 0xC6]
    |>.emit [0x7B, 0xEA, 0xA3, 0xC6]
    |>.emit [0x79, 0xEA, 0xA4, 0xC6]
    |>.emit [0x7D, 0xEA, 0xA5, 0xC6, 0x7C, 0xEA, 0xA6, 0xC6]
    |>.emit [0x54, 0x5D]
    |>.emit [0x78, 0x87, 0x85, 0x6F]
    |>.emit [0x06, 0xC7]
    |>.emit [0xFA, 0xA2, 0xC6, 0xE0, hrCnt, 0xB7]
    |>.lbl "fe_kc_s1"
    |> emitRep 8 (fun b => b.emit [0x1A, 0x8E, 0x02, 0x1C, 0x2C, 0x0C])
    |>.emit [0xF0, hrCnt, 0x3D, 0xE0, hrCnt]
    |>.jrNZ "fe_kc_s1"
    |>.emit [0x3E, 0x00, 0x17, 0xEA, 0xA7, 0xC6]
    |>.emit [0x16, 0xC7, 0xFA, 0xA4, 0xC6, 0x5F]
    |>.emit [0x26, 0xC7, 0xFA, 0xA3, 0xC6, 0x6F]
    |>.emit [0xFA, 0xA2, 0xC6, 0xE0, hrCnt]
    |>.emit [0xFA, 0xA0, 0xC6, 0xB7]
    |>.jrZ "fe_kc_subm"
    |>.lbl "fe_kc_addm"
    |> emitRep 8 (fun b => b.emit [0x1A, 0x8E, 0x12, 0x1C, 0x2C])
    |>.emit [0xF0, hrCnt, 0x3D, 0xE0, hrCnt]
    |>.jrNZ "fe_kc_addm"
    |>.emit [0xFA, 0xA7, 0xC6, 0xCE, 0x00, 0xEA, 0xA7, 0xC6]
    |>.jr "fe_kc_step3"
    |>.lbl "fe_kc_subm"
    |> emitRep 8 (fun b => b.emit [0x1A, 0x9E, 0x12, 0x1C, 0x2C])
    |>.emit [0xF0, hrCnt, 0x3D, 0xE0, hrCnt]
    |>.jrNZ "fe_kc_subm"
    |>.emit [0xFA, 0xA7, 0xC6, 0xDE, 0x00, 0xEA, 0xA7, 0xC6]
    |>.lbl "fe_kc_step3"
    |>.emit [0xFA, 0xA6, 0xC6, 0x57]
    |>.emit [0x21, 0xA1, 0xC6, 0xFA, 0xA5, 0xC6, 0x86, 0x5F]
    |>.emit [0x26, 0xC7, 0xFA, 0xA4, 0xC6, 0x6F]
    |>.emit [0xFA, 0xA2, 0xC6, 0xE0, hrCnt, 0xB7]
    |>.lbl "fe_kc_s3"
    |> emitRep 8 (fun b => b.emit [0x1A, 0x8E, 0x12, 0x1C, 0x2C])
    |>.emit [0xF0, hrCnt, 0x3D, 0xE0, hrCnt]
    |>.jrNZ "fe_kc_s3"
    |>.emit [0xFA, 0xA7, 0xC6, 0xCE, 0x00, 0xC8]
    |>.emit [0x62, 0x6B, 0x86, 0x22, 0xD0]
    |>.lbl "fe_kc_prop"
    |>.emit [0x7E, 0xCE, 0x00, 0x22]
    |>.jrC "fe_kc_prop"
    |>.emit [0xC9]

  let b := b
    -- =========================================================================
    -- Karatsuba multiplication & squaring drivers
    -- =========================================================================
    |>.lbl "fe_mul8"
    |>.emit [0x7D, 0xEA, 0x96, 0xC6, 0x7B, 0xEA, 0x97, 0xC6]
    |>.emit [0x79, 0xEA, 0x98, 0xC6, 0x78, 0xEA, 0x99, 0xC6]
    |>.callLbl "fe_mul4"
    |>.emit [0xFA, 0x96, 0xC6, 0xC6, 4, 0x6F]
    |>.emit [0xFA, 0x97, 0xC6, 0xC6, 4, 0x5F]
    |>.emit [0xFA, 0x98, 0xC6, 0xC6, 8, 0x4F, 0xFA, 0x99, 0xC6, 0x47]
    |>.callLbl "fe_mul4"
    |>.emit [0xFA, 0x96, 0xC6, 0x5F, 0xC6, 4, 0x6F, 0x0E, offDX4]
    |>.callLbl "fe_abs_diff4"
    |>.emit [0xEA, 0x9A, 0xC6]
    |>.emit [0xFA, 0x97, 0xC6, 0x6F, 0xC6, 4, 0x5F, 0x0E, offDY4]
    |>.callLbl "fe_abs_diff4"
    |>.emit [0x21, 0x9A, 0xC6, 0xAE, 0xEE, 0x01, 0x77]
    |>.emit [0x2E, offDX4, 0x1E, offDY4]
    |>.emit (0x01 :: u16le wramM8)
    |>.callLbl "fe_mul4"
    |>.emit [0xFA, 0x98, 0xC6, 0x6F, 0xFA, 0x99, 0xC6, 0x67]
    |>.emit [0xFA, 0x9A, 0xC6]
    |>.jp "fe_kara_combine4"

    |>.lbl "fe_mul16"
    |>.emit [0x7D, 0xEA, 0x91, 0xC6, 0x7B, 0xEA, 0x92, 0xC6]
    |>.emit [0x79, 0xEA, 0x93, 0xC6, 0x78, 0xEA, 0x94, 0xC6]
    |>.callLbl "fe_mul8"
    |>.emit [0xFA, 0x91, 0xC6, 0xC6, 8, 0x6F]
    |>.emit [0xFA, 0x92, 0xC6, 0xC6, 8, 0x5F]
    |>.emit [0xFA, 0x93, 0xC6, 0xC6, 16, 0x4F, 0xFA, 0x94, 0xC6, 0x47]
    |>.callLbl "fe_mul8"
    |>.emit [0xFA, 0x91, 0xC6, 0x5F, 0xC6, 8, 0x6F, 0x0E, offDX8, 0x3E, 2]
    |>.callLbl "fe_abs_diff"
    |>.emit [0xEA, 0x95, 0xC6]
    |>.emit [0xFA, 0x92, 0xC6, 0x6F, 0xC6, 8, 0x5F, 0x0E, offDY8, 0x3E, 2]
    |>.callLbl "fe_abs_diff"
    |>.emit [0x21, 0x95, 0xC6, 0xAE, 0xEE, 0x01, 0x77]
    |>.emit [0x2E, offDX8, 0x1E, offDY8]
    |>.emit (0x01 :: u16le wramM16)
    |>.callLbl "fe_mul8"
    |>.emit [0xFA, 0x93, 0xC6, 0x6F, 0xFA, 0x94, 0xC6, 0x67]
    |>.emit [0xFA, 0x95, 0xC6]
    |>.jp "fe_kara_combine8"

    |>.lbl "fe_mul32_raw"
    |>.emit [0xD5]
    |>.emit (0x11 :: u16le wramFeOpA)
    |>.callLbl "fe_copy"
    |>.emit [0xE1]
    |>.emit (0x11 :: u16le wramFeOpB)
    |>.callLbl "fe_copy"
    |>.emit [0x2E, offOpA, 0x1E, offOpB]
    |>.emit (0x01 :: u16le wramFeProd)
    |>.callLbl "fe_mul16"
    |>.emit [0x2E, offOpA + 16, 0x1E, offOpB + 16]
    |>.emit (0x01 :: u16le (wramFeProd + 32))
    |>.callLbl "fe_mul16"
    |>.emit [0x1E, offOpA, 0x2E, offOpA + 16, 0x0E, offDX16, 0x3E, 4]
    |>.callLbl "fe_abs_diff"
    |>.emit [0xEA, 0x90, 0xC6]
    |>.emit [0x2E, offOpB, 0x1E, offOpB + 16, 0x0E, offDY16, 0x3E, 4]
    |>.callLbl "fe_abs_diff"
    |>.emit [0x21, 0x90, 0xC6, 0xAE, 0xEE, 0x01, 0x77]
    |>.emit [0x2E, offDX16, 0x1E, offDY16]
    |>.emit (0x01 :: u16le wramM32)
    |>.callLbl "fe_mul16"
    |>.emit (0x21 :: u16le wramFeProd)
    |>.emit [0x1E, UInt8.ofNat (wramM32 % 256), 0x0E, UInt8.ofNat (wramT32 % 256), 0x06, 16]
    |>.emit [0xFA, 0x90, 0xC6]
    |>.jp "fe_kara_combine"

    |>.lbl "fe_mul"
    |>.emit [0x79] |>.emit (0xEA :: u16le wramFeOut)
    |>.emit [0x78] |>.emit (0xEA :: u16le (wramFeOut + 1))
    |>.callLbl "fe_mul32_raw"
    |>.callLbl "fe_reduce_prod"
    |>.lbl "fe_store_prod"
    |>.emit (0x21 :: u16le wramFeProd)
    |>.emit (0xFA :: u16le wramFeOut) |>.emit [0x5F]
    |>.emit (0xFA :: u16le (wramFeOut + 1)) |>.emit [0x57]
    |>.jp "fe_copy"

    -- 2-level symmetric Karatsuba squaring: fe_sq16 -> 3x fe_sq8, fe_sq -> 3x fe_sq16
    |>.lbl "fe_sq16"
    |>.emit [0x7D, 0xEA, 0x91, 0xC6, 0x79, 0xEA, 0x93, 0xC6, 0x78, 0xEA, 0x94, 0xC6]
    |>.callLbl "fe_sq8"
    |>.emit [0xFA, 0x91, 0xC6, 0xC6, 8, 0x6F]
    |>.emit [0xFA, 0x93, 0xC6, 0xC6, 16, 0x4F, 0xFA, 0x94, 0xC6, 0x47]
    |>.callLbl "fe_sq8"
    |>.emit [0xFA, 0x91, 0xC6, 0x5F, 0xC6, 8, 0x6F, 0x0E, offDX8, 0x3E, 2]
    |>.callLbl "fe_abs_diff"
    |>.emit [0x2E, offDX8]
    |>.emit (0x01 :: u16le wramM16)
    |>.callLbl "fe_sq8"
    |>.emit [0xFA, 0x93, 0xC6, 0x6F, 0xFA, 0x94, 0xC6, 0x67, 0xAF]
    |>.jp "fe_kara_combine8"

    |>.lbl "fe_sq"
    |>.emit [0x7B] |>.emit (0xEA :: u16le wramFeOut)
    |>.emit [0x7A] |>.emit (0xEA :: u16le (wramFeOut + 1))
    |>.emit (0x11 :: u16le wramFeOpA)
    |>.callLbl "fe_copy"
    |>.emit [0x2E, offOpA]
    |>.emit (0x01 :: u16le wramFeProd)
    |>.callLbl "fe_sq16"
    |>.emit [0x2E, offOpA + 16]
    |>.emit (0x01 :: u16le (wramFeProd + 32))
    |>.callLbl "fe_sq16"
    |>.emit [0x1E, offOpA, 0x2E, offOpA + 16, 0x0E, offDX16, 0x3E, 4]
    |>.callLbl "fe_abs_diff"
    |>.emit [0x2E, offDX16]
    |>.emit (0x01 :: u16le wramM32)
    |>.callLbl "fe_sq16"
    |>.emit (0x21 :: u16le wramFeProd)
    |>.emit [0x1E, UInt8.ofNat (wramM32 % 256), 0x0E, UInt8.ofNat (wramT32 % 256), 0x06, 16, 0xAF]
    |>.callLbl "fe_kara_combine"
    |>.callLbl "fe_reduce_prod"
    |>.jp "fe_store_prod"

  let b := b
    -- =========================================================================
    -- fe_reduce_prod, fe_sq_n, fe_inv, fe_canon, fe_cmov, fe_cswap
    -- =========================================================================
    |>.lbl "fe_reduce_prod"
    |>.emit [0x06, 0x00, 0x0E, 0x00, 0x16, 0xC8]
    |>.lbl "fe_red_lp"
    |>.emit [0x79, 0xF6, 0x20, 0x5F]
    |>.emit [0x1A, 0x6F, 0x26, mul38Page]
    |>.emit [0x59]
    |>.emit [0x1A, 0x80]
    |>.emit [0x06, 0x00, 0x30, 0x01, 0x04]
    |>.emit [0x86, 0x12]
    |>.emit [0x24, 0x78, 0x8E, 0x47]
    |>.emit [0x0C, 0xCB, 0x69]
    |>.jrZ "fe_red_lp"
    |>.emit [0x68, 0x26, mul38Page, 0x5E, 0x24, 0x56]
    |>.emit (0x21 :: u16le wramFeProd)
    |>.emit [0x7E, 0x83, 0x22]
    |>.emit [0x7E, 0x8A, 0x22]
    |>.emit [0xD0]
    |>.emit [0x06, 30]
    |>.lbl "fe_red_c2"
    |>.emit [0x7E, 0xCE, 0x00, 0x22, 0x05]
    |>.jrNZ "fe_red_c2"
    |>.emit [0xD0]
    |>.emit (0x21 :: u16le wramFeProd)
    |>.jp "fe_fold38_add_hl"

    |>.lbl "fe_sq_n"
    |>.emit [0xE0, hrSqCnt]
    |>.emit [0xD5]
    |>.callLbl "fe_sq"
    |>.emit [0xD1]
    |>.emit [0xF0, hrSqCnt, 0x3D, 0xE0, hrSqCnt]
    |>.emit [0xC8]
    |>.lbl "fe_sqn_lp"
    |>.emit [0xD5, 0x62, 0x6B]
    |>.callLbl "fe_sq"
    |>.emit [0xD1]
    |>.emit [0xF0, hrSqCnt, 0x3D, 0xE0, hrSqCnt]
    |>.jrNZ "fe_sqn_lp"
    |>.emit [0xC9]

    |>.lbl "fe_inv"
    |>.emit [0x7D] |>.emit (0xEA :: u16le wramFeInvIn)
    |>.emit [0x7C] |>.emit (0xEA :: u16le (wramFeInvIn + 1))
    |>.emit [0x7B] |>.emit (0xEA :: u16le wramFeInvOut)
    |>.emit [0x7A] |>.emit (0xEA :: u16le (wramFeInvOut + 1))
    |>.emit (0x11 :: u16le wramFeTmp0)
    |>.callLbl "fe_sq"
    |> (emitCallFeSqN · wramFeTmp0 wramFeTmp4 2)
    |>.emit (0x21 :: u16le wramFeTmp4)
    |>.emit (0xFA :: u16le wramFeInvIn) |>.emit [0x5F]
    |>.emit (0xFA :: u16le (wramFeInvIn + 1)) |>.emit [0x57]
    |>.emit (0x01 :: u16le wramFeTmp1)
    |>.callLbl "fe_mul"
    |> (emitCallFeMul · wramFeTmp1 wramFeTmp0 wramFeTmp2)
    |> (emitCallFeSq · wramFeTmp2 wramFeTmp0)
    |> (emitCallFeMul · wramFeTmp0 wramFeTmp1 wramFeTmp0)
    |> (emitCallFeSqN · wramFeTmp0 wramFeTmp4 5)
    |> (emitCallFeMul · wramFeTmp4 wramFeTmp0 wramFeTmp1)
    |> (emitCallFeSqN · wramFeTmp1 wramFeTmp0 10)
    |> (emitCallFeMul · wramFeTmp0 wramFeTmp1 wramFeTmp0)
    |> (emitCallFeSqN · wramFeTmp0 wramFeTmp4 20)
    |> (emitCallFeMul · wramFeTmp4 wramFeTmp0 wramFeTmp4)
    |> (emitCallFeSqN · wramFeTmp4 wramFeTmp3 10)
    |> (emitCallFeMul · wramFeTmp3 wramFeTmp1 wramFeTmp3)
    |> (emitCallFeSqN · wramFeTmp3 wramFeTmp4 50)
    |> (emitCallFeMul · wramFeTmp4 wramFeTmp3 wramFeTmp4)
    |> (emitCallFeSqN · wramFeTmp4 wramFeTmp0 100)
    |> (emitCallFeMul · wramFeTmp0 wramFeTmp4 wramFeTmp0)
    |> (emitCallFeSqN · wramFeTmp0 wramFeTmp0 50)
    |> (emitCallFeMul · wramFeTmp0 wramFeTmp3 wramFeTmp0)
    |> (emitCallFeSqN · wramFeTmp0 wramFeTmp0 5)
    |>.emit (0x21 :: u16le wramFeTmp0)
    |>.emit (0x11 :: u16le wramFeTmp2)
    |>.emit (0xFA :: u16le wramFeInvOut) |>.emit [0x4F]
    |>.emit (0xFA :: u16le (wramFeInvOut + 1)) |>.emit [0x47]
    |>.jp "fe_mul"

    |>.lbl "fe_canon"
    |>.emit [0xE5]
    |>.callLbl "fe_canon_fold255"
    |>.emit [0xE1, 0xE5]
    |>.callLbl "fe_canon_fold255"
    |>.emit [0xE1, 0xE5]
    |>.emit (0x11 :: u16le wramFeTmp0)
    |>.emit [0x2A, 0xC6, 19, 0x12, 0x13]
    |>.emit [0x06, 31]
    |>.lbl "fe_can_p19"
    |>.emit [0x2A, 0xCE, 0x00, 0x12, 0x13, 0x05]
    |>.jrNZ "fe_can_p19"
    |>.emit (0xFA :: u16le (wramFeTmp0 + 31))
    |>.emit [0x47, 0xE6, 0x7F]
    |>.emit (0xEA :: u16le (wramFeTmp0 + 31))
    |>.emit [0x78, 0xE6, 0x80]
    |>.emit [0xD1]
    |>.emit (0x21 :: u16le wramFeTmp0)
    |>.jp "fe_cmov"

    |>.lbl "fe_canon_fold255"
    |>.emit [0xE5]
    |>.emit [0x11, 31, 0, 0x19]
    |>.emit [0x7E, 0x47, 0xE6, 0x7F, 0x77]
    |>.emit [0x78, 0x07, 0xE6, 0x01, 0x47, 0xAF, 0x90, 0xE6, 19]
    |>.emit [0xE1]
    |>.emit [0x86, 0x22, 0x06, 31]
    |>.lbl "fe_cf255_lp"
    |>.emit [0x7E, 0xCE, 0x00, 0x22, 0x05]
    |>.jrNZ "fe_cf255_lp"
    |>.emit [0xC9]

    |>.lbl "fe_cmov"
    |>.emit [0xFE, 0x01, 0x9F, 0x2F, 0x4F]
    |>.emit [0x3E, 8, 0xE0, hrCnt]
    |>.lbl "fe_cmov_lp"
    |> emitRep 4 (fun b => b.emit [0x1A, 0x47, 0x2A, 0xA8, 0xA1, 0xA8, 0x12, 0x13])
    |>.emit [0xF0, hrCnt, 0x3D, 0xE0, hrCnt]
    |>.jrNZ "fe_cmov_lp"
    |>.emit [0xC9]

    |>.lbl "fe_cswap"
    |>.emit [0xFE, 0x01, 0x9F, 0x2F, 0x4F]
    |>.emit [0x3E, 16, 0xE0, hrCnt]
    |>.lbl "fe_cswap_lp"
    |> emitRep 2 (fun b =>
        b.emit [0x1A, 0x47, 0xAE, 0xA1, 0xE0, hrMask, 0xA8, 0x12, 0xF0, hrMask, 0xAE, 0x22, 0x13])
    |>.emit [0xF0, hrCnt, 0x3D, 0xE0, hrCnt]
    |>.jrNZ "fe_cswap_lp"
    |>.emit [0xC9]
  b

end LeanGB.Field25519Rom
