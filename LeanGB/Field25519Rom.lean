import LeanGB.Lr35902

namespace LeanGB.Field25519Rom

open LeanGB.Lr35902

/-!
## Clean-Room 8-Bit Sharp LR35902 Curve25519 Field Arithmetic (`GF(2^255 - 19)`)

Optimizations:
- 1 KB 256-byte-aligned quarter-square multiplication table at `0x3A00..0x3DFF`
  (`a * b = floor((a+b)^2/4) - floor(|a-b|^2/4)`).
- 256-byte-aligned WRAM operands (`0xC600`, `0xC700`, `0xC800`) + HRAM accumulators
  (`0xFF80..0xFF9F`) for zero-page-crossing Comba column-order `fe_mul` and
  symmetric `fe_sq`.
- Bernstein's 11-mul + 254-sq addition chain for `fe_inv` (`z^(p-2)`).
- Constant-time `fe_cmov`, `fe_cswap`, and `fe_canon`.

WRAM workspace: `0xC600..0xC8FF` (768 bytes).
HRAM workspace: `0xFF80..0xFF9F` (assumes `SP` in WRAM, e.g. `0xDFFE`).
-/

def addrQuarterSquare : Nat := 0x3A00

/-- Exact 1,024-byte quarter-square table (`sq0_lo[256] ++ sq0_hi[256] ++ sq1_lo[256] ++ sq1_hi[256]`). -/
def quarterSquareTable : List UInt8 :=
  let sq0Lo := (List.range 256).map (fun x => UInt8.ofNat (((x * x) / 4) % 256))
  let sq0Hi := (List.range 256).map (fun x => UInt8.ofNat ((((x * x) / 4) / 256) % 256))
  let sq1Lo := (List.range 256).map (fun x => let s := x + 256; UInt8.ofNat (((s * s) / 4) % 256))
  let sq1Hi := (List.range 256).map (fun x => let s := x + 256; UInt8.ofNat ((((s * s) / 4) / 256) % 256))
  sq0Lo ++ sq0Hi ++ sq1Lo ++ sq1Hi

def wramFeOpA    : Nat := 0xC600  -- 32 B (page 0xC6, 0x00..0x1F)
def wramFeOpB    : Nat := 0xC700  -- 32 B (page 0xC7, 0x00..0x1F)
def wramFeProd   : Nat := 0xC800  -- 64 B (page 0xC8, 0x00..0x3F)
def wramFeTmp0   : Nat := 0xC840  -- 32 B
def wramFeTmp1   : Nat := 0xC860  -- 32 B
def wramFeTmp2   : Nat := 0xC880  -- 32 B
def wramFeTmp3   : Nat := 0xC8A0  -- 32 B
def wramFeTmp4   : Nat := 0xC8C0  -- 32 B
def wramFeOut    : Nat := 0xC8E0  -- 2 B saved output ptr (BC/DE)
def wramFeInvIn  : Nat := 0xC8E2  -- 2 B saved fe_inv input ptr
def wramFeInvOut : Nat := 0xC8E4  -- 2 B saved fe_inv output ptr

-- HRAM scratch (0xFF80..0xFF9F)
private def hrAcc0  : UInt8 := 0x80
private def hrAcc1  : UInt8 := 0x81
private def hrAcc2  : UInt8 := 0x82
private def hrCol   : UInt8 := 0x83
private def hrI     : UInt8 := 0x84
private def hrJ     : UInt8 := 0x85
private def hrCnt   : UInt8 := 0x86
private def hrSq0   : UInt8 := 0x87
private def hrSq1   : UInt8 := 0x88
private def hrSq2   : UInt8 := 0x89
private def hrMask  : UInt8 := 0x8A
private def hrCyLo  : UInt8 := 0x8B
private def hrCyHi  : UInt8 := 0x8C
private def hrSqCnt : UInt8 := 0x8D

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
Defines labels: `fe_copy`, `fe_add`, `fe_sub`, `fe_neg`, `fe_mul`, `fe_sq`,
`fe_inv`, `fe_canon`, `fe_cmov`, `fe_cswap`. -/
def emitField25519 (b0 : Builder) : Builder :=
  b0
    -- =========================================================================
    -- fe_copy: copy 32 B (HL) -> (DE)
    -- =========================================================================
    |>.lbl "fe_copy"
    |>.emit [0x06, 32]
    |>.lbl "fe_cp_lp"
    |>.emit [0x2A, 0x12, 0x13, 0x05]
    |>.jrNZ "fe_cp_lp"
    |>.emit [0xC9]

    -- Helper: load (HL) -> feOpA (0xC600), (DE) -> feOpB (0xC700), save BC -> wramFeOut
    |>.lbl "fe_load_ab_out"
    |>.emit [0x79] |>.emit (0xEA :: u16le wramFeOut)
    |>.emit [0x78] |>.emit (0xEA :: u16le (wramFeOut + 1))
    |>.emit [0xD5]                             -- save DE (srcB)
    |>.emit (0x11 :: u16le wramFeOpA)
    |>.callLbl "fe_copy"
    |>.emit [0xE1]                             -- HL = srcB
    |>.emit (0x11 :: u16le wramFeOpB)
    |>.jp "fe_copy"

    -- Helper: copy wramFeProd (0xC800) -> (wramFeOut)
    |>.lbl "fe_store_prod"
    |>.emit (0x21 :: u16le wramFeProd)
    |>.emit (0xFA :: u16le wramFeOut) |>.emit [0x5F]
    |>.emit (0xFA :: u16le (wramFeOut + 1)) |>.emit [0x57]
    |>.jp "fe_copy"

    -- =========================================================================
    -- fe_add: (BC) = (HL) + (DE) mod p (aliasing-safe)
    -- =========================================================================
    |>.lbl "fe_add"
    |>.callLbl "fe_load_ab_out"
    -- DE = 0xC600 (OpA), HL = 0xC700 (OpB), BC = 0xC800 (Prod)
    |>.emit (0x11 :: u16le wramFeOpA)
    |>.emit (0x21 :: u16le wramFeOpB)
    |>.emit (0x01 :: u16le wramFeProd)
    |>.emit [0xB7]                             -- clear Carry
    |>.lbl "fe_add_lp"
    |>.emit [0x1A, 0x8E, 0x02]                 -- LD A,(DE); ADC A,(HL); LD (BC),A
    |>.emit [0x1C, 0x2C, 0x0C]                 -- INC E; INC L; INC C (all preserve Carry!)
    |>.emit [0xCB, 0x69]                       -- BIT 5, C (preserves Carry! Z=1 while C<32)
    |>.jrZ "fe_add_lp"
    |>.jrNC "fe_store_prod"
    |>.callLbl "fe_fold38_add"
    |>.jp "fe_store_prod"

    -- fe_fold38_add: wramFeProd[0..31] += 38 (at most twice)
    |>.lbl "fe_fold38_add"
    |>.emit (0x21 :: u16le wramFeProd)
    |>.emit [0x7E, 0xC6, 38, 0x22, 0x06, 31]
    |>.lbl "fe_f38a_lp1"
    |>.emit [0x7E, 0xCE, 0x00, 0x22, 0x05]
    |>.jrNZ "fe_f38a_lp1"
    |>.emit [0xD0]                             -- RET NC
    |>.emit (0x21 :: u16le wramFeProd)
    |>.emit [0x7E, 0xC6, 38, 0x22, 0x06, 31]
    |>.lbl "fe_f38a_lp2"
    |>.emit [0x7E, 0xCE, 0x00, 0x22, 0x05]
    |>.jrNZ "fe_f38a_lp2"
    |>.emit [0xC9]

    -- =========================================================================
    -- fe_sub: (BC) = (HL) - (DE) mod p (aliasing-safe, never underflows)
    -- =========================================================================
    |>.lbl "fe_sub"
    |>.callLbl "fe_load_ab_out"
    |>.lbl "fe_sub_loaded"
    |>.emit (0x11 :: u16le wramFeOpA)
    |>.emit (0x21 :: u16le wramFeOpB)
    |>.emit (0x01 :: u16le wramFeProd)
    |>.emit [0xB7]                             -- clear Carry
    |>.lbl "fe_sub_lp"
    |>.emit [0x1A, 0x9E, 0x02]                 -- LD A,(DE); SBC A,(HL); LD (BC),A
    |>.emit [0x1C, 0x2C, 0x0C]                 -- INC E; INC L; INC C (preserve Carry!)
    |>.emit [0xCB, 0x69]                       -- BIT 5, C (preserves Carry!)
    |>.jrZ "fe_sub_lp"
    |>.jrNC "fe_store_prod"
    -- Borrow = 1 -> add 2*p = 2^256 - 38 (i.e. subtract 38 mod 2^256; at most twice)
    |>.callLbl "fe_fold38_sub"
    |>.jp "fe_store_prod"

    -- fe_fold38_sub: wramFeProd[0..31] -= 38 (and again if borrow)
    |>.lbl "fe_fold38_sub"
    |>.emit (0x21 :: u16le wramFeProd)
    |>.emit [0x7E, 0xD6, 38, 0x22, 0x06, 31]
    |>.lbl "fe_f38s_lp1"
    |>.emit [0x7E, 0xDE, 0x00, 0x22, 0x05]
    |>.jrNZ "fe_f38s_lp1"
    |>.emit [0xD0]                             -- RET NC
    |>.emit (0x21 :: u16le wramFeProd)
    |>.emit [0x7E, 0xD6, 38, 0x22, 0x06, 31]
    |>.lbl "fe_f38s_lp2"
    |>.emit [0x7E, 0xDE, 0x00, 0x22, 0x05]
    |>.jrNZ "fe_f38s_lp2"
    |>.emit [0xC9]

    -- =========================================================================
    -- fe_neg: (DE) = (0 - (HL)) mod p (aliasing-safe)
    -- =========================================================================
    |>.lbl "fe_neg"
    |>.emit [0x7B] |>.emit (0xEA :: u16le wramFeOut)
    |>.emit [0x7A] |>.emit (0xEA :: u16le (wramFeOut + 1))
    |>.emit (0x11 :: u16le wramFeOpB)
    |>.callLbl "fe_copy"                       -- OpB = (HL)
    |>.emit (0x21 :: u16le wramFeOpA)
    |>.emit [0xAF, 0x06, 32]
    |>.lbl "fe_neg_z"
    |>.emit [0x22, 0x05]
    |>.jrNZ "fe_neg_z"
    |>.jr "fe_sub_loaded"

    -- =========================================================================
    -- fe_mul: (BC) = (HL) * (DE) mod p
    -- Comba column-order with 1 KB quarter-square table (0x3A00..0x3DFF) & HRAM
    -- =========================================================================
    |>.lbl "fe_mul"
    |>.callLbl "fe_load_ab_out"
    |>.emit [0xAF, 0xE0, hrAcc0, 0xE0, hrAcc1, 0xE0, hrAcc2, 0xE0, hrCol]
    |>.lbl "fe_mul_col"
    -- Compute i_start = max(0, k - 31), j_start = min(k, 31), count = j_start - i_start + 1
    |>.emit [0xF0, hrCol]
    |>.emit [0xFE, 32]
    |>.jrNC "fe_mul_hi"
    -- k <= 31: i = 0, j = k, cnt = k + 1
    |>.emit [0xE0, hrJ]
    |>.emit [0x3C, 0xE0, hrCnt]
    |>.emit [0xAF, 0xE0, hrI]
    |>.jr "fe_mul_inner"
    |>.lbl "fe_mul_hi"
    -- k >= 32: i = k - 31, j = 31, cnt = 63 - k
    |>.emit [0xD6, 31, 0xE0, hrI]
    |>.emit [0x3E, 31, 0xE0, hrJ]
    |>.emit [0x3E, 63, 0x47, 0xF0, hrCol, 0x4F, 0x78, 0x91, 0xE0, hrCnt]
    |>.lbl "fe_mul_inner"
    -- Inner quarter-square multiply-accumulate loop:
    -- acc += feOpA[hrI] * feOpB[hrJ]; hrI++; hrJ--; hrCnt--
    |>.emit [0xF0, hrI, 0x6F, 0x26, 0xC6, 0x46] -- B = feOpA[i]
    |>.emit [0xF0, hrJ, 0x6F, 0x26, 0xC7, 0x4E] -- C = feOpB[j]
    -- s = B + C
    |>.emit [0x78, 0x81, 0x6F, 0x26, 0x3A]      -- L = (B+C)&0xFF, H = 0x3A (sq0_lo)
    |>.jrNC "fe_mi_slo"
    |>.emit [0x26, 0x3C]                        -- H = 0x3C (sq1_lo)
    |>.lbl "fe_mi_slo"
    |>.emit [0x5E, 0x24, 0x56]                  -- E = sq_lo[s]; INC H; D = sq_hi[s]
    -- d = |B - C|
    |>.emit [0x78, 0x91]                        -- A = B - C
    |>.jrNC "fe_mi_dpos"
    |>.emit [0x2F, 0x3C]                        -- A = C - B
    |>.lbl "fe_mi_dpos"
    |>.emit [0x6F, 0x26, 0x3A]                  -- HL = &sq0_lo[|B-C|]
    |>.emit [0x7B, 0x96, 0x5F]                  -- E = E - sq0_lo[d]
    |>.emit [0x24, 0x7A, 0x9E, 0x57]            -- INC H; D = D - sq0_hi[d] - cy
    -- hrAcc0:hrAcc1:hrAcc2 += D:E
    |>.emit [0xF0, hrAcc0, 0x83, 0xE0, hrAcc0]
    |>.emit [0xF0, hrAcc1, 0x8A, 0xE0, hrAcc1]
    |>.jrNC "fe_mi_nc2"
    |>.emit [0xF0, hrAcc2, 0x3C, 0xE0, hrAcc2]
    |>.lbl "fe_mi_nc2"
    -- Step i++, j--, cnt--
    |>.emit [0xF0, hrI, 0x3C, 0xE0, hrI]
    |>.emit [0xF0, hrJ, 0x3D, 0xE0, hrJ]
    |>.emit [0xF0, hrCnt, 0x3D, 0xE0, hrCnt]
    |>.jrNZ "fe_mul_inner"
    -- Store hrAcc0 -> feProd[k], shift hrAcc1->hrAcc0, hrAcc2->hrAcc1, 0->hrAcc2
    |>.emit [0xF0, hrCol, 0x6F, 0x26, 0xC8]
    |>.emit [0xF0, hrAcc0, 0x77]
    |>.emit [0xF0, hrAcc1, 0xE0, hrAcc0]
    |>.emit [0xF0, hrAcc2, 0xE0, hrAcc1]
    |>.emit [0xAF, 0xE0, hrAcc2]
    -- k++; loop until k == 63
    |>.emit [0xF0, hrCol, 0x3C, 0xE0, hrCol, 0xFE, 63]
    |>.jpNZ "fe_mul_col"
    -- Store final carry hrAcc0 -> feProd[63]
    |>.emit [0xF0, hrAcc0] |>.emit (0xEA :: u16le (wramFeProd + 63))
    |>.callLbl "fe_reduce_prod"
    |>.jp "fe_store_prod"

    -- =========================================================================
    -- fe_sq: (DE) = (HL)^2 mod p
    -- Symmetric Comba (i < j doubled + diagonal sq[2*a[k/2]]) using 0x3A00..0x3DFF
    -- =========================================================================
    |>.lbl "fe_sq"
    |>.emit [0x7B] |>.emit (0xEA :: u16le wramFeOut)
    |>.emit [0x7A] |>.emit (0xEA :: u16le (wramFeOut + 1))
    |>.emit (0x11 :: u16le wramFeOpA)
    |>.callLbl "fe_copy"                       -- OpA = (HL)
    |>.emit [0xAF, 0xE0, hrAcc0, 0xE0, hrAcc1, 0xE0, hrAcc2, 0xE0, hrCol]
    |>.lbl "fe_sq_col"
    -- Clear per-column off-diagonal sum hrSq0:hrSq1:hrSq2
    |>.emit [0xAF, 0xE0, hrSq0, 0xE0, hrSq1, 0xE0, hrSq2]
    -- Off-diagonal pairs: i_start = max(0, k - 31), i_end_excl = (k + 1) / 2
    -- cnt = i_end_excl - i_start (0 when k == 0 or k == 62)
    |>.emit [0xF0, hrCol]
    |>.emit [0xFE, 32]
    |>.jrNC "fe_sq_hi"
    -- k <= 31: i_start = 0, j_start = k, cnt = (k + 1) >> 1
    |>.emit [0xE0, hrJ]
    |>.emit [0x3C, 0xCB, 0x3F, 0xE0, hrCnt]    -- cnt = (k + 1) >> 1
    |>.emit [0xAF, 0xE0, hrI]
    |>.jr "fe_sq_chk_cnt"
    |>.lbl "fe_sq_hi"
    -- k >= 32: i_start = k - 31, j_start = 31, cnt = (63 - k) >> 1
    |>.emit [0xD6, 31, 0xE0, hrI]
    |>.emit [0x3E, 31, 0xE0, hrJ]
    |>.emit [0x3E, 63, 0x47, 0xF0, hrCol, 0x4F, 0x78, 0x91, 0xCB, 0x3F, 0xE0, hrCnt]
    |>.lbl "fe_sq_chk_cnt"
    |>.emit [0xF0, hrCnt, 0xB7]
    |>.jrZ "fe_sq_diag"
    |>.lbl "fe_sq_inner"
    -- hrSq += feOpA[hrI] * feOpA[hrJ]
    |>.emit [0xF0, hrI, 0x6F, 0x26, 0xC6, 0x46] -- B = OpA[i]
    |>.emit [0xF0, hrJ, 0x6F, 0x4E]             -- C = OpA[j] (H is still 0xC6!)
    |>.emit [0x78, 0x81, 0x6F, 0x26, 0x3A]
    |>.jrNC "fe_si_slo"
    |>.emit [0x26, 0x3C]
    |>.lbl "fe_si_slo"
    |>.emit [0x5E, 0x24, 0x56]
    |>.emit [0x78, 0x91]
    |>.jrNC "fe_si_dpos"
    |>.emit [0x2F, 0x3C]
    |>.lbl "fe_si_dpos"
    |>.emit [0x6F, 0x26, 0x3A]
    |>.emit [0x7B, 0x96, 0x5F]
    |>.emit [0x24, 0x7A, 0x9E, 0x57]
    |>.emit [0xF0, hrSq0, 0x83, 0xE0, hrSq0]
    |>.emit [0xF0, hrSq1, 0x8A, 0xE0, hrSq1]
    |>.jrNC "fe_si_nc2"
    |>.emit [0xF0, hrSq2, 0x3C, 0xE0, hrSq2]
    |>.lbl "fe_si_nc2"
    |>.emit [0xF0, hrI, 0x3C, 0xE0, hrI]
    |>.emit [0xF0, hrJ, 0x3D, 0xE0, hrJ]
    |>.emit [0xF0, hrCnt, 0x3D, 0xE0, hrCnt]
    |>.jrNZ "fe_sq_inner"
    -- Double hrSq0:hrSq1:hrSq2 (<<= 1)
    |>.emit [0xF0, hrSq0, 0x87, 0xE0, hrSq0]
    |>.emit [0xF0, hrSq1, 0x17, 0xE0, hrSq1]
    |>.emit [0xF0, hrSq2, 0x17, 0xE0, hrSq2]
    -- Diagonal term if k is even: OpA[k/2]^2 = sq[2 * OpA[k/2]]
    |>.lbl "fe_sq_diag"
    |>.emit [0xF0, hrCol, 0xCB, 0x47]          -- BIT 0, A
    |>.jrNZ "fe_sq_merge"
    |>.emit [0xCB, 0x3F, 0x6F, 0x26, 0xC6, 0x7E] -- A = OpA[k/2]
    |>.emit [0x87, 0x6F, 0x26, 0x3A]           -- L = (2*a)&0xFF, Carry = (a >= 128)
    |>.jrNC "fe_sd_lo"
    |>.emit [0x26, 0x3C]
    |>.lbl "fe_sd_lo"
    |>.emit [0x5E, 0x24, 0x56]                 -- D:E = a^2
    |>.emit [0xF0, hrSq0, 0x83, 0xE0, hrSq0]
    |>.emit [0xF0, hrSq1, 0x8A, 0xE0, hrSq1]
    |>.jrNC "fe_sq_merge"
    |>.emit [0xF0, hrSq2, 0x3C, 0xE0, hrSq2]
    -- Merge hrSq into hrAcc0:hrAcc1:hrAcc2
    |>.lbl "fe_sq_merge"
    |>.emit [0xF0, hrSq0, 0x4F, 0xF0, hrAcc0, 0x81, 0xE0, hrAcc0]
    |>.emit [0xF0, hrSq1, 0x4F, 0xF0, hrAcc1, 0x89, 0xE0, hrAcc1]
    |>.emit [0xF0, hrSq2, 0x4F, 0xF0, hrAcc2, 0x89, 0xE0, hrAcc2]
    -- Store hrAcc0 -> feProd[k], shift hrAcc
    |>.emit [0xF0, hrCol, 0x6F, 0x26, 0xC8]
    |>.emit [0xF0, hrAcc0, 0x77]
    |>.emit [0xF0, hrAcc1, 0xE0, hrAcc0]
    |>.emit [0xF0, hrAcc2, 0xE0, hrAcc1]
    |>.emit [0xAF, 0xE0, hrAcc2]
    |>.emit [0xF0, hrCol, 0x3C, 0xE0, hrCol, 0xFE, 63]
    |>.jpNZ "fe_sq_col"
    |>.emit [0xF0, hrAcc0] |>.emit (0xEA :: u16le (wramFeProd + 63))
    |>.callLbl "fe_reduce_prod"
    |>.jp "fe_store_prod"

    -- =========================================================================
    -- fe_reduce_prod: fold 64 B wramFeProd (0xC800..0xC83F) -> 32 B mod (2^255-19)
    -- =========================================================================
    |>.lbl "fe_reduce_prod"
    |>.emit [0xAF, 0xE0, hrCyLo, 0xE0, hrCyHi, 0xE0, hrCol]
    |>.lbl "fe_red_lp"
    -- B = feProd[32 + i], compute D:E = B * 38 via quarter-square table
    |>.emit [0xF0, hrCol, 0xC6, 32, 0x6F, 0x26, 0xC8, 0x46] -- B = upper[i]
    |>.emit [0x0E, 38]                         -- C = 38
    |>.callLbl "fe_mul8_bc_de"                 -- D:E = B * 38
    -- Add lower[i] + hrCyLo + E -> store lower[i]; carry -> hrCyLo (fits in 8 bits <= 38!)
    |>.emit [0xF0, hrCol, 0x6F, 0x26, 0xC8]    -- HL = &feProd[i]
    |>.emit [0x7E, 0x83]                       -- A = lower[i] + E
    |>.emit [0x4F, 0x3E, 0x00, 0x8A, 0x47]     -- C = sum_lo, B = D + cy1
    |>.emit [0xF0, hrCyLo, 0x81, 0x77]         -- feProd[i] = sum_lo + hrCyLo
    |>.emit [0x78, 0xCE, 0x00, 0xE0, hrCyLo]   -- hrCyLo = B + cy2 (<= 38)
    |>.emit [0xF0, hrCol, 0x3C, 0xE0, hrCol, 0xFE, 32]
    |>.jrNZ "fe_red_lp"
    -- Fold final carry hrCyLo * 38 (<= 1444) into feProd[0..31]
    |>.emit [0xF0, hrCyLo, 0x47, 0x0E, 38]
    |>.callLbl "fe_mul8_bc_de"                 -- D:E = hrCyLo * 38
    |>.emit (0x21 :: u16le wramFeProd)
    |>.emit [0x7E, 0x83, 0x22]                 -- feProd[0] += E
    |>.emit [0x7E, 0x8A, 0x22]                 -- feProd[1] += D + cy
    |>.emit [0x06, 30]
    |>.lbl "fe_red_c2"
    |>.emit [0x7E, 0xCE, 0x00, 0x22, 0x05]
    |>.jrNZ "fe_red_c2"
    |>.emit [0xD0]                             -- RET NC
    |>.jp "fe_fold38_add"

    -- fe_mul8_bc_de: D:E = B * C using quarter-square table (clobbers A, HL)
    |>.lbl "fe_mul8_bc_de"
    |>.emit [0x78, 0x81, 0x6F, 0x26, 0x3A]
    |>.jrNC "fe_m8_lo"
    |>.emit [0x26, 0x3C]
    |>.lbl "fe_m8_lo"
    |>.emit [0x5E, 0x24, 0x56]
    |>.emit [0x78, 0x91]
    |>.jrNC "fe_m8_pos"
    |>.emit [0x2F, 0x3C]
    |>.lbl "fe_m8_pos"
    |>.emit [0x6F, 0x26, 0x3A]
    |>.emit [0x7B, 0x96, 0x5F]
    |>.emit [0x24, 0x7A, 0x9E, 0x57, 0xC9]

    -- =========================================================================
    -- fe_sq_n: (DE) = (HL)^(2^A) mod p (A >= 1)
    -- =========================================================================
    |>.lbl "fe_sq_n"
    |>.emit [0xE0, hrSqCnt]
    |>.emit [0xD5]                             -- save DE (dst)
    |>.callLbl "fe_sq"                         -- 1st squaring: (HL) -> (DE)
    |>.emit [0xD1]                             -- restore DE (dst)
    |>.emit [0xF0, hrSqCnt, 0x3D, 0xE0, hrSqCnt]
    |>.emit [0xC8]                             -- RET Z
    |>.lbl "fe_sqn_lp"
    |>.emit [0xD5, 0x62, 0x6B]                 -- HL = DE
    |>.callLbl "fe_sq"                         -- (DE) = (DE)^2 in-place
    |>.emit [0xD1]
    |>.emit [0xF0, hrSqCnt, 0x3D, 0xE0, hrSqCnt]
    |>.jrNZ "fe_sqn_lp"
    |>.emit [0xC9]

    -- =========================================================================
    -- fe_inv: (DE) = (HL)^(p-2) mod p (Bernstein 11-mul + 254-sq chain)
    -- =========================================================================
    |>.lbl "fe_inv"
    |>.emit [0x7D] |>.emit (0xEA :: u16le wramFeInvIn)
    |>.emit [0x7C] |>.emit (0xEA :: u16le (wramFeInvIn + 1))
    |>.emit [0x7B] |>.emit (0xEA :: u16le wramFeInvOut)
    |>.emit [0x7A] |>.emit (0xEA :: u16le (wramFeInvOut + 1))
    -- 1. tmp0 = z^2
    |>.emit (0x11 :: u16le wramFeTmp0)
    |>.callLbl "fe_sq"
    -- 2. tmp4 = (z^2)^4 = z^8
    |> (emitCallFeSqN · wramFeTmp0 wramFeTmp4 2)
    -- 3. tmp1 = z^8 * z = z^9
    |>.emit (0x21 :: u16le wramFeTmp4)
    |>.emit (0xFA :: u16le wramFeInvIn) |>.emit [0x5F]
    |>.emit (0xFA :: u16le (wramFeInvIn + 1)) |>.emit [0x57]
    |>.emit (0x01 :: u16le wramFeTmp1)
    |>.callLbl "fe_mul"
    -- 4. tmp2 = z^9 * z^2 = z^11 (kept until final step)
    |> (emitCallFeMul · wramFeTmp1 wramFeTmp0 wramFeTmp2)
    -- 5. tmp0 = (z^11)^2 = z^22
    |> (emitCallFeSq · wramFeTmp2 wramFeTmp0)
    -- 6. tmp0 = z^22 * z^9 = z^(2^5 - 1)
    |> (emitCallFeMul · wramFeTmp0 wramFeTmp1 wramFeTmp0)
    -- 7. tmp1 = z^(2^10 - 1)
    |> (emitCallFeSqN · wramFeTmp0 wramFeTmp4 5)
    |> (emitCallFeMul · wramFeTmp4 wramFeTmp0 wramFeTmp1)
    -- 8. tmp0 = z^(2^20 - 1)
    |> (emitCallFeSqN · wramFeTmp1 wramFeTmp0 10)
    |> (emitCallFeMul · wramFeTmp0 wramFeTmp1 wramFeTmp0)
    -- 9. tmp4 = z^(2^40 - 1)
    |> (emitCallFeSqN · wramFeTmp0 wramFeTmp4 20)
    |> (emitCallFeMul · wramFeTmp4 wramFeTmp0 wramFeTmp4)
    -- 10. tmp3 = z^(2^50 - 1) (kept until step 13)
    |> (emitCallFeSqN · wramFeTmp4 wramFeTmp3 10)
    |> (emitCallFeMul · wramFeTmp3 wramFeTmp1 wramFeTmp3)
    -- 11. tmp4 = z^(2^100 - 1)
    |> (emitCallFeSqN · wramFeTmp3 wramFeTmp4 50)
    |> (emitCallFeMul · wramFeTmp4 wramFeTmp3 wramFeTmp4)
    -- 12. tmp0 = z^(2^200 - 1)
    |> (emitCallFeSqN · wramFeTmp4 wramFeTmp0 100)
    |> (emitCallFeMul · wramFeTmp0 wramFeTmp4 wramFeTmp0)
    -- 13. tmp0 = z^(2^250 - 1)
    |> (emitCallFeSqN · wramFeTmp0 wramFeTmp0 50)
    |> (emitCallFeMul · wramFeTmp0 wramFeTmp3 wramFeTmp0)
    -- 14. out = (z^(2^250 - 1))^32 * z^11 = z^(2^255 - 21) = z^(p - 2)
    |> (emitCallFeSqN · wramFeTmp0 wramFeTmp0 5)
    |>.emit (0x21 :: u16le wramFeTmp0)
    |>.emit (0x11 :: u16le wramFeTmp2)
    |>.emit (0xFA :: u16le wramFeInvOut) |>.emit [0x4F]
    |>.emit (0xFA :: u16le (wramFeInvOut + 1)) |>.emit [0x47]
    |>.jp "fe_mul"

    -- =========================================================================
    -- fe_canon: reduce 32 B at (HL) in-place strictly into [0, 2^255 - 20] (CT)
    -- =========================================================================
    |>.lbl "fe_canon"
    |>.emit [0xE5]                             -- save HL
    |>.callLbl "fe_canon_fold255"
    |>.emit [0xE1, 0xE5]                       -- restore & re-save HL
    |>.callLbl "fe_canon_fold255"
    -- Now val < 2^255. Compute t = val + 19 into wramFeTmp0.
    |>.emit [0xE1, 0xE5]                       -- HL = val
    |>.emit (0x11 :: u16le wramFeTmp0)
    |>.emit [0x2A, 0xC6, 19, 0x12, 0x13]       -- byte 0: +19
    |>.emit [0x06, 31]
    |>.lbl "fe_can_p19"
    |>.emit [0x2A, 0xCE, 0x00, 0x12, 0x13, 0x05]
    |>.jrNZ "fe_can_p19"
    -- Check bit 7 of wramFeTmp0[31]: 1 iff val >= 2^255 - 19!
    |>.emit (0xFA :: u16le (wramFeTmp0 + 31))
    |>.emit [0x47]                             -- B = old t[31]
    |>.emit [0xE6, 0x7F]                       -- clear bit 7 (subtracts 2^255)
    |>.emit (0xEA :: u16le (wramFeTmp0 + 31))
    |>.emit [0x78, 0xE6, 0x80]                 -- A = 0x80 if val >= p else 0x00
    |>.emit [0xD1]                             -- DE = original HL (dst)
    |>.emit (0x21 :: u16le wramFeTmp0)         -- HL = t (src)
    |>.jp "fe_cmov"

    -- fe_canon_fold255: fold bit 255 of (HL) into +19 (constant-time, no branch!)
    |>.lbl "fe_canon_fold255"
    |>.emit [0xE5]                             -- save HL
    |>.emit [0x11, 31, 0, 0x19]                -- HL += 31
    |>.emit [0x7E, 0x47]                       -- B = byte[31]
    |>.emit [0xE6, 0x7F, 0x77]                 -- clear bit 7
    -- Compute addend = (B & 0x80) ? 19 : 0 in constant time:
    -- B >> 7 -> A in {0, 1}; 0 - A -> mask in {0x00, 0xFF}; mask & 19 -> {0, 19}
    |>.emit [0x78, 0x07, 0xE6, 0x01]           -- A = bit 7 (0 or 1)
    |>.emit [0x47, 0xAF, 0x90, 0xE6, 19]       -- A = (0 - bit7) & 19
    |>.emit [0xE1]                             -- restore HL
    |>.emit [0x86, 0x22, 0x06, 31]             -- byte[0] += {0, 19}
    |>.lbl "fe_cf255_lp"
    |>.emit [0x7E, 0xCE, 0x00, 0x22, 0x05]
    |>.jrNZ "fe_cf255_lp"
    |>.emit [0xC9]

    -- =========================================================================
    -- fe_cmov: CONSTANT-TIME conditional copy (HL) -> (DE) if A != 0 (32 B)
    -- =========================================================================
    |>.lbl "fe_cmov"
    -- Mask: A == 0 -> 0x00, A != 0 -> 0xFF (zero branches!)
    |>.emit [0xFE, 0x01, 0x9F, 0x2F, 0x4F]     -- C = mask
    |>.emit [0x3E, 32, 0xE0, hrCnt]
    |>.lbl "fe_cmov_lp"
    |>.emit [0x1A, 0x47, 0xAE, 0xA1, 0xA8, 0x12, 0x23, 0x13]
    |>.emit [0xF0, hrCnt, 0x3D, 0xE0, hrCnt]
    |>.jrNZ "fe_cmov_lp"
    |>.emit [0xC9]

    -- =========================================================================
    -- fe_cswap: CONSTANT-TIME conditional swap (HL) <-> (DE) if A != 0 (32 B)
    -- =========================================================================
    |>.lbl "fe_cswap"
    |>.emit [0xFE, 0x01, 0x9F, 0x2F, 0x4F]     -- C = mask
    |>.emit [0x3E, 32, 0xE0, hrCnt]
    |>.lbl "fe_cswap_lp"
    |>.emit [0x1A, 0x47, 0xAE, 0xA1, 0xE0, hrMask]
    |>.emit [0xA8, 0x12]                       -- (DE) = y ^ diff
    |>.emit [0xF0, hrMask, 0xAE, 0x22, 0x13]   -- (HL+) = x ^ diff; INC DE
    |>.emit [0xF0, hrCnt, 0x3D, 0xE0, hrCnt]
    |>.jrNZ "fe_cswap_lp"
    |>.emit [0xC9]

end LeanGB.Field25519Rom
