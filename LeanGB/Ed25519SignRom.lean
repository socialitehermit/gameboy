import LeanGB.Lr35902
import LeanGB.Sha512Rom
import LeanGB.Field25519Rom
import LeanGB.ScrubRom

namespace LeanGB.Ed25519SignRom

open LeanGB.Lr35902
open LeanGB.Sha512Rom
open LeanGB.Field25519Rom
open LeanGB.ScrubRom

/-!
## Clean-Room 8-Bit Sharp LR35902 RFC 8032 Ed25519 Signer

Uses:
- `LeanGB/Sha512Rom.lean` (`sha512_init`, `sha512_update`, `sha512_final`)
- `LeanGB/Field25519Rom.lean` (`fe_copy`, `fe_add`, `fe_sub`, `fe_neg`, `fe_mul`, `fe_sq`,
  `fe_inv`, `fe_canon`, `fe_cmov`, `fe_cswap`, `fe_mul8_bc_de`)
- 12,288-byte 16-table radix-16 precomputed basepoint comb at `0x5000..0x7FFF`
  (`LeanGB.Ed25519Tables.ed25519CombTable`)

WRAM workspace: `0xCB00..0xCE1F` (zero overlap with parser `0xC000..0xC53F`,
Field25519 `0xC600..0xC8FF`, SHA-512 `0xC900..0xCAFF`, or stack `0xDF80..0xDFFF`).
Signature output: `0xC100..0xC13F` (`R || S`, 64 bytes).
-/

def addrWalletSeed : Nat := 0x3FBC  -- 32 B Ed25519 seed
def addrWalletPub  : Nat := 0x3FDC  -- 32 B Ed25519 pubkey A
def addrCombTable  : Nat := 0x5000  -- 12,288 B (16 x 8 x 96 B)
def wramSigOut     : Nat := 0xC100  -- 64 B output signature (R || S)
def edEphemeralSeed : Nat := 0xCE20  -- 32 B ephemeral seed (inside scrubbed 0xC600..0xCEFF)

-- Extended point P = (X, Y, Z, T)
def edPX      : Nat := 0xCB00
def edPY      : Nat := 0xCB20
def edPZ      : Nat := 0xCB40
def edPT      : Nat := 0xCB60
-- Selected precomputed affine point Q = (y+x, y-x, 2dxy)
def edQYpX    : Nat := 0xCB80
def edQYmX    : Nat := 0xCBA0
def edQT2d    : Nat := 0xCBC0
-- Point arithmetic temps A..F
def edA       : Nat := 0xCBE0
def edB       : Nat := 0xCC00
def edC       : Nat := 0xCC20
def edD       : Nat := 0xCC40
def edE       : Nat := 0xCC60
def edF       : Nat := 0xCC80
-- Signing scalar/hash buffers
def edClampedA: Nat := 0xCCA0  -- 32 B
def edPrefix  : Nat := 0xCCC0  -- 32 B
def edHashBuf : Nat := 0xCCE0  -- 64 B
def edR       : Nat := 0xCD20  -- 32 B
def edK       : Nat := 0xCD40  -- 32 B
def edWide    : Nat := 0xCD60  -- 64 B
def edDigits  : Nat := 0xCDA0  -- 64 B (signed radix-16 digits)
def edModRem  : Nat := 0xCDE0  -- 32 B
def edModTop  : Nat := 0xCE00  -- 1 B
def edPassG   : Nat := 0xCE01  -- 1 B (3..0)
def edTblT    : Nat := 0xCE02  -- 1 B (0..15)
def edDigAbs  : Nat := 0xCE03  -- 1 B (0..8)
def edDigSign : Nat := 0xCE04  -- 1 B (0 or 1)
def edSelM    : Nat := 0xCE05  -- 1 B (1..8)
def edMsgPtr  : Nat := 0xCE06  -- 2 B u16 LE
def edMsgLen  : Nat := 0xCE08  -- 2 B u16 LE
def edModByte : Nat := 0xCE0A  -- 1 B (63..0)
def edModBit  : Nat := 0xCE0B  -- 1 B (8..1)
def edMulI    : Nat := 0xCE0C  -- 1 B (0..31)
def edMulJ    : Nat := 0xCE0D  -- 1 B (0..31)
def edCombPtr : Nat := 0xCE0E  -- 2 B u16 LE

-- Low 16 bytes of group order L = 2^252 + 27742317777372353535851937790883648493 (bytes 16..30 are 0x00, byte 31 is 0x10)
private def orderLLow16 : List UInt8 := [
  0xED, 0xD3, 0xF5, 0x5C, 0x1A, 0x63, 0x12, 0x58,
  0xD6, 0x9C, 0xF7, 0xA2, 0xDE, 0xF9, 0xDE, 0x14
]

private def emitRep (n : Nat) (step : Builder → Builder) (b : Builder) : Builder :=
  (List.range n).foldl (fun acc _ => step acc) b

private def callFeAdd (b : Builder) (x y dst : Nat) : Builder :=
  b |>.emit (0x21 :: u16le x) |>.emit (0x11 :: u16le y) |>.emit (0x01 :: u16le dst) |>.callLbl "fe_add"

private def callFeSub (b : Builder) (x y dst : Nat) : Builder :=
  b |>.emit (0x21 :: u16le x) |>.emit (0x11 :: u16le y) |>.emit (0x01 :: u16le dst) |>.callLbl "fe_sub"

private def callFeMul (b : Builder) (x y dst : Nat) : Builder :=
  b |>.emit (0x21 :: u16le x) |>.emit (0x11 :: u16le y) |>.emit (0x01 :: u16le dst) |>.callLbl "fe_mul"

private def callFeSq (b : Builder) (x dst : Nat) : Builder :=
  b |>.emit (0x21 :: u16le x) |>.emit (0x11 :: u16le dst) |>.callLbl "fe_sq"

private def callFeNeg (b : Builder) (x dst : Nat) : Builder :=
  b |>.emit (0x21 :: u16le x) |>.emit (0x11 :: u16le dst) |>.callLbl "fe_neg"

private def callShaUpdFixed (b : Builder) (src len : Nat) : Builder :=
  b |>.emit (0x21 :: u16le src) |>.emit (0x01 :: u16le len) |>.callLbl "sha512_update"

private def callShaUpdMsg (b : Builder) : Builder :=
  b |>.emit (0xFA :: u16le edMsgPtr) |>.emit [0x6F]
    |>.emit (0xFA :: u16le (edMsgPtr + 1)) |>.emit [0x67]
    |>.emit (0xFA :: u16le edMsgLen) |>.emit [0x4F]
    |>.emit (0xFA :: u16le (edMsgLen + 1)) |>.emit [0x47]
    |>.callLbl "sha512_update"

/-- Emit all Ed25519 signing routines (requires `emitSha512` and `emitField25519`
in the same `Builder`). Defines top-level label `"ed25519_sign"`. -/
def emitEd25519Sign (b0 : Builder) : Builder :=
  b0
    -- =========================================================================
    -- ed25519_sign: HL = message ptr, BC = message len
    -- Reads seed at 0x3FBC, pubkey A at 0x3FDC, writes 64 B (R||S) to 0xC100.
    -- =========================================================================
    |>.lbl "ed25519_sign"
    |>.emit [0x7D] |>.emit (0xEA :: u16le edMsgPtr)
    |>.emit [0x7C] |>.emit (0xEA :: u16le (edMsgPtr + 1))
    |>.emit [0x79] |>.emit (0xEA :: u16le edMsgLen)
    |>.emit [0x78] |>.emit (0xEA :: u16le (edMsgLen + 1))

    -- 1. h = SHA-512(seed[0..31]) -> edHashBuf
    -- Stateless keyless mode (wramKeyMode == 1) hashes the 32-byte ephemeral
    -- seed derived on-device from the 4-button passphrase; otherwise the ROM seed.
    |>.callLbl "sha512_init"
    |>.emit (0xFA :: u16le wramKeyMode)
    |>.emit [0xFE, 0x01]
    |>.jrNZ "ed_seed_rom"
    |>.emit (0x21 :: u16le edEphemeralSeed)
    |>.jr "ed_seed_upd"
    |>.lbl "ed_seed_rom"
    |>.emit (0x21 :: u16le addrWalletSeed)
    |>.lbl "ed_seed_upd"
    |>.emit (0x01 :: u16le 32)
    |>.callLbl "sha512_update"
    |>.emit (0x11 :: u16le edHashBuf)
    |>.callLbl "sha512_final"

    -- 2. Clamp h[0..31] -> edClampedA; copy h[32..63] -> edPrefix
    |>.emit (0x21 :: u16le edHashBuf)
    |>.emit (0x11 :: u16le edClampedA)
    |>.callLbl "fe_copy"
    |>.emit (0xFA :: u16le edClampedA)
    |>.emit [0xE6, 0xF8]
    |>.emit (0xEA :: u16le edClampedA)
    |>.emit (0xFA :: u16le (edClampedA + 31))
    |>.emit [0xE6, 0x7F, 0xF6, 0x40]
    |>.emit (0xEA :: u16le (edClampedA + 31))
    |>.emit (0x21 :: u16le (edHashBuf + 32))
    |>.emit (0x11 :: u16le edPrefix)
    |>.callLbl "fe_copy"

    -- 3. rHash = SHA-512(prefix || M) -> edWide; edR = rHash mod L
    |>.callLbl "sha512_init"
    |> (callShaUpdFixed · edPrefix 32)
    |> callShaUpdMsg
    |>.emit (0x11 :: u16le edWide)
    |>.callLbl "sha512_final"
    |>.emit (0x11 :: u16le edR)
    |>.callLbl "ed_mod_l"

    -- 4. R = encode([edR]B) -> wramSigOut (0xC100..0xC11F)
    |>.callLbl "ed_scalarmul_base"
    |>.emit (0x11 :: u16le wramSigOut)
    |>.callLbl "ed_encode_p"

    -- 5. kHash = SHA-512(R || A || M) -> edWide; edK = kHash mod L
    |>.callLbl "sha512_init"
    |> (callShaUpdFixed · wramSigOut 32)
    |> (callShaUpdFixed · addrWalletPub 32)
    |> callShaUpdMsg
    |>.emit (0x11 :: u16le edWide)
    |>.callLbl "sha512_final"
    |>.emit (0x11 :: u16le edK)
    |>.callLbl "ed_mod_l"

    -- 6. edWide = edR + edK * edClampedA; S = edWide mod L -> wramSigOut + 32
    |>.callLbl "ed_muladd_r_ka"
    |>.emit (0x11 :: u16le (wramSigOut + 32))
    |>.callLbl "ed_mod_l"
    |>.emit (0xC3 :: u16le addrScrubRam)       -- tail-call verified 8-round entropy scrub + zero pass!

    -- =========================================================================
    -- ed_double_not & ed_double: P = 2 * P in extended coordinates (a = -1)
    -- =========================================================================
    |>.lbl "ed_double_not"
    |> (callFeSq  · edPX edA)                  -- A = X^2
    |> (callFeSq  · edPY edB)                  -- B = Y^2
    |> (callFeSq  · edPZ edC)                  -- Z^2
    |> (callFeAdd · edC edC edC)               -- C = 2*Z^2
    |> (callFeNeg · edA edD)                   -- D = -A
    |> (callFeAdd · edD edB edF)               -- G = D + B (in edF)
    |> (callFeSub · edF edC edA)               -- F = G - C (in edA)
    |> (callFeSub · edD edB edB)               -- H = D - B = -A - B (in edB)
    |> (callFeAdd · edPX edPY edE)             -- X + Y
    |> (callFeSq  · edE edE)                   -- (X + Y)^2
    |> (callFeAdd · edE edB edE)               -- E = (X+Y)^2 + H = (X+Y)^2 - A - B
    |> (callFeMul · edE edA edPX)              -- X' = E * F
    |> (callFeMul · edF edB edPY)              -- Y' = G * H
    |> (callFeMul · edA edF edPZ)              -- Z' = F * G
    |>.emit [0xC9]

    |>.lbl "ed_double"
    |>.callLbl "ed_double_not"
    |> (callFeMul · edE edB edPT)              -- T' = E * H
    |>.emit [0xC9]

    -- =========================================================================
    -- ed_add_mixed_not & ed_add_mixed: P = P + Q where Q = (edQYpX, edQYmX, edQT2d)
    -- =========================================================================
    |>.lbl "ed_add_mixed_not"
    |> (callFeSub · edPY edPX edA)             -- Y - X
    |> (callFeMul · edA edQYmX edA)            -- A = (Y - X) * (y2 - x2)
    |> (callFeAdd · edPY edPX edB)             -- Y + X
    |> (callFeMul · edB edQYpX edB)            -- B = (Y + X) * (y2 + x2)
    |> (callFeMul · edPT edQT2d edC)           -- C = T * (2*d*x2*y2)
    |> (callFeAdd · edPZ edPZ edD)             -- D = 2 * Z
    |> (callFeSub · edB edA edE)               -- E = B - A
    |> (callFeSub · edD edC edF)               -- F = D - C
    |> (callFeAdd · edD edC edC)               -- G = D + C (in edC)
    |> (callFeAdd · edB edA edA)               -- H = B + A (in edA)
    |> (callFeMul · edE edF edPX)              -- X' = E * F
    |> (callFeMul · edC edA edPY)              -- Y' = G * H
    |> (callFeMul · edF edC edPZ)              -- Z' = F * G
    |>.emit [0xC9]

    |>.lbl "ed_add_mixed"
    |>.callLbl "ed_add_mixed_not"
    |> (callFeMul · edE edA edPT)              -- T' = E * H
    |>.emit [0xC9]

    -- =========================================================================
    -- ed_scalarmul_base: P = [edR] * B using 16-table radix-16 comb at 0x5000
    -- Constant-time: 64 mixed adds + 12 doublings, zero secret-dependent branches!
    -- =========================================================================
    |>.lbl "ed_scalarmul_base"
    -- 1) Extract 64 nibbles from edR[0..31] -> edDigits[0..63]
    |>.emit (0x21 :: u16le edR)
    |>.emit (0x11 :: u16le edDigits)
    |>.emit [0x06, 32]
    |>.lbl "ed_nib_lp"
    |>.emit [0x2A, 0x4F]                       -- A = byte, C = byte
    |>.emit [0xE6, 0x0F, 0x12, 0x13]           -- low nibble
    |>.emit [0x79, 0xCB, 0x37, 0xE6, 0x0F, 0x12, 0x13] -- SWAP A; high nibble
    |>.emit [0x05]
    |>.jrNZ "ed_nib_lp"
    -- 2) Signed radix-16 recoding in-place over edDigits[0..63] (carry in C)
    |>.emit (0x21 :: u16le edDigits)
    |>.emit [0x0E, 0x00, 0x06, 64]             -- C = carry (0), B = 64
    |>.lbl "ed_rec_lp"
    |>.emit [0x7E, 0x81]                       -- A = dig + carry (0..16)
    |>.emit [0x57]                             -- D = val
    |>.emit [0xC6, 8, 0xCB, 0x37, 0xE6, 0x0F]  -- carry_next = (val + 8) >> 4 (0 or 1)
    |>.emit [0x4F]                             -- C = carry_next
    |>.emit [0xCB, 0x37]                       -- A = carry_next << 4 (0 or 16)
    |>.emit [0x5F, 0x7A, 0x93, 0x22]           -- (HL+) = val - (carry_next << 4)
    |>.emit [0x05]
    |>.jrNZ "ed_rec_lp"

    -- 3) Initialize P = identity (X=0, Y=1, Z=1, T=0)
    |>.emit (0x21 :: u16le edPX)
    |>.emit [0xAF, 0x06, 128]
    |>.lbl "ed_id_z"
    |>.emit [0x22, 0x05]
    |>.jrNZ "ed_id_z"
    |>.emit [0x3E, 1]
    |>.emit (0xEA :: u16le edPY)
    |>.emit (0xEA :: u16le edPZ)

    -- 4) 4 passes: g = 3 down to 0
    |>.emit [0x3E, 3] |>.emit (0xEA :: u16le edPassG)
    |>.lbl "ed_pass_lp"
    |>.emit (0xFA :: u16le edPassG)
    |>.emit [0xFE, 3]
    |>.jrZ "ed_no_dbl4"
    -- 4 point doublings (first 3 skip T' = E * H since ed_double never reads edPT)
    |>.callLbl "ed_double_not"
    |>.callLbl "ed_double_not"
    |>.callLbl "ed_double_not"
    |>.callLbl "ed_double"
    |>.lbl "ed_no_dbl4"
    -- For t = 0..15
    |>.emit [0xAF] |>.emit (0xEA :: u16le edTblT)
    |>.lbl "ed_tbl_lp"
    -- Load signed digit = edDigits[4 * t + g]
    |>.emit (0xFA :: u16le edTblT)
    |>.emit [0x87, 0x87, 0x47]                 -- B = 4 * t
    |>.emit (0xFA :: u16le edPassG)
    |>.emit [0x80, 0x4F, 0x06, 0x00]           -- BC = 4 * t + g
    |>.emit (0x21 :: u16le edDigits)
    |>.emit [0x09, 0x7E]                       -- A = signed digit
    -- Branchless sign & abs:
    -- sign = (A >> 7) & 1; mask = 0 - sign (0x00 or 0xFF); abs = (A ^ mask) - mask
    |>.emit [0x47]                             -- B = digit
    |>.emit [0x07, 0xE6, 0x01]                 -- A = sign (0 or 1)
    |>.emit (0xEA :: u16le edDigSign)
    |>.emit [0x4F, 0xAF, 0x91, 0x4F]           -- C = mask = 0 - sign (0x00 or 0xFF)
    |>.emit [0x78, 0xA9, 0x91]                 -- A = (digit ^ mask) - mask = |digit|
    |>.emit (0xEA :: u16le edDigAbs)

    -- Set Q = affine identity (YpX = 1, YmX = 1, T2d = 0)
    |>.emit (0x21 :: u16le edQYpX)
    |>.emit [0xAF, 0x06, 96]
    |>.lbl "ed_qid_z"
    |>.emit [0x22, 0x05]
    |>.jrNZ "ed_qid_z"
    |>.emit [0x3E, 1]
    |>.emit (0xEA :: u16le edQYpX)
    |>.emit (0xEA :: u16le edQYmX)

    -- Constant-time 4x-unrolled 96-byte scan m = 1..8 over table t:
    -- HL = 0x5000 + t * 768 = ((0x50 + 3*t) << 8)
    |>.emit (0xFA :: u16le edTblT)
    |>.emit [0x47, 0x87, 0x80, 0xC6, 0x50, 0x67, 0x2E, 0x00]
    |>.emit [0x3E, 1] |>.emit (0xEA :: u16le edSelM)
    |>.lbl "ed_sel_lp"
    -- C = (edSelM == edDigAbs) ? 0xFF : 0x00 (branchless!)
    |>.emit (0xFA :: u16le edDigAbs) |>.emit [0x47]
    |>.emit (0xFA :: u16le edSelM) |>.emit [0xA8, 0xFE, 0x01, 0x9F, 0x4F]
    |>.emit (0x11 :: u16le edQYpX)             -- DE = 0xCB80..0xCBDF (96 B)
    |>.lbl "ed_cmov96_lp"
    |> emitRep 4 (fun b => b.emit [0x1A, 0x47, 0x2A, 0xA8, 0xA1, 0xA8, 0x12, 0x1C])
    |>.emit [0x7B, 0xFE, 0xE0]
    |>.jrNZ "ed_cmov96_lp"
    |>.emit (0xFA :: u16le edSelM) |>.emit [0x3C] |>.emit (0xEA :: u16le edSelM)
    |>.emit [0xFE, 9]
    |>.jrNZ "ed_sel_lp"

    -- Constant-time conditional negation of Q if edDigSign != 0:
    |>.emit (0x21 :: u16le edQYpX)
    |>.emit (0x11 :: u16le edQYmX)
    |>.emit (0xFA :: u16le edDigSign)
    |>.callLbl "fe_cswap"
    |> (callFeNeg · edQT2d edA)
    |>.emit (0x21 :: u16le edA)
    |>.emit (0x11 :: u16le edQT2d)
    |>.emit (0xFA :: u16le edDigSign)
    |>.callLbl "fe_cmov"

    -- P = P + Q (t == 15 is followed by ed_double_not or ed_encode_p, neither reading edPT)
    |>.emit (0xFA :: u16le edTblT)
    |>.emit [0xFE, 15]
    |>.jrZ "ed_am_last"
    |>.callLbl "ed_add_mixed"
    |>.jr "ed_am_done"
    |>.lbl "ed_am_last"
    |>.callLbl "ed_add_mixed_not"
    |>.lbl "ed_am_done"

    -- Next table t (0..15)
    |>.emit (0xFA :: u16le edTblT) |>.emit [0x3C] |>.emit (0xEA :: u16le edTblT)
    |>.emit [0xFE, 16]
    |>.jpNZ "ed_tbl_lp"

    -- Next pass g (3 -> 2 -> 1 -> 0)
    |>.emit (0xFA :: u16le edPassG)
    |>.emit [0xB7]
    |>.jrZ "ed_sm_done"
    |>.emit [0x3D] |>.emit (0xEA :: u16le edPassG)
    |>.jp "ed_pass_lp"
    |>.lbl "ed_sm_done"
    |>.emit [0xC9]

    -- =========================================================================
    -- ed_encode_p: encode extended point P -> 32 B RFC 8032 at (DE)
    -- =========================================================================
    |>.lbl "ed_encode_p"
    |>.emit [0xD5]                             -- save DE (dst)
    |>.emit (0x21 :: u16le edPZ)
    |>.emit (0x11 :: u16le edA)
    |>.callLbl "fe_inv"                        -- edA = Z^-1
    |> (callFeMul · edPX edA edB)              -- edB = x
    |>.emit (0x21 :: u16le edB) |>.callLbl "fe_canon"
    |> (callFeMul · edPY edA edC)              -- edC = y
    |>.emit (0x21 :: u16le edC) |>.callLbl "fe_canon"
    -- Set sign bit: edC[31] |= (edB[0] & 1) << 7
    |>.emit (0xFA :: u16le edB)
    |>.emit [0xE6, 0x01, 0x0F, 0x47]           -- B = (x & 1) << 7 (RRCA puts bit 0 into bit 7!)
    |>.emit (0xFA :: u16le (edC + 31))
    |>.emit [0xB0]
    |>.emit (0xEA :: u16le (edC + 31))
    |>.emit (0x21 :: u16le edC)
    |>.emit [0xD1]                             -- restore DE
    |>.jp "fe_copy"

    -- =========================================================================
    -- ed_mod_l: reduce 64 B LE at edWide modulo L -> 32 B LE at (DE) (constant-time)
    -- Preloads top 31 bytes (< 2^248 < L) directly, then runs 264 bit steps (bytes 32..0)
    -- =========================================================================
    |>.lbl "ed_mod_l"
    |>.emit [0xD5]                             -- save DE (dst)
    |>.emit (0x21 :: u16le (edWide + 33))
    |>.emit (0x11 :: u16le edModRem)
    |>.emit [0x06, 31]
    |>.lbl "ed_ml_init"
    |>.emit [0x2A, 0x12, 0x13, 0x05]
    |>.jrNZ "ed_ml_init"
    |>.emit [0xAF, 0x12]                       -- edModRem[31] = 0
    |>.emit (0xEA :: u16le edModTop)           -- edModTop = 0
    -- Outer loop: byte index 32 down to 0
    |>.emit [0x3E, 32] |>.emit (0xEA :: u16le edModByte)
    |>.lbl "ed_ml_byte"
    |>.emit (0xFA :: u16le edModByte)
    |>.emit [0x4F, 0x06, 0x00]
    |>.emit (0x21 :: u16le edWide)
    |>.emit [0x09, 0x4E]                       -- C = edWide[byteIdx]
    |>.emit [0x3E, 8] |>.emit (0xEA :: u16le edModBit)
    |>.lbl "ed_ml_bit"
    |>.emit [0xCB, 0x21, 0xC5]                 -- SLA C; PUSH BC
    |>.emit (0x21 :: u16le edModRem)
    |>.emit [0x06, 8]
    |>.lbl "ed_ml_shl"
    |>.emit [0xCB, 0x16, 0x23, 0xCB, 0x16, 0x23, 0xCB, 0x16, 0x23, 0xCB, 0x16, 0x23, 0x05]
    |>.jrNZ "ed_ml_shl"
    |>.emit [0xCB, 0x16]                       -- RL (edModTop)
    -- Constant-time trial subtract edA[0..31] = edModRem[0..31] - L[0..31]
    |>.emit (0x11 :: u16le edModRem)           -- DE = 0xCDE0
    |>.ldHL_lbl "ed_order_l"                   -- HL = L[0..15]
    |>.emit (0x01 :: u16le edA)                -- BC = 0xCBE0
    |>.emit [0xB7]                             -- clear Carry
    |>.lbl "ed_ml_sub_lo"
    |> emitRep 4 (fun b => b.emit [0x1A, 0x9E, 0x02, 0x1C, 0x23, 0x0C])
    |>.emit [0xCB, 0x63]                       -- BIT 4, E (Z=1 for 0xE0..0xEF, Z=0 at 0xF0)
    |>.jrZ "ed_ml_sub_lo"
    -- Bytes 16..30 (L == 0x00) & Byte 31 (L == 0x10)
    |>.emit [0x26, 15]
    |>.lbl "ed_ml_sub_mid"
    |>.emit [0x1A, 0xDE, 0x00, 0x02, 0x1C, 0x0C, 0x25]
    |>.jrNZ "ed_ml_sub_mid"
    |>.emit [0x1A, 0xDE, 0x10, 0x02]
    -- Check edModTop - borrow -> constant-time mask
    |>.emit (0xFA :: u16le edModTop)
    |>.emit [0xDE, 0x00, 0x9F, 0x2F, 0x47]     -- B = mask (0xFF if rem >= L else 0x00)
    |>.emit [0x2F, 0x4F]                       -- C = ~mask
    |>.emit (0xFA :: u16le edModTop) |>.emit [0xA1] |>.emit (0xEA :: u16le edModTop)
    |>.emit (0x21 :: u16le edA)
    |>.emit (0x11 :: u16le edModRem)
    |>.emit [0x78]
    |>.callLbl "fe_cmov"
    |>.emit [0xC1]
    |>.emit (0xFA :: u16le edModBit) |>.emit [0x3D] |>.emit (0xEA :: u16le edModBit)
    |>.jpNZ "ed_ml_bit"
    |>.emit (0xFA :: u16le edModByte)
    |>.emit [0xB7]
    |>.jrZ "ed_ml_done"
    |>.emit [0x3D] |>.emit (0xEA :: u16le edModByte)
    |>.jp "ed_ml_byte"
    |>.lbl "ed_ml_done"
    |>.emit (0x21 :: u16le edModRem)
    |>.emit [0xD1]
    |>.jp "fe_copy"

    -- =========================================================================
    -- ed_muladd_r_ka: edWide[0..63] = edR[0..31] + edK[0..31] * edClampedA[0..31]
    -- Uses 3-level Karatsuba fe_mul32_raw!
    -- =========================================================================
    |>.lbl "ed_muladd_r_ka"
    |>.emit (0x21 :: u16le edK)
    |>.emit (0x11 :: u16le edClampedA)
    |>.callLbl "fe_mul32_raw"
    |>.emit (0x11 :: u16le wramFeProd)
    |>.emit (0x21 :: u16le edR)
    |>.emit (0x01 :: u16le edWide)
    |>.emit [0x3E, 32, 0xE0, 0x9D, 0xB7]
    |>.lbl "ed_ma_lo"
    |>.emit [0x1A, 0x8E, 0x02, 0x13, 0x23, 0x03, 0xF0, 0x9D, 0x3D, 0xE0, 0x9D]
    |>.jrNZ "ed_ma_lo"
    |>.emit [0x26, 32]
    |>.lbl "ed_ma_hi"
    |>.emit [0x1A, 0xCE, 0x00, 0x02, 0x13, 0x03, 0x25]
    |>.jrNZ "ed_ma_hi"
    |>.emit [0xC9]

    -- Group order L low 16 bytes
    |>.lbl "ed_order_l"
    |>.emit orderLLow16

end LeanGB.Ed25519SignRom
