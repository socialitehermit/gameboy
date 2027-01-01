import LeanGB.Lr35902

namespace LeanGB.Sha512Rom

open LeanGB.Lr35902

/-!
## Clean-Room 8-Bit Sharp LR35902 Streaming SHA-512 (FIPS 180-4)

WRAM workspace: `0xC900..0xCAFF` (512 bytes, zero overlap with parser `0xC000..0xC53F`
or Field25519 `0xC600..0xC8FF`).
HRAM workspace: `0xFF80..0xFF9F` (assumes `SP` in WRAM, e.g. `0xDFFE`).

Internal 64-bit words are stored little-endian in WRAM so 64-bit addition is a single
8-byte `ADC` loop. Incoming message blocks are byte-swapped in-place at compression
start, and `sha512_final` writes the standard big-endian 64-byte digest to `(DE)`.
-/

def wramShaH        : Nat := 0xC900  -- 64 B: H0..H7 (8 x 8B LE)
def wramShaV        : Nat := 0xC940  -- 64 B: a..h (8 x 8B LE)
def wramShaW        : Nat := 0xC980  -- 128 B: 128-byte block buffer / W[0..15] ring (LE)
def wramShaT1       : Nat := 0xCA00  -- 8 B
def wramShaT2       : Nat := 0xCA08  -- 8 B
def wramShaT3       : Nat := 0xCA10  -- 8 B
def wramShaT4       : Nat := 0xCA18  -- 8 B
def wramShaFill     : Nat := 0xCA20  -- 1 B (0..127)
def wramShaTotalLen : Nat := 0xCA21  -- 4 B u32 LE total bytes hashed
def wramShaRound    : Nat := 0xCA25  -- 1 B (0..79)
def wramShaOutPtr   : Nat := 0xCA26  -- 2 B saved DE in sha512_final

-- Working variable addresses inside wramShaV
private def vA : Nat := wramShaV + 0
private def vB : Nat := wramShaV + 8
private def vC : Nat := wramShaV + 16
private def vD : Nat := wramShaV + 24
private def vE : Nat := wramShaV + 32
private def vF : Nat := wramShaV + 40
private def vG : Nat := wramShaV + 48
private def vH : Nat := wramShaV + 56

private def u64le (v : UInt64) : List UInt8 :=
  (List.range 8).map (fun i => ((v >>> (UInt64.ofNat (8 * i))) &&& 0xFF).toUInt8)

private def sha512IVBytes : List UInt8 :=
  ([
    (0x6a09e667f3bcc908 : UInt64), (0xbb67ae8584caa73b : UInt64),
    (0x3c6ef372fe94f82b : UInt64), (0xa54ff53a5f1d36f1 : UInt64),
    (0x510e527fade682d1 : UInt64), (0x9b05688c2b3e6c1f : UInt64),
    (0x1f83d9abfb41bd6b : UInt64), (0x5be0cd19137e2179 : UInt64)
  ].map u64le).flatten

private def sha512KBytes : List UInt8 :=
  ([
    (0x428a2f98d728ae22 : UInt64), (0x7137449123ef65cd : UInt64),
    (0xb5c0fbcfec4d3b2f : UInt64), (0xe9b5dba58189dbbc : UInt64),
    (0x3956c25bf348b538 : UInt64), (0x59f111f1b605d019 : UInt64),
    (0x923f82a4af194f9b : UInt64), (0xab1c5ed5da6d8118 : UInt64),
    (0xd807aa98a3030242 : UInt64), (0x12835b0145706fbe : UInt64),
    (0x243185be4ee4b28c : UInt64), (0x550c7dc3d5ffb4e2 : UInt64),
    (0x72be5d74f27b896f : UInt64), (0x80deb1fe3b1696b1 : UInt64),
    (0x9bdc06a725c71235 : UInt64), (0xc19bf174cf692694 : UInt64),
    (0xe49b69c19ef14ad2 : UInt64), (0xefbe4786384f25e3 : UInt64),
    (0x0fc19dc68b8cd5b5 : UInt64), (0x240ca1cc77ac9c65 : UInt64),
    (0x2de92c6f592b0275 : UInt64), (0x4a7484aa6ea6e483 : UInt64),
    (0x5cb0a9dcbd41fbd4 : UInt64), (0x76f988da831153b5 : UInt64),
    (0x983e5152ee66dfab : UInt64), (0xa831c66d2db43210 : UInt64),
    (0xb00327c898fb213f : UInt64), (0xbf597fc7beef0ee4 : UInt64),
    (0xc6e00bf33da88fc2 : UInt64), (0xd5a79147930aa725 : UInt64),
    (0x06ca6351e003826f : UInt64), (0x142929670a0e6e70 : UInt64),
    (0x27b70a8546d22ffc : UInt64), (0x2e1b21385c26c926 : UInt64),
    (0x4d2c6dfc5ac42aed : UInt64), (0x53380d139d95b3df : UInt64),
    (0x650a73548baf63de : UInt64), (0x766a0abb3c77b2a8 : UInt64),
    (0x81c2c92e47edaee6 : UInt64), (0x92722c851482353b : UInt64),
    (0xa2bfe8a14cf10364 : UInt64), (0xa81a664bbc423001 : UInt64),
    (0xc24b8b70d0f89791 : UInt64), (0xc76c51a30654be30 : UInt64),
    (0xd192e819d6ef5218 : UInt64), (0xd69906245565a910 : UInt64),
    (0xf40e35855771202a : UInt64), (0x106aa07032bbd1b8 : UInt64),
    (0x19a4c116b8d2d0c8 : UInt64), (0x1e376c085141ab53 : UInt64),
    (0x2748774cdf8eeb99 : UInt64), (0x34b0bcb5e19b48a8 : UInt64),
    (0x391c0cb3c5c95a63 : UInt64), (0x4ed8aa4ae3418acb : UInt64),
    (0x5b9cca4f7763e373 : UInt64), (0x682e6ff3d6b2b8a3 : UInt64),
    (0x748f82ee5defb2fc : UInt64), (0x78a5636f43172f60 : UInt64),
    (0x84c87814a1f0ab72 : UInt64), (0x8cc702081a6439ec : UInt64),
    (0x90befffa23631e28 : UInt64), (0xa4506cebde82bde9 : UInt64),
    (0xbef9a3f7b2c67915 : UInt64), (0xc67178f2e372532b : UInt64),
    (0xca273eceea26619c : UInt64), (0xd186b8c721c0c207 : UInt64),
    (0xeada7dd6cde0eb1e : UInt64), (0xf57d4f7fee6ed178 : UInt64),
    (0x06f067aa72176fba : UInt64), (0x0a637dc5a2c898a6 : UInt64),
    (0x113f9804bef90dae : UInt64), (0x1b710b35131c471b : UInt64),
    (0x28db77f523047d84 : UInt64), (0x32caab7b40c72493 : UInt64),
    (0x3c9ebe0a15c9bebc : UInt64), (0x431d67c49c100d4c : UInt64),
    (0x4cc5d4becb3e42b6 : UInt64), (0x597f299cfc657e2a : UInt64),
    (0x5fcb6fab3ad6faec : UInt64), (0x6c44198c4a475817 : UInt64)
  ].map u64le).flatten

/-! ### Lean Combinators for 64-bit Rotations & Arithmetic -/

/-- Emit `shaT3 = ROTR(src, bits)` where `HL` already points to an 8-byte-aligned
64-bit LE word in page `0xC9` (such as `shaV` or `shaW`). Preserves `HL`. -/
private def emitRotrToT3 (b : Builder) (bits : Nat) : Builder :=
  let rem := bits % 8
  let (byteShift, dir, bitSteps) :=
    if rem ≤ 4 then (bits / 8, 0, rem)       -- dir=0: right rotate
    else ((bits / 8 + 1) % 8, 1, 8 - rem)    -- dir=1: left rotate
  let b := b
    |>.emit [0xE5]                           -- PUSH HL (preserve src)
    |>.emit [0x3E, UInt8.ofNat byteShift]    -- LD A, byteShift
    |>.callLbl "sha_rotr_bytes_t3"           -- shaT3 = byte-rotated (HL)
  let b :=
    if bitSteps == 0 then b
    else if dir == 0 then
      b |>.emit [0x0E, UInt8.ofNat bitSteps] |>.callLbl "sha_rotr_n_t3"
    else
      b |>.emit [0x0E, UInt8.ofNat bitSteps] |>.callLbl "sha_rotl_n_t3"
  b |>.emit [0xE1]                           -- POP HL

/-- Emit `shaT3 = SHR(src, bits)` where `HL` points to an 8-byte word (fast single/two-pass for `bits = 7` or `6`). Preserves `HL`. -/
private def emitShrToT3 (b : Builder) (bits : Nat) : Builder :=
  if bits == 7 then
    b |>.emit [0xE5] |>.callLbl "sha_shr7_hl_t3" |>.emit [0xE1]
  else if bits == 6 then
    b |>.emit [0xE5] |>.callLbl "sha_shr6_hl_t3" |>.emit [0xE1]
  else
    b |>.emit [0xE5]
      |>.emit (0x11 :: u16le wramShaT3)
      |>.callLbl "sha_copy8"
      |>.emit [0x0E, UInt8.ofNat bits]
      |>.callLbl "sha_shr_n_t3"
      |>.emit [0xE1]

/-- Emit `shaT4 = ROTR(src, r1) ^ ROTR(src, r2) ^ ROTR(src, r3)` (or `SHR(src, r3)` if `isShr3`).
`HL` points to 8-byte-aligned LE word in page `0xC9`. Preserves `HL`. -/
private def emitSigma (b : Builder) (r1 r2 r3 : Nat) (isShr3 : Bool) : Builder :=
  let b := emitRotrToT3 b r1
  let b := b
    |>.emit [0xE5]
    |>.emit (0x21 :: u16le wramShaT3)
    |>.emit (0x11 :: u16le wramShaT4)
    |>.callLbl "sha_copy8"
    |>.emit [0xE1]
  let b := emitRotrToT3 b r2
  let b := b
    |>.emit [0xE5]
    |>.emit (0x21 :: u16le wramShaT3)
    |>.emit (0x11 :: u16le wramShaT4)
    |>.callLbl "sha_xor8"
    |>.emit [0xE1]
  let b := if isShr3 then emitShrToT3 b r3 else emitRotrToT3 b r3
  b |>.emit [0xE5]
    |>.emit (0x21 :: u16le wramShaT3)
    |>.emit (0x11 :: u16le wramShaT4)
    |>.callLbl "sha_xor8"
    |>.emit [0xE1]

/-- Emit all streaming SHA-512 LR35902 routines and constants into `Builder`.
Defines labels: `sha512_init`, `sha512_update`, `sha512_final`. -/
def emitSha512 (b0 : Builder) : Builder :=
  b0
    -- =========================================================================
    -- sha512_init: load IVs -> wramShaH, zero fill & totalLen
    -- =========================================================================
    |>.lbl "sha512_init"
    |>.ldHL_lbl "sha512_iv_tbl"
    |>.emit (0x11 :: u16le wramShaH)
    |>.emit [0x06, 64]
    |>.lbl "sha_init_lp"
    |>.emit [0x2A, 0x12, 0x13, 0x05]
    |>.jrNZ "sha_init_lp"
    |>.emit [0xAF]
    |>.emit (0xEA :: u16le wramShaFill)
    |>.emit (0xEA :: u16le wramShaTotalLen)
    |>.emit (0xEA :: u16le (wramShaTotalLen + 1))
    |>.emit (0xEA :: u16le (wramShaTotalLen + 2))
    |>.emit (0xEA :: u16le (wramShaTotalLen + 3))
    |>.emit [0xC9]

    -- =========================================================================
    -- sha512_update: HL = src ptr, BC = len (0..65535)
    -- =========================================================================
    |>.lbl "sha512_update"
    |>.emit [0x78, 0xB1, 0xC8]                 -- LD A, B; OR C; RET Z
    -- totalLen += BC (u32 LE)
    |>.emit [0xE5]                             -- PUSH HL (save src)
    |>.emit (0x21 :: u16le wramShaTotalLen)
    |>.emit [0x7E, 0x81, 0x22]                 -- byte0 += C
    |>.emit [0x7E, 0x88, 0x22]                 -- byte1 += B + cy
    |>.emit [0x7E, 0xCE, 0x00, 0x22]           -- byte2 += cy
    |>.emit [0x7E, 0xCE, 0x00, 0x77]           -- byte3 += cy
    |>.emit [0xE1]                             -- POP HL (restore src)
    |>.lbl "sha_upd_lp"
    |>.emit [0x2A]                             -- LD A, (HL+)
    |>.emit [0xE5, 0xC5]                       -- PUSH HL; PUSH BC
    |>.emit [0x47]                             -- B = byte
    |>.emit (0xFA :: u16le wramShaFill)        -- A = fill (0..127)
    |>.emit [0x5F]                             -- E = fill
    |>.emit [0xF6, 0x80, 0x6F, 0x26, 0xC9]     -- HL = 0xC980 + fill
    |>.emit [0x70]                             -- (HL) = B
    |>.emit [0x7B, 0x3C]                       -- A = fill + 1
    |>.emit (0xEA :: u16le wramShaFill)
    |>.emit [0xFE, 128]
    |>.jrNZ "sha_upd_nc"
    |>.callLbl "sha512_compress"
    |>.lbl "sha_upd_nc"
    |>.emit [0xC1, 0xE1]                       -- POP BC; POP HL
    |>.emit [0x0B, 0x78, 0xB1]                 -- DEC BC; LD A,B; OR C
    |>.jrNZ "sha_upd_lp"
    |>.emit [0xC9]

    -- =========================================================================
    -- sha512_final: DE = 64-byte big-endian digest destination
    -- =========================================================================
    |>.lbl "sha512_final"
    |>.emit [0x7B] |>.emit (0xEA :: u16le wramShaOutPtr)
    |>.emit [0x7A] |>.emit (0xEA :: u16le (wramShaOutPtr + 1))
    -- Append 0x80 at wramShaW + fill
    |>.emit (0xFA :: u16le wramShaFill)
    |>.emit [0x4F]                             -- C = fill
    |>.emit [0xF6, 0x80, 0x6F, 0x26, 0xC9]
    |>.emit [0x36, 0x80]
    |>.emit [0x79, 0x3C]                       -- A = fill + 1
    |>.emit (0xEA :: u16le wramShaFill)
    |>.emit [0xFE, 128]
    |>.jrNZ "sha_fin_chk112"
    |>.callLbl "sha512_compress"               -- resets fill = 0
    |>.lbl "sha_fin_chk112"
    |>.emit (0xFA :: u16le wramShaFill)
    |>.emit [0xFE, 113]                        -- if fill > 112 (i.e. >= 113), pad to 128 & compress
    |>.jrC "sha_fin_pad112"
    -- Zero bytes [fill..127]
    |>.emit [0x4F]                             -- C = fill
    |>.lbl "sha_fin_z128"
    |>.emit [0x79, 0xF6, 0x80, 0x6F, 0x26, 0xC9, 0x36, 0x00]
    |>.emit [0x0C, 0x79, 0xFE, 128]
    |>.jrNZ "sha_fin_z128"
    |>.callLbl "sha512_compress"               -- resets fill = 0
    |>.lbl "sha_fin_pad112"
    -- Zero bytes [fill..127] (this also clears upper 8 bytes of 128-bit length at 112..119!)
    |>.emit (0xFA :: u16le wramShaFill)
    |>.emit [0x4F]
    |>.lbl "sha_fin_zall"
    |>.emit [0x79, 0xFE, 128]
    |>.jrZ "sha_fin_len"
    |>.emit [0xF6, 0x80, 0x6F, 0x26, 0xC9, 0x36, 0x00]
    |>.emit [0x0C]
    |>.jr "sha_fin_zall"
    -- Write 64-bit big-endian bit length = totalLen * 8 into wramShaW + 120..127
    -- Compute totalLen * 8 in shaT1 (8 B LE: bytes 0..4 hold u32 << 3, bytes 5..7 = 0)
    |>.lbl "sha_fin_len"
    |>.emit (0x21 :: u16le wramShaT1)
    |>.emit [0xAF, 0x06, 8]
    |>.lbl "sha_fin_zt1"
    |>.emit [0x22, 0x05]
    |>.jrNZ "sha_fin_zt1"
    -- Copy 4-byte totalLen into shaT1[0..3]
    |>.emit (0x21 :: u16le wramShaTotalLen)
    |>.emit (0x11 :: u16le wramShaT1)
    |>.emit [0x06, 4]
    |>.lbl "sha_fin_cp4"
    |>.emit [0x2A, 0x12, 0x13, 0x05]
    |>.jrNZ "sha_fin_cp4"
    -- Shift shaT1 left by 3 bits (bytes 0..4)
    |>.emit [0x0E, 3]
    |>.lbl "sha_fin_shl3"
    |>.emit (0x21 :: u16le wramShaT1)
    |>.emit [0xB7, 0x06, 5]                    -- clear C, 5 bytes
    |>.lbl "sha_fin_shl_b"
    |>.emit [0xCB, 0x16, 0x23, 0x05]           -- RL (HL); INC HL; DEC B
    |>.jrNZ "sha_fin_shl_b"
    |>.emit [0x0D]
    |>.jrNZ "sha_fin_shl3"
    -- Write shaT1[7..0] big-endian into 0xC9F8..0xC9FF
    |>.emit (0x21 :: u16le (wramShaT1 + 7))
    |>.emit (0x11 :: u16le (wramShaW + 120))
    |>.emit [0x06, 8]
    |>.lbl "sha_fin_wlen"
    |>.emit [0x3A, 0x12, 0x13, 0x05]           -- LD A,(HL-); LD (DE),A; INC DE
    |>.jrNZ "sha_fin_wlen"
    -- Final compression
    |>.callLbl "sha512_compress"
    -- Write H0..H7 (8 x 8B LE at wramShaH) as big-endian 64 bytes to (shaOutPtr)
    |>.emit (0xFA :: u16le wramShaOutPtr) |>.emit [0x5F]
    |>.emit (0xFA :: u16le (wramShaOutPtr + 1)) |>.emit [0x57]
    |>.emit (0x21 :: u16le wramShaH)
    |>.emit [0x0E, 8]                          -- 8 words
    |>.lbl "sha_fin_out_w"
    |>.emit [0xE5]                             -- save word base
    |>.emit [0x7D, 0xC6, 0x07, 0x6F]           -- HL += 7 (word stays within 8-byte aligned block!)
    |>.emit [0x06, 8]
    |>.lbl "sha_fin_out_b"
    |>.emit [0x3A, 0x12, 0x13, 0x05]
    |>.jrNZ "sha_fin_out_b"
    |>.emit [0xE1]                             -- restore word base
    |>.emit [0x7D, 0xC6, 0x08, 0x6F]           -- HL += 8 (all 64B inside page 0xC9!)
    |>.emit [0x0D]
    |>.jrNZ "sha_fin_out_w"
    |>.emit [0xC9]

    -- =========================================================================
    -- sha512_compress: compresses 128 B in wramShaW (0xC980..0xC9FF), resets fill=0
    -- =========================================================================
    |>.lbl "sha512_compress"
    -- 1) Byte-swap all 16 8-byte words in wramShaW in-place (BE -> LE)
    |>.emit (0x21 :: u16le wramShaW)
    |>.emit [0x0E, 16]
    |>.lbl "sha_bswap_w"
    |>.emit [0x54, 0x7D, 0xC6, 0x07, 0x5F]     -- DE = HL + 7 (same page 0xC9!)
    |>.emit [0x06, 4]                          -- 4 byte pairs
    |>.lbl "sha_bswap_p"
    |>.emit [0x7E, 0xF5, 0x1A, 0x22, 0xF1, 0x12, 0x1B, 0x05]
    |>.jrNZ "sha_bswap_p"
    |>.emit [0x7D, 0xC6, 0x04, 0x6F]           -- HL advanced by 4, +4 => next word
    |>.emit [0x0D]
    |>.jrNZ "sha_bswap_w"

    -- 2) Copy wramShaH (64 B) -> wramShaV (64 B)
    |>.emit (0x21 :: u16le wramShaH)
    |>.emit (0x11 :: u16le wramShaV)
    |>.emit [0x06, 64]
    |>.lbl "sha_cp_hv"
    |>.emit [0x2A, 0x12, 0x13, 0x05]
    |>.jrNZ "sha_cp_hv"

    -- 3) 80 rounds: shaRound = 0..79
    |>.emit [0xAF]
    |>.emit (0xEA :: u16le wramShaRound)
    |>.lbl "sha_round_lp"
    |>.emit (0xFA :: u16le wramShaRound)
    |>.emit [0xFE, 16]
    |>.jpC "sha_no_sched"

    -- Message schedule update for r >= 16:
    -- idx = r & 15; W[idx] += s0(W[(idx+1)&15]) + W[(idx+9)&15] + s1(W[(idx+14)&15])
    -- Step A: s0(W[(idx+1)&15]) -> shaT4, add to W[idx]
    |>.emit [0x3C]                             -- (r + 1)
    |>.callLbl "sha_w_ptr_a"                   -- HL = &W[(r+1)&15]
    |> (emitSigma · 1 8 7 true)                -- shaT4 = sigma0(HL)
    |>.emit (0xFA :: u16le wramShaRound)
    |>.callLbl "sha_w_ptr_a"                   -- HL = &W[idx]
    |>.emit [0x54, 0x5D]                       -- DE = &W[idx]
    |>.emit (0x21 :: u16le wramShaT4)
    |>.callLbl "sha_add8"                      -- W[idx] += s0
    -- Step B: W[idx] += W[(idx+9)&15]
    |>.emit (0xFA :: u16le wramShaRound)
    |>.emit [0xC6, 9]
    |>.callLbl "sha_w_ptr_a"                   -- HL = &W[(idx+9)&15]
    |>.emit [0xE5]
    |>.emit (0xFA :: u16le wramShaRound)
    |>.callLbl "sha_w_ptr_a"
    |>.emit [0x54, 0x5D]                       -- DE = &W[idx]
    |>.emit [0xE1]                             -- HL = &W[(idx+9)&15]
    |>.callLbl "sha_add8"
    -- Step C: s1(W[(idx+14)&15]) -> shaT4, add to W[idx]
    |>.emit (0xFA :: u16le wramShaRound)
    |>.emit [0xC6, 14]
    |>.callLbl "sha_w_ptr_a"                   -- HL = &W[(idx+14)&15]
    |> (emitSigma · 19 61 6 true)              -- shaT4 = sigma1(HL)
    |>.emit (0xFA :: u16le wramShaRound)
    |>.callLbl "sha_w_ptr_a"
    |>.emit [0x54, 0x5D]                       -- DE = &W[idx]
    |>.emit (0x21 :: u16le wramShaT4)
    |>.callLbl "sha_add8"

    |>.lbl "sha_no_sched"
    -- T1 = h + Sigma1(e) + Ch(e, f, g) + K[r] + W[r & 15]
    |>.emit (0x21 :: u16le vH)
    |>.emit (0x11 :: u16le wramShaT1)
    |>.callLbl "sha_copy8"
    -- + Sigma1(e)
    |>.emit (0x21 :: u16le vE)
    |> (emitSigma · 14 18 41 false)            -- shaT4 = Sigma1(e)
    |>.emit (0x21 :: u16le wramShaT4)
    |>.emit (0x11 :: u16le wramShaT1)
    |>.callLbl "sha_add8"
    -- + Ch(e, f, g) = ((f ^ g) & e) ^ g -> shaT3
    |>.callLbl "sha_ch_t3"
    |>.emit (0x21 :: u16le wramShaT3)
    |>.emit (0x11 :: u16le wramShaT1)
    |>.callLbl "sha_add8"
    -- + K[r]: HL = sha512_k_tbl + r * 8
    |>.emit (0xFA :: u16le wramShaRound)
    |>.emit [0x6F, 0x26, 0x00, 0x29, 0x29, 0x29] -- HL = r * 8
    |>.ldDE_lbl "sha512_k_tbl"
    |>.emit [0x19]                             -- HL = &K[r]
    |>.emit (0x11 :: u16le wramShaT1)
    |>.callLbl "sha_add8"
    -- + W[r & 15]
    |>.emit (0xFA :: u16le wramShaRound)
    |>.callLbl "sha_w_ptr_a"
    |>.emit (0x11 :: u16le wramShaT1)
    |>.callLbl "sha_add8"

    -- T2 = Sigma0(a) + Maj(a, b, c)
    |>.emit (0x21 :: u16le vA)
    |> (emitSigma · 28 34 39 false)            -- shaT4 = Sigma0(a)
    |>.emit (0x21 :: u16le wramShaT4)
    |>.emit (0x11 :: u16le wramShaT2)
    |>.callLbl "sha_copy8"
    |>.callLbl "sha_maj_t3"
    |>.emit (0x21 :: u16le wramShaT3)
    |>.emit (0x11 :: u16le wramShaT2)
    |>.callLbl "sha_add8"

    -- Shift a..g -> b..h (copy 56 bytes backwards: 0xC977..0xC940 -> 0xC97F..0xC948)
    |>.emit (0x21 :: u16le (vG + 7))
    |>.emit (0x11 :: u16le (vH + 7))
    |>.emit [0x06, 56]
    |>.lbl "sha_shift_v"
    |>.emit [0x3A, 0x12, 0x1B, 0x05]
    |>.jrNZ "sha_shift_v"
    -- e (which now holds old d) += T1
    |>.emit (0x21 :: u16le wramShaT1)
    |>.emit (0x11 :: u16le vE)
    |>.callLbl "sha_add8"
    -- a = T1 + T2
    |>.emit (0x21 :: u16le wramShaT1)
    |>.emit (0x11 :: u16le vA)
    |>.callLbl "sha_copy8"
    |>.emit (0x21 :: u16le wramShaT2)
    |>.emit (0x11 :: u16le vA)
    |>.callLbl "sha_add8"

    -- Next round
    |>.emit (0xFA :: u16le wramShaRound)
    |>.emit [0x3C]
    |>.emit (0xEA :: u16le wramShaRound)
    |>.emit [0xFE, 80]
    |>.jpNZ "sha_round_lp"

    -- 4) H[i] += V[i] for i = 0..7
    |>.emit (0x21 :: u16le wramShaV)
    |>.emit (0x11 :: u16le wramShaH)
    |>.emit [0x0E, 8]
    |>.lbl "sha_add_hv"
    |>.emit [0xE5, 0xD5]
    |>.callLbl "sha_add8"
    |>.emit [0xD1, 0xE1]
    |>.emit [0x7D, 0xC6, 0x08, 0x6F]           -- HL += 8 (inside page 0xC9)
    |>.emit [0x7B, 0xC6, 0x08, 0x5F]           -- DE += 8 (inside page 0xC9)
    |>.emit [0x0D]
    |>.jrNZ "sha_add_hv"
    |>.emit [0xAF]
    |>.emit (0xEA :: u16le wramShaFill)
    |>.emit [0xC9]

    -- =========================================================================
    -- Compact 64-bit helpers
    -- =========================================================================
    -- sha_w_ptr_a: A -> HL = 0xC980 + ((A & 15) << 3)
    |>.lbl "sha_w_ptr_a"
    |>.emit [0xE6, 0x0F, 0x87, 0x87, 0x87, 0xF6, 0x80, 0x6F, 0x26, 0xC9, 0xC9]

    -- sha_copy8: copy 8 B (HL) -> (DE) (unrolled)
    |>.lbl "sha_copy8"
    |>.emit [0x2A, 0x12, 0x13, 0x2A, 0x12, 0x13, 0x2A, 0x12, 0x13, 0x2A, 0x12, 0x13]
    |>.emit [0x2A, 0x12, 0x13, 0x2A, 0x12, 0x13, 0x2A, 0x12, 0x13, 0x2A, 0x12, 0xC9]

    -- sha_add8: (DE) += (HL) (8 B LE, unrolled)
    |>.lbl "sha_add8"
    |>.emit [0xB7]
    |>.emit [0x1A, 0x8E, 0x12, 0x23, 0x13, 0x1A, 0x8E, 0x12, 0x23, 0x13]
    |>.emit [0x1A, 0x8E, 0x12, 0x23, 0x13, 0x1A, 0x8E, 0x12, 0x23, 0x13]
    |>.emit [0x1A, 0x8E, 0x12, 0x23, 0x13, 0x1A, 0x8E, 0x12, 0x23, 0x13]
    |>.emit [0x1A, 0x8E, 0x12, 0x23, 0x13, 0x1A, 0x8E, 0x12, 0xC9]

    -- sha_xor8: (DE) ^= (HL) (8 B LE, unrolled)
    |>.lbl "sha_xor8"
    |>.emit [0x1A, 0xAE, 0x12, 0x23, 0x13, 0x1A, 0xAE, 0x12, 0x23, 0x13]
    |>.emit [0x1A, 0xAE, 0x12, 0x23, 0x13, 0x1A, 0xAE, 0x12, 0x23, 0x13]
    |>.emit [0x1A, 0xAE, 0x12, 0x23, 0x13, 0x1A, 0xAE, 0x12, 0x23, 0x13]
    |>.emit [0x1A, 0xAE, 0x12, 0x23, 0x13, 0x1A, 0xAE, 0x12, 0xC9]

    -- sha_rotr_bytes_t3: HL = 8B-aligned src in page 0xC9, A = byteShift (0..7) -> shaT3 (HRAM-free, unrolled)
    |>.lbl "sha_rotr_bytes_t3"
    |>.emit [0x4F, 0x7D, 0xE6, 0xF8, 0x47, 0xB1, 0x6F] -- B = L_base, L = B | byteShift
    |>.emit (0x11 :: u16le wramShaT3)
    |>.emit [0x7E, 0x12, 0x1C, 0x2C, 0x7D, 0xE6, 0x07, 0x20, 0x01, 0x68]
    |>.emit [0x7E, 0x12, 0x1C, 0x2C, 0x7D, 0xE6, 0x07, 0x20, 0x01, 0x68]
    |>.emit [0x7E, 0x12, 0x1C, 0x2C, 0x7D, 0xE6, 0x07, 0x20, 0x01, 0x68]
    |>.emit [0x7E, 0x12, 0x1C, 0x2C, 0x7D, 0xE6, 0x07, 0x20, 0x01, 0x68]
    |>.emit [0x7E, 0x12, 0x1C, 0x2C, 0x7D, 0xE6, 0x07, 0x20, 0x01, 0x68]
    |>.emit [0x7E, 0x12, 0x1C, 0x2C, 0x7D, 0xE6, 0x07, 0x20, 0x01, 0x68]
    |>.emit [0x7E, 0x12, 0x1C, 0x2C, 0x7D, 0xE6, 0x07, 0x20, 0x01, 0x68]
    |>.emit [0x7E, 0x12, 0xC9]

    -- sha_shr7_hl_t3: shaT3 = (HL) >> 7 in 1 pass ((2 * X) >> 8)
    |>.lbl "sha_shr7_hl_t3"
    |>.emit (0x11 :: u16le wramShaT3)
    |>.emit [0x2A, 0x4F, 0x17]                 -- C = src[0], Carry = bit 7 of src[0]
    |>.emit [0x2A, 0x17, 0x12, 0x1C, 0x2A, 0x17, 0x12, 0x1C, 0x2A, 0x17, 0x12, 0x1C]
    |>.emit [0x2A, 0x17, 0x12, 0x1C, 0x2A, 0x17, 0x12, 0x1C, 0x2A, 0x17, 0x12, 0x1C]
    |>.emit [0x2A, 0x17, 0x12, 0x1C, 0x3E, 0x00, 0x17, 0x12, 0xC9]

    -- sha_shr6_hl_t3: shaT3 = (HL) >> 6 in 2 passes (((X >> 7) << 1) | ((src[0] >> 6) & 1))
    |>.lbl "sha_shr6_hl_t3"
    |>.callLbl "sha_shr7_hl_t3"
    |>.emit [0x79, 0x87, 0x87]                 -- Carry = bit 6 of src[0]
    |>.emit (0x21 :: u16le wramShaT3)
    |>.emit [0xCB, 0x16, 0x2C, 0xCB, 0x16, 0x2C, 0xCB, 0x16, 0x2C, 0xCB, 0x16, 0x2C]
    |>.emit [0xCB, 0x16, 0x2C, 0xCB, 0x16, 0x2C, 0xCB, 0x16, 0x2C, 0xCB, 0x16, 0xC9]

    -- sha_rotr_n_t3: rotate shaT3 right by C bits (C >= 1, unrolled 8B inner pass)
    |>.lbl "sha_rotr_n_t3"
    |>.lbl "sha_rrn_lp"
    |>.emit (0x21 :: u16le wramShaT3)
    |>.emit [0x7E, 0x0F, 0x2E, UInt8.ofNat ((wramShaT3 + 7) % 256)]
    |>.emit [0xCB, 0x1E, 0x2D, 0xCB, 0x1E, 0x2D, 0xCB, 0x1E, 0x2D, 0xCB, 0x1E, 0x2D]
    |>.emit [0xCB, 0x1E, 0x2D, 0xCB, 0x1E, 0x2D, 0xCB, 0x1E, 0x2D, 0xCB, 0x1E]
    |>.emit [0x0D]
    |>.jrNZ "sha_rrn_lp"
    |>.emit [0xC9]

    -- sha_rotl_n_t3: rotate shaT3 left by C bits (C >= 1, unrolled 8B inner pass)
    |>.lbl "sha_rotl_n_t3"
    |>.lbl "sha_rln_lp"
    |>.emit (0x21 :: u16le (wramShaT3 + 7))
    |>.emit [0x7E, 0x07, 0x2E, UInt8.ofNat (wramShaT3 % 256)]
    |>.emit [0xCB, 0x16, 0x2C, 0xCB, 0x16, 0x2C, 0xCB, 0x16, 0x2C, 0xCB, 0x16, 0x2C]
    |>.emit [0xCB, 0x16, 0x2C, 0xCB, 0x16, 0x2C, 0xCB, 0x16, 0x2C, 0xCB, 0x16]
    |>.emit [0x0D]
    |>.jrNZ "sha_rln_lp"
    |>.emit [0xC9]

    -- sha_shr_n_t3: logical shift right shaT3 by C bits (C >= 1)
    |>.lbl "sha_shr_n_t3"
    |>.lbl "sha_srn_lp"
    |>.emit (0x21 :: u16le (wramShaT3 + 7))
    |>.emit [0xB7, 0x06, 8]
    |>.lbl "sha_srn_b"
    |>.emit [0xCB, 0x1E, 0x2B, 0x05]
    |>.jrNZ "sha_srn_b"
    |>.emit [0x0D]
    |>.jrNZ "sha_srn_lp"
    |>.emit [0xC9]

    -- sha_ch_t3: shaT3[j] = ((f[j] ^ g[j]) & e[j]) ^ g[j]
    |>.lbl "sha_ch_t3"
    |>.emit [0x0E, 0]                          -- C = j (0..7)
    |>.lbl "sha_ch_lp"
    |>.emit [0x26, 0xC9]
    |>.emit [0x79, 0xC6, UInt8.ofNat (vF % 256), 0x6F, 0x46] -- B = f[j]
    |>.emit [0x79, 0xC6, UInt8.ofNat (vG % 256), 0x6F, 0x56] -- D = g[j]
    |>.emit [0x79, 0xC6, UInt8.ofNat (vE % 256), 0x6F]       -- HL = &e[j]
    |>.emit [0x78, 0xAA, 0xA6, 0xAA]                         -- ((f^g) & e) ^ g
    |>.emit [0x26, 0xCA, 0x5F]                               -- E = result
    |>.emit [0x79, 0xC6, UInt8.ofNat (wramShaT3 % 256), 0x6F, 0x73]
    |>.emit [0x0C, 0x79, 0xFE, 8]
    |>.jrNZ "sha_ch_lp"
    |>.emit [0xC9]

    -- sha_maj_t3: shaT3[j] = (a[j] & b[j]) | (c[j] & (a[j] | b[j]))
    |>.lbl "sha_maj_t3"
    |>.emit [0x0E, 0]
    |>.lbl "sha_maj_lp"
    |>.emit [0x26, 0xC9]
    |>.emit [0x79, 0xC6, UInt8.ofNat (vA % 256), 0x6F, 0x46] -- B = a[j]
    |>.emit [0x79, 0xC6, UInt8.ofNat (vB % 256), 0x6F, 0x56] -- D = b[j]
    |>.emit [0x79, 0xC6, UInt8.ofNat (vC % 256), 0x6F]       -- HL = &c[j]
    |>.emit [0x78, 0xA2, 0x5F]                               -- E = a & b
    |>.emit [0x78, 0xB2, 0xA6, 0xB3]                         -- ((a | b) & c) | (a & b)
    |>.emit [0x26, 0xCA, 0x5F]
    |>.emit [0x79, 0xC6, UInt8.ofNat (wramShaT3 % 256), 0x6F, 0x73]
    |>.emit [0x0C, 0x79, 0xFE, 8]
    |>.jrNZ "sha_maj_lp"
    |>.emit [0xC9]

    -- =========================================================================
    -- Tables (704 B total: 64 B IV + 640 B K[0..79] LE)
    -- =========================================================================
    |>.lbl "sha512_iv_tbl"
    |>.emit sha512IVBytes
    |>.lbl "sha512_k_tbl"
    |>.emit sha512KBytes

end LeanGB.Sha512Rom
