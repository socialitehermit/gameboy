import LeanGB.Lr35902
import LeanGB.SolanaTx

namespace LeanGB.SignerRom

open LeanGB.Lr35902
open LeanGB.SolanaTx

/-! ## Fixed ROM addresses for formally verified LR35902 subroutines -/

def addrVersionDispatch : Nat := 0x0160
def addrConfigMaskCheck : Nat := 0x0180
def addrCompactU16      : Nat := 0x01C0
def addrMain            : Nat := 0x0200
def addrTxLen           : Nat := 0x3FFE
def addrTxPayload       : Nat := 0x4000

/-! ## Exact LR35902 bytes proven in `LeanGB/Proofs.lean` -/

/-- Classifies `A = b0` into Legacy(0), V0(1), V1(2), V2(3) with `Carry=0`,
or Invalid(`0xFF`) with `Carry=1`. (19 bytes) -/
def emitVersionDispatch : List UInt8 := [
  0xFE, 0x80,  -- CP 0x80
  0x30, 0x02,  -- JR NC, +2 (check80)
  0xAF,        -- XOR A (A=0, C=0)
  0xC9,        -- RET
  0xD6, 0x80,  -- check80: SUB 0x80
  0xFE, 0x03,  -- CP 0x03
  0x30, 0x03,  -- JR NC, +3 (invalid)
  0x3C,        -- INC A (1=V0, 2=V1, 3=V2; keeps C=1)
  0x3F,        -- CCF (C=0)
  0xC9,        -- RET
  0x3E, 0xFF,  -- invalid: LD A, 0xFF
  0x37,        -- SCF (C=1)
  0xC9         -- RET
]

/-- Validates 4-byte LE V1/V2 `configMask` at `(HL)` and advances `HL` by 4.
Valid: `Carry=0`, `A = configValuesBytesLen` (`0..20`).
Invalid: `Carry=1`, `A = 0xFF`. Clobbers `B, C`. (58 bytes) -/
def emitConfigMaskCheck : List UInt8 := [
  0x2A,        -- LD A, (HL+)    ; m0
  0x47,        -- LD B, A        ; B = m0
  0x2A,        -- LD A, (HL+)    ; m1
  0xB6,        -- OR (HL)        ; m1 | m2
  0x23,        -- INC HL         ; -> m3
  0xB6,        -- OR (HL)        ; m1 | m2 | m3
  0x23,        -- INC HL         ; -> blockhash (HL += 4)
  0x20, 0x2D,  -- JR NZ, invalid (54 - 9 = 45 = 0x2D)
  0x78,        -- LD A, B
  0xE6, 0xE0,  -- AND 0xE0       ; bits 5..7 must be 0
  0x20, 0x28,  -- JR NZ, invalid (54 - 14 = 40 = 0x28)
  0x0E, 0x00,  -- LD C, 0x00     ; len = 0
  0x78,        -- LD A, B
  0xE6, 0x03,  -- AND 0x03       ; priorityFee bits 0..1
  0x28, 0x06,  -- JR Z, chk_bit2 (27 - 21 = 6)
  0xFE, 0x03,  -- CP 0x03
  0x20, 0x1D,  -- JR NZ, invalid (54 - 25 = 29 = 0x1D)
  0x0E, 0x08,  -- LD C, 0x08     ; 0b11 -> 8 bytes
  0xCB, 0x50,  -- chk_bit2: BIT 2, B
  0x28, 0x04,  -- JR Z, chk_bit3
  0x79,        -- LD A, C
  0xC6, 0x04,  -- ADD A, 0x04
  0x4F,        -- LD C, A
  0xCB, 0x58,  -- chk_bit3: BIT 3, B
  0x28, 0x04,  -- JR Z, chk_bit4
  0x79,        -- LD A, C
  0xC6, 0x04,  -- ADD A, 0x04
  0x4F,        -- LD C, A
  0xCB, 0x60,  -- chk_bit4: BIT 4, B
  0x28, 0x04,  -- JR Z, done
  0x79,        -- LD A, C
  0xC6, 0x04,  -- ADD A, 0x04
  0x4F,        -- LD C, A
  0x79,        -- done: LD A, C
  0xB7,        -- OR A (clears Carry)
  0xC9,        -- RET
  0x3E, 0xFF,  -- invalid: LD A, 0xFF
  0x37,        -- SCF (Carry=1)
  0xC9         -- RET
]

/-- Decodes canonical 1- or 2-byte Solana `compact-u16` at `(HL)`.
Valid: `Carry=0`, value in `BC`, `HL` advanced by 1 or 2.
Overlong (`b0>=0x80, b1==0`) or 3-byte (`b1>=0x80`): `Carry=1`, `BC=0xFFFF`. (36 bytes) -/
def emitCompactU16 : List UInt8 := [
  0x2A,        -- LD A, (HL+)    ; b0
  0xCB, 0x7F,  -- BIT 7, A
  0x20, 0x05,  -- JR NZ, two_byte (10 - 5 = 5)
  0x4F,        -- LD C, A
  0x06, 0x00,  -- LD B, 0x00
  0xB7,        -- OR A (Carry=0)
  0xC9,        -- RET
  0xE6, 0x7F,  -- two_byte: AND 0x7F
  0x4F,        -- LD C, A
  0x2A,        -- LD A, (HL+)    ; b1
  0xB7,        -- OR A
  0x28, 0x0E,  -- JR Z, invalid (31 - 17 = 14 = 0x0E)
  0xCB, 0x7F,  -- BIT 7, A
  0x20, 0x0A,  -- JR NZ, invalid (31 - 21 = 10 = 0x0A)
  0x47,        -- LD B, A        ; B = b1
  0x0F,        -- RRCA           ; bit0 of b1 -> bit7 of A
  0xE6, 0x80,  -- AND 0x80
  0xB1,        -- OR C
  0x4F,        -- LD C, A        ; C = (b0 & 0x7F) | ((b1 & 1) << 7)
  0xCB, 0x38,  -- SRL B          ; B = b1 >> 1
  0xB7,        -- OR A (Carry=0)
  0xC9,        -- RET
  0x01, 0xFF, 0xFF, -- invalid: LD BC, 0xFFFF
  0x37,        -- SCF (Carry=1)
  0xC9         -- RET
]

/-! ## WRAM Layout (0xC000..0xC03F) -/

def wramStatus   : Nat := 0xC000
def wramVer      : Nat := 0xC001
def wramNumSigs  : Nat := 0xC002
def wramNumKeys  : Nat := 0xC003
def wramNumIx    : Nat := 0xC004
def wramProgKind : Nat := 0xC005
def wramCfgMask  : Nat := 0xC006
def wramCfgLen   : Nat := 0xC007
def wramAmount   : Nat := 0xC008  -- 8 bytes u64 LE
def wramToAddr   : Nat := 0xC010  -- 8 bytes
def wramBh       : Nat := 0xC018  -- 8 bytes
def wramScratch  : Nat := 0xC020  -- 8 bytes (SOL decimal subtraction)
def wramMsgEnd   : Nat := 0xC028  -- 2 bytes u16 LE
def wramKeysPtr  : Nat := 0xC02A  -- 2 bytes u16 LE
def wramDataPtr  : Nat := 0xC02C  -- 2 bytes u16 LE
def wramDataLen  : Nat := 0xC02E  -- 2 bytes u16 LE
def wramProgIdx  : Nat := 0xC030  -- 1 byte
def wramNAccts   : Nat := 0xC031  -- 1 byte
def wramAcctsPtr : Nat := 0xC032  -- 2 bytes u16 LE
def wramFmtBuf   : Nat := 0xC034  -- 12 bytes (formatted decimal tile IDs)

/-! ## Crisp 8x8 1bpp Bitmap Font (54 tiles, tile 1..10='0'..'9', 11..16='A'..'F') -/

private def parseGlyphRow (s : String) : UInt8 :=
  Id.run do
    let mut v : UInt8 := 0
    for c in s.toList do
      v := (v <<< 1) ||| (if c == '#' then 1 else 0)
    return v

private def mkGlyph (rows : List String) : List UInt8 :=
  rows.map parseGlyphRow

def fontTiles : List (List UInt8) := [
  -- 0: ' '
  mkGlyph ["........","........","........","........","........","........","........","........"],
  -- 1..10: '0'..'9'
  mkGlyph ["..####..",".##..##.",".##.###.",".####.#.",".###.##.",".##..##.","..####..","........"],
  mkGlyph ["...##...","..###...","...##...","...##...","...##...","...##...",".######.","........"],
  mkGlyph ["..####..",".##..##.",".....##.","...###..","..##....",".##.....",".######.","........"],
  mkGlyph ["..####..",".##..##.",".....##.","...###..",".....##.",".##..##.","..####..","........"],
  mkGlyph ["....##..","...###..","..####..",".##.##..",".######.","....##..","....##..","........"],
  mkGlyph [".######.",".##.....",".#####..",".....##.",".....##.",".##..##.","..####..","........"],
  mkGlyph ["..####..",".##.....",".#####..",".##..##.",".##..##.",".##..##.","..####..","........"],
  mkGlyph [".######.",".....##.","....##..","...##...","..##....","..##....","..##....","........"],
  mkGlyph ["..####..",".##..##.",".##..##.","..####..",".##..##.",".##..##.","..####..","........"],
  mkGlyph ["..####..",".##..##.",".##..##.","..#####.",".....##.",".##..##.","..####..","........"],
  -- 11..36: 'A'..'Z'
  mkGlyph ["..####..",".##..##.",".##..##.",".######.",".##..##.",".##..##.",".##..##.","........"],
  mkGlyph [".#####..",".##..##.",".##..##.",".#####..",".##..##.",".##..##.",".#####..","........"],
  mkGlyph ["..####..",".##..##.",".##.....",".##.....",".##.....",".##..##.","..####..","........"],
  mkGlyph [".#####..",".##..##.",".##..##.",".##..##.",".##..##.",".##..##.",".#####..","........"],
  mkGlyph [".######.",".##.....",".##.....",".#####..",".##.....",".##.....",".######.","........"],
  mkGlyph [".######.",".##.....",".##.....",".#####..",".##.....",".##.....",".##.....","........"],
  mkGlyph ["..####..",".##..##.",".##.....",".##.###.",".##..##.",".##..##.","..####..","........"],
  mkGlyph [".##..##.",".##..##.",".##..##.",".######.",".##..##.",".##..##.",".##..##.","........"],
  mkGlyph [".######.","...##...","...##...","...##...","...##...","...##...",".######.","........"],
  mkGlyph ["...####.",".....##.",".....##.",".....##.",".##..##.",".##..##.","..####..","........"],
  mkGlyph [".##..##.",".##.##..",".####...",".###....",".####...",".##.##..",".##..##.","........"],
  mkGlyph [".##.....",".##.....",".##.....",".##.....",".##.....",".##.....",".######.","........"],
  mkGlyph ["##....##","###..###","########","##.##.##","##....##","##....##","##....##","........"],
  mkGlyph [".##..##.",".###.##.",".######.",".##.###.",".##..##.",".##..##.",".##..##.","........"],
  mkGlyph ["..####..",".##..##.",".##..##.",".##..##.",".##..##.",".##..##.","..####..","........"],
  mkGlyph [".#####..",".##..##.",".##..##.",".#####..",".##.....",".##.....",".##.....","........"],
  mkGlyph ["..####..",".##..##.",".##..##.",".##..##.",".##.###.",".##..##.","..###.##","........"],
  mkGlyph [".#####..",".##..##.",".##..##.",".#####..",".##.##..",".##..##.",".##..##.","........"],
  mkGlyph ["..####..",".##..##.",".##.....","..####..",".....##.",".##..##.","..####..","........"],
  mkGlyph [".######.","...##...","...##...","...##...","...##...","...##...","...##...","........"],
  mkGlyph [".##..##.",".##..##.",".##..##.",".##..##.",".##..##.",".##..##.","..####..","........"],
  mkGlyph [".##..##.",".##..##.",".##..##.",".##..##.",".##..##.","..####..","...##...","........"],
  mkGlyph ["##....##","##....##","##....##","##.##.##","########","###..###","##....##","........"],
  mkGlyph [".##..##.",".##..##.","..####..","...##...","..####..",".##..##.",".##..##.","........"],
  mkGlyph [".##..##.",".##..##.","..####..","...##...","...##...","...##...","...##...","........"],
  mkGlyph [".######.",".....##.","....##..","...##...","..##....",".##.....",".######.","........"],
  -- 37..45: ':' '-' '.' '(' ')' '[' ']' '!' '/'
  mkGlyph ["........","...##...","...##...","........","...##...","...##...","........","........"],
  mkGlyph ["........","........","........",".######.","........","........","........","........"],
  mkGlyph ["........","........","........","........","........","...##...","...##...","........"],
  mkGlyph ["...###..","..##....","..##....","..##....","..##....","..##....","...###..","........"],
  mkGlyph ["..###...","...##...","...##...","...##...","...##...","...##...","..###...","........"],
  mkGlyph ["..####..","..##....","..##....","..##....","..##....","..##....","..####..","........"],
  mkGlyph ["..####..","....##..","....##..","....##..","....##..","....##..","..####..","........"],
  mkGlyph ["...##...","...##...","...##...","...##...","...##...","........","...##...","........"],
  mkGlyph [".....##.","....##..","...##...","...##...","..##....",".##.....","##......","........"],
  -- 46..53: box drawing (TL, TR, BL, BR, H, V, TeeL, TeeR)
  mkGlyph ["........","........","...#####","..##....","..##....","..##....","..##....","..##...."],
  mkGlyph ["........","........","#####...","....##..","....##..","....##..","....##..","....##.."],
  mkGlyph ["..##....","..##....","..##....","..##....","..##....","...#####","........","........"],
  mkGlyph ["....##..","....##..","....##..","....##..","....##..","#####...","........","........"],
  mkGlyph ["........","........","########","........","........","........","........","........"],
  mkGlyph ["...##...","...##...","...##...","...##...","...##...","...##...","...##...","...##..."],
  mkGlyph ["..##....","..##....","..######","..##....","..##....","..##....","..##....","..##...."],
  mkGlyph ["....##..","....##..","######..","....##..","....##..","....##..","....##..","....##.."]
]

def tileTL : UInt8 := 46
def tileTR : UInt8 := 47
def tileBL : UInt8 := 48
def tileBR : UInt8 := 49
def tileH  : UInt8 := 50
def tileV  : UInt8 := 51
def tileTeeL : UInt8 := 52
def tileTeeR : UInt8 := 53

def charToTile (c : Char) : UInt8 :=
  if c == ' ' then 0
  else if '0' ≤ c && c ≤ '9' then UInt8.ofNat (1 + c.toNat - '0'.toNat)
  else if 'A' ≤ c && c ≤ 'Z' then UInt8.ofNat (11 + c.toNat - 'A'.toNat)
  else if c == ':' then 37
  else if c == '-' then 38
  else if c == '.' then 39
  else if c == '(' then 40
  else if c == ')' then 41
  else if c == '[' then 42
  else if c == ']' then 43
  else if c == '!' then 44
  else if c == '/' then 45
  else 0

def encodeStr (s : String) : List UInt8 :=
  (s.toList.map charToTile) ++ [0xFF]

def encodeRawRow (l : UInt8) (inner : String) (r : UInt8) : List UInt8 :=
  [l] ++ (inner.toList.map charToTile) ++ [r]

def tilemapAddr (row col : Nat) : Nat :=
  0x9800 + row * 32 + col

/-- 8-byte LE powers of 10 from 10^12 (1000 SOL) down to 10^5 (0.0001 SOL). -/
def pow10Lamports : List UInt8 :=
  let vals : List UInt64 := [
    1000000000000, -- 1000.0000 SOL
    100000000000,  --  100.0000 SOL
    10000000000,   --   10.0000 SOL
    1000000000,    --    1.0000 SOL
    100000000,     --    0.1000 SOL
    10000000,      --    0.0100 SOL
    1000000,       --    0.0010 SOL
    100000         --    0.0001 SOL
  ]
  vals.foldl (fun acc v =>
    let bytes := (List.range 8).map (fun i => UInt8.ofNat ((v.toNat >>> (i * 8)) &&& 0xFF))
    acc ++ bytes) []

/-! ## Complete Clear-Signer Main Program Builder (at 0x0200) -/

private def emitMainHeader (b0 : Builder) : Builder :=
  b0
    |>.emit [0xF3]
    |>.emit (0x31 :: u16le 0xFFFE)
    |>.emit [0x3E, 0xE4, 0xE0, 0x47]
    |>.emit [0xAF, 0xE0, 0x42, 0xE0, 0x43]
    |>.emit [0x3E, 0x91, 0xE0, 0x40]
    |>.emit (0x21 :: u16le wramStatus)
    |>.emit [0x06, 0x40, 0xAF]
    |>.lbl "clr_wram"
    |>.emit [0x22, 0x05]
    |>.jrNZ "clr_wram"
    |>.emit [0x3E, 0xFF]
    |>.emit (0xEA :: u16le wramVer)
    |>.emit (0xEA :: u16le wramProgKind)
    |>.emit (0x21 :: u16le addrTxLen)
    |>.emit [0x2A, 0x4F, 0x2A, 0x47]
    |>.emit [0x78, 0xB1]
    |>.jpZ "mark_invalid"
    |>.emit [0x78, 0xFE, 0x41]
    |>.jpNC "mark_invalid"
    |>.emit [0x78, 0xFE, 0x40]
    |>.jrNZ "len_ok"
    |>.emit [0x79, 0xB7]
    |>.jpNZ "mark_invalid"
    |>.lbl "len_ok"
    |>.emit [0x79]
    |>.emit (0xEA :: u16le wramMsgEnd)
    |>.emit [0x78, 0xC6, 0x40]
    |>.emit (0xEA :: u16le (wramMsgEnd + 1))
    |>.emit (0xFA :: u16le addrTxPayload)
    |>.callAddr addrVersionDispatch
    |>.jpC "mark_invalid"
    |>.emit (0xEA :: u16le wramVer)
    |>.emit [0xFE, 0x02]
    |>.jpNC "parse_v1v2"

private def emitParseLegacyV0 (b0 : Builder) : Builder :=
  b0
    |>.emit (0x21 :: u16le addrTxPayload)
    |>.emit [0xB7]
    |>.jrZ "leg_hdr"
    |>.emit [0x23]
    |>.lbl "leg_hdr"
    |>.emit [0x2A]
    |>.emit (0xEA :: u16le wramNumSigs)
    |>.emit [0x23, 0x23]
    |>.callAddr addrCompactU16
    |>.jpC "mark_invalid"
    |>.emit [0x78, 0xB7]
    |>.jpNZ "mark_invalid"
    |>.emit [0x79, 0xB7]
    |>.jpZ "mark_invalid"
    |>.emit (0xEA :: u16le wramNumKeys)
    |>.emit [0x7D]
    |>.emit (0xEA :: u16le wramKeysPtr)
    |>.emit [0x7C]
    |>.emit (0xEA :: u16le (wramKeysPtr + 1))
    |>.emit [0x79]
    |>.callLbl "hl_add_32a"
    |>.callLbl "check_hl_lt_end"
    |>.jpC "mark_invalid"
    |>.emit [0xE5]
    |>.emit (0x11 :: u16le wramBh)
    |>.emit [0x06, 0x08]
    |>.callLbl "copy_hl_de_b"
    |>.emit [0xE1]
    |>.emit (0x11 :: u16le 32)
    |>.emit [0x19]
    |>.callLbl "check_hl_lt_end"
    |>.jpC "mark_invalid"
    |>.callAddr addrCompactU16
    |>.jpC "mark_invalid"
    |>.emit [0x78, 0xB7]
    |>.jpNZ "mark_invalid"
    |>.emit [0x79, 0xB7]
    |>.jpZ "mark_invalid"
    |>.emit (0xEA :: u16le wramNumIx)
    |>.callLbl "check_hl_lt_end"
    |>.jpC "mark_invalid"
    |>.emit [0x2A]
    |>.emit (0xEA :: u16le wramProgIdx)
    |>.callAddr addrCompactU16
    |>.jpC "mark_invalid"
    |>.emit [0x78, 0xB7]
    |>.jpNZ "mark_invalid"
    |>.emit [0x79]
    |>.emit (0xEA :: u16le wramNAccts)
    |>.emit [0x7D]
    |>.emit (0xEA :: u16le wramAcctsPtr)
    |>.emit [0x7C]
    |>.emit (0xEA :: u16le (wramAcctsPtr + 1))
    |>.emit [0x58, 0x59, 0x19]
    |>.callLbl "check_hl_lt_end"
    |>.jpC "mark_invalid"
    |>.callAddr addrCompactU16
    |>.jpC "mark_invalid"
    |>.emit [0x79]
    |>.emit (0xEA :: u16le wramDataLen)
    |>.emit [0x78]
    |>.emit (0xEA :: u16le (wramDataLen + 1))
    |>.emit [0x7D]
    |>.emit (0xEA :: u16le wramDataPtr)
    |>.emit [0x7C]
    |>.emit (0xEA :: u16le (wramDataPtr + 1))
    |>.emit [0x50, 0x59, 0x19]
    |>.callLbl "check_hl_le_end"
    |>.jpC "mark_invalid"
    |>.jp "recognize_ix0"

private def emitParseV1V2 (b0 : Builder) : Builder :=
  b0
    |>.lbl "parse_v1v2"
    |>.emit (0xFA :: u16le addrTxLen)
    |>.emit [0xFE, 42]
    |>.jrNC "v12_len_ok"
    |>.emit (0xFA :: u16le (addrTxLen + 1))
    |>.emit [0xB7]
    |>.jpZ "mark_invalid"
    |>.lbl "v12_len_ok"
    |>.emit (0xFA :: u16le (addrTxPayload + 1))
    |>.emit (0xEA :: u16le wramNumSigs)
    |>.emit (0xFA :: u16le (addrTxPayload + 4))
    |>.emit (0xEA :: u16le wramCfgMask)
    |>.emit (0x21 :: u16le (addrTxPayload + 4))
    |>.callAddr addrConfigMaskCheck
    |>.jpC "mark_invalid"
    |>.emit (0xEA :: u16le wramCfgLen)
    |>.emit (0x11 :: u16le wramBh)
    |>.emit [0x06, 0x08]
    |>.callLbl "copy_hl_de_b"
    |>.emit (0xFA :: u16le (addrTxPayload + 40))
    |>.emit [0xB7]
    |>.jpZ "mark_invalid"
    |>.emit (0xEA :: u16le wramNumIx)
    |>.emit (0xFA :: u16le (addrTxPayload + 41))
    |>.emit [0xB7]
    |>.jpZ "mark_invalid"
    |>.emit (0xEA :: u16le wramNumKeys)
    |>.emit (0x21 :: u16le (addrTxPayload + 42))
    |>.emit [0x7D]
    |>.emit (0xEA :: u16le wramKeysPtr)
    |>.emit [0x7C]
    |>.emit (0xEA :: u16le (wramKeysPtr + 1))
    |>.emit (0xFA :: u16le wramNumKeys)
    |>.callLbl "hl_add_32a"
    |>.emit [0x16, 0x00]
    |>.emit (0xFA :: u16le wramCfgLen)
    |>.emit [0x5F, 0x19]
    |>.callLbl "check_hl_lt_end"
    |>.jpC "mark_invalid"
    |>.emit [0xE5]
    |>.emit (0xFA :: u16le wramNumIx)
    |>.emit [0x5F, 0x16, 0x00]
    |>.emit [0xCB, 0x23, 0xCB, 0x12]
    |>.emit [0xCB, 0x23, 0xCB, 0x12]
    |>.emit [0x19]
    |>.callLbl "check_hl_le_end"
    |>.jpC "pop_invalid"
    |>.emit [0x7D]
    |>.emit (0xEA :: u16le wramAcctsPtr)
    |>.emit [0x7C]
    |>.emit (0xEA :: u16le (wramAcctsPtr + 1))
    |>.emit [0x54, 0x5D]
    |>.emit [0xE1]
    |>.emit [0x2A]
    |>.emit (0xEA :: u16le wramProgIdx)
    |>.emit [0x2A]
    |>.emit (0xEA :: u16le wramNAccts)
    |>.emit [0x47]
    |>.emit [0x2A]
    |>.emit (0xEA :: u16le wramDataLen)
    |>.emit [0x2A]
    |>.emit (0xEA :: u16le (wramDataLen + 1))
    |>.emit [0x62, 0x6B]
    |>.emit [0x16, 0x00, 0x58, 0x19]
    |>.emit [0x7D]
    |>.emit (0xEA :: u16le wramDataPtr)
    |>.emit [0x7C]
    |>.emit (0xEA :: u16le (wramDataPtr + 1))
    |>.emit (0xFA :: u16le wramDataLen)
    |>.emit [0x5F]
    |>.emit (0xFA :: u16le (wramDataLen + 1))
    |>.emit [0x57, 0x19]
    |>.callLbl "check_hl_le_end"
    |>.jpC "mark_invalid"

private def emitRecognizeIx (b0 : Builder) : Builder :=
  b0
    |>.lbl "recognize_ix0"
    |>.emit (0xFA :: u16le wramNumKeys)
    |>.emit [0x47]
    |>.emit (0xFA :: u16le wramProgIdx)
    |>.emit [0xB8]
    |>.jpNC "mark_invalid"
    |>.callLbl "load_keys_ptr_hl"
    |>.emit (0xFA :: u16le wramProgIdx)
    |>.callLbl "hl_add_32a"
    |>.emit [0xE5]
    |>.emit [0x06, 32, 0xAF]
    |>.lbl "chk_sys_loop"
    |>.emit [0xB6, 0x23, 0x05]
    |>.jrNZ "chk_sys_loop"
    |>.emit [0xE1]
    |>.emit [0xB7]
    |>.jrNZ "chk_spl"
    |>.emit (0xFA :: u16le wramNAccts)
    |>.emit [0xFE, 2]
    |>.jrC "set_custom"
    |>.emit (0xFA :: u16le (wramDataLen + 1))
    |>.emit [0xB7]
    |>.jrNZ "set_custom"
    |>.emit (0xFA :: u16le wramDataLen)
    |>.emit [0xFE, 12]
    |>.jrNZ "set_custom"
    |>.callLbl "load_data_ptr_hl"
    |>.emit [0x2A, 0xFE, 2]
    |>.jrNZ "set_custom"
    |>.emit [0x2A, 0xB6, 0x23, 0xB6, 0x23]
    |>.jrNZ "set_custom"
    |>.emit [0x3E, 0x01]
    |>.emit (0xEA :: u16le wramProgKind)
    |>.emit (0x11 :: u16le wramAmount)
    |>.emit [0x06, 0x08]
    |>.callLbl "copy_hl_de_b"
    |>.callLbl "copy_to_acct1"
    |>.jp "parse_ready"
    |>.lbl "chk_spl"
    |>.emit [0xE5]
    |>.ldDE_lbl "spl_prog_id"
    |>.emit [0x06, 32]
    |>.lbl "chk_spl_loop"
    |>.emit [0x1A, 0xBE]
    |>.jrNZ "chk_spl_miss"
    |>.emit [0x23, 0x13, 0x05]
    |>.jrNZ "chk_spl_loop"
    |>.emit [0xE1]
    |>.emit (0xFA :: u16le wramNAccts)
    |>.emit [0xFE, 3]
    |>.jrC "set_custom"
    |>.emit (0xFA :: u16le (wramDataLen + 1))
    |>.emit [0xB7]
    |>.jrNZ "set_custom"
    |>.emit (0xFA :: u16le wramDataLen)
    |>.emit [0xFE, 9]
    |>.jrNZ "set_custom"
    |>.callLbl "load_data_ptr_hl"
    |>.emit [0x2A, 0xFE, 3]
    |>.jrNZ "set_custom"
    |>.emit [0x3E, 0x02]
    |>.emit (0xEA :: u16le wramProgKind)
    |>.emit (0x11 :: u16le wramAmount)
    |>.emit [0x06, 0x08]
    |>.callLbl "copy_hl_de_b"
    |>.callLbl "copy_to_acct1"
    |>.jp "parse_ready"
    |>.lbl "chk_spl_miss"
    |>.emit [0xE1]
    |>.lbl "set_custom"
    |>.emit [0xAF]
    |>.emit (0xEA :: u16le wramProgKind)
    |>.callLbl "copy_to_acct1"
    |>.jp "parse_ready"
    |>.lbl "pop_invalid"
    |>.emit [0xE1]
    |>.lbl "mark_invalid"
    |>.emit [0x3E, 0xEE]
    |>.emit (0xEA :: u16le wramStatus)
    |>.emit [0x3E, 0xFF]
    |>.emit (0xEA :: u16le wramProgKind)
    |>.jr "draw_screen"
    |>.lbl "parse_ready"
    |>.emit [0x3E, 0x01]
    |>.emit (0xEA :: u16le wramStatus)

private def emitDrawFrameAndText (b0 : Builder) : Builder :=
  b0
    |>.lbl "draw_screen"
    |>.ldHL_lbl "font_data"
    |>.emit (0x11 :: u16le 0x8000)
    |>.emit (0x01 :: u16le (fontTiles.length * 8))
    |>.lbl "font_loop"
    |>.emit [0x2A, 0x12, 0x13, 0x12, 0x13, 0x0B, 0x78, 0xB1]
    |>.jrNZ "font_loop"
    |>.emit (0x21 :: u16le (tilemapAddr 0 0))
    |>.ldDE_lbl "tpl_top"
    |>.callLbl "draw_20_de"
    |>.emit (0x21 :: u16le (tilemapAddr 1 0))
    |>.ldDE_lbl "tpl_title"
    |>.callLbl "draw_20_de"
    |>.emit (0x21 :: u16le (tilemapAddr 2 0))
    |>.ldDE_lbl "tpl_div"
    |>.callLbl "draw_20_de"
    |>.emit [0x0E, 14]
    |>.emit (0x21 :: u16le (tilemapAddr 3 0))
    |>.lbl "clr_rows"
    |>.emit [0x3E, tileV, 0x22, 0x06, 18, 0xAF]
    |>.lbl "clr_cols"
    |>.emit [0x22, 0x05]
    |>.jrNZ "clr_cols"
    |>.emit [0x3E, tileV, 0x22]
    |>.emit (0x11 :: u16le 12)
    |>.emit [0x19, 0x0D]
    |>.jrNZ "clr_rows"
    |>.emit (0x21 :: u16le (tilemapAddr 6 0))
    |>.ldDE_lbl "tpl_div"
    |>.callLbl "draw_20_de"
    |>.emit (0x21 :: u16le (tilemapAddr 13 0))
    |>.ldDE_lbl "tpl_div"
    |>.callLbl "draw_20_de"
    |>.emit (0x21 :: u16le (tilemapAddr 15 0))
    |>.ldDE_lbl "tpl_div"
    |>.callLbl "draw_20_de"
    |>.emit (0x21 :: u16le (tilemapAddr 17 0))
    |>.ldDE_lbl "tpl_bot"
    |>.callLbl "draw_20_de"
    |>.emit (0x21 :: u16le (tilemapAddr 3 1))
    |>.emit (0xFA :: u16le wramVer)
    |>.emit [0xFE, 0] |>.jrNZ "ver_n0" |>.ldDE_lbl "str_ver_leg" |>.jr "ver_draw"
    |>.lbl "ver_n0" |>.emit [0xFE, 1] |>.jrNZ "ver_n1" |>.ldDE_lbl "str_ver_v0" |>.jr "ver_draw"
    |>.lbl "ver_n1" |>.emit [0xFE, 2] |>.jrNZ "ver_n2" |>.ldDE_lbl "str_ver_v1" |>.jr "ver_draw"
    |>.lbl "ver_n2" |>.emit [0xFE, 3] |>.jrNZ "ver_inv" |>.ldDE_lbl "str_ver_v2" |>.jr "ver_draw"
    |>.lbl "ver_inv" |>.ldDE_lbl "str_ver_inv"
    |>.lbl "ver_draw" |>.callLbl "draw_str_de"
    |>.emit (0x21 :: u16le (tilemapAddr 4 1))
    |>.ldDE_lbl "str_sig_lbl" |>.callLbl "draw_str_de"
    |>.emit (0xFA :: u16le wramNumSigs) |>.callLbl "draw_hex_a"
    |>.ldDE_lbl "str_k_lbl" |>.callLbl "draw_str_de"
    |>.emit (0xFA :: u16le wramNumKeys) |>.callLbl "draw_hex_a"
    |>.ldDE_lbl "str_ix_lbl" |>.callLbl "draw_str_de"
    |>.emit (0xFA :: u16le wramNumIx) |>.callLbl "draw_hex_a"

private def emitDrawDetailsAndLoop (b0 : Builder) : Builder :=
  b0
    |>.emit (0x21 :: u16le (tilemapAddr 5 1))
    |>.emit (0xFA :: u16le wramVer)
    |>.emit [0xFE, 2] |>.jrC "cfg_none"
    |>.emit [0xFE, 4] |>.jrNC "cfg_none"
    |>.ldDE_lbl "str_cfg_lbl" |>.callLbl "draw_str_de"
    |>.emit (0xFA :: u16le wramCfgMask) |>.callLbl "draw_hex_a"
    |>.emit (0xFA :: u16le wramStatus) |>.emit [0xFE, 0xEE] |>.jrNZ "cfg_ok"
    |>.ldDE_lbl "str_cfg_bad" |>.callLbl "draw_str_de" |>.jr "draw_prog"
    |>.lbl "cfg_ok"
    |>.ldDE_lbl "str_cfg_len" |>.callLbl "draw_str_de"
    |>.emit (0xFA :: u16le wramCfgLen) |>.callLbl "draw_hex_a"
    |>.ldDE_lbl "str_cfg_end" |>.callLbl "draw_str_de" |>.jr "draw_prog"
    |>.lbl "cfg_none"
    |>.ldDE_lbl "str_cfg_none" |>.callLbl "draw_str_de"
    |>.lbl "draw_prog"
    |>.emit (0x21 :: u16le (tilemapAddr 7 1))
    |>.emit (0xFA :: u16le wramProgKind)
    |>.emit [0xFE, 1] |>.jrNZ "pk_n1" |>.ldDE_lbl "str_prog_sys" |>.jr "pk_draw"
    |>.lbl "pk_n1" |>.emit [0xFE, 2] |>.jrNZ "pk_n2" |>.ldDE_lbl "str_prog_spl" |>.jr "pk_draw"
    |>.lbl "pk_n2" |>.emit [0xFE, 0xFF] |>.jrNZ "pk_cust" |>.ldDE_lbl "str_prog_blk" |>.jr "pk_draw"
    |>.lbl "pk_cust" |>.ldDE_lbl "str_prog_cust"
    |>.lbl "pk_draw" |>.callLbl "draw_str_de"
    |>.emit (0x21 :: u16le (tilemapAddr 8 1))
    |>.emit (0xFA :: u16le wramProgKind)
    |>.emit [0xFE, 1] |>.jrZ "draw_amt_val"
    |>.emit [0xFE, 2] |>.jrZ "draw_amt_val"
    |>.ldDE_lbl "str_amt_na" |>.callLbl "draw_str_de" |>.jr "draw_addrs"
    |>.lbl "draw_amt_val"
    |>.callLbl "format_sol_decimal"
    |>.emit (0x21 :: u16le (tilemapAddr 8 1))
    |>.ldDE_lbl "str_amt_lbl" |>.callLbl "draw_str_de"
    |>.emit (0x11 :: u16le wramFmtBuf) |>.callLbl "draw_str_de"
    |>.emit (0xFA :: u16le wramProgKind) |>.emit [0xFE, 2] |>.jrNZ "amt_sol_sfx"
    |>.ldDE_lbl "str_tok_sfx" |>.jr "amt_sfx_go"
    |>.lbl "amt_sol_sfx" |>.ldDE_lbl "str_sol_sfx"
    |>.lbl "amt_sfx_go" |>.callLbl "draw_str_de"
    |>.lbl "draw_addrs"
    |>.emit (0x21 :: u16le (tilemapAddr 9 1))
    |>.ldDE_lbl "str_to_lbl" |>.callLbl "draw_str_de"
    |>.emit (0x21 :: u16le (tilemapAddr 10 2))
    |>.emit (0x11 :: u16le wramToAddr) |>.emit [0x06, 8] |>.callLbl "draw_hex_de_b"
    |>.emit (0x21 :: u16le (tilemapAddr 11 1))
    |>.ldDE_lbl "str_bh_lbl" |>.callLbl "draw_str_de"
    |>.emit (0x21 :: u16le (tilemapAddr 12 2))
    |>.emit (0x11 :: u16le wramBh) |>.emit [0x06, 8] |>.callLbl "draw_hex_de_b"
    |>.emit (0x21 :: u16le (tilemapAddr 14 1))
    |>.emit (0xFA :: u16le wramStatus) |>.emit [0xFE, 0xEE] |>.jrNZ "row14_ok"
    |>.ldDE_lbl "str_blocked_hint" |>.jr "row14_go"
    |>.lbl "row14_ok" |>.ldDE_lbl "str_verified_hint"
    |>.lbl "row14_go" |>.callLbl "draw_str_de"
    |>.callLbl "draw_status_row"
    |>.emit [0x3E, 0x01, 0xE0, 0xFF, 0xFB]
    |>.lbl "main_loop"
    |>.emit [0x76]
    |>.emit (0xFA :: u16le wramStatus) |>.emit [0xFE, 0x01] |>.jrNZ "main_loop"
    |>.emit [0x3E, 0x10, 0xE0, 0x00, 0xF0, 0x00, 0xF0, 0x00]
    |>.emit [0xCB, 0x47] |>.jrNZ "chk_btn_b"
    |>.emit [0x3E, 0xA1] |>.emit (0xEA :: u16le wramStatus)
    |>.callLbl "draw_status_row" |>.jr "main_loop"
    |>.lbl "chk_btn_b"
    |>.emit [0xCB, 0x4F] |>.jrNZ "main_loop"
    |>.emit [0x3E, 0xB0] |>.emit (0xEA :: u16le wramStatus)
    |>.callLbl "draw_status_row" |>.jr "main_loop"

private def emitHelpersA (b0 : Builder) : Builder :=
  b0
    |>.lbl "draw_status_row"
    |>.emit (0x21 :: u16le (tilemapAddr 16 1))
    |>.emit (0xFA :: u16le wramStatus)
    |>.emit [0xFE, 0x01] |>.jrNZ "st_nready" |>.ldDE_lbl "str_st_ready" |>.jr "st_go"
    |>.lbl "st_nready" |>.emit [0xFE, 0xA1] |>.jrNZ "st_napp" |>.ldDE_lbl "str_st_approved" |>.jr "st_go"
    |>.lbl "st_napp" |>.emit [0xFE, 0xB0] |>.jrNZ "st_inv" |>.ldDE_lbl "str_st_rejected" |>.jr "st_go"
    |>.lbl "st_inv" |>.ldDE_lbl "str_st_invalid"
    |>.lbl "st_go" |>.callLbl "draw_str_de" |>.emit [0xC9]
    |>.lbl "hl_add_32a"
    |>.emit [0x16, 0x00, 0x5F]
    |>.emit [0xCB, 0x23, 0xCB, 0x12, 0xCB, 0x23, 0xCB, 0x12]
    |>.emit [0xCB, 0x23, 0xCB, 0x12, 0xCB, 0x23, 0xCB, 0x12]
    |>.emit [0xCB, 0x23, 0xCB, 0x12, 0x19, 0xC9]
    |>.lbl "check_hl_lt_end"
    |>.emit (0xFA :: u16le (wramMsgEnd + 1)) |>.emit [0xBC, 0xD8, 0xC0]
    |>.emit (0xFA :: u16le wramMsgEnd) |>.emit [0xBD, 0xD8, 0xC0, 0x37, 0xC9]
    |>.lbl "check_hl_le_end"
    |>.emit (0xFA :: u16le (wramMsgEnd + 1)) |>.emit [0xBC, 0xD8, 0xC0]
    |>.emit (0xFA :: u16le wramMsgEnd) |>.emit [0xBD, 0xC9]
    |>.lbl "load_keys_ptr_hl"
    |>.emit (0xFA :: u16le wramKeysPtr) |>.emit [0x6F]
    |>.emit (0xFA :: u16le (wramKeysPtr + 1)) |>.emit [0x67, 0xC9]
    |>.lbl "load_data_ptr_hl"
    |>.emit (0xFA :: u16le wramDataPtr) |>.emit [0x6F]
    |>.emit (0xFA :: u16le (wramDataPtr + 1)) |>.emit [0x67, 0xC9]
    |>.lbl "copy_hl_de_b"
    |>.emit [0x2A, 0x12, 0x13, 0x05] |>.jrNZ "copy_hl_de_b" |>.emit [0xC9]
    |>.lbl "copy_to_acct1"
    |>.emit (0xFA :: u16le wramNAccts) |>.emit [0xFE, 2] |>.jrC "cta_prog"
    |>.emit (0xFA :: u16le wramAcctsPtr) |>.emit [0x6F]
    |>.emit (0xFA :: u16le (wramAcctsPtr + 1)) |>.emit [0x67]
    |>.emit [0x23, 0x7E, 0x4F]
    |>.emit (0xFA :: u16le wramNumKeys) |>.emit [0x47, 0x79, 0xB8] |>.jrNC "cta_prog"
    |>.callLbl "load_keys_ptr_hl" |>.emit [0x79] |>.callLbl "hl_add_32a" |>.jr "cta_copy"
    |>.lbl "cta_prog"
    |>.callLbl "load_keys_ptr_hl" |>.emit (0xFA :: u16le wramProgIdx) |>.callLbl "hl_add_32a"
    |>.lbl "cta_copy"
    |>.emit (0x11 :: u16le wramToAddr) |>.emit [0x06, 8] |>.jp "copy_hl_de_b"
    |>.lbl "draw_20_de"
    |>.emit [0x06, 20]
    |>.lbl "d20_l"
    |>.emit [0x1A, 0x22, 0x13, 0x05] |>.jrNZ "d20_l" |>.emit [0xC9]
    |>.lbl "draw_str_de"
    |>.emit [0x1A, 0xFE, 0xFF, 0xC8, 0x22, 0x13] |>.jr "draw_str_de"
    |>.lbl "draw_hex_a"
    |>.emit [0xF5, 0xCB, 0x37, 0xE6, 0x0F, 0x3C, 0x22]
    |>.emit [0xF1, 0xE6, 0x0F, 0x3C, 0x22, 0xC9]
    |>.lbl "draw_hex_de_b"
    |>.emit [0xC5, 0x1A, 0x13] |>.callLbl "draw_hex_a"
    |>.emit [0xC1, 0x05] |>.jrNZ "draw_hex_de_b" |>.emit [0xC9]

private def emitFormatSol (b0 : Builder) : Builder :=
  b0
    |>.lbl "format_sol_decimal"
    |>.emit (0x21 :: u16le wramAmount)
    |>.emit (0x11 :: u16le wramScratch)
    |>.emit [0x06, 8] |>.callLbl "copy_hl_de_b"
    |>.emit [0x0E, 0]
    |>.lbl "fsol_digit"
    |>.emit [0xC5]
    |>.ldDE_lbl "pow10_tbl"
    |>.emit [0x79, 0x07, 0x07, 0x07, 0x83, 0x5F, 0x30, 0x01, 0x14]
    |>.emit [0x06, 0]
    |>.lbl "fsol_sub_try"
    |>.emit [0xD5, 0xC5]
    |>.emit (0x21 :: u16le (wramScratch + 7))
    |>.emit [0x7B, 0xC6, 7, 0x5F, 0x30, 0x01, 0x14]
    |>.emit [0x0E, 8]
    |>.lbl "fsol_cmp"
    |>.emit [0x1A, 0x47, 0x7E, 0x2B, 0x1B, 0xB8]
    |>.jrC "fsol_lt"
    |>.jrNZ "fsol_ge"
    |>.emit [0x0D] |>.jrNZ "fsol_cmp"
    |>.lbl "fsol_ge"
    |>.emit [0xC1, 0xD1]
    |>.emit [0xD5, 0xC5]
    |>.emit (0x21 :: u16le wramScratch)
    |>.emit [0x0E, 8, 0xB7]
    |>.lbl "fsol_sub2"
    |>.emit [0x1A, 0x13, 0x47, 0x7E, 0x98, 0x22, 0x0D]
    |>.jrNZ "fsol_sub2"
    |>.emit [0xC1, 0xD1, 0x04]
    |>.jr "fsol_sub_try"
    |>.lbl "fsol_lt"
    |>.emit [0xC1, 0xD1, 0x78, 0x3C, 0xC1, 0x47]
    |>.emit [0x79, 0xFE, 4] |>.jrC "fsol_pos_ok" |>.emit [0x3C]
    |>.lbl "fsol_pos_ok"
    |>.emit (0x21 :: u16le wramFmtBuf)
    |>.emit [0x85, 0x6F, 0x30, 0x01, 0x24, 0x70, 0x0C, 0x79, 0xFE, 8]
    |>.jpC "fsol_digit"
    |>.emit [0x3E, 39] |>.emit (0xEA :: u16le (wramFmtBuf + 4))
    |>.emit [0x3E, 0xFF] |>.emit (0xEA :: u16le (wramFmtBuf + 9))
    |>.emit (0x21 :: u16le wramFmtBuf) |>.emit [0x06, 3]
    |>.lbl "fsol_trim"
    |>.emit [0x7E, 0xFE, 1] |>.jrNZ "fsol_done"
    |>.emit [0x36, 0, 0x23, 0x05] |>.jrNZ "fsol_trim"
    |>.lbl "fsol_done" |>.emit [0xC9]

private def emitStaticData (b0 : Builder) : Builder :=
  b0
    |>.lbl "spl_prog_id" |>.emit splTokenProgramId
    |>.lbl "pow10_tbl" |>.emit pow10Lamports
    |>.lbl "font_data" |>.emit (fontTiles.foldl (fun acc g => acc ++ g) [])
    |>.lbl "tpl_top" |>.emit ([tileTL] ++ List.replicate 18 tileH ++ [tileTR])
    |>.lbl "tpl_title" |>.emit (encodeRawRow tileV "  LEAN-GB SIGNER  " tileV)
    |>.lbl "tpl_div" |>.emit ([tileTeeL] ++ List.replicate 18 tileH ++ [tileTeeR])
    |>.lbl "tpl_bot" |>.emit ([tileBL] ++ List.replicate 18 tileH ++ [tileBR])
    |>.lbl "str_ver_leg" |>.emit (encodeStr "VER: LEGACY")
    |>.lbl "str_ver_v0" |>.emit (encodeStr "VER: V0 (ALTS)")
    |>.lbl "str_ver_v1" |>.emit (encodeStr "VER: V1 (CONFIG)")
    |>.lbl "str_ver_v2" |>.emit (encodeStr "VER: V2 PQ MLDSA")
    |>.lbl "str_ver_inv" |>.emit (encodeStr "VER: INVALID")
    |>.lbl "str_sig_lbl" |>.emit (encodeStr "SIG:")
    |>.lbl "str_k_lbl" |>.emit (encodeStr " K:")
    |>.lbl "str_ix_lbl" |>.emit (encodeStr " IX:")
    |>.lbl "str_cfg_lbl" |>.emit (encodeStr "CFG:")
    |>.lbl "str_cfg_len" |>.emit (encodeStr " LEN:")
    |>.lbl "str_cfg_end" |>.emit (encodeStr "B OK")
    |>.lbl "str_cfg_bad" |>.emit (encodeStr " BAD MASK!")
    |>.lbl "str_cfg_none" |>.emit (encodeStr "CFG: NONE")
    |>.lbl "str_prog_sys" |>.emit (encodeStr "PROG: SYS XFER")
    |>.lbl "str_prog_spl" |>.emit (encodeStr "PROG: SPL XFER")
    |>.lbl "str_prog_cust" |>.emit (encodeStr "PROG: CUSTOM PROG")
    |>.lbl "str_prog_blk" |>.emit (encodeStr "PROG: BLOCKED")
    |>.lbl "str_amt_lbl" |>.emit (encodeStr "AMT:")
    |>.lbl "str_sol_sfx" |>.emit (encodeStr " SOL")
    |>.lbl "str_tok_sfx" |>.emit (encodeStr " TOK")
    |>.lbl "str_amt_na" |>.emit (encodeStr "AMT: N/A")
    |>.lbl "str_to_lbl" |>.emit (encodeStr "TO (FIRST 8B):")
    |>.lbl "str_bh_lbl" |>.emit (encodeStr "BLOCKHASH (8B):")
    |>.lbl "str_verified_hint" |>.emit (encodeStr "LEAN 4 PROVEN ROM")
    |>.lbl "str_blocked_hint" |>.emit (encodeStr "PRESS [A] BLOCKED")
    |>.lbl "str_st_ready" |>.emit (encodeStr " [A] OK  [B] REJ")
    |>.lbl "str_st_approved" |>.emit (encodeStr " STATUS: APPROVED!")
    |>.lbl "str_st_rejected" |>.emit (encodeStr " STATUS: REJECTED!")
    |>.lbl "str_st_invalid" |>.emit (encodeStr " ERR: INVALID TX!")

def buildMainProgram : List UInt8 :=
  let b : Builder := { base := addrMain }
  let b := emitMainHeader b
  let b := emitParseLegacyV0 b
  let b := emitParseV1V2 b
  let b := emitRecognizeIx b
  let b := emitDrawFrameAndText b
  let b := emitDrawDetailsAndLoop b
  let b := emitHelpersA b
  let b := emitFormatSol b
  let b := emitStaticData b
  b.resolve

/-- Build a complete 32 KB MBC0 `.gb` cartridge embedding `txMessage` at `0x4000`. -/
def buildSignerRom (txMessage : ByteArray) : ByteArray :=
  let base := ByteArray.mk (Array.replicate romSize (0 : UInt8))
  let r1 := patchBytes base 0x0040 [0xD9]
  let r2 := patchBytes r1 0x0100 (0x00 :: 0xC3 :: u16le addrMain)
  let r3 := patchBytes r2 0x0104 nintendoLogo
  let titleBytes := "LEAN-GB SIGNER".toList.map (fun c => UInt8.ofNat c.toNat)
  let r4 := patchBytes r3 0x0134 titleBytes
  let r5 := patchBytes r4 0x0147 [0x00, 0x00, 0x00]
  let r6 := patchBytes r5 addrVersionDispatch emitVersionDispatch
  let r7 := patchBytes r6 addrConfigMaskCheck emitConfigMaskCheck
  let r8 := patchBytes r7 addrCompactU16 emitCompactU16
  let r9 := patchBytes r8 addrMain buildMainProgram
  let len := min txMessage.size (romSize - addrTxPayload)
  let r10 := patchBytes r9 addrTxLen (u16le len)
  let r11 := patchByteArray r10 addrTxPayload (txMessage.extract 0 len)
  finalizeHeader (normalizeRomSize r11)

end LeanGB.SignerRom
