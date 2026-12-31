import LeanGB.Lr35902
import LeanGB.SolanaTx
import LeanGB.Sha512Rom
import LeanGB.Field25519Rom
import LeanGB.Ed25519Tables
import LeanGB.Ed25519SignRom
import LeanGB.ScrubRom

namespace LeanGB.SignerRom

open LeanGB.Lr35902
open LeanGB.SolanaTx
open LeanGB.Sha512Rom
open LeanGB.Field25519Rom
open LeanGB.Ed25519Tables
open LeanGB.Ed25519SignRom
open LeanGB.ScrubRom

/-! ## Fixed ROM addresses for formally verified LR35902 subroutines -/

def addrVersionDispatch : Nat := 0x0160
def addrConfigMaskCheck : Nat := 0x0180
def addrCheckedAdvance  : Nat := 0x01C0
def addrCheckExactEnd   : Nat := 0x01E0
def addrCompactU16      : Nat := 0x0200
def addrApprovalGate    : Nat := 0x0260
-- addrScrubRam (0x02A0) and the keyless/entropy/scrub WRAM bytes come from LeanGB.ScrubRom.
def addrMain            : Nat := 0x0300
def addrMultiLens       : Nat := 0x3FB0  -- 4 x u16 LE slot lengths (slots 0..3 at 0x4000+k*0x400)
def addrMultiMagic      : Nat := 0x3FB8  -- "M4" (0x4D, 0x34) enables 4-in-1 multi-tx ROM mode
def addrWalletSeed      : Nat := 0x3FBC
def addrWalletPubkey    : Nat := 0x3FDC
def addrTxLen           : Nat := 0x3FFE
def addrTxPayload       : Nat := 0x4000
def maxTxPayloadLen     : Nat := 0x1000  -- 4,096 B (0x4000..0x4FFF); 0x5000..0x7FFF holds Ed25519 comb table

/-- RFC 8032 Ed25519 test vector 1 seed (public test key, never holds real funds). -/
def defaultWalletSeed : ByteArray :=
  ByteArray.mk #[
    0x9d, 0x61, 0xb1, 0x9d, 0xef, 0xfd, 0x5a, 0x60,
    0xba, 0x84, 0x4a, 0xf4, 0x92, 0xec, 0x2c, 0xc4,
    0x44, 0x49, 0xc5, 0x69, 0x7b, 0x32, 0x69, 0x19,
    0x70, 0x3b, 0xac, 0x03, 0x1c, 0xae, 0x7f, 0x60
  ]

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
  0x2A, 0x47, 0x2A, 0xB6, 0x23, 0xB6, 0x23,
  0x20, 0x2D,
  0x78, 0xE6, 0xE0,
  0x20, 0x28,
  0x0E, 0x00,
  0x78, 0xE6, 0x03,
  0x28, 0x06,
  0xFE, 0x03,
  0x20, 0x1D,
  0x0E, 0x08,
  0xCB, 0x50,
  0x28, 0x04,
  0x79, 0xC6, 0x04, 0x4F,
  0xCB, 0x58,
  0x28, 0x04,
  0x79, 0xC6, 0x04, 0x4F,
  0xCB, 0x60,
  0x28, 0x04,
  0x79, 0xC6, 0x04, 0x4F,
  0x79, 0xB7, 0xC9,
  0x3E, 0xFF, 0x37, 0xC9
]

/-- `HL + BC <= DE` with zero 16-bit wraparound.
Valid: `Carry=0`, `HL := HL + BC`. Invalid: `Carry=1`, `HL` unchanged. (21 bytes) -/
def emitCheckedAdvance : List UInt8 := [
  0x09,        -- ADD HL, BC
  0x38, 0x10,  -- JR C, fail
  0x7C, 0xBA,  -- LD A, H ; CP D
  0x38, 0x0A,  -- JR C, ok
  0x20, 0x0A,  -- JR NZ, fail
  0x7D, 0xBB,  -- LD A, L ; CP E
  0x28, 0x04,  -- JR Z, ok
  0x38, 0x02,  -- JR C, ok
  0x18, 0x02,  -- JR fail
  0xB7, 0xC9,  -- ok: OR A ; RET
  0x37, 0xC9   -- fail: SCF ; RET
]

/-- `HL == DE` -> `Carry=0`, else `Carry=1`. (12 bytes) -/
def emitCheckExactEnd : List UInt8 := [
  0x7C, 0xBA,  -- LD A, H ; CP D
  0x20, 0x06,  -- JR NZ, fail
  0x7D, 0xBB,  -- LD A, L ; CP E
  0x20, 0x02,  -- JR NZ, fail
  0xB7, 0xC9,  -- OR A ; RET
  0x37, 0xC9   -- fail: SCF ; RET
]

/-- Decodes canonical 1-, 2-, or 3-byte Solana `compact-u16` at `(HL)` bounded by `DE`.
Valid: `Carry=0`, value in `BC`, `HL` advanced by 1/2/3.
Invalid (truncation, overlong `b1==0`, `b2==0`, `b2>=4`): `Carry=1`, `BC=0xFFFF`. (91 bytes) -/
def emitCompactU16 : List UInt8 := [
  0x7C, 0xBA, 0x38, 0x06, 0x20, 0x50, 0x7D, 0xBB, 0x30, 0x4C,
  0x2A, 0xCB, 0x7F, 0x20, 0x05, 0x4F, 0x06, 0x00, 0xB7, 0xC9,
  0xE6, 0x7F, 0x4F,
  0x7C, 0xBA, 0x38, 0x06, 0x20, 0x39, 0x7D, 0xBB, 0x30, 0x35,
  0x2A, 0xB7, 0x28, 0x31, 0xCB, 0x7F, 0x20, 0x0A,
  0x47, 0x0F, 0xE6, 0x80, 0xB1, 0x4F, 0xCB, 0x38, 0xB7, 0xC9,
  0x47, 0x0F, 0xE6, 0x80, 0xB1, 0x4F, 0x78, 0xE6, 0x7F, 0xCB, 0x3F, 0x47,
  0x7C, 0xBA, 0x38, 0x06, 0x20, 0x11, 0x7D, 0xBB, 0x30, 0x0D,
  0x2A, 0xB7, 0x28, 0x09, 0xFE, 0x04, 0x30, 0x05, 0x0F, 0x0F, 0xB0, 0x47, 0xC9,
  0x01, 0xFF, 0xFF, 0x37, 0xC9
]

/-- Multi-page approval gate. Reads WRAM `0xC000` status, `0xC048` walletIsSigner,
`0xC004` numIx, `0xC049` curPage, `0xC04A` maxViewed.
`Carry=0` iff `status == 0x01 ∧ walletIsSigner == 1 ∧ numIx > 0 ∧
curPage == numIx - 1 ∧ maxViewed == numIx - 1`. (38 bytes) -/
def emitApprovalGate : List UInt8 := [
  0xFA, 0x00, 0xC0, 0xFE, 0x01, 0x20, 0x1D,
  0xFA, 0x48, 0xC0, 0xFE, 0x01, 0x20, 0x16,
  0xFA, 0x04, 0xC0, 0xB7, 0x28, 0x10,
  0x47, 0x05,
  0xFA, 0x49, 0xC0, 0xB8, 0x20, 0x08,
  0xFA, 0x4A, 0xC0, 0xB8, 0x20, 0x02,
  0xB7, 0xC9,
  0x37, 0xC9
]

/-! ## WRAM Layout (0xC000..0xC53F; 0xC100..0xC13F & 0xC540..0xDF7F reserved for Step 2) -/

def wramStatus         : Nat := 0xC000
def wramVer            : Nat := 0xC001
def wramNumSigs        : Nat := 0xC002
def wramNumKeys        : Nat := 0xC003
def wramNumIx          : Nat := 0xC004
def wramProgKind       : Nat := 0xC005
def wramCfgMask        : Nat := 0xC006
def wramCfgLen         : Nat := 0xC007
def wramAmount         : Nat := 0xC008  -- 8 bytes u64 LE (active page)
def wramToAddr         : Nat := 0xC010  -- 8 bytes (active page)
def wramBh             : Nat := 0xC018  -- 8 bytes
def wramScratch        : Nat := 0xC020  -- 8 bytes (decimal formatter scratch)
def wramMsgEnd         : Nat := 0xC028  -- 2 bytes u16 LE
def wramKeysPtr        : Nat := 0xC02A  -- 2 bytes u16 LE
def wramCursor         : Nat := 0xC02C  -- 2 bytes u16 LE
def wramIxHdrCur       : Nat := 0xC02E  -- 2 bytes u16 LE (V1/V2 ix header cursor)
def wramFmtBuf         : Nat := 0xC034  -- 12 bytes
def wramNumStatic      : Nat := 0xC040  -- 1 byte
def wramNumAlt         : Nat := 0xC041  -- 1 byte
def wramTotalKeys      : Nat := 0xC042  -- 2 bytes u16 LE (1..256)
def wramNumRoSigned    : Nat := 0xC044  -- 1 byte
def wramNumRoUnsigned  : Nat := 0xC045  -- 1 byte
def wramCurIx          : Nat := 0xC046  -- 1 byte
def wramAltRem         : Nat := 0xC047  -- 1 byte
def wramWalletIsSigner : Nat := 0xC048  -- 1 byte
def wramCurPage        : Nat := 0xC049  -- 1 byte
def wramMaxViewed      : Nat := 0xC04A  -- 1 byte
def wramHasDanger      : Nat := 0xC04B  -- 1 byte (sticky)
def wramHasWarn        : Nat := 0xC04C  -- 1 byte (sticky)
def wramActiveIxKind   : Nat := 0xC04D  -- 1 byte
def wramAltBadge       : Nat := 0xC04E  -- 1 byte (active page)
def wramActiveAltIdx   : Nat := 0xC04F  -- 1 byte (active page)
-- Parser scratch relocated to 0xC0A0..0xC0AE so 0xC050..0xC053 hold the
-- shared keyless/entropy/scrub state (see ScrubRom).
def wramIxProgIdx      : Nat := 0xC0A0  -- 1 byte
def wramIxNAccts       : Nat := 0xC0A1  -- 1 byte
def wramIxAcctsPtr     : Nat := 0xC0A2  -- 2 bytes u16 LE
def wramIxDataOff      : Nat := 0xC0A4  -- 2 bytes u16 LE
def wramIxDataLen      : Nat := 0xC0A6  -- 2 bytes u16 LE
def wramIxProgPtr      : Nat := 0xC0A8  -- 2 bytes u16 LE
def wramIxKind         : Nat := 0xC0AA  -- 1 byte
def wramIxProgKind     : Nat := 0xC0AB  -- 1 byte
def wramIxRisk         : Nat := 0xC0AC  -- 1 byte
def wramIxAltBadge     : Nat := 0xC0AD  -- 1 byte
def wramIxAltIdx       : Nat := 0xC0AE  -- 1 byte
def wramActiveRisk     : Nat := 0xC05F  -- 1 byte
def edPassBuf          : Nat := 0xCE40  -- 16 B keyless passphrase buffer (scrubbed range)
def wramIxAmount       : Nat := 0xC060  -- 8 bytes
def wramIxTo8          : Nat := 0xC068  -- 8 bytes
def wramIxProgId8      : Nat := 0xC070  -- 8 bytes
def wramActiveDataOff  : Nat := 0xC078  -- 2 bytes u16 LE
def wramActiveDataLen  : Nat := 0xC07A  -- 2 bytes u16 LE
def wramActiveProgId8  : Nat := 0xC07C  -- 8 bytes (0xC07C..0xC083)
def wramPrevPad        : Nat := 0xC084  -- 1 byte (rising-edge joypad debounce)
def wramTxBase         : Nat := 0xC086  -- 2 bytes u16 LE (active tx start in ROM: 0x4000+slot*0x400)
def wramTxLen          : Nat := 0xC088  -- 2 bytes u16 LE (active tx length)

/-- 16 x 64-byte instruction summary slots at `0xC140..0xC53F`. -/
def ixSlotBase : Nat := 0xC140
def ixSlotSize : Nat := 64

/-! ## Crisp 8x8 1bpp Bitmap Font -/

private def parseGlyphRow (s : String) : UInt8 :=
  Id.run do
    let mut v : UInt8 := 0
    for c in s.toList do
      v := (v <<< 1) ||| (if c == '#' then 1 else 0)
    return v

private def mkGlyph (rows : List String) : List UInt8 :=
  rows.map parseGlyphRow

def fontTiles : List (List UInt8) := [
  mkGlyph ["........","........","........","........","........","........","........","........"],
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
  mkGlyph ["........","...##...","...##...","........","...##...","...##...","........","........"],
  mkGlyph ["........","........","........",".######.","........","........","........","........"],
  mkGlyph ["........","........","........","........","........","...##...","...##...","........"],
  mkGlyph ["...###..","..##....","..##....","..##....","..##....","..##....","...###..","........"],
  mkGlyph ["..###...","...##...","...##...","...##...","...##...","...##...","..###...","........"],
  mkGlyph ["..####..","..##....","..##....","..##....","..##....","..##....","..####..","........"],
  mkGlyph ["..####..","....##..","....##..","....##..","....##..","....##..","..####..","........"],
  mkGlyph ["...##...","...##...","...##...","...##...","...##...","........","...##...","........"],
  mkGlyph [".....##.","....##..","...##...","...##...","..##....",".##.....","##......","........"],
  mkGlyph ["........","........","...#####","..##....","..##....","..##....","..##....","..##...."],
  mkGlyph ["........","........","#####...","....##..","....##..","....##..","....##..","....##.."],
  mkGlyph ["..##....","..##....","..##....","..##....","..##....","...#####","........","........"],
  mkGlyph ["....##..","....##..","....##..","....##..","....##..","#####...","........","........"],
  mkGlyph ["........","........","........","........","########","........","........","........"],
  mkGlyph ["...##...","...##...","...##...","...##...","...##...","...##...","...##...","...##..."],
  mkGlyph ["..##....","..##....","..######","..##....","..##....","..##....","..##....","..##...."],
  mkGlyph ["....##..","....##..","######..","....##..","....##..","....##..","....##..","....##.."],
  mkGlyph [".##.....","..##....","...##...","....##..","...##...","..##....",".##.....","........"], -- 54: '>'
  mkGlyph ["..##.##.","..##.##.",".#######","..##.##.",".#######","..##.##.","..##.##.","........"], -- 55: '#'
  mkGlyph ["........","........","...##...","##.##.##","...##...","........","........","........"], -- 56: '*'
  mkGlyph ["........","........","........","........","........","........","#######.","........"]  -- 57: '_'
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
  else if c == '>' then 54
  else if c == '#' then 55
  else if c == '*' then 56
  else if c == '_' then 57
  else 0

def encodeStr (s : String) : List UInt8 :=
  (s.toList.map charToTile) ++ [0xFF]

def encodeInvStr (s : String) : List UInt8 :=
  (s.toList.map (fun c => charToTile c + 64)) ++ [0xFF]

def encodeRawRow (l : UInt8) (inner : String) (r : UInt8) : List UInt8 :=
  [l] ++ (inner.toList.map charToTile) ++ [r]

def encodeInvRow (inner : String) : List UInt8 :=
  inner.toList.map (fun c => charToTile c + 64)

def tilemapAddr (row col : Nat) : Nat :=
  0x9800 + row * 32 + col

/-- 8-byte LE powers of 10 from 10^12 down to 10^5. -/
def pow10Lamports : List UInt8 :=
  let vals : List UInt64 := [
    1000000000000, 100000000000, 10000000000, 1000000000,
    100000000, 10000000, 1000000, 100000
  ]
  vals.foldl (fun acc v =>
    let bytes := (List.range 8).map (fun i => UInt8.ofNat ((v.toNat >>> (i * 8)) &&& 0xFF))
    acc ++ bytes) []

/-! ## Complete Clear-Signer Main Program Builder (at 0x0300) -/

private def ldDE (addr : Nat) (b : Builder) : Builder :=
  b.emit (0xFA :: u16le addr) |>.emit [0x5F] |>.emit (0xFA :: u16le (addr + 1)) |>.emit [0x57]

private def ldHL (addr : Nat) (b : Builder) : Builder :=
  b.emit (0xFA :: u16le addr) |>.emit [0x6F] |>.emit (0xFA :: u16le (addr + 1)) |>.emit [0x67]

private def stHL (addr : Nat) (b : Builder) : Builder :=
  b.emit [0x7D] |>.emit (0xEA :: u16le addr) |>.emit [0x7C] |>.emit (0xEA :: u16le (addr + 1))

private def ldBC (addr : Nat) (b : Builder) : Builder :=
  b.emit (0xFA :: u16le addr) |>.emit [0x4F] |>.emit (0xFA :: u16le (addr + 1)) |>.emit [0x47]

private def stBC (addr : Nat) (b : Builder) : Builder :=
  b.emit [0x79] |>.emit (0xEA :: u16le addr) |>.emit [0x78] |>.emit (0xEA :: u16le (addr + 1))

/-- Boot (ModRetro Chromatic / GBC 8.38 MHz double-speed + GBC palette + DMG fallback),
clear WRAM 0xC000..0xC084, validate txLen (4..4096), compute wramMsgEnd,
and dispatch transaction version via `addrVersionDispatch`. -/
private def emitMainHeader (b0 : Builder) : Builder :=
  b0
    |>.emit [0xF3]                            -- DI
    |>.emit (0x31 :: u16le 0xDFFE)            -- SP in WRAM (keeps HRAM 0xFF80..0xFFFE free!)
    |>.emit [0xAF, 0xE0, 0x40]                -- LCDC = 0x00 (LCD off during boot VBlank for safe VRAM writes)
    -- GBC / ModRetro Chromatic hardware init (detected via KEY1 0xFF4D != 0xFF)
    |>.emit [0xF0, 0x4D, 0xFE, 0xFF]
    |>.jrZ "boot_dmg"
    |>.emit [0xCB, 0x7F]                      -- BIT 7, A (already double-speed?)
    |>.jrNZ "boot_cgb_pal"
    |>.emit [0x3E, 0x01, 0xE0, 0x4D]          -- arm KEY1 speed switch
    |>.emit [0x3E, 0x30, 0xE0, 0x00]          -- JOYP deselect
    |>.emit [0x10, 0x00]                      -- STOP -> 8.38 MHz double-speed!
    |>.lbl "boot_cgb_pal"
    -- Set GBC BG Palette 0 (auto-increment 0x80 -> ModRetro Chromatic obsidian + lavender + white)
    -- Color 0: #101018 (0x0C42), Color 1: #3B3452 (0x28C7), Color 2: #8763C1 (0x6191), Color 3: #F4F2FA (0x7FDE)
    |>.emit [0x3E, 0x80, 0xE0, 0x68]
    |>.emit [0x3E, 0x42, 0xE0, 0x69, 0x3E, 0x0C, 0xE0, 0x69]
    |>.emit [0x3E, 0xC7, 0xE0, 0x69, 0x3E, 0x28, 0xE0, 0x69]
    |>.emit [0x3E, 0x91, 0xE0, 0x69, 0x3E, 0x61, 0xE0, 0x69]
    |>.emit [0x3E, 0xDE, 0xE0, 0x69, 0x3E, 0x7F, 0xE0, 0x69]
    |>.lbl "boot_dmg"
    |>.emit [0x3E, 0xE4, 0xE0, 0x47]          -- DMG BGP = 0xE4
    |>.emit [0xAF, 0xE0, 0x42, 0xE0, 0x43]    -- SCY = 0, SCX = 0
    -- Clear WRAM 0xC000..0xC089 (138 bytes)
    |>.emit (0x21 :: u16le wramStatus)
    |>.emit [0x06, 138, 0xAF]
    |>.lbl "clr_wram"
    |>.emit [0x22, 0x05]
    |>.jrNZ "clr_wram"
    |>.emit [0x3E, 0xFF]
    |>.emit (0xEA :: u16le wramVer)
    |>.emit (0xEA :: u16le wramProgKind)
    -- Boot entropy seed = DIV ^ LY ^ 0x5A; clear scrub/pass counters; detect stateless ROM
    |>.emit [0xF0, 0x04, 0x47]                -- A = DIV; B = DIV
    |>.emit [0xF0, 0x44, 0xA8, 0xEE, 0x5A]    -- A = LY; XOR B; XOR 0x5A
    |>.emit (0xEA :: u16le wramEntropySeed)
    |>.emit [0xAF]
    |>.emit (0xEA :: u16le wramScrubRounds)
    |>.emit (0xEA :: u16le wramPassLen)
    -- wramKeyMode = 1 iff all 32 bytes of addrWalletSeed are zero (stateless keyless ROM)
    |>.emit (0x21 :: u16le addrWalletSeed)
    |>.emit [0x06, 32, 0xAF]
    |>.lbl "boot_seed_lp"
    |>.emit [0xB6, 0x23, 0x05]
    |>.jrNZ "boot_seed_lp"
    |>.emit [0xB7]                            -- OR A (A still holds OR of all 32 bytes)
    |>.jrNZ "boot_seed_nz"
    |>.emit [0x3E, 0x01]
    |>.jr "boot_seed_st"
    |>.lbl "boot_seed_nz"
    |>.emit [0xAF]
    |>.lbl "boot_seed_st"
    |>.emit (0xEA :: u16le wramKeyMode)
    -- Default single-tx slot: txBase = 0x4000, txLen = *(u16*)0x3FFE
    |>.emit (0x21 :: u16le addrTxPayload)
    |> stHL wramTxBase
    |>.emit (0x21 :: u16le addrTxLen)
    |>.emit [0x2A, 0x5F, 0x7E, 0x57]          -- DE = txLen
    -- Optional 4-in-1 multi-tx ROM mode ("M4" at 0x3FB8): D-pad selects slot 0..3 at 0x4000 + slot*0x400
    |>.emit (0xFA :: u16le addrMultiMagic)
    |>.emit [0xFE, 0x4D] |>.jrNZ "slot_done"
    |>.emit (0xFA :: u16le (addrMultiMagic + 1))
    |>.emit [0xFE, 0x34] |>.jrNZ "slot_done"
    -- Read D-pad (active-high low nibble: b0=R->slot1, b1=L->slot2, b2=U->slot3, else slot0)
    |>.emit [0x3E, 0x20, 0xE0, 0x00, 0xF0, 0x00, 0xF0, 0x00, 0x2F, 0xE6, 0x0F]
    |>.emit [0x06, 0]                         -- B = slot (0..3)
    |>.emit [0xCB, 0x47] |>.jrZ "ms_chk2" |>.emit [0x06, 1] |>.jr "ms_apply"
    |>.lbl "ms_chk2"
    |>.emit [0xCB, 0x4F] |>.jrZ "ms_chk3" |>.emit [0x06, 2] |>.jr "ms_apply"
    |>.lbl "ms_chk3"
    |>.emit [0xCB, 0x57] |>.jrZ "ms_apply" |>.emit [0x06, 3]
    |>.lbl "ms_apply"
    -- txBase = 0x4000 + (B << 10) -> H = 0x40 + B*4, L = 0
    |>.emit [0x78, 0x87, 0x87, 0xC6, 0x40, 0x67, 0x2E, 0x00]
    |> stHL wramTxBase
    -- DE = *(u16*)(addrMultiLens + B*2)
    |>.emit [0x78, 0x87]                      -- A = B*2
    |>.emit (0x21 :: u16le addrMultiLens)
    |>.emit [0x85, 0x6F, 0x30, 0x01, 0x24]    -- HL += A
    |>.emit [0x2A, 0x5F, 0x7E, 0x57]          -- DE = slot len
    |>.lbl "slot_done"
    -- Save DE into wramTxLen; require 4 <= txLen <= 0x1000 (4,096 B)
    |>.emit [0x7B] |>.emit (0xEA :: u16le wramTxLen)
    |>.emit [0x7A] |>.emit (0xEA :: u16le (wramTxLen + 1))
    |>.emit [0x7A, 0xB7]                      -- hi == 0?
    |>.jrNZ "len_hi_nz"
    |>.emit [0x7B, 0xFE, 4]                   -- lo < 4?
    |>.jpC "mark_invalid"
    |>.jr "len_ok"
    |>.lbl "len_hi_nz"
    |>.emit [0x7A, 0xFE, 0x10]
    |>.jrC "len_ok"
    |>.jpNZ "mark_invalid"
    |>.emit [0x7B, 0xB7]
    |>.jpNZ "mark_invalid"
    |>.lbl "len_ok"
    -- wramMsgEnd = wramTxBase + DE
    |> ldHL wramTxBase
    |>.emit [0x19]                            -- HL = txBase + DE
    |> stHL wramMsgEnd
    -- Classify version via verified routine @ 0x0160
    |> ldHL wramTxBase
    |>.emit [0x7E]                            -- A = *(wramTxBase)
    |>.callAddr addrVersionDispatch
    |>.jpC "mark_invalid"
    |>.emit (0xEA :: u16le wramVer)
    |>.emit [0xFE, 0x02]
    |>.jpNC "parse_v1v2"

/-- Parse Legacy (ver=0) and V0 (ver=1) headers, static keys, blockhash, and numIx. -/
private def emitParseLegacyV0 (b0 : Builder) : Builder :=
  b0
    |> ldHL wramTxBase
    |>.emit (0xFA :: u16le wramVer)
    |>.emit [0xFE, 1]
    |>.jrNZ "leg_hdr"
    |>.emit [0x23]                            -- skip 0x80 prefix for V0
    |>.lbl "leg_hdr"
    -- CheckedAdvance 3 bytes for header (numReqSigs, numRoSigned, numRoUnsigned)
    |>.emit [0x01, 3, 0]
    |> ldDE wramMsgEnd
    |>.emit [0xE5]                            -- save hdr start
    |>.callAddr addrCheckedAdvance
    |>.jpC "pop_invalid"
    |>.emit [0xE1]                            -- HL = hdr start (known +3 <= msgEnd)
    |>.emit [0x2A]                            -- A = numReqSigs, HL++
    |>.emit (0xEA :: u16le wramNumSigs)
    |>.emit [0xB7]                            -- numReqSigs == 0 -> invalid
    |>.jpZ "mark_invalid"
    |>.emit [0x47]                            -- B = numReqSigs
    |>.emit [0x2A]                            -- A = numRoSigned, HL++
    |>.emit (0xEA :: u16le wramNumRoSigned)
    |>.emit [0x5F]                            -- E = numRoSigned
    |>.emit [0x78, 0xBB]                      -- CP numReqSigs, numRoSigned (C iff numReqSigs < numRoSigned)
    |>.jpC "mark_invalid"
    |>.emit [0x2A]                            -- A = numRoUnsigned, HL++
    |>.emit (0xEA :: u16le wramNumRoUnsigned)
    -- Decode compact-u16 numStaticKeys (require 1..255)
    |> ldDE wramMsgEnd
    |>.callAddr addrCompactU16
    |>.jpC "mark_invalid"
    |>.emit [0x78, 0xB7]                      -- hi != 0 -> invalid (>255)
    |>.jpNZ "mark_invalid"
    |>.emit [0x79, 0xB7]                      -- lo == 0 -> invalid
    |>.jpZ "mark_invalid"
    |>.emit [0x79]
    |>.emit (0xEA :: u16le wramNumStatic)
    |>.emit (0xEA :: u16le wramNumKeys)
    |>.emit (0xEA :: u16le wramTotalKeys)     -- totalKeys = numStatic (hi=0)
    -- Check numReqSigs + numRoUnsigned <= numStatic (no 8-bit overflow)
    |>.emit (0xFA :: u16le wramNumSigs)
    |>.emit [0x47]
    |>.emit (0xFA :: u16le wramNumRoUnsigned)
    |>.emit [0x80]                            -- A = numSigs + numRoUnsigned
    |>.jpC "mark_invalid"                     -- overflow > 255 > numStatic
    |>.emit [0x47]                            -- B = sum
    |>.emit (0xFA :: u16le wramNumStatic)
    |>.emit [0xB8]                            -- numStatic < sum -> Carry
    |>.jpC "mark_invalid"
    -- Save keysPtr = HL; advance by numStatic * 32 via addrCheckedAdvance
    |> stHL wramKeysPtr
    |>.emit [0xE5]                            -- save HL = keysPtr
    |>.emit (0xFA :: u16le wramNumStatic)
    |>.emit [0x6F, 0x26, 0x00]                -- HL = numStatic
    |>.emit [0x29, 0x29, 0x29, 0x29, 0x29]    -- HL = numStatic * 32
    |>.emit [0x44, 0x4D]                      -- BC = numStatic * 32
    |>.emit [0xE1]                            -- HL = keysPtr
    |> ldDE wramMsgEnd
    |>.callAddr addrCheckedAdvance
    |>.jpC "mark_invalid"
    -- HL now points to 32-byte blockhash; check +32 <= msgEnd, copy 8B to wramBh
    |>.emit [0xE5]                            -- save bhPtr
    |>.emit [0x01, 32, 0]
    |> ldDE wramMsgEnd
    |>.callAddr addrCheckedAdvance
    |>.jpC "pop_invalid"
    |> stHL wramCursor                        -- save cursor after blockhash
    |>.emit [0xE1]                            -- HL = bhPtr
    |>.emit (0x11 :: u16le wramBh)
    |>.emit [0x06, 8]
    |>.callLbl "copy_hl_de_b"
    -- Decode compact-u16 numIx (require 1..16)
    |> ldHL wramCursor
    |> ldDE wramMsgEnd
    |>.callAddr addrCompactU16
    |>.jpC "mark_invalid"
    |>.emit [0x78, 0xB7]
    |>.jpNZ "mark_invalid"
    |>.emit [0x79, 0xB7]
    |>.jpZ "mark_invalid"
    |>.emit [0x79, 0xFE, 17]                  -- numIx < 17
    |>.jpNC "mark_invalid"
    |>.emit [0x79]
    |>.emit (0xEA :: u16le wramNumIx)
    |> stHL wramCursor                        -- cursor at first instruction
    |>.jp "check_wallet"

    -- Parse V1 (0x81) and V2 PQ (0x82) header, configMask, blockhash, keys, cfgVals, ixHeaders
    |>.lbl "parse_v1v2"
    -- Require txLen >= 42
    |>.emit (0xFA :: u16le (wramTxLen + 1))
    |>.emit [0xB7]
    |>.jrNZ "v12_len_ok"
    |>.emit (0xFA :: u16le wramTxLen)
    |>.emit [0xFE, 42]
    |>.jpC "mark_invalid"
    |>.lbl "v12_len_ok"
    |> ldHL wramTxBase
    |>.emit [0x23]                            -- HL = txBase + 1
    |>.emit [0x2A]                            -- numReqSigs
    |>.emit (0xEA :: u16le wramNumSigs)
    |>.emit [0xB7]
    |>.jpZ "mark_invalid"
    |>.emit [0x47]
    |>.emit [0x2A]                            -- numRoSigned
    |>.emit (0xEA :: u16le wramNumRoSigned)
    |>.emit [0x5F]
    |>.emit [0x78, 0xBB]                      -- numReqSigs < numRoSigned?
    |>.jpC "mark_invalid"
    |>.emit [0x2A]                            -- numRoUnsigned
    |>.emit (0xEA :: u16le wramNumRoUnsigned)
    -- Validate 4-byte configMask at txBase + 4 via verified routine @ 0x0180
    |>.emit [0x7E]                            -- m0 = (HL)
    |>.emit (0xEA :: u16le wramCfgMask)
    |>.callAddr addrConfigMaskCheck
    |>.jpC "mark_invalid"
    |>.emit (0xEA :: u16le wramCfgLen)
    -- HL now at txBase + 8 (blockhash); copy 8 bytes to wramBh (advances HL to txBase + 16)
    |>.emit (0x11 :: u16le wramBh)
    |>.emit [0x06, 8]
    |>.callLbl "copy_hl_de_b"
    -- Advance HL + 24 -> txBase + 40 (numIx), +41 (numKeys), +42 (keysPtr)
    |>.emit [0x11, 24, 0, 0x19]
    |>.emit [0x2A]                            -- numIx at +40
    |>.emit [0xB7]
    |>.jpZ "mark_invalid"
    |>.emit [0xFE, 17]
    |>.jpNC "mark_invalid"
    |>.emit (0xEA :: u16le wramNumIx)
    |>.emit [0x2A]                            -- numKeys at +41
    |>.emit [0xB7]
    |>.jpZ "mark_invalid"
    |>.emit (0xEA :: u16le wramNumStatic)
    |>.emit (0xEA :: u16le wramNumKeys)
    |>.emit (0xEA :: u16le wramTotalKeys)
    -- HL is now keysPtr = txBase + 42! Save it before checking counts
    |> stHL wramKeysPtr
    -- Check numReqSigs + numRoUnsigned <= numStatic
    |>.emit (0xFA :: u16le wramNumSigs)
    |>.emit [0x47]
    |>.emit (0xFA :: u16le wramNumRoUnsigned)
    |>.emit [0x80]
    |>.jpC "mark_invalid"
    |>.emit [0x47]
    |>.emit (0xFA :: u16le wramNumStatic)
    |>.emit [0xB8]
    |>.jpC "mark_invalid"
    -- Advance by numStatic * 32
    |> ldHL wramKeysPtr
    |>.emit [0xE5]
    |>.emit (0xFA :: u16le wramNumStatic)
    |>.emit [0x6F, 0x26, 0x00]
    |>.emit [0x29, 0x29, 0x29, 0x29, 0x29]
    |>.emit [0x44, 0x4D]                      -- BC = numStatic * 32
    |>.emit [0xE1]                            -- HL = keysPtr
    |> ldDE wramMsgEnd
    |>.callAddr addrCheckedAdvance
    |>.jpC "mark_invalid"
    -- Advance by cfgLen
    |>.emit (0xFA :: u16le wramCfgLen)
    |>.emit [0x4F, 0x06, 0x00]                -- BC = cfgLen
    |> ldDE wramMsgEnd
    |>.callAddr addrCheckedAdvance
    |>.jpC "mark_invalid"
    -- HL now points to ixHeaders (numIx * 4 bytes)
    |> stHL wramIxHdrCur
    |>.emit [0xE5]
    |>.emit (0xFA :: u16le wramNumIx)
    |>.emit [0x6F, 0x26, 0x00]
    |>.emit [0x29, 0x29]                      -- HL = numIx * 4
    |>.emit [0x44, 0x4D]                      -- BC = numIx * 4
    |>.emit [0xE1]                            -- HL = ixHdrStart
    |> ldDE wramMsgEnd
    |>.callAddr addrCheckedAdvance
    |>.jpC "mark_invalid"
    |> stHL wramCursor                        -- cursor at first ix payload
    |>.jp "check_wallet"

/-- Check if walletPubkey matches ANY required signer key in keys[0..numSigs-1],
then parse all `numIx` instructions, V0 ALTs, exact end, and all account indices. -/
private def emitWalletAndParseLoop (b0 : Builder) : Builder :=
  b0
    |>.lbl "check_wallet"
    |> ldHL wramKeysPtr
    |>.emit (0xFA :: u16le wramNumSigs)
    |>.emit [0x4F]                            -- C = remaining signer keys
    |>.lbl "wal_loop"
    |>.emit [0xC5, 0xE5]                      -- push BC, HL
    |>.emit (0x11 :: u16le addrWalletPubkey)
    |>.emit [0x06, 32]
    |>.callLbl "cmp_hl_de_b"
    |>.emit [0xE1, 0xC1]                      -- pop HL, BC
    |>.jrNC "wal_found"
    |>.emit [0x11, 32, 0, 0x19]               -- HL += 32
    |>.emit [0x0D]                            -- DEC C
    |>.jrNZ "wal_loop"
    |>.emit [0xAF]                            -- not found -> 0
    |>.jr "wal_store"
    |>.lbl "wal_found"
    |>.emit [0x3E, 0x01]
    |>.lbl "wal_store"
    |>.emit (0xEA :: u16le wramWalletIsSigner)

    -- Loop ix = 0 .. numIx - 1
    |>.emit [0xAF]
    |>.emit (0xEA :: u16le wramCurIx)
    |>.lbl "ix_loop"
    |>.emit (0xFA :: u16le wramCurIx)
    |>.emit [0x47]
    |>.emit (0xFA :: u16le wramNumIx)
    |>.emit [0xB8]
    |>.jpZ "after_ix"
    -- Dispatch Legacy/V0 vs V1/V2 instruction framing
    |>.emit (0xFA :: u16le wramVer)
    |>.emit [0xFE, 0x02]
    |>.jpNC "ix_v12"

    -- Legacy / V0 instruction: progIdx[1], compact(nAccts), accts[nAccts], compact(dLen), data[dLen]
    |> ldHL wramCursor
    |>.emit [0x01, 1, 0]
    |> ldDE wramMsgEnd
    |>.emit [0xE5]
    |>.callAddr addrCheckedAdvance
    |>.jpC "pop_invalid"
    |>.emit [0xE1]
    |>.emit [0x2A]                            -- A = progIdx, HL++
    |>.emit (0xEA :: u16le wramIxProgIdx)
    -- compact-u16 nAccts (< 256)
    |> ldDE wramMsgEnd
    |>.callAddr addrCompactU16
    |>.jpC "mark_invalid"
    |>.emit [0x78, 0xB7]
    |>.jpNZ "mark_invalid"
    |>.emit [0x79]
    |>.emit (0xEA :: u16le wramIxNAccts)
    |> stHL wramIxAcctsPtr
    -- advance HL by nAccts (BC already = nAccts)
    |> ldDE wramMsgEnd
    |>.callAddr addrCheckedAdvance
    |>.jpC "mark_invalid"
    -- compact-u16 dataLen
    |> ldDE wramMsgEnd
    |>.callAddr addrCompactU16
    |>.jpC "mark_invalid"
    |> stBC wramIxDataLen
    |> stHL wramIxDataOff
    -- advance HL by dataLen (BC already = dataLen)
    |> ldDE wramMsgEnd
    |>.callAddr addrCheckedAdvance
    |>.jpC "mark_invalid"
    |> stHL wramCursor
    |>.jp "ix_body"

    -- V1 / V2 instruction: header 4B at wramIxHdrCur, payload at wramCursor
    |>.lbl "ix_v12"
    |> ldHL wramIxHdrCur
    |>.emit [0x2A]
    |>.emit (0xEA :: u16le wramIxProgIdx)
    |>.emit [0x2A]
    |>.emit (0xEA :: u16le wramIxNAccts)
    |>.emit [0x2A]
    |>.emit (0xEA :: u16le wramIxDataLen)
    |>.emit [0x2A]
    |>.emit (0xEA :: u16le (wramIxDataLen + 1))
    |> stHL wramIxHdrCur
    |> ldHL wramCursor
    |> stHL wramIxAcctsPtr
    |>.emit (0xFA :: u16le wramIxNAccts)
    |>.emit [0x4F, 0x06, 0x00]
    |> ldDE wramMsgEnd
    |>.callAddr addrCheckedAdvance
    |>.jpC "mark_invalid"
    |> stHL wramIxDataOff
    |> ldBC wramIxDataLen
    |> ldDE wramMsgEnd
    |>.callAddr addrCheckedAdvance
    |>.jpC "mark_invalid"
    |> stHL wramCursor

    -- Common per-instruction validation, 32-byte program classification, and slot storage
    |>.lbl "ix_body"
    -- Reject progIdx >= numStatic (strict Solana V0 + Legacy + V1 + V2 rule)
    |>.emit (0xFA :: u16le wramNumStatic)
    |>.emit [0x47]                            -- B = numStatic
    |>.emit (0xFA :: u16le wramIxProgIdx)     -- A = progIdx
    |>.emit [0xB8]                            -- Carry iff progIdx < numStatic
    |>.jpNC "mark_invalid"
    -- wramIxProgPtr = wramKeysPtr + progIdx * 32
    |>.emit [0x6F, 0x26, 0x00]
    |>.emit [0x29, 0x29, 0x29, 0x29, 0x29]
    |> ldDE wramKeysPtr
    |>.emit [0x19]
    |> stHL wramIxProgPtr
    -- Copy first 8 bytes of progId -> wramIxProgId8
    |>.emit (0x11 :: u16le wramIxProgId8)
    |>.emit [0x06, 8]
    |>.callLbl "copy_hl_de_b"
    -- Classify program & instruction (sets wramIxKind, wramIxProgKind, wramIxRisk, wramIxAmount)
    |>.callLbl "classify_ix"
    -- Update sticky wramHasDanger / wramHasWarn
    |>.emit (0xFA :: u16le wramIxRisk)
    |>.emit [0xFE, 2]
    |>.jrNZ "ix_not_danger"
    |>.emit [0x3E, 1]
    |>.emit (0xEA :: u16le wramHasDanger)
    |>.jr "ix_to_calc"
    |>.lbl "ix_not_danger"
    |>.emit [0xFE, 1]
    |>.jrNZ "ix_to_calc"
    |>.emit [0x3E, 1]
    |>.emit (0xEA :: u16le wramHasWarn)
    -- Compute wramIxTo8: acct[1] pubkey[0..7] if nAccts >= 2 && acct[1] < numStatic, else progId8
    |>.lbl "ix_to_calc"
    |>.emit (0xFA :: u16le wramIxNAccts)
    |>.emit [0xFE, 2]
    |>.jrC "ix_to_prog"
    |> ldHL wramIxAcctsPtr
    |>.emit [0x23, 0x7E]                      -- A = acct[1]
    |>.emit [0x4F]                            -- C = acct[1]
    |>.emit (0xFA :: u16le wramNumStatic)
    |>.emit [0x47]                            -- B = numStatic
    |>.emit [0x79, 0xB8]                      -- Carry iff acct[1] < numStatic
    |>.jrNC "ix_to_prog"
    |>.emit [0x79, 0x6F, 0x26, 0x00]
    |>.emit [0x29, 0x29, 0x29, 0x29, 0x29]    -- HL = acct[1] * 32
    |> ldDE wramKeysPtr
    |>.emit [0x19]
    |>.emit (0x11 :: u16le wramIxTo8)
    |>.emit [0x06, 8]
    |>.callLbl "copy_hl_de_b"
    |>.jr "ix_store_slot"
    |>.lbl "ix_to_prog"
    |>.emit (0x21 :: u16le wramIxProgId8)
    |>.emit (0x11 :: u16le wramIxTo8)
    |>.emit [0x06, 8]
    |>.callLbl "copy_hl_de_b"
    -- Store current ix summary into 64-byte slot at ixSlotBase + wramCurIx * 64
    |>.lbl "ix_store_slot"
    |>.emit (0xFA :: u16le wramCurIx)
    |>.callLbl "calc_slot_hl"                 -- HL = 0xC140 + A * 64
    |>.emit (0xFA :: u16le wramIxKind)        |>.emit [0x22] -- +0
    |>.emit (0xFA :: u16le wramIxProgKind)    |>.emit [0x22] -- +1
    |>.emit (0xFA :: u16le wramIxRisk)        |>.emit [0x22] -- +2
    |>.emit [0xAF, 0x22]                                     -- +3 altBadge (filled in acct pass)
    |>.emit (0xFA :: u16le wramIxNAccts)      |>.emit [0x22] -- +4
    |>.emit (0xFA :: u16le wramIxAcctsPtr)    |>.emit [0x22] -- +5
    |>.emit (0xFA :: u16le (wramIxAcctsPtr+1))|>.emit [0x22] -- +6
    |>.emit [0xAF, 0x22]                                     -- +7 altIdx (filled in acct pass)
    -- Copy +8..+15 amount, +16..+23 to8, +24..+31 progId8 (24 contiguous bytes from wramIxAmount!)
    |>.emit [0x54, 0x5D]                      -- DE = slot + 8
    |>.emit (0x21 :: u16le wramIxAmount)      -- HL = wramIxAmount (contiguous 24 B)
    |>.emit [0x06, 24]
    |>.callLbl "copy_hl_de_b"
    -- DE now at slot + 32: store dataOff (2B) and dataLen (2B)
    |>.emit [0x62, 0x6B]                      -- HL = DE = slot + 32
    |>.emit (0xFA :: u16le wramIxDataOff)     |>.emit [0x22]
    |>.emit (0xFA :: u16le (wramIxDataOff+1)) |>.emit [0x22]
    |>.emit (0xFA :: u16le wramIxDataLen)     |>.emit [0x22]
    |>.emit (0xFA :: u16le (wramIxDataLen+1)) |>.emit [0x22]
    -- wramCurIx++
    |>.emit (0xFA :: u16le wramCurIx)
    |>.emit [0x3C]
    |>.emit (0xEA :: u16le wramCurIx)
    |>.jp "ix_loop"

    -- After all instructions: if V0, parse ALTs; then verify exact end & validate all acct indices
    |>.lbl "after_ix"
    |>.emit (0xFA :: u16le wramVer)
    |>.emit [0xFE, 0x01]
    |>.jrNZ "check_exact_end"
    |>.callLbl "parse_alts"
    |>.jpC "mark_invalid"
    |>.lbl "check_exact_end"
    |> ldHL wramCursor
    |> ldDE wramMsgEnd
    |>.callAddr addrCheckExactEnd
    |>.jpC "mark_invalid"
    -- Validate every instruction's account indices < totalKeys and tag ALT refs
    |>.callLbl "validate_all_accts"
    |>.jpC "mark_invalid"
    -- Load page 0 into active WRAM mirrors (0xC005, 0xC008..0xC017, 0xC04D..0xC04F)
    |>.emit [0xAF]
    |>.emit (0xEA :: u16le wramCurPage)
    |>.emit (0xEA :: u16le wramMaxViewed)
    |>.callLbl "load_active_slot"
    -- Check walletIsSigner
    |>.emit (0xFA :: u16le wramWalletIsSigner)
    |>.emit [0xB7]
    |>.jrZ "mark_not_signer"
    |>.emit [0x3E, 0x01]
    |>.emit (0xEA :: u16le wramStatus)
    |>.jp "draw_screen"
    |>.lbl "mark_not_signer"
    |>.emit [0x3E, 0xEE]
    |>.emit (0xEA :: u16le wramStatus)
    |>.jp "draw_screen"
    |>.lbl "pop_invalid"
    |>.emit [0xE1]
    |>.lbl "mark_invalid"
    |>.emit [0x3E, 0xEE]
    |>.emit (0xEA :: u16le wramStatus)
    |>.emit [0x3E, 0xFF]
    |>.emit (0xEA :: u16le wramProgKind)
    |>.emit (0xEA :: u16le wramActiveIxKind)
    |>.jp "draw_screen"

/-- Full 32-byte program ID classifier + instruction discriminator & amount extractor. -/
private def emitClassifier (b0 : Builder) : Builder :=
  b0
    |>.lbl "classify_ix"
    -- Zero wramIxAmount (8 B) and defaults
    |>.emit (0x21 :: u16le wramIxAmount)
    |>.emit [0x06, 8, 0xAF]
    |>.lbl "cl_clr_amt"
    |>.emit [0x22, 0x05]
    |>.jrNZ "cl_clr_amt"
    |>.emit [0xAF]
    |>.emit (0xEA :: u16le wramIxProgKind)
    |>.emit (0xEA :: u16le wramIxRisk)
    -- 1. SystemProgram (32B)
    |> ldHL wramIxProgPtr
    |>.ldDE_lbl "sys_prog_id"
    |>.emit [0x06, 32]
    |>.callLbl "cmp_hl_de_b"
    |>.jrC "cl_chk_spl"
    -- SystemProgram: require dataLen >= 4 and data[1..3] == 0
    |>.emit (0xFA :: u16le (wramIxDataLen + 1))
    |>.emit [0xB7]
    |>.jrNZ "cl_sys_len_ok"
    |>.emit (0xFA :: u16le wramIxDataLen)
    |>.emit [0xFE, 4]
    |>.jpC "cl_unk"
    |>.lbl "cl_sys_len_ok"
    |> ldHL wramIxDataOff
    |>.emit [0x2A, 0x4F]                      -- C = data[0], HL = data+1
    |>.emit [0x2A, 0xB6, 0x23, 0xB6]          -- A = data[1] | data[2] | data[3]
    |>.jpNZ "cl_unk"
    |>.emit [0x79]
    |>.emit [0xFE, 0] |>.jrNZ "cl_sys_1"
    |>.emit [0x3E, 0] |>.jp "cl_set_safe"     -- CreateAccount
    |>.lbl "cl_sys_1"
    |>.emit [0xFE, 1] |>.jrNZ "cl_sys_2"
    |>.emit [0x3E, 1] |>.jp "cl_set_danger"   -- Assign (DANGER)
    |>.lbl "cl_sys_2"
    |>.emit [0xFE, 2] |>.jrNZ "cl_sys_8"
    -- System Transfer: progKindCompat=1, extract u64 at data+4 if dataLen >= 12
    |>.emit [0x3E, 1] |>.emit (0xEA :: u16le wramIxProgKind)
    |>.emit (0xFA :: u16le (wramIxDataLen + 1))
    |>.emit [0xB7] |>.jrNZ "cl_sys_amt"
    |>.emit (0xFA :: u16le wramIxDataLen)
    |>.emit [0xFE, 12] |>.jrC "cl_sys_2_done"
    |>.lbl "cl_sys_amt"
    |> ldHL wramIxDataOff
    |>.emit [0x23, 0x23, 0x23, 0x23]
    |>.emit (0x11 :: u16le wramIxAmount)
    |>.emit [0x06, 8]
    |>.callLbl "copy_hl_de_b"
    |>.lbl "cl_sys_2_done"
    |>.emit [0x3E, 2] |>.jp "cl_set_safe"
    |>.lbl "cl_sys_8"
    |>.emit [0xFE, 8] |>.jpNZ "cl_unk"
    |>.emit [0x3E, 3] |>.jp "cl_set_safe"     -- Allocate

    -- 2. SPL Token / Token-2022 (32B)
    |>.lbl "cl_chk_spl"
    |> ldHL wramIxProgPtr
    |>.ldDE_lbl "spl_prog_id"
    |>.emit [0x06, 32]
    |>.callLbl "cmp_hl_de_b"
    |>.jrNC "cl_is_spl"
    |> ldHL wramIxProgPtr
    |>.ldDE_lbl "token2022_prog_id"
    |>.emit [0x06, 32]
    |>.callLbl "cmp_hl_de_b"
    |>.jrC "cl_chk_cb"
    |>.lbl "cl_is_spl"
    |>.emit (0xFA :: u16le (wramIxDataLen + 1))
    |>.emit [0xB7] |>.jrNZ "cl_spl_len_ok"
    |>.emit (0xFA :: u16le wramIxDataLen)
    |>.emit [0xB7] |>.jpZ "cl_unk"
    |>.lbl "cl_spl_len_ok"
    |> ldHL wramIxDataOff
    |>.emit [0x7E]                            -- A = disc byte
    |>.emit [0xFE, 3]  |>.jrZ "cl_spl_xfer"
    |>.emit [0xFE, 12] |>.jrZ "cl_spl_xfer_chk"
    |>.emit [0xFE, 4]  |>.jrZ "cl_spl_approve"
    |>.emit [0xFE, 13] |>.jrZ "cl_spl_app_chk"
    |>.emit [0xFE, 6]  |>.jrZ "cl_spl_auth"
    |>.emit [0xFE, 9]  |>.jrZ "cl_spl_close"
    |>.emit [0xFE, 8]  |>.jrZ "cl_spl_burn"
    |>.emit [0xFE, 15] |>.jrZ "cl_spl_burn_chk"
    |>.jp "cl_unk"
    |>.lbl "cl_spl_xfer"
    |>.emit [0x3E, 2] |>.emit (0xEA :: u16le wramIxProgKind)
    |>.callLbl "copy_spl_amt"
    |>.emit [0x3E, 4] |>.jp "cl_set_safe"
    |>.lbl "cl_spl_xfer_chk"
    |>.emit [0x3E, 2] |>.emit (0xEA :: u16le wramIxProgKind)
    |>.callLbl "copy_spl_amt"
    |>.emit [0x3E, 9] |>.jp "cl_set_safe"
    |>.lbl "cl_spl_approve"
    |>.callLbl "copy_spl_amt"
    |>.emit [0x3E, 5] |>.jp "cl_set_danger"
    |>.lbl "cl_spl_app_chk"
    |>.callLbl "copy_spl_amt"
    |>.emit [0x3E, 10] |>.jp "cl_set_danger"
    |>.lbl "cl_spl_auth"
    |>.emit [0x3E, 6] |>.jp "cl_set_danger"
    |>.lbl "cl_spl_close"
    |>.emit [0x3E, 8] |>.jp "cl_set_danger"
    |>.lbl "cl_spl_burn"
    |>.callLbl "copy_spl_amt"
    |>.emit [0x3E, 7] |>.jp "cl_set_warn"
    |>.lbl "cl_spl_burn_chk"
    |>.callLbl "copy_spl_amt"
    |>.emit [0x3E, 11] |>.jp "cl_set_warn"

    -- 3. ComputeBudget (32B)
    |>.lbl "cl_chk_cb"
    |> ldHL wramIxProgPtr
    |>.ldDE_lbl "compute_budget_id"
    |>.emit [0x06, 32]
    |>.callLbl "cmp_hl_de_b"
    |>.jrC "cl_chk_memo"
    |>.emit (0xFA :: u16le (wramIxDataLen + 1))
    |>.emit [0xB7] |>.jrNZ "cl_cb_len_ok"
    |>.emit (0xFA :: u16le wramIxDataLen)
    |>.emit [0xB7] |>.jpZ "cl_unk"
    |>.lbl "cl_cb_len_ok"
    |> ldHL wramIxDataOff
    |>.emit [0x7E]
    |>.emit [0xFE, 1] |>.jrNZ "cl_cb2" |>.emit [0x3E, 12] |>.jp "cl_set_safe"
    |>.lbl "cl_cb2"
    |>.emit [0xFE, 2] |>.jrNZ "cl_cb3" |>.emit [0x3E, 13] |>.jp "cl_set_safe"
    |>.lbl "cl_cb3"
    |>.emit [0xFE, 3] |>.jrNZ "cl_cb4" |>.emit [0x3E, 14] |>.jp "cl_set_safe"
    |>.lbl "cl_cb4"
    |>.emit [0xFE, 4] |>.jpNZ "cl_unk" |>.emit [0x3E, 15] |>.jp "cl_set_safe"

    -- 4. Memo V2 / Memo V1 (32B)
    |>.lbl "cl_chk_memo"
    |> ldHL wramIxProgPtr
    |>.ldDE_lbl "memo_v2_id"
    |>.emit [0x06, 32]
    |>.callLbl "cmp_hl_de_b"
    |>.jrC "cl_chk_memo1"
    |>.emit [0x3E, 16] |>.jp "cl_set_safe"
    |>.lbl "cl_chk_memo1"
    |> ldHL wramIxProgPtr
    |>.ldDE_lbl "memo_v1_id"
    |>.emit [0x06, 32]
    |>.callLbl "cmp_hl_de_b"
    |>.jrC "cl_unk"
    |>.emit [0x3E, 17] |>.jp "cl_set_safe"

    -- Setters
    |>.lbl "cl_unk"
    |>.emit [0x3E, 0xFF]
    |>.lbl "cl_set_danger"
    |>.emit (0xEA :: u16le wramIxKind)
    |>.emit [0x3E, 2]
    |>.emit (0xEA :: u16le wramIxRisk)
    |>.emit [0xC9]
    |>.lbl "cl_set_warn"
    |>.emit (0xEA :: u16le wramIxKind)
    |>.emit [0x3E, 1]
    |>.emit (0xEA :: u16le wramIxRisk)
    |>.emit [0xC9]
    |>.lbl "cl_set_safe"
    |>.emit (0xEA :: u16le wramIxKind)
    |>.emit [0xAF]
    |>.emit (0xEA :: u16le wramIxRisk)
    |>.emit [0xC9]

    -- Helper: copy 8-byte SPL amount at data+1 if dataLen >= 9
    |>.lbl "copy_spl_amt"
    |>.emit (0xFA :: u16le (wramIxDataLen + 1))
    |>.emit [0xB7] |>.jrNZ "csa_go"
    |>.emit (0xFA :: u16le wramIxDataLen)
    |>.emit [0xFE, 9] |>.jrNC "csa_go"
    |>.emit [0xC9]
    |>.lbl "csa_go"
    |> ldHL wramIxDataOff
    |>.emit [0x23]
    |>.emit (0x11 :: u16le wramIxAmount)
    |>.emit [0x06, 8]
    |>.jp "copy_hl_de_b"

/-- Parse V0 Address Lookup Tables, validate totalKeys <= 256, validate all ix acct indices,
and provide slot/memory helpers. -/
private def emitAltsAndHelpers (b0 : Builder) : Builder :=
  b0
    |>.lbl "parse_alts"
    |> ldHL wramCursor
    |> ldDE wramMsgEnd
    |>.callAddr addrCompactU16
    |>.jpC "alts_fail"
    |>.emit [0x78, 0xB7]                      -- numAlts <= 255
    |>.jpNZ "alts_fail"
    |>.emit [0x79]
    |>.emit (0xEA :: u16le wramAltRem)
    |> stHL wramCursor
    |>.lbl "alts_loop"
    |>.emit (0xFA :: u16le wramAltRem)
    |>.emit [0xB7]
    |>.jrZ "alts_ok"
    |>.emit [0x3D]
    |>.emit (0xEA :: u16le wramAltRem)
    -- Skip 32-byte ALT pubkey
    |> ldHL wramCursor
    |>.emit [0x01, 32, 0]
    |> ldDE wramMsgEnd
    |>.callAddr addrCheckedAdvance
    |>.jpC "alts_fail"
    -- Writable indices compact-u16 + bytes
    |> ldDE wramMsgEnd
    |>.callAddr addrCompactU16
    |>.jpC "alts_fail"
    |>.callLbl "add_alt_keys_bc"
    |>.jpC "alts_fail"
    |> ldDE wramMsgEnd
    |>.callAddr addrCheckedAdvance
    |>.jpC "alts_fail"
    -- Readonly indices compact-u16 + bytes
    |> ldDE wramMsgEnd
    |>.callAddr addrCompactU16
    |>.jpC "alts_fail"
    |>.callLbl "add_alt_keys_bc"
    |>.jpC "alts_fail"
    |> ldDE wramMsgEnd
    |>.callAddr addrCheckedAdvance
    |>.jpC "alts_fail"
    |> stHL wramCursor
    |>.jp "alts_loop"
    |>.lbl "alts_ok"
    |>.emit [0xB7, 0xC9]                      -- Carry=0
    |>.lbl "alts_fail"
    |>.emit [0x37, 0xC9]                      -- Carry=1

    -- Add BC to 16-bit wramTotalKeys & wramNumAlt; fail (Carry=1) if totalKeys > 256. Preserves HL, BC!
    |>.lbl "add_alt_keys_bc"
    |>.emit [0xE5]                            -- push HL
    |>.emit [0x78, 0xB7]                      -- BC high byte != 0 -> >255 -> totalKeys > 256
    |>.jrNZ "aak_fail"
    -- Update wramNumAlt += C
    |>.emit (0xFA :: u16le wramNumAlt)
    |>.emit [0x81]
    |>.emit (0xEA :: u16le wramNumAlt)
    -- Update 16-bit wramTotalKeys += BC
    |> ldHL wramTotalKeys
    |>.emit [0x09]                            -- HL += BC
    |>.jrC "aak_fail"
    -- Require HL <= 256: valid iff H == 0 || (H == 1 && L == 0)
    |>.emit [0x7C, 0xB7]
    |>.jrZ "aak_ok"
    |>.emit [0xFE, 1]
    |>.jrNZ "aak_fail"
    |>.emit [0x7D, 0xB7]
    |>.jrNZ "aak_fail"
    |>.lbl "aak_ok"
    |> stHL wramTotalKeys
    |>.emit [0xE1, 0xB7, 0xC9]
    |>.lbl "aak_fail"
    |>.emit [0xE1, 0x37, 0xC9]

    -- Validate all instructions' account indices < totalKeys and tag ALT refs (>= numStatic)
    |>.lbl "validate_all_accts"
    |>.emit [0xAF]
    |>.emit (0xEA :: u16le wramCurIx)
    |>.lbl "vaa_ix"
    |>.emit (0xFA :: u16le wramCurIx)
    |>.emit [0x47]
    |>.emit (0xFA :: u16le wramNumIx)
    |>.emit [0xB8]
    |>.jrZ "vaa_ok"
    |>.emit [0x78]
    |>.callLbl "calc_slot_hl"                 -- HL = slot base
    |>.emit [0xE5]                            -- push slot base
    |>.emit [0x11, 4, 0, 0x19]                -- HL = slot + 4 (nAccts)
    |>.emit [0x2A, 0x47]                      -- B = nAccts
    |>.emit [0x2A, 0x5F, 0x7E, 0x57]          -- DE = acctsPtr
    |>.emit [0x62, 0x6B]                      -- HL = acctsPtr
    |>.lbl "vaa_loop"
    |>.emit [0x78, 0xB7]
    |>.jrZ "vaa_next_ix"
    |>.emit [0x2A, 0x4F]                      -- C = acctIdx, HL++
    -- Check C < wramTotalKeys (if totalKeys_hi != 0, totalKeys == 256 so any u8 C < 256 is valid!)
    |>.emit (0xFA :: u16le (wramTotalKeys + 1))
    |>.emit [0xB7]
    |>.jrNZ "vaa_in_bounds"
    |>.emit (0xFA :: u16le wramTotalKeys)
    |>.emit [0x57]                            -- D = totalKeys_lo
    |>.emit [0x79, 0xBA]                      -- Carry iff C < totalKeys_lo
    |>.jrNC "vaa_fail"
    |>.lbl "vaa_in_bounds"
    -- Check if C >= numStatic -> ALT reference!
    |>.emit (0xFA :: u16le wramNumStatic)
    |>.emit [0x57]                            -- D = numStatic
    |>.emit [0x79, 0xBA]                      -- Carry iff C < numStatic
    |>.jrC "vaa_cont"
    -- Tag slot+3 = 1 (altBadge) and slot+7 = C (altIdx)
    |>.emit [0xE5]                            -- push acctsPtr
    |>.emit (0xFA :: u16le wramCurIx)
    |>.callLbl "calc_slot_hl"
    |>.emit [0x23, 0x23, 0x23]                -- slot + 3
    |>.emit [0x36, 1]                         -- altBadge = 1
    |>.emit [0x23, 0x23, 0x23, 0x23]          -- slot + 7
    |>.emit [0x71]                            -- altIdx = C
    |>.emit [0xE1]                            -- pop acctsPtr
    |>.lbl "vaa_cont"
    |>.emit [0x05]                            -- DEC B
    |>.jr "vaa_loop"
    |>.lbl "vaa_next_ix"
    |>.emit [0xE1]                            -- pop slot base
    |>.emit (0xFA :: u16le wramCurIx)
    |>.emit [0x3C]
    |>.emit (0xEA :: u16le wramCurIx)
    |>.jr "vaa_ix"
    |>.lbl "vaa_ok"
    |>.emit [0xB7, 0xC9]
    |>.lbl "vaa_fail"
    |>.emit [0xE1, 0x37, 0xC9]

    -- Load slot `wramCurPage` into active WRAM mirrors (0xC005, 0xC008..0xC017, 0xC04D..0xC04F, etc.)
    |>.lbl "load_active_slot"
    |>.emit (0xFA :: u16le wramCurPage)
    |>.callLbl "calc_slot_hl"                 -- HL = slot base
    |>.emit [0x2A] |>.emit (0xEA :: u16le wramActiveIxKind)  -- +0
    |>.emit [0x2A] |>.emit (0xEA :: u16le wramProgKind)      -- +1
    |>.emit [0x2A] |>.emit (0xEA :: u16le wramActiveRisk)    -- +2
    |>.emit [0x2A] |>.emit (0xEA :: u16le wramAltBadge)      -- +3
    |>.emit [0x23, 0x23, 0x23]                               -- skip +4..+6
    |>.emit [0x2A] |>.emit (0xEA :: u16le wramActiveAltIdx)  -- +7
    -- +8..+15 -> wramAmount, +16..+23 -> wramToAddr (16 contiguous bytes!)
    |>.emit (0x11 :: u16le wramAmount)
    |>.emit [0x06, 16]
    |>.callLbl "copy_hl_de_b"
    -- +24..+31 -> wramActiveProgId8
    |>.emit (0x11 :: u16le wramActiveProgId8)
    |>.emit [0x06, 8]
    |>.callLbl "copy_hl_de_b"
    -- +32..+35 -> wramActiveDataOff, wramActiveDataLen
    |>.emit [0x2A] |>.emit (0xEA :: u16le wramActiveDataOff)
    |>.emit [0x2A] |>.emit (0xEA :: u16le (wramActiveDataOff + 1))
    |>.emit [0x2A] |>.emit (0xEA :: u16le wramActiveDataLen)
    |>.emit [0x2A] |>.emit (0xEA :: u16le (wramActiveDataLen + 1))
    |>.emit [0xC9]

    -- HL = ixSlotBase (0xC140) + A * 64
    |>.lbl "calc_slot_hl"
    |>.emit [0x6F, 0x26, 0x00]                -- HL = A
    |>.emit [0x29, 0x29, 0x29, 0x29, 0x29, 0x29] -- HL = A * 64
    |>.emit (0x11 :: u16le ixSlotBase)
    |>.emit [0x19, 0xC9]

    -- Copy B bytes from (HL) to (DE)
    |>.lbl "copy_hl_de_b"
    |>.emit [0x2A, 0x12, 0x13, 0x05]
    |>.jrNZ "copy_hl_de_b"
    |>.emit [0xC9]

    -- Compare B bytes at (HL) and (DE); Carry=0 if equal, Carry=1 if mismatch
    |>.lbl "cmp_hl_de_b"
    |>.emit [0x1A, 0xBE]
    |>.jrNZ "cmp_miss"
    |>.emit [0x23, 0x13, 0x05]
    |>.jrNZ "cmp_hl_de_b"
    |>.emit [0xB7, 0xC9]
    |>.lbl "cmp_miss"
    |>.emit [0x37, 0xC9]

/-- Draw Chromatic 4-shade bitmap font, borderless hardware-wallet chrome, dynamic page content, and joypad HALT loop. -/
private def emitDrawAndLoop (b0 : Builder) : Builder :=
  b0
    |>.lbl "draw_screen"
    -- Pass 1: Load 56 x 8B glyphs into VRAM 0x8000 (shade 3 crisp white on shade 0 obsidian: lo=A, hi=A)
    |>.ldHL_lbl "font_data"
    |>.emit (0x11 :: u16le 0x8000)
    |>.emit (0x01 :: u16le (fontTiles.length * 8))
    |>.lbl "font_loop"
    |>.emit [0x2A, 0x12, 0x13, 0x12, 0x13, 0x0B, 0x78, 0xB1]
    |>.jrNZ "font_loop"
    -- Pass 1b: Re-tint chrome rule tiles 46..53 (8 tiles = 64 B) to shade 1 (lo=A, hi=0) for subtle hairlines
    |>.ldHL_lbl "font_data"
    |>.emit (0x01 :: u16le (46 * 8))
    |>.emit [0x09]
    |>.emit (0x11 :: u16le (0x8000 + 46 * 16))
    |>.emit [0x06, 64]
    |>.lbl "rule_loop"
    |>.emit [0x2A, 0x12, 0x13, 0xAF, 0x12, 0x13, 0x05]
    |>.jrNZ "rule_loop"
    -- Pass 2: Load inverted accent pill font at tiles 64..119 (VRAM 0x8400): lo=A, hi=0xFF -> white text on solid accent!
    |>.ldHL_lbl "font_data"
    |>.emit (0x11 :: u16le 0x8400)
    |>.emit (0x01 :: u16le (fontTiles.length * 8))
    |>.lbl "inv_font_loop"
    |>.emit [0x2A, 0x12, 0x13, 0x3E, 0xFF, 0x12, 0x13, 0x0B, 0x78, 0xB1]
    |>.jrNZ "inv_font_loop"
    -- Clear entire 20x18 tilemap rows 0..17 to shade 0 (tile 0)
    |>.emit [0x0E, 18]
    |>.emit (0x21 :: u16le (tilemapAddr 0 0))
    |>.lbl "clr_rows"
    |>.emit [0x06, 20, 0xAF]
    |>.lbl "clr_cols"
    |>.emit [0x22, 0x05]
    |>.jrNZ "clr_cols"
    |>.emit [0x11, 12, 0, 0x19, 0x0D]
    |>.jrNZ "clr_rows"
    -- Row 0: full-bleed solid accent header banner ("  CHROMATIC SIGNER  ")
    |>.emit (0x21 :: u16le (tilemapAddr 0 0))  |>.ldDE_lbl "tpl_title" |>.callLbl "draw_20_de"
    -- Subtle 1px hairline dividers on Row 4 and Row 13
    |>.emit (0x21 :: u16le (tilemapAddr 4 0))  |>.ldDE_lbl "tpl_div"   |>.callLbl "draw_20_de"
    |>.emit (0x21 :: u16le (tilemapAddr 13 0)) |>.ldDE_lbl "tpl_div"   |>.callLbl "draw_20_de"
    -- Row 2 col 1: version string (<= 11 chars)
    |>.emit (0x21 :: u16le (tilemapAddr 2 1))
    |>.emit (0xFA :: u16le wramVer)
    |>.emit [0xFE, 0] |>.jrNZ "dv_1" |>.ldDE_lbl "str_ver_leg" |>.jr "dv_go"
    |>.lbl "dv_1"
    |>.emit [0xFE, 1] |>.jrNZ "dv_2" |>.ldDE_lbl "str_ver_v0"  |>.jr "dv_go"
    |>.lbl "dv_2"
    |>.emit [0xFE, 2] |>.jrNZ "dv_3" |>.ldDE_lbl "str_ver_v1"  |>.jr "dv_go"
    |>.lbl "dv_3"
    |>.emit [0xFE, 3] |>.jrNZ "dv_i" |>.ldDE_lbl "str_ver_v2"  |>.jr "dv_go"
    |>.lbl "dv_i"
    |>.ldDE_lbl "str_ver_inv"
    |>.lbl "dv_go"
    |>.callLbl "draw_str_de"
    -- Row 3 col 1: SIG:OK / NO-SIG
    |>.emit (0x21 :: u16le (tilemapAddr 3 1))
    |>.emit (0xFA :: u16le wramWalletIsSigner)
    |>.emit [0xB7] |>.jrZ "ds_no"
    |>.ldDE_lbl "str_sig_ok" |>.jr "ds_go"
    |>.lbl "ds_no"
    |>.ldDE_lbl "str_no_sig"
    |>.lbl "ds_go"
    |>.callLbl "draw_str_de"
    -- Row 3 col 9: solid inverted badge (10 chars -> cols 9..18, symmetric 1-tile margin)
    |>.emit (0x21 :: u16le (tilemapAddr 3 9))
    |>.emit (0xFA :: u16le wramStatus)
    |>.emit [0xFE, 0xEE] |>.jrNZ "db_d"
    |>.ldDE_lbl "str_blocked" |>.jr "db_go"
    |>.lbl "db_d"
    |>.emit (0xFA :: u16le wramHasDanger)
    |>.emit [0xB7] |>.jrZ "db_w"
    |>.ldDE_lbl "str_danger" |>.jr "db_go"
    |>.lbl "db_w"
    |>.emit (0xFA :: u16le wramHasWarn)
    |>.emit [0xB7] |>.jrZ "db_ok"
    |>.ldDE_lbl "str_warn" |>.jr "db_go"
    |>.lbl "db_ok"
    |>.ldDE_lbl "str_safe"
    |>.lbl "db_go"
    |>.callLbl "draw_str_de"
    -- Draw initial page (with LCD off for hardware-safe VRAM writes), then turn LCD on and enable VBlank
    |>.callLbl "draw_page"
    |>.emit [0x3E, 0x91, 0xE0, 0x40]          -- LCDC = 0x91 (LCD ON, BG ON, 0x8000 unsigned tiles)
    |>.emit [0x3E, 0x01, 0xE0, 0xFF, 0xFB]    -- IE = VBlank, EI

    -- Main HALT joypad loop (wakes at VBlank start -> VRAM-safe on ModRetro Chromatic & Agave)
    |>.lbl "main_loop"
    |>.emit [0x76]                            -- HALT
    |>.emit (0xFA :: u16le wramStatus)
    |>.emit [0xFE, 0x01]
    |>.jrZ "ml_input"                         -- clear-signing input
    |>.emit [0xFE, 0x50]
    |>.jpNZ "main_loop"                       -- approved/rejected/invalid are absorbing!
    |>.lbl "ml_input"
    -- Read D-pad (low nibble: b0=R, b1=L) and Buttons (high nibble: b4=A, b5=B) into B
    |>.emit [0x3E, 0x20, 0xE0, 0x00, 0xF0, 0x00, 0xF0, 0x00, 0x2F, 0xE6, 0x0F, 0x47]
    |>.emit [0x3E, 0x10, 0xE0, 0x00, 0xF0, 0x00, 0xF0, 0x00, 0x2F, 0xE6, 0x0F, 0xCB, 0x37]
    |>.emit [0xB0, 0x47]                      -- B = curPad (active-high: b0=R,b1=L,b4=A,b5=B)
    -- Rising-edge debounce: C = curPad & ~prevPad; prevPad = curPad
    |>.emit (0xFA :: u16le wramPrevPad)
    |>.emit [0x2F, 0xA0, 0x4F]                -- C = edge
    |>.emit [0x78] |>.emit (0xEA :: u16le wramPrevPad)
    -- Entropy harvest on EVERY rising-edge press (C != 0; C and prevPad preserved)
    |>.emit [0x79, 0xB7]                      -- A = C; OR A (Z iff C == 0)
    |>.jrZ "ml_no_entropy"
    |>.emit (0xFA :: u16le wramEntropySeed)   -- A = seed
    |>.emit [0x0F, 0xA9, 0x47]                -- RRCA; XOR C; B = A
    |>.emit [0xF0, 0x04, 0xA8, 0x47]          -- A = DIV; XOR B; B = A
    |>.emit [0xF0, 0x44, 0xA8]                -- A = LY; XOR B
    |>.emit (0xEA :: u16le wramEntropySeed)   -- store mixed seed
    |>.lbl "ml_no_entropy"
    -- Status 0x50 enters keyless 4-button passphrase handler
    |>.emit (0xFA :: u16le wramStatus)
    |>.emit [0xFE, 0x50]
    |>.jpZ "keyless_input"
    -- Check Right (bit 0 of C)
    |>.emit [0xCB, 0x41]                      -- BIT 0, C
    |>.jrZ "chk_left"
    |>.emit (0xFA :: u16le wramCurPage)
    |>.emit [0x3C, 0x47]                      -- B = curPage + 1
    |>.emit (0xFA :: u16le wramNumIx)         -- A = numIx
    |>.emit [0xB8]                            -- Z if curPage+1 == numIx; C if numIx < curPage+1
    |>.jrZ "chk_btns"
    |>.jrC "chk_btns"
    |>.emit [0x78]
    |>.emit (0xEA :: u16le wramCurPage)
    -- Update maxViewed = max(maxViewed, curPage)
    |>.emit (0xFA :: u16le wramMaxViewed)
    |>.emit [0xB8]                            -- C iff maxViewed < curPage
    |>.jrNC "pg_redraw"
    |>.emit [0x78]
    |>.emit (0xEA :: u16le wramMaxViewed)
    |>.jr "pg_redraw"
    |>.lbl "chk_left"
    |>.emit [0xCB, 0x49]                      -- BIT 1, C
    |>.jrZ "chk_btns"
    |>.emit (0xFA :: u16le wramCurPage)
    |>.emit [0xB7]
    |>.jrZ "chk_btns"
    |>.emit [0x3D]
    |>.emit (0xEA :: u16le wramCurPage)
    |>.lbl "pg_redraw"
    |>.emit [0xAF, 0xE0, 0x40]                -- LCD off during VBlank for clean hardware VRAM write
    |>.callLbl "load_active_slot"
    |>.callLbl "draw_page"
    |>.emit [0x3E, 0x91, 0xE0, 0x40]          -- LCD back on
    |>.jp "main_loop"
    -- Check Buttons (b4=A, b5=B in C)
    |>.lbl "chk_btns"
    |>.emit [0xCB, 0x61]                      -- BIT 4, C (BTN_A)
    |>.jrZ "chk_btn_b"
    |>.callAddr addrApprovalGate              -- formally verified multi-page approval gate!
    |>.jpC "main_loop"
    -- Stateless keyless ROM? (wramKeyMode == 1) -> enter 4-button passphrase entry
    |>.emit (0xFA :: u16le wramKeyMode)
    |>.emit [0xB7]
    |>.jrZ "do_ed25519_sign"
    |>.emit [0x3E, 0x50]                      -- status = 0x50 (KEYLESS PASS ENTRY)
    |>.emit (0xEA :: u16le wramStatus)
    |>.emit [0xAF]
    |>.emit (0xEA :: u16le wramPassLen)
    |>.emit [0xAF, 0xE0, 0x40]
    |>.callLbl "draw_status_row"
    |>.emit [0x3E, 0x91, 0xE0, 0x40]
    |>.jp "main_loop"
    |>.lbl "do_ed25519_sign"
    -- Real on-device Ed25519 signing!
    |>.emit [0xF3]                            -- DI during crypto
    |>.emit [0x3E, 0x51]                      -- status = 0x51 (SIGNING)
    |>.emit (0xEA :: u16le wramStatus)
    |>.emit [0xAF, 0xE0, 0x40]
    |>.callLbl "draw_status_row"              -- displays SIGNING ED25519...
    |>.emit [0x3E, 0x91, 0xE0, 0x40]
    -- Call clean-room 8-bit LR35902 RFC 8032 Ed25519 signer (HL=wramTxBase, BC=wramTxLen -> sig @ 0xC100)
    |> ldHL wramTxBase
    |> ldBC wramTxLen
    |>.callLbl "ed25519_sign"
    -- Mark approved & signed (0xA1), display signature hex on screen
    |>.emit [0x3E, 0xA1]
    |>.emit (0xEA :: u16le wramStatus)
    |>.emit [0xAF, 0xE0, 0x40]
    |>.callLbl "draw_status_row"
    |>.emit [0x3E, 0x91, 0xE0, 0x40]
    |>.emit [0x3E, 0x01, 0xE0, 0xFF, 0xFB]    -- re-enable VBlank
    |>.jp "main_loop"
    |>.lbl "chk_btn_b"
    |>.emit [0xCB, 0x69]                      -- BIT 5, C (BTN_B)
    |>.jpZ "main_loop"
    |>.emit [0x3E, 0xB0]
    |>.emit (0xEA :: u16le wramStatus)
    |>.emit [0xAF, 0xE0, 0x40]
    |>.callLbl "draw_status_row"
    |>.emit [0x3E, 0x91, 0xE0, 0x40]
    |>.jp "main_loop"
    -- Keyless 4-button passphrase entry (wramStatus == 0x50)
    |>.lbl "keyless_input"
    |>.emit [0x79, 0xE6, 0x3F]                -- A = C & 0x3F (R/L/U/D/A/B)
    |>.emit [0xB7]
    |>.jpZ "main_loop"
    |>.emit [0x4F]                            -- C = masked press
    |>.emit (0xFA :: u16le wramPassLen)
    |>.emit [0x5F, 0x16, 0x00]                -- E = passLen, D = 0
    |>.emit (0x21 :: u16le edPassBuf)
    |>.emit [0x19]                            -- HL = edPassBuf + passLen
    |>.emit [0x71]                            -- (HL) = C
    |>.emit (0xFA :: u16le wramPassLen)
    |>.emit [0x3C]                            -- passLen++
    |>.emit (0xEA :: u16le wramPassLen)
    |>.emit [0xAF, 0xE0, 0x40]
    |>.callLbl "draw_status_row"
    |>.emit [0x3E, 0x91, 0xE0, 0x40]
    |>.emit (0xFA :: u16le wramPassLen)
    |>.emit [0xFE, 4]
    |>.jpC "main_loop"                        -- fewer than 4 presses -> keep waiting
    -- 4 presses entered: DI, mark SIGNING, derive ephemeral seed = SHA-512(pass[0..3])[0..31]
    |>.emit [0xF3]
    |>.emit [0x3E, 0x51]
    |>.emit (0xEA :: u16le wramStatus)
    |>.emit [0xAF, 0xE0, 0x40]
    |>.callLbl "draw_status_row"
    |>.emit [0x3E, 0x91, 0xE0, 0x40]
    |>.callLbl "sha512_init"
    |>.emit (0x21 :: u16le edPassBuf)
    |>.emit [0x01, 4, 0]
    |>.callLbl "sha512_update"
    |>.emit (0x11 :: u16le edHashBuf)
    |>.callLbl "sha512_final"
    |>.emit (0x21 :: u16le edHashBuf)
    |>.emit (0x11 :: u16le edEphemeralSeed)
    |>.callLbl "fe_copy"
    |>.jp "do_ed25519_sign"

/-- Draw the active page body (rows 6..12), page indicator on row 3, and footer rows 14 & 16. -/
private def emitDrawPage (b0 : Builder) : Builder :=
  b0
    |>.lbl "draw_page"
    -- Clear rows 6..12 (7 rows) inner 18 cols
    |>.emit [0x0E, 7]
    |>.emit (0x21 :: u16le (tilemapAddr 6 1))
    |>.lbl "dp_clr_r"
    |>.emit [0x06, 18, 0xAF]
    |>.lbl "dp_clr_c"
    |>.emit [0x22, 0x05]
    |>.jrNZ "dp_clr_c"
    |>.emit [0x11, 14, 0, 0x19, 0x0D]
    |>.jrNZ "dp_clr_r"
    -- Check if error state (status == 0xEE)
    |>.emit (0xFA :: u16le wramStatus)
    |>.emit [0xFE, 0xEE]
    |>.jpZ "draw_error_page"
    -- Row 2 col 13: PG:k/N (1-indexed digits)
    |>.emit (0x21 :: u16le (tilemapAddr 2 13))
    |>.ldDE_lbl "str_pg_lbl"
    |>.callLbl "draw_str_de"
    |>.emit (0xFA :: u16le wramCurPage)
    |>.emit [0x3C]                            -- curPage + 1
    |>.callLbl "draw_dec_small"
    |>.emit [0x3E, 45, 0x22]                  -- '/'
    |>.emit (0xFA :: u16le wramNumIx)
    |>.callLbl "draw_dec_small"
    -- Row 6 col 1: Instruction kind label
    |>.emit (0x21 :: u16le (tilemapAddr 6 1))
    |>.callLbl "draw_ix_label"
    -- Row 7 col 1: AMT (for transfer/approve/burn), MEMO preview, or PROG prefix
    |>.emit (0xFA :: u16le wramActiveIxKind)
    |>.emit [0xFE, 2]  |>.jrZ "dp_show_amt"
    |>.emit [0xFE, 4]  |>.jrZ "dp_show_amt"
    |>.emit [0xFE, 5]  |>.jrZ "dp_show_amt"
    |>.emit [0xFE, 7]  |>.jrZ "dp_show_amt"
    |>.emit [0xFE, 9]  |>.jrZ "dp_show_amt"
    |>.emit [0xFE, 10] |>.jrZ "dp_show_amt"
    |>.emit [0xFE, 11] |>.jrZ "dp_show_amt"
    |>.emit [0xFE, 16] |>.jrZ "dp_show_memo"
    |>.emit [0xFE, 17] |>.jrZ "dp_show_memo"
    -- Otherwise show PROG: <4B hex>
    |>.emit (0x21 :: u16le (tilemapAddr 7 1))
    |>.ldDE_lbl "str_id_lbl"
    |>.callLbl "draw_str_de"
    |>.emit (0x11 :: u16le wramActiveProgId8)
    |>.emit [0x06, 6]
    |>.callLbl "draw_hex_de_b"
    |>.jr "dp_row8"
    |>.lbl "dp_show_memo"
    |>.emit (0x21 :: u16le (tilemapAddr 7 1))
    |>.ldDE_lbl "str_memo_lbl"
    |>.callLbl "draw_str_de"
    -- Print up to 12 ASCII chars from wramActiveDataOff
    |>.emit (0xFA :: u16le wramActiveDataLen)
    |>.emit [0xFE, 12] |>.jrC "dpm_len_ok"
    |>.emit [0x3E, 12]
    |>.lbl "dpm_len_ok"
    |>.emit [0xB7] |>.jrZ "dp_row8"
    |>.emit [0x47]                            -- B = count
    |> ldDE wramActiveDataOff
    |>.lbl "dpm_loop"
    |>.emit [0x1A, 0x13]                      -- A = ascii byte, DE++
    |>.callLbl "ascii_to_tile"
    |>.emit [0x22, 0x05]
    |>.jrNZ "dpm_loop"
    |>.jr "dp_row8"
    |>.lbl "dp_show_amt"
    |>.callLbl "format_sol_decimal"
    |>.emit (0x21 :: u16le (tilemapAddr 7 1))
    |>.ldDE_lbl "str_amt_lbl"
    |>.callLbl "draw_str_de"
    |>.emit (0x11 :: u16le wramFmtBuf)
    |>.callLbl "draw_str_de"
    |>.emit (0xFA :: u16le wramActiveIxKind)
    |>.emit [0xFE, 2] |>.jrNZ "dp_unit_tok"
    |>.ldDE_lbl "str_sol_unit" |>.jr "dp_unit_go"
    |>.lbl "dp_unit_tok"
    |>.ldDE_lbl "str_tok_unit"
    |>.lbl "dp_unit_go"
    |>.callLbl "draw_str_de"
    -- Row 8 & 9: TO: (either ALT#xx UNRESOLVED or 16-hex addr)
    |>.lbl "dp_row8"
    |>.emit (0x21 :: u16le (tilemapAddr 8 1))
    |>.emit (0xFA :: u16le wramAltBadge)
    |>.emit [0xB7] |>.jrZ "dp_to_static"
    |>.ldDE_lbl "str_to_alt"
    |>.callLbl "draw_str_de"
    |>.emit (0xFA :: u16le wramActiveAltIdx)
    |>.callLbl "draw_hex_a"
    |>.emit (0x21 :: u16le (tilemapAddr 9 1))
    |>.ldDE_lbl "str_alt_unres"
    |>.callLbl "draw_str_de"
    |>.jr "dp_row10"
    |>.lbl "dp_to_static"
    |>.ldDE_lbl "str_to_lbl"
    |>.callLbl "draw_str_de"
    |>.emit (0x21 :: u16le (tilemapAddr 9 2))
    |>.emit (0x11 :: u16le wramToAddr)
    |>.emit [0x06, 8]
    |>.callLbl "draw_hex_de_b"
    -- Row 10 & 11: Blockhash
    |>.lbl "dp_row10"
    |>.emit (0x21 :: u16le (tilemapAddr 10 1))
    |>.ldDE_lbl "str_bh_lbl"
    |>.callLbl "draw_str_de"
    |>.emit (0x21 :: u16le (tilemapAddr 11 2))
    |>.emit (0x11 :: u16le wramBh)
    |>.emit [0x06, 8]
    |>.callLbl "draw_hex_de_b"
    -- Row 12: Page risk status
    |>.emit (0x21 :: u16le (tilemapAddr 12 1))
    |>.emit (0xFA :: u16le wramActiveRisk)
    |>.emit [0xFE, 2] |>.jrNZ "dpr_w"
    |>.ldDE_lbl "str_ix_danger" |>.jr "dpr_go"
    |>.lbl "dpr_w"
    |>.emit [0xFE, 1] |>.jrNZ "dpr_ok"
    |>.ldDE_lbl "str_ix_warn" |>.jr "dpr_go"
    |>.lbl "dpr_ok"
    |>.ldDE_lbl "str_ix_ok"
    |>.lbl "dpr_go"
    |>.callLbl "draw_str_de"
    -- Footer rows 14 & 16
    |>.callLbl "draw_status_row"
    |>.emit [0xC9]

    |>.lbl "draw_error_page"
    |>.emit (0x21 :: u16le (tilemapAddr 7 1))
    |>.emit (0xFA :: u16le wramProgKind)
    |>.emit [0xFE, 0xFF] |>.jrZ "dep_inv"
    |>.ldDE_lbl "str_err_signer" |>.jr "dep_go"
    |>.lbl "dep_inv"
    |>.ldDE_lbl "str_err_invalid"
    |>.lbl "dep_go"
    |>.callLbl "draw_str_de"
    |>.emit (0x21 :: u16le (tilemapAddr 9 1))
    |>.ldDE_lbl "str_sign_locked"
    |>.callLbl "draw_str_de"
    |>.callLbl "draw_status_row"
    |>.emit [0xC9]

    |>.lbl "draw_status_row"
    -- Clear rows 14, 15, 16 inner 18 cols
    |>.emit (0x21 :: u16le (tilemapAddr 14 1))
    |>.emit [0x06, 18, 0xAF]
    |>.lbl "dsr_c1" |>.emit [0x22, 0x05] |>.jrNZ "dsr_c1"
    |>.emit (0x21 :: u16le (tilemapAddr 15 1))
    |>.emit [0x06, 18, 0xAF]
    |>.lbl "dsr_c15" |>.emit [0x22, 0x05] |>.jrNZ "dsr_c15"
    |>.emit (0x21 :: u16le (tilemapAddr 16 1))
    |>.emit [0x06, 18, 0xAF]
    |>.lbl "dsr_c2" |>.emit [0x22, 0x05] |>.jrNZ "dsr_c2"
    |>.emit (0x21 :: u16le (tilemapAddr 14 1))
    |>.emit (0xFA :: u16le wramStatus)
    |>.emit [0xFE, 0x01] |>.jrNZ "dsr_chk_50"
    -- Ready: check if curPage + 1 == numIx && maxViewed + 1 == numIx
    |>.emit (0xFA :: u16le wramCurPage)
    |>.emit [0x3C, 0x47]
    |>.emit (0xFA :: u16le wramNumIx)
    |>.emit [0xB8] |>.jrNZ "dsr_next"
    |>.emit (0xFA :: u16le wramMaxViewed)
    |>.emit [0x3C, 0x47]
    |>.emit (0xFA :: u16le wramNumIx)
    |>.emit [0xB8] |>.jrNZ "dsr_next"
    |>.ldDE_lbl "str_bar_sign" |>.callLbl "draw_str_de"
    |>.emit (0x21 :: u16le (tilemapAddr 16 1))
    |>.ldDE_lbl "str_foot_ready" |>.jp "draw_str_de"
    |>.lbl "dsr_next"
    |>.ldDE_lbl "str_bar_next" |>.callLbl "draw_str_de"
    |>.emit (0x21 :: u16le (tilemapAddr 16 1))
    |>.ldDE_lbl "str_foot_lock" |>.jp "draw_str_de"
    |>.lbl "dsr_chk_50"
    |>.emit [0xFE, 0x50] |>.jrNZ "dsr_chk_a1"
    |>.ldDE_lbl "str_st_keyless" |>.callLbl "draw_str_de"
    |>.emit (0x21 :: u16le (tilemapAddr 16 1))
    |>.ldDE_lbl "str_pass_pfx" |>.callLbl "draw_str_de"
    -- Draw 4 passphrase slots at row 16 cols 7,9,11,13 ('*' entered, '_' pending)
    |>.emit (0x21 :: u16le (tilemapAddr 16 7))
    |>.emit (0xFA :: u16le wramPassLen)
    |>.emit [0x4F, 0x06, 4]                   -- C = passLen, B = 4 slots
    |>.lbl "dsr_pass_slot"
    |>.emit [0x79, 0xB7]                      -- A = C; OR A
    |>.jrZ "dsr_pass_und"
    |>.emit [0x3E, 56]                        -- '*' tile
    |>.emit [0x0D]                            -- DEC C
    |>.jr "dsr_pass_wr"
    |>.lbl "dsr_pass_und"
    |>.emit [0x3E, 57]                        -- '_' tile
    |>.lbl "dsr_pass_wr"
    |>.emit [0x77, 0x23, 0x23]                -- (HL)=A; HL += 2 (skip space)
    |>.emit [0x05]
    |>.jrNZ "dsr_pass_slot"
    |>.emit [0xC9]
    |>.lbl "dsr_chk_a1"
    |>.emit [0xFE, 0xA1] |>.jrNZ "dsr_chk_51"
    |>.ldDE_lbl "str_st_signed" |>.callLbl "draw_str_de"
    -- Signature hex on row 15
    |>.emit (0x21 :: u16le (tilemapAddr 15 1))
    |>.ldDE_lbl "str_sig_pfx" |>.callLbl "draw_str_de"
    |>.emit (0x11 :: u16le wramSigOut)
    |>.emit [0x06, 8]
    |>.callLbl "draw_hex_de_b"
    -- Bottom footer row 16: report 8-round RAM wipe when verified
    |>.emit (0x21 :: u16le (tilemapAddr 16 1))
    |>.emit (0xFA :: u16le wramScrubRounds)
    |>.emit [0xFE, 8] |>.jrNZ "dsr_a1_nowipe"
    |>.ldDE_lbl "str_foot_wiped" |>.jp "draw_str_de"
    |>.lbl "dsr_a1_nowipe"
    |>.ldDE_lbl "str_foot_done" |>.jp "draw_str_de"
    |>.lbl "dsr_chk_51"
    |>.emit [0xFE, 0x51] |>.jrNZ "dsr_chk_b0"
    |>.ldDE_lbl "str_st_signing" |>.callLbl "draw_str_de"
    |>.emit (0x21 :: u16le (tilemapAddr 16 1))
    |>.ldDE_lbl "str_foot_wait" |>.jp "draw_str_de"
    |>.lbl "dsr_chk_b0"
    |>.emit [0xFE, 0xB0] |>.jrNZ "dsr_inv"
    |>.ldDE_lbl "str_st_rejected" |>.callLbl "draw_str_de"
    |>.emit (0x21 :: u16le (tilemapAddr 16 1))
    |>.ldDE_lbl "str_foot_done" |>.jp "draw_str_de"
    |>.lbl "dsr_inv"
    |>.ldDE_lbl "str_bar_err" |>.callLbl "draw_str_de"
    |>.emit (0x21 :: u16le (tilemapAddr 16 1))
    |>.ldDE_lbl "str_foot_err" |>.jp "draw_str_de"

/-- Drawing primitives, ASCII-to-tile converter, instruction label selector, and SOL formatter. -/
private def emitDrawHelpers (b0 : Builder) : Builder :=
  b0
    |>.lbl "draw_ix_label"
    |>.emit (0xFA :: u16le wramActiveIxKind)
    |>.emit [0xFE, 0]  |>.jrNZ "dl1"  |>.ldDE_lbl "str_ix_sys_crt"  |>.jp "draw_str_de"
    |>.lbl "dl1"
    |>.emit [0xFE, 1]  |>.jrNZ "dl2"  |>.ldDE_lbl "str_ix_sys_asg"  |>.jp "draw_str_de"
    |>.lbl "dl2"
    |>.emit [0xFE, 2]  |>.jrNZ "dl3"  |>.ldDE_lbl "str_ix_sys_xfr"  |>.jp "draw_str_de"
    |>.lbl "dl3"
    |>.emit [0xFE, 3]  |>.jrNZ "dl4"  |>.ldDE_lbl "str_ix_sys_alc"  |>.jp "draw_str_de"
    |>.lbl "dl4"
    |>.emit [0xFE, 4]  |>.jrNZ "dl5"  |>.ldDE_lbl "str_ix_spl_xfr"  |>.jp "draw_str_de"
    |>.lbl "dl5"
    |>.emit [0xFE, 5]  |>.jrNZ "dl6"  |>.ldDE_lbl "str_ix_spl_app"  |>.jp "draw_str_de"
    |>.lbl "dl6"
    |>.emit [0xFE, 6]  |>.jrNZ "dl7"  |>.ldDE_lbl "str_ix_spl_aut"  |>.jp "draw_str_de"
    |>.lbl "dl7"
    |>.emit [0xFE, 7]  |>.jrNZ "dl8"  |>.ldDE_lbl "str_ix_spl_brn"  |>.jp "draw_str_de"
    |>.lbl "dl8"
    |>.emit [0xFE, 8]  |>.jrNZ "dl9"  |>.ldDE_lbl "str_ix_spl_cls"  |>.jp "draw_str_de"
    |>.lbl "dl9"
    |>.emit [0xFE, 9]  |>.jrNZ "dl10" |>.ldDE_lbl "str_ix_spl_xck"  |>.jp "draw_str_de"
    |>.lbl "dl10"
    |>.emit [0xFE, 10] |>.jrNZ "dl11" |>.ldDE_lbl "str_ix_spl_ack"  |>.jp "draw_str_de"
    |>.lbl "dl11"
    |>.emit [0xFE, 11] |>.jrNZ "dl12" |>.ldDE_lbl "str_ix_spl_bck"  |>.jp "draw_str_de"
    |>.lbl "dl12"
    |>.emit [0xFE, 12] |>.jrNZ "dl13" |>.ldDE_lbl "str_ix_cb_heap"  |>.jp "draw_str_de"
    |>.lbl "dl13"
    |>.emit [0xFE, 13] |>.jrNZ "dl14" |>.ldDE_lbl "str_ix_cb_lim"   |>.jp "draw_str_de"
    |>.lbl "dl14"
    |>.emit [0xFE, 14] |>.jrNZ "dl15" |>.ldDE_lbl "str_ix_cb_prc"   |>.jp "draw_str_de"
    |>.lbl "dl15"
    |>.emit [0xFE, 15] |>.jrNZ "dl16" |>.ldDE_lbl "str_ix_cb_acc"   |>.jp "draw_str_de"
    |>.lbl "dl16"
    |>.emit [0xFE, 16] |>.jrNZ "dl17" |>.ldDE_lbl "str_ix_memo2"    |>.jp "draw_str_de"
    |>.lbl "dl17"
    |>.emit [0xFE, 17] |>.jrNZ "dlU"  |>.ldDE_lbl "str_ix_memo1"    |>.jp "draw_str_de"
    |>.lbl "dlU"
    |>.ldDE_lbl "str_ix_unk" |>.jp "draw_str_de"

    -- Draw 1..16 as decimal (1 digit if <10, 2 digits if 10..16)
    |>.lbl "draw_dec_small"
    |>.emit [0xFE, 10] |>.jrC "dds_1"
    |>.emit [0xD6, 10, 0x4F, 0x3E, 2, 0x22, 0x79] -- write '1' (tile 2), A = A - 10
    |>.lbl "dds_1"
    |>.emit [0x3C, 0x22, 0xC9]                    -- tile = digit + 1

    -- Convert ASCII byte in A to tile index in A
    |>.lbl "ascii_to_tile"
    |>.emit [0xFE, 0x30] |>.jrC "att_sp"
    |>.emit [0xFE, 0x3A] |>.jrNC "att_u"
    |>.emit [0xD6, 0x2F, 0xC9]                -- '0'..'9' -> 1..10
    |>.lbl "att_u"
    |>.emit [0xFE, 0x41] |>.jrC "att_sp"
    |>.emit [0xFE, 0x5B] |>.jrNC "att_l"
    |>.emit [0xD6, 0x36, 0xC9]                -- 'A'..'Z' -> 11..36
    |>.lbl "att_l"
    |>.emit [0xFE, 0x61] |>.jrC "att_sp"
    |>.emit [0xFE, 0x7B] |>.jrNC "att_sp"
    |>.emit [0xD6, 0x56, 0xC9]                -- 'a'..'z' -> 11..36
    |>.lbl "att_sp"
    |>.emit [0xAF, 0xC9]

    |>.lbl "draw_20_de"
    |>.emit [0x06, 20]
    |>.lbl "d20_l"
    |>.emit [0x1A, 0x22, 0x13, 0x05]
    |>.jrNZ "d20_l"
    |>.emit [0xC9]

    |>.lbl "draw_str_de"
    |>.emit [0x1A, 0xFE, 0xFF, 0xC8, 0x22, 0x13]
    |>.jr "draw_str_de"

    |>.lbl "draw_hex_a"
    |>.emit [0xF5, 0xCB, 0x37, 0xE6, 0x0F, 0x3C, 0x22]
    |>.emit [0xF1, 0xE6, 0x0F, 0x3C, 0x22, 0xC9]

    |>.lbl "draw_hex_de_b"
    |>.emit [0xC5, 0x1A, 0x13]
    |>.callLbl "draw_hex_a"
    |>.emit [0xC1, 0x05]
    |>.jrNZ "draw_hex_de_b"
    |>.emit [0xC9]

private def emitFormatSol (b0 : Builder) : Builder :=
  b0
    |>.lbl "format_sol_decimal"
    |>.emit (0x21 :: u16le wramAmount)
    |>.emit (0x11 :: u16le wramScratch)
    |>.emit [0x06, 8]
    |>.callLbl "copy_hl_de_b"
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
    |>.emit [0x0D]
    |>.jrNZ "fsol_cmp"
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
    |>.emit [0x79, 0xFE, 4]
    |>.jrC "fsol_pos_ok"
    |>.emit [0x3C]
    |>.lbl "fsol_pos_ok"
    |>.emit (0x21 :: u16le wramFmtBuf)
    |>.emit [0x85, 0x6F, 0x30, 0x01, 0x24, 0x70, 0x0C, 0x79, 0xFE, 8]
    |>.jpC "fsol_digit"
    |>.emit [0x3E, 39]
    |>.emit (0xEA :: u16le (wramFmtBuf + 4))
    |>.emit [0x3E, 0xFF]
    |>.emit (0xEA :: u16le (wramFmtBuf + 9))
    |>.emit (0x21 :: u16le wramFmtBuf)
    |>.emit [0x06, 3]
    |>.lbl "fsol_trim"
    |>.emit [0x7E, 0xFE, 1]
    |>.jrNZ "fsol_done"
    |>.emit [0x36, 0, 0x23, 0x05]
    |>.jrNZ "fsol_trim"
    |>.lbl "fsol_done"
    |>.emit [0xC9]

private def emitStaticData (b0 : Builder) : Builder :=
  b0
    |>.lbl "sys_prog_id"       |>.emit systemProgramId
    |>.lbl "spl_prog_id"       |>.emit splTokenProgramId
    |>.lbl "token2022_prog_id" |>.emit token2022ProgramId
    |>.lbl "compute_budget_id" |>.emit computeBudgetProgramId
    |>.lbl "memo_v2_id"        |>.emit memoV2ProgramId
    |>.lbl "memo_v1_id"        |>.emit memoV1ProgramId
    |>.lbl "pow10_tbl"         |>.emit pow10Lamports
    |>.lbl "font_data"         |>.emit (fontTiles.foldl (fun acc g => acc ++ g) [])
    |>.lbl "tpl_top"           |>.emit (List.replicate 20 tileH)
    |>.lbl "tpl_title"         |>.emit (encodeInvRow "  CHROMATIC SIGNER  ")
    |>.lbl "tpl_div"           |>.emit ([0] ++ List.replicate 18 tileH ++ [0])
    |>.lbl "tpl_bot"           |>.emit (List.replicate 20 tileH)
    |>.lbl "str_ver_leg"       |>.emit (encodeStr "LEGACY TX")
    |>.lbl "str_ver_v0"        |>.emit (encodeStr "V0 ALT TX")
    |>.lbl "str_ver_v1"        |>.emit (encodeStr "V1 CFG TX")
    |>.lbl "str_ver_v2"        |>.emit (encodeStr "V2 PQ TX")
    |>.lbl "str_ver_inv"       |>.emit (encodeStr "INVALID TX")
    |>.lbl "str_pg_lbl"        |>.emit (encodeStr "PG ")
    |>.lbl "str_sig_ok"        |>.emit (encodeStr "SIG:OK")
    |>.lbl "str_no_sig"        |>.emit (encodeStr "NO-SIG")
    |>.lbl "str_danger"        |>.emit (encodeInvStr " !DANGER! ")
    |>.lbl "str_warn"          |>.emit (encodeInvStr "  !WARN!  ")
    |>.lbl "str_safe"          |>.emit (encodeInvStr "   SAFE   ")
    |>.lbl "str_blocked"       |>.emit (encodeInvStr " BLOCKED! ")
    |>.lbl "str_amt_lbl"       |>.emit (encodeStr "AMT:")
    |>.lbl "str_sol_unit"      |>.emit (encodeStr " SOL")
    |>.lbl "str_tok_unit"      |>.emit (encodeStr " TOK")
    |>.lbl "str_id_lbl"        |>.emit (encodeStr "ID: ")
    |>.lbl "str_memo_lbl"      |>.emit (encodeStr "MEMO:")
    |>.lbl "str_to_lbl"        |>.emit (encodeStr "TO:")
    |>.lbl "str_to_alt"        |>.emit (encodeStr "TO: ALT#")
    |>.lbl "str_alt_unres"     |>.emit (encodeStr " (UNRESOLVED ALT)")
    |>.lbl "str_bh_lbl"        |>.emit (encodeStr "BLOCKHASH:")
    |>.lbl "str_ix_danger"     |>.emit (encodeInvStr " RISK: !DANGER! ")
    |>.lbl "str_ix_warn"       |>.emit (encodeInvStr "  RISK: !WARN!  ")
    |>.lbl "str_ix_ok"         |>.emit (encodeStr "RISK: OK")
    |>.lbl "str_bar_next"      |>.emit (encodeInvRow " > NEXT " ++ [0, 0] ++ encodeStr "[B] REJ")
    |>.lbl "str_bar_sign"      |>.emit (encodeInvRow " A SIGN " ++ [0, 0] ++ encodeStr "[B] REJ")
    |>.lbl "str_bar_err"       |>.emit (encodeInvStr " SIGNING BLOCKED! ")
    |>.lbl "str_err_invalid"   |>.emit (encodeStr "ERR: INVALID TX!")
    |>.lbl "str_err_signer"    |>.emit (encodeStr "ERR: NOT A SIGNER")
    |>.lbl "str_sign_locked"   |>.emit (encodeStr "APPROVAL LOCKED")
    |>.lbl "str_st_signed"     |>.emit (encodeInvStr " SIGNED! ED25519  ")
    |>.lbl "str_st_signing"    |>.emit (encodeInvStr " SIGNING ED25519  ")
    |>.lbl "str_st_keyless"    |>.emit (encodeInvStr "KEYLESS: TAP 4-BTN")
    |>.lbl "str_pass_pfx"      |>.emit (encodeStr "PASS: ")
    |>.lbl "str_sig_pfx"       |>.emit (encodeStr "S:")
    |>.lbl "str_foot_wait"     |>.emit (encodeStr "COMPUTING ON CPU")
    |>.lbl "str_st_rejected"   |>.emit (encodeInvStr "  TX REJECTED!    ")
    |>.lbl "str_foot_ready"    |>.emit (encodeStr "ALL PAGES VIEWED")
    |>.lbl "str_foot_lock"     |>.emit (encodeStr "VIEW ALL TO SIGN")
    |>.lbl "str_foot_done"     |>.emit (encodeStr "LEAN4 VERIFIED")
    |>.lbl "str_foot_wiped"    |>.emit (encodeStr "RAM WIPED 8X OK!")
    |>.lbl "str_foot_err"      |>.emit (encodeStr "KERNEL GATE: DENY")
    -- Instruction labels (<= 18 chars each)
    |>.lbl "str_ix_sys_crt"    |>.emit (encodeStr "SYS CREATE ACCT")
    |>.lbl "str_ix_sys_asg"    |>.emit (encodeStr "SYS ASSIGN!")
    |>.lbl "str_ix_sys_xfr"    |>.emit (encodeStr "SYS TRANSFER")
    |>.lbl "str_ix_sys_alc"    |>.emit (encodeStr "SYS ALLOCATE")
    |>.lbl "str_ix_spl_xfr"    |>.emit (encodeStr "SPL TRANSFER")
    |>.lbl "str_ix_spl_app"    |>.emit (encodeStr "SPL APPROVE!")
    |>.lbl "str_ix_spl_aut"    |>.emit (encodeStr "SPL SET AUTH!")
    |>.lbl "str_ix_spl_brn"    |>.emit (encodeStr "SPL BURN")
    |>.lbl "str_ix_spl_cls"    |>.emit (encodeStr "SPL CLOSE ACCT!")
    |>.lbl "str_ix_spl_xck"    |>.emit (encodeStr "SPL XFER CHECKED")
    |>.lbl "str_ix_spl_ack"    |>.emit (encodeStr "SPL APPROVE CHK!")
    |>.lbl "str_ix_spl_bck"    |>.emit (encodeStr "SPL BURN CHECKED")
    |>.lbl "str_ix_cb_heap"    |>.emit (encodeStr "CB HEAP FRAME")
    |>.lbl "str_ix_cb_lim"     |>.emit (encodeStr "CB CU LIMIT")
    |>.lbl "str_ix_cb_prc"     |>.emit (encodeStr "CB CU PRICE")
    |>.lbl "str_ix_cb_acc"     |>.emit (encodeStr "CB ACCT LIMIT")
    |>.lbl "str_ix_memo2"      |>.emit (encodeStr "MEMO V2")
    |>.lbl "str_ix_memo1"      |>.emit (encodeStr "MEMO V1")
    |>.lbl "str_ix_unk"        |>.emit (encodeStr "UNKNOWN PROG!")

def buildMainProgram : List UInt8 :=
  let b : Builder := { base := addrMain }
  let b := emitMainHeader b
  let b := emitParseLegacyV0 b
  let b := emitWalletAndParseLoop b
  let b := emitClassifier b
  let b := emitAltsAndHelpers b
  let b := emitDrawAndLoop b
  let b := emitDrawPage b
  let b := emitDrawHelpers b
  let b := emitFormatSol b
  let b := emitStaticData b
  let b := emitSha512 b
  let b := emitField25519 b
  let b := emitEd25519Sign b
  b.resolve

/-- Build a complete 32 KB MBC0 `.gb` cartridge (DMG + GBC/ModRetro Chromatic dual-mode `$80`)
embedding `txPayload` at `0x4000..0x4FFF`, the 32-byte `walletSeed` at `0x3FBC..0x3FDB`
(all-zero bytes select stateless keyless mode), the 32-byte `walletPubkey` at `0x3FDC..0x3FFB`,
the 1 KB quarter-square table at `0x3A00..0x3DFF`, the 8-round scrub routine at `0x02A0..0x02FF`,
and the 12,288 B precomputed Ed25519 basepoint comb at `0x5000..0x7FFF`. -/
def buildSignerRomWithSeed (txPayload walletPubkey walletSeed : ByteArray) : ByteArray :=
  let base := ByteArray.mk (Array.replicate romSize (0 : UInt8))
  let r1 := patchBytes base 0x0040 [0xD9]
  let r2 := patchBytes r1 0x0100 (0x00 :: 0xC3 :: u16le addrMain)
  let r3 := patchBytes r2 0x0104 nintendoLogo
  let titleBytes := "LEAN-GB SIGNER".toList.map (fun c => UInt8.ofNat c.toNat)
  let r4 := patchBytes r3 0x0134 titleBytes
  let r4b := patchBytes r4 0x0143 [0x80]  -- DMG + GBC/ModRetro Chromatic dual-mode
  let r5 := patchBytes r4b 0x0147 [0x00, 0x00, 0x00]
  let r6 := patchBytes r5 addrVersionDispatch emitVersionDispatch
  let r7 := patchBytes r6 addrConfigMaskCheck emitConfigMaskCheck
  let r8 := patchBytes r7 addrCheckedAdvance emitCheckedAdvance
  let r9 := patchBytes r8 addrCheckExactEnd emitCheckExactEnd
  let r10 := patchBytes r9 addrCompactU16 emitCompactU16
  let r11 := patchBytes r10 addrApprovalGate emitApprovalGate
  let r11b := patchBytes r11 addrScrubRam emitScrubSigningRam
  let r12 := patchBytes r11b addrMain buildMainProgram
  let r13 := patchBytes r12 addrQuarterSquare quarterSquareTable
  let slen := min walletSeed.size 32
  let r14 := if walletSeed.size == 0 then patchBytes r13 addrWalletSeed (List.replicate 32 0)
             else patchByteArray r13 addrWalletSeed (walletSeed.extract 0 slen)
  let wlen := min walletPubkey.size 32
  let r15 := patchByteArray r14 addrWalletPubkey (walletPubkey.extract 0 wlen)
  let len := min txPayload.size maxTxPayloadLen
  let r16 := patchBytes r15 addrTxLen (u16le len)
  let r17 := patchByteArray r16 addrTxPayload (txPayload.extract 0 len)
  let r18 := patchByteArray r17 addrCombTable ed25519CombTable
  finalizeHeader (normalizeRomSize r18)

/-- Build a 32 KB `.gb` cartridge using the default RFC 8032 test seed. -/
def buildSignerRom (txPayload walletPubkey : ByteArray) : ByteArray :=
  buildSignerRomWithSeed txPayload walletPubkey defaultWalletSeed

end LeanGB.SignerRom
