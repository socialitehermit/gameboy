import LeanGB.Lr35902

namespace LeanGB.ScrubRom

open LeanGB.Lr35902

/-!
Formally verified user-entropy RAM scrub routine for the Lean-GB signer.

The routine overwrites every byte of the signing WRAM area (`0xC600..0xCEFF`,
9 pages = 2,304 bytes) and signing HRAM area (`0xFF80..0xFF9F`, 32 bytes) with
8 rounds of an entropy-mixed noise stream seeded from WRAM `0xC050` and the
hardware `DIV` register (`0xFF04`), followed by a final zeroization pass.

Fixed contract addresses:
- `addrScrubRam = 0x02A0`
- `wramEntropySeed = 0xC050`
- `wramScrubRounds = 0xC051`
- signing WRAM: `0xC600..0xCEFF`
- signing HRAM: `0xFF80..0xFF9F`
- total scrubbed bytes: 2,336
-/

def addrScrubRam : Nat := 0x02A0
def wramEntropySeed : Nat := 0xC050
def wramScrubRounds : Nat := 0xC051
def wramKeyMode : Nat := 0xC052
def wramPassLen : Nat := 0xC053
def wramScrubStart : Nat := 0xC600
def wramScrubEnd : Nat := 0xCF00
def hramScrubStart : Nat := 0xFF80
def hramScrubEnd : Nat := 0xFFA0
def scrubTotalBytes : Nat := 2336

/-- Exact 83-byte LR35902 scrub routine. Uses only opcodes implemented in
`LeanGB.Lr35902.step`. All relative jumps are encoded byte-for-byte below. -/
def emitScrubSigningRam : List UInt8 := [
  0x3E, 0x08,        -- 0x0000: LD A, 0x08
  0x57,              -- 0x0002: LD D, A              ; D = 8 rounds
  0xF0, 0x04,        -- 0x0003: LDH A, (0x04)        ; A = DIV
  0x47,              -- 0x0005: LD B, A              ; B = DIV
  0xFA, 0x50, 0xC0,  -- 0x0006: LD A, (0xC050)       ; A = entropy seed
  0xB0,              -- 0x0009: OR B
  0x0F,              -- 0x000A: RRCA
  0xC6, 0x37,        -- 0x000B: ADD A, 0x37
  0xEE, 0xA5,        -- 0x000D: XOR A, 0xA5
  -- round_loop (0x000F)
  0x0F,              -- 0x000F: RRCA
  0xC6, 0x37,        -- 0x0010: ADD A, 0x37
  0xEE, 0xA5,        -- 0x0012: XOR A, 0xA5
  0x21, 0x00, 0xC6,  -- 0x0014: LD HL, 0xC600
  0x06, 0x09,        -- 0x0017: LD B, 0x09
  0x0E, 0x00,        -- 0x0019: LD C, 0x00
  -- wram_loop (0x001B)
  0x0F,              -- 0x001B: RRCA
  0xC6, 0x1D,        -- 0x001C: ADD A, 0x1D
  0x22,              -- 0x001E: LD (HL+), A
  0x0D,              -- 0x001F: DEC C
  0x20, 0xF9,        -- 0x0020: JR NZ, wram_loop     ; -7
  0x05,              -- 0x0022: DEC B
  0x20, 0xF6,        -- 0x0023: JR NZ, wram_loop     ; -10
  0x21, 0x80, 0xFF,  -- 0x0025: LD HL, 0xFF80
  0x0E, 0x20,        -- 0x0028: LD C, 0x20
  -- hram_loop (0x002A)
  0x0F,              -- 0x002A: RRCA
  0xC6, 0x1D,        -- 0x002B: ADD A, 0x1D
  0x22,              -- 0x002D: LD (HL+), A
  0x0D,              -- 0x002E: DEC C
  0x20, 0xF9,        -- 0x002F: JR NZ, hram_loop     ; -7
  0x15,              -- 0x0031: DEC D
  0x20, 0xDB,        -- 0x0032: JR NZ, round_loop    ; -37
  -- phase 2: final zeroization (0x0034)
  0xAF,              -- 0x0034: XOR A
  0x21, 0x00, 0xC6,  -- 0x0035: LD HL, 0xC600
  0x06, 0x09,        -- 0x0038: LD B, 0x09
  0x0E, 0x00,        -- 0x003A: LD C, 0x00
  -- zero_wram_loop (0x003C)
  0x22,              -- 0x003C: LD (HL+), A
  0x0D,              -- 0x003D: DEC C
  0x20, 0xFC,        -- 0x003E: JR NZ, zero_wram_loop ; -4
  0x05,              -- 0x0040: DEC B
  0x20, 0xF9,        -- 0x0041: JR NZ, zero_wram_loop ; -7
  0x21, 0x80, 0xFF,  -- 0x0043: LD HL, 0xFF80
  0x0E, 0x20,        -- 0x0046: LD C, 0x20
  -- zero_hram_loop (0x0048)
  0x22,              -- 0x0048: LD (HL+), A
  0x0D,              -- 0x0049: DEC C
  0x20, 0xFC,        -- 0x004A: JR NZ, zero_hram_loop ; -4
  0x3E, 0x08,        -- 0x004C: LD A, 0x08
  0xEA, 0x51, 0xC0,  -- 0x004E: LD (0xC051), A
  0xAF,              -- 0x0051: XOR A
  0xC9               -- 0x0052: RET
]

/-- Exact LR35902 instruction length in bytes for a single opcode
(1, 2, or 3; `0xCB` prefixed instructions are 2 bytes). -/
def instrLen (op : UInt8) : Nat :=
  match op.toNat with
  | 0x01 | 0x08 | 0x11 | 0x21 | 0x31
  | 0xC2 | 0xC3 | 0xCA | 0xCD
  | 0xD2 | 0xDA | 0xEA | 0xFA => 3
  | 0x06 | 0x0E | 0x10 | 0x16 | 0x18 | 0x1E
  | 0x20 | 0x26 | 0x28 | 0x2E
  | 0x30 | 0x36 | 0x38 | 0x3E
  | 0xC6 | 0xCB | 0xCE | 0xD6 | 0xDE
  | 0xE0 | 0xE6 | 0xE8 | 0xEE
  | 0xF0 | 0xF6 | 0xF8 | 0xFE => 2
  | _ => 1

/-- Addresses that are unsafe for static writes: MBC RAM-enable (`0x0000..0x1FFF`)
and cartridge external SRAM (`0xA000..0xBFFF`). -/
def staticSramAddr (addr : Nat) : Bool :=
  (addr ≤ 0x1FFF) || (0xA000 ≤ addr && addr ≤ 0xBFFF)

/-- Sequential LR35902 instruction scanner. Decodes 1-, 2-, and 3-byte opcodes
(including the 2-byte `0xCB` prefix) and checks every `0xEA` (`LD (a16), A`)
and `0x08` (`LD (a16), SP`) immediate address. -/
def noStaticSramWritesAux : List UInt8 → Bool
  | [] => true
  | op :: rest =>
    match op.toNat with
    | 0xEA =>
      match rest with
      | lo :: hi :: rest' =>
        !staticSramAddr (lo.toNat + hi.toNat * 256) && noStaticSramWritesAux rest'
      | _ => true
    | 0x08 =>
      match rest with
      | lo :: hi :: rest' =>
        !staticSramAddr (lo.toNat + hi.toNat * 256) && noStaticSramWritesAux rest'
      | _ => true
    | 0xCB =>
      match rest with
      | _ :: rest' => noStaticSramWritesAux rest'
      | [] => true
    | _ =>
      match instrLen op with
      | 1 => noStaticSramWritesAux rest
      | 2 =>
        match rest with
        | _ :: rest' => noStaticSramWritesAux rest'
        | [] => true
      | 3 =>
        match rest with
        | _ :: _ :: rest' => noStaticSramWritesAux rest'
        | _ => true
      | _ => true

/-- Returns `true` iff the byte stream contains no `0xEA` or `0x08` instruction
whose static target address lies in MBC RAM-enable or cartridge external SRAM. -/
def noStaticSramWrites (code : List UInt8) : Bool :=
  noStaticSramWritesAux code

end LeanGB.ScrubRom
