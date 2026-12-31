namespace LeanGB.Lr35902

/-!
Sharp LR35902 CPU operational semantics, assembler helpers, and 32 KB MBC0 `.gb`
cartridge builder with verified Nintendo header checksum.
-/

structure CpuState where
  a      : UInt8 := 0
  b      : UInt8 := 0
  c      : UInt8 := 0
  d      : UInt8 := 0
  e      : UInt8 := 0
  h      : UInt8 := 0
  l      : UInt8 := 0
  flagZ  : Bool  := false
  flagN  : Bool  := false
  flagH  : Bool  := false
  flagC  : Bool  := false
  pc     : Nat   := 0
  sp     : Nat   := 0xFFFE
  halted : Bool  := false
  mem    : Nat → UInt8 := fun _ => 0

def CpuState.hl (s : CpuState) : Nat :=
  s.h.toNat * 256 + s.l.toNat

def CpuState.setHL (s : CpuState) (v : Nat) : CpuState :=
  let v16 := v % 65536
  { s with h := UInt8.ofNat (v16 / 256), l := UInt8.ofNat (v16 % 256) }

def CpuState.bc (s : CpuState) : Nat :=
  s.b.toNat * 256 + s.c.toNat

def CpuState.setBC (s : CpuState) (v : Nat) : CpuState :=
  let v16 := v % 65536
  { s with b := UInt8.ofNat (v16 / 256), c := UInt8.ofNat (v16 % 256) }

def CpuState.de (s : CpuState) : Nat :=
  s.d.toNat * 256 + s.e.toNat

def CpuState.setDE (s : CpuState) (v : Nat) : CpuState :=
  let v16 := v % 65536
  { s with d := UInt8.ofNat (v16 / 256), e := UInt8.ofNat (v16 % 256) }

def subFlags (a b : UInt8) : Bool × Bool × Bool × Bool :=
  let res := a - b
  (res == 0, true, (a &&& 0x0F) < (b &&& 0x0F), a < b)

def addFlags (a b : UInt8) : Bool × Bool × Bool × Bool :=
  let res := a + b
  let sum := a.toNat + b.toNat
  (res == 0, false, (a.toNat % 16) + (b.toNat % 16) > 15, sum > 255)

def incFlags (v : UInt8) (oldC : Bool) : Bool × Bool × Bool × Bool :=
  let res := v + 1
  (res == 0, false, (v.toNat % 16) == 15, oldC)

def signExtend (u : UInt8) : Int :=
  if u.toNat < 128 then Int.ofNat u.toNat else Int.ofNat u.toNat - 256

def applyRel (pc : Nat) (rel : UInt8) : Nat :=
  ((Int.ofNat pc + signExtend rel) % 65536).toNat

/-- Fetch one byte at `addr` from `code` (if `addr` is in `0..code.length-1`), else `s.mem`. -/
def fetchByte (code : List UInt8) (s : CpuState) (addr : Nat) : UInt8 :=
  if h : addr < code.length then
    code[addr]
  else
    s.mem addr

/-- Execute one LR35902 instruction from `code` (supporting the exact instruction subset
emitted by verified clear-signer routines). Returns `none` on `RET` (halting subroutine). -/
def step (code : List UInt8) (s : CpuState) : Option CpuState :=
  if s.halted then none
  else
    let op := fetchByte code s s.pc
    let pc1 := (s.pc + 1) % 65536
    match op.toNat with
    | 0x00 => some { s with pc := pc1 }                                       -- NOP
    | 0x02 =>                                                                  -- LD (BC), A
      some { s with mem := fun addr => if addr == s.bc then s.a else s.mem addr, pc := pc1 }
    | 0x03 =>                                                                  -- INC BC
      some { s.setBC (s.bc + 1) with pc := pc1 }
    | 0x04 =>                                                                  -- INC B
      let (z, n, h, c) := incFlags s.b s.flagC
      some { s with b := s.b + 1, flagZ := z, flagN := n, flagH := h, flagC := c, pc := pc1 }
    | 0x05 =>                                                                  -- DEC B
      let res := s.b - 1
      some { s with b := res, flagZ := res == 0, flagN := true, flagH := (s.b &&& 0x0F) == 0, pc := pc1 }
    | 0x01 =>                                                                  -- LD BC, d16
      let lo := fetchByte code s pc1
      let hi := fetchByte code s ((pc1 + 1) % 65536)
      some { s with c := lo, b := hi, pc := (pc1 + 2) % 65536 }
    | 0x06 =>                                                                  -- LD B, d8
      some { s with b := fetchByte code s pc1, pc := (pc1 + 1) % 65536 }
    | 0x09 =>                                                                  -- ADD HL, BC
      let hl := s.hl
      let bc := s.bc
      let sum := hl + bc
      some { s.setHL sum with flagN := false, flagH := (hl % 4096) + (bc % 4096) > 4095, flagC := sum >= 65536, pc := pc1 }
    | 0x0A =>                                                                  -- LD A, (BC)
      some { s with a := s.mem s.bc, pc := pc1 }
    | 0x0B =>                                                                  -- DEC BC
      some { s.setBC (s.bc - 1) with pc := pc1 }
    | 0x0C =>                                                                  -- INC C
      let (z, n, h, c) := incFlags s.c s.flagC
      some { s with c := s.c + 1, flagZ := z, flagN := n, flagH := h, flagC := c, pc := pc1 }
    | 0x0D =>                                                                  -- DEC C
      let res := s.c - 1
      some { s with c := res, flagZ := res == 0, flagN := true, flagH := (s.c &&& 0x0F) == 0, pc := pc1 }
    | 0x0E =>                                                                  -- LD C, d8
      some { s with c := fetchByte code s pc1, pc := (pc1 + 1) % 65536 }
    | 0x0F =>                                                                  -- RRCA
      let cbit := (s.a &&& 1) != 0
      let res := (s.a >>> 1) ||| (if cbit then 0x80 else 0)
      some { s with a := res, flagZ := false, flagN := false, flagH := false, flagC := cbit, pc := pc1 }
    | 0x11 =>                                                                  -- LD DE, d16
      let lo := fetchByte code s pc1
      let hi := fetchByte code s ((pc1 + 1) % 65536)
      some { s with e := lo, d := hi, pc := (pc1 + 2) % 65536 }
    | 0x12 =>                                                                  -- LD (DE), A
      some { s with mem := fun addr => if addr == s.de then s.a else s.mem addr, pc := pc1 }
    | 0x13 =>                                                                  -- INC DE
      some { s.setDE (s.de + 1) with pc := pc1 }
    | 0x14 =>                                                                  -- INC D
      let (z, n, h, c) := incFlags s.d s.flagC
      some { s with d := s.d + 1, flagZ := z, flagN := n, flagH := h, flagC := c, pc := pc1 }
    | 0x15 =>                                                                  -- DEC D
      let res := s.d - 1
      some { s with d := res, flagZ := res == 0, flagN := true, flagH := (s.d &&& 0x0F) == 0, pc := pc1 }
    | 0x18 =>                                                                  -- JR r8
      let rel := fetchByte code s pc1
      let nextPc := (pc1 + 1) % 65536
      some { s with pc := applyRel nextPc rel }
    | 0x19 =>                                                                  -- ADD HL, DE
      let hl := s.hl
      let de := s.de
      let sum := hl + de
      some { s.setHL sum with flagN := false, flagH := (hl % 4096) + (de % 4096) > 4095, flagC := sum >= 65536, pc := pc1 }
    | 0x1A =>                                                                  -- LD A, (DE)
      some { s with a := s.mem s.de, pc := pc1 }
    | 0x1B =>                                                                  -- DEC DE
      some { s.setDE (s.de - 1) with pc := pc1 }
    | 0x1C =>                                                                  -- INC E
      let (z, n, h, c) := incFlags s.e s.flagC
      some { s with e := s.e + 1, flagZ := z, flagN := n, flagH := h, flagC := c, pc := pc1 }
    | 0x1D =>                                                                  -- DEC E
      let res := s.e - 1
      some { s with e := res, flagZ := res == 0, flagN := true, flagH := (s.e &&& 0x0F) == 0, pc := pc1 }
    | 0x20 =>                                                                  -- JR NZ, r8
      let rel := fetchByte code s pc1
      let nextPc := (pc1 + 1) % 65536
      some { s with pc := if !s.flagZ then applyRel nextPc rel else nextPc }
    | 0x21 =>                                                                  -- LD HL, d16
      let lo := fetchByte code s pc1
      let hi := fetchByte code s ((pc1 + 1) % 65536)
      some { s with l := lo, h := hi, pc := (pc1 + 2) % 65536 }
    | 0x22 =>                                                                  -- LD (HL+), A
      some { (s.setHL (s.hl + 1)) with mem := fun addr => if addr == s.hl then s.a else s.mem addr, pc := pc1 }
    | 0x23 =>                                                                  -- INC HL
      some { s.setHL (s.hl + 1) with pc := pc1 }
    | 0x28 =>                                                                  -- JR Z, r8
      let rel := fetchByte code s pc1
      let nextPc := (pc1 + 1) % 65536
      some { s with pc := if s.flagZ then applyRel nextPc rel else nextPc }
    | 0x29 =>                                                                  -- ADD HL, HL
      let hl := s.hl
      let sum := hl + hl
      some { s.setHL sum with flagN := false, flagH := (hl % 4096) + (hl % 4096) > 4095, flagC := sum >= 65536, pc := pc1 }
    | 0x2A =>                                                                  -- LD A, (HL+)
      let val := s.mem s.hl
      some { s.setHL (s.hl + 1) with a := val, pc := pc1 }
    | 0x2B =>                                                                  -- DEC HL
      some { s.setHL (s.hl - 1) with pc := pc1 }
    | 0x2C =>                                                                  -- INC L
      let (z, n, h, c) := incFlags s.l s.flagC
      some { s with l := s.l + 1, flagZ := z, flagN := n, flagH := h, flagC := c, pc := pc1 }
    | 0x2D =>                                                                  -- DEC L
      let res := s.l - 1
      some { s with l := res, flagZ := res == 0, flagN := true, flagH := (s.l &&& 0x0F) == 0, pc := pc1 }
    | 0x30 =>                                                                  -- JR NC, r8
      let rel := fetchByte code s pc1
      let nextPc := (pc1 + 1) % 65536
      some { s with pc := if !s.flagC then applyRel nextPc rel else nextPc }
    | 0x31 =>                                                                  -- LD SP, d16
      let lo := fetchByte code s pc1
      let hi := fetchByte code s ((pc1 + 1) % 65536)
      some { s with sp := lo.toNat + hi.toNat * 256, pc := (pc1 + 2) % 65536 }
    | 0x32 =>                                                                  -- LD (HL-), A
      some { (s.setHL (s.hl - 1)) with mem := fun addr => if addr == s.hl then s.a else s.mem addr, pc := pc1 }
    | 0x37 =>                                                                  -- SCF
      some { s with flagN := false, flagH := false, flagC := true, pc := pc1 }
    | 0x38 =>                                                                  -- JR C, r8
      let rel := fetchByte code s pc1
      let nextPc := (pc1 + 1) % 65536
      some { s with pc := if s.flagC then applyRel nextPc rel else nextPc }
    | 0x39 =>                                                                  -- ADD HL, SP
      let hl := s.hl
      let sum := hl + s.sp
      some { s.setHL sum with flagN := false, flagH := (hl % 4096) + (s.sp % 4096) > 4095, flagC := sum >= 65536, pc := pc1 }
    | 0x3A =>                                                                  -- LD A, (HL-)
      let val := s.mem s.hl
      some { s.setHL (s.hl - 1) with a := val, pc := pc1 }
    | 0x3D =>                                                                  -- DEC A
      let res := s.a - 1
      some { s with a := res, flagZ := res == 0, flagN := true, flagH := (s.a &&& 0x0F) == 0, pc := pc1 }
    | 0x3C =>                                                                  -- INC A
      let (z, n, h, c) := incFlags s.a s.flagC
      some { s with a := s.a + 1, flagZ := z, flagN := n, flagH := h, flagC := c, pc := pc1 }
    | 0x3E =>                                                                  -- LD A, d8
      some { s with a := fetchByte code s pc1, pc := (pc1 + 1) % 65536 }
    | 0x3F =>                                                                  -- CCF
      some { s with flagN := false, flagH := false, flagC := !s.flagC, pc := pc1 }
    | 0x46 =>                                                                  -- LD B, (HL)
      some { s with b := s.mem s.hl, pc := pc1 }
    | 0x47 => some { s with b := s.a, pc := pc1 }                              -- LD B, A
    | 0x4E =>                                                                  -- LD C, (HL)
      some { s with c := s.mem s.hl, pc := pc1 }
    | 0x4F => some { s with c := s.a, pc := pc1 }                              -- LD C, A
    | 0x57 => some { s with d := s.a, pc := pc1 }                              -- LD D, A
    | 0x5F => some { s with e := s.a, pc := pc1 }                              -- LD E, A
    | 0x67 => some { s with h := s.a, pc := pc1 }                              -- LD H, A
    | 0x6F => some { s with l := s.a, pc := pc1 }                              -- LD L, A
    | 0x76 => some { s with halted := true, pc := pc1 }                        -- HALT
    | 0x77 =>                                                                  -- LD (HL), A
      some { s with mem := fun addr => if addr == s.hl then s.a else s.mem addr, pc := pc1 }
    | 0x78 => some { s with a := s.b, pc := pc1 }                              -- LD A, B
    | 0x79 => some { s with a := s.c, pc := pc1 }                              -- LD A, C
    | 0x7A => some { s with a := s.d, pc := pc1 }                              -- LD A, D
    | 0x7B => some { s with a := s.e, pc := pc1 }                              -- LD A, E
    | 0x7C => some { s with a := s.h, pc := pc1 }                              -- LD A, H
    | 0x7D => some { s with a := s.l, pc := pc1 }                              -- LD A, L
    | 0x7E =>                                                                  -- LD A, (HL)
      some { s with a := s.mem s.hl, pc := pc1 }
    | 0xAF =>                                                                  -- XOR A
      some { s with a := 0, flagZ := true, flagN := false, flagH := false, flagC := false, pc := pc1 }
    | 0xB0 =>                                                                  -- OR B
      let res := s.a ||| s.b
      some { s with a := res, flagZ := res == 0, flagN := false, flagH := false, flagC := false, pc := pc1 }
    | 0xB1 =>                                                                  -- OR C
      let res := s.a ||| s.c
      some { s with a := res, flagZ := res == 0, flagN := false, flagH := false, flagC := false, pc := pc1 }
    | 0xB6 =>                                                                  -- OR (HL)
      let res := s.a ||| s.mem s.hl
      some { s with a := res, flagZ := res == 0, flagN := false, flagH := false, flagC := false, pc := pc1 }
    | 0xB7 =>                                                                  -- OR A
      some { s with flagZ := s.a == 0, flagN := false, flagH := false, flagC := false, pc := pc1 }
    | 0xB8 =>                                                                  -- CP B
      let (z, n, h, c) := subFlags s.a s.b
      some { s with flagZ := z, flagN := n, flagH := h, flagC := c, pc := pc1 }
    | 0xB9 =>                                                                  -- CP C
      let (z, n, h, c) := subFlags s.a s.c
      some { s with flagZ := z, flagN := n, flagH := h, flagC := c, pc := pc1 }
    | 0xBA =>                                                                  -- CP D
      let (z, n, h, c) := subFlags s.a s.d
      some { s with flagZ := z, flagN := n, flagH := h, flagC := c, pc := pc1 }
    | 0xBB =>                                                                  -- CP E
      let (z, n, h, c) := subFlags s.a s.e
      some { s with flagZ := z, flagN := n, flagH := h, flagC := c, pc := pc1 }
    | 0xC6 =>                                                                  -- ADD A, d8
      let d8 := fetchByte code s pc1
      let (z, n, h, c) := addFlags s.a d8
      some { s with a := s.a + d8, flagZ := z, flagN := n, flagH := h, flagC := c, pc := (pc1 + 1) % 65536 }
    | 0xC9 => none                                                             -- RET (subroutine exit)
    | 0xCB =>                                                                  -- CB prefix
      let cb := fetchByte code s pc1
      let pc2 := (pc1 + 1) % 65536
      match cb.toNat with
      | 0x38 =>                                                                -- SRL B
        let cbit := (s.b &&& 1) != 0
        let res := s.b >>> 1
        some { s with b := res, flagZ := res == 0, flagN := false, flagH := false, flagC := cbit, pc := pc2 }
      | 0x3F =>                                                                -- SRL A
        let cbit := (s.a &&& 1) != 0
        let res := s.a >>> 1
        some { s with a := res, flagZ := res == 0, flagN := false, flagH := false, flagC := cbit, pc := pc2 }
      | 0x50 =>                                                                -- BIT 2, B
        some { s with flagZ := (s.b &&& 0x04) == 0, flagN := false, flagH := true, pc := pc2 }
      | 0x58 =>                                                                -- BIT 3, B
        some { s with flagZ := (s.b &&& 0x08) == 0, flagN := false, flagH := true, pc := pc2 }
      | 0x60 =>                                                                -- BIT 4, B
        some { s with flagZ := (s.b &&& 0x10) == 0, flagN := false, flagH := true, pc := pc2 }
      | 0x7F =>                                                                -- BIT 7, A
        some { s with flagZ := (s.a &&& 0x80) == 0, flagN := false, flagH := true, pc := pc2 }
      | _ => none
    | 0xD6 =>                                                                  -- SUB d8
      let d8 := fetchByte code s pc1
      let (z, n, h, c) := subFlags s.a d8
      some { s with a := s.a - d8, flagZ := z, flagN := n, flagH := h, flagC := c, pc := (pc1 + 1) % 65536 }
    | 0xE0 =>                                                                  -- LDH (a8), A
      let a8 := fetchByte code s pc1
      let addr := 0xFF00 + a8.toNat
      some { s with mem := fun x => if x == addr then s.a else s.mem x, pc := (pc1 + 1) % 65536 }
    | 0xE6 =>                                                                  -- AND d8
      let res := s.a &&& fetchByte code s pc1
      some { s with a := res, flagZ := res == 0, flagN := false, flagH := true, flagC := false, pc := (pc1 + 1) % 65536 }
    | 0xEA =>                                                                  -- LD (a16), A
      let lo := fetchByte code s pc1
      let hi := fetchByte code s ((pc1 + 1) % 65536)
      let addr := lo.toNat + hi.toNat * 256
      some { s with mem := fun x => if x == addr then s.a else s.mem x, pc := (pc1 + 2) % 65536 }
    | 0xEE =>                                                                  -- XOR d8
      let d8 := fetchByte code s pc1
      let res := s.a ^^^ d8
      some { s with a := res, flagZ := res == 0, flagN := false, flagH := false, flagC := false, pc := (pc1 + 1) % 65536 }
    | 0xF0 =>                                                                  -- LDH A, (a8)
      let a8 := fetchByte code s pc1
      some { s with a := s.mem (0xFF00 + a8.toNat), pc := (pc1 + 1) % 65536 }
    | 0xF6 =>                                                                  -- OR d8
      let res := s.a ||| fetchByte code s pc1
      some { s with a := res, flagZ := res == 0, flagN := false, flagH := false, flagC := false, pc := (pc1 + 1) % 65536 }
    | 0xFA =>                                                                  -- LD A, (a16)
      let lo := fetchByte code s pc1
      let hi := fetchByte code s ((pc1 + 1) % 65536)
      let addr := lo.toNat + hi.toNat * 256
      some { s with a := s.mem addr, pc := (pc1 + 2) % 65536 }
    | 0xFE =>                                                                  -- CP d8
      let d8 := fetchByte code s pc1
      let (z, n, h, c) := subFlags s.a d8
      some { s with flagZ := z, flagN := n, flagH := h, flagC := c, pc := (pc1 + 1) % 65536 }
    | _ => none

/-- Run LR35902 subroutine with bounded fuel until `RET` or `HALT`. -/
def runFuel (code : List UInt8) : Nat → CpuState → CpuState
  | 0, s => s
  | n + 1, s =>
    match step code s with
    | none => s
    | some s' => runFuel code n s'

/-! ## Compact Cartridge Constants & Checksum Builder -/

def romSize : Nat := 32768

/-- Official 48-byte Game Boy boot logo required at `0x0104..0x0133`. -/
def nintendoLogo : List UInt8 := [
  0xCE, 0xED, 0x66, 0x66, 0xCC, 0x0D, 0x00, 0x0B,
  0x03, 0x73, 0x00, 0x83, 0x00, 0x0C, 0x00, 0x0D,
  0x00, 0x08, 0x11, 0x1F, 0x88, 0x89, 0x00, 0x0E,
  0xDC, 0xCC, 0x6E, 0xE6, 0xDD, 0xDD, 0xD9, 0x99,
  0xBB, 0xBB, 0x67, 0x63, 0x6E, 0x0E, 0xEC, 0xCC,
  0xDD, 0xDC, 0x99, 0x9F, 0xBB, 0xB9, 0x33, 0x3E
]

/-- Compute standard Game Boy header checksum over `0x0134..0x014C` (25 bytes). -/
def calcHeaderChecksumAux (rom : ByteArray) : Nat → UInt8 → UInt8
  | 0, acc => acc
  | n + 1, acc =>
    let idx := 0x0134 + n
    let b := if idx < rom.size then rom.get! idx else 0
    calcHeaderChecksumAux rom n (acc - b - 1)

def calcHeaderChecksum (rom : ByteArray) : UInt8 :=
  calcHeaderChecksumAux rom 25 0

private theorem byteArray_get!_set!_ne (rom : ByteArray) (k i : Nat) (v : UInt8) (hne : k ≠ i) :
    (rom.set! k v).get! i = rom.get! i := by
  simp only [ByteArray.set!, ByteArray.get!, Array.set!, Array.setIfInBounds]
  by_cases hk : k < rom.data.size
  · simp only [dite_eq_left hk, Array.getElem!_eq_getD, Array.getD, Array.size_set]
    by_cases hi : i < rom.data.size
    · simp only [dite_eq_left hi]
      exact Array.getElem_set_ne hk hi hne
    · simp only [dite_eq_right hi]
  · simp only [dite_eq_right hk]

private theorem byteArray_get!_set!_eq (rom : ByteArray) (k : Nat) (v : UInt8) (hk : k < rom.size) :
    (rom.set! k v).get! k = v := by
  simp only [ByteArray.set!, ByteArray.get!, Array.set!, Array.setIfInBounds]
  have hkd : k < rom.data.size := hk
  simp only [dite_eq_left hkd, Array.getElem!_eq_getD, Array.getD, Array.size_set]
  exact Array.getElem_set_self hkd

theorem calcHeaderChecksumAux_set!_ge (rom : ByteArray) (k n : Nat) (v : UInt8)
    (hk : 0x0134 + n ≤ k) (acc : UInt8) :
    calcHeaderChecksumAux (rom.set! k v) n acc = calcHeaderChecksumAux rom n acc := by
  induction n generalizing acc with
  | zero => rfl
  | succ n ih =>
    simp only [calcHeaderChecksumAux, ByteArray.size_set!]
    rw [byteArray_get!_set!_ne rom k (0x0134 + n) v (by omega)]
    exact ih (by omega) _

theorem calcHeaderChecksum_set!_ge (rom : ByteArray) (k : Nat) (v : UInt8)
    (hk : 0x014D ≤ k) :
    calcHeaderChecksum (rom.set! k v) = calcHeaderChecksum rom :=
  calcHeaderChecksumAux_set!_ge rom k 25 v (by omega) 0

/-- Compute standard Game Boy 16-bit global checksum (excluding `0x014E..0x014F`). -/
def calcGlobalChecksum (rom : ByteArray) : UInt16 :=
  Id.run do
    let mut s : UInt16 := 0
    for i in [0:rom.size] do
      if i != 0x014E && i != 0x014F then
        s := s + (rom.get! i).toUInt16
    return s

def patchBytes (rom : ByteArray) (addr : Nat) : List UInt8 → ByteArray
  | [] => rom
  | b :: bs =>
    let r' := if addr < rom.size then rom.set! addr b else rom
    patchBytes r' (addr + 1) bs

def patchByteArrayAux (rom : ByteArray) (addr : Nat) (src : ByteArray) : Nat → Nat → ByteArray
  | _, 0 => rom
  | i, rem + 1 =>
    let r' := if addr + i < rom.size then rom.set! (addr + i) (src.get! i) else rom
    patchByteArrayAux r' addr src (i + 1) rem

def patchByteArray (rom : ByteArray) (addr : Nat) (src : ByteArray) : ByteArray :=
  patchByteArrayAux rom addr src 0 src.size

def finalizeHeader (rom : ByteArray) : ByteArray :=
  let hchk := calcHeaderChecksum rom
  let r1 := if 0x014D < rom.size then rom.set! 0x014D hchk else rom
  let gchk := calcGlobalChecksum r1
  let hi := UInt8.ofNat (gchk.toNat / 256)
  let lo := UInt8.ofNat (gchk.toNat % 256)
  let r2 := if 0x014E < r1.size then r1.set! 0x014E hi else r1
  if 0x014F < r2.size then r2.set! 0x014F lo else r2

/-- Pad or truncate an array to exact 32,768 bytes (`romSize`). -/
def normalizeRomSize (rom : ByteArray) : ByteArray :=
  let n := min rom.size romSize
  ByteArray.mk (Array.ofFn (fun i : Fin romSize =>
    if i.val < n then rom.get! i.val else 0))

theorem normalizeRomSize_size (rom : ByteArray) :
    (normalizeRomSize rom).size = romSize := by
  dsimp only [normalizeRomSize]
  exact Array.size_ofFn

theorem patchBytes_size (rom : ByteArray) (addr : Nat) (bytes : List UInt8) :
    (patchBytes rom addr bytes).size = rom.size := by
  induction bytes generalizing rom addr with
  | nil => rfl
  | cons b bs ih =>
    simp only [patchBytes]
    rw [ih]
    split
    · exact ByteArray.size_set! _ _ _
    · rfl

theorem finalizeHeader_size (rom : ByteArray) :
    (finalizeHeader rom).size = rom.size := by
  unfold finalizeHeader
  repeat (split <;> simp_all [ByteArray.size_set!])

theorem finalizeHeader_header_checksum (rom : ByteArray) (hsz : 0x014F < rom.size) :
    calcHeaderChecksum (finalizeHeader rom) = (finalizeHeader rom).get! 0x014D := by
  unfold finalizeHeader
  have h1 : 0x014D < rom.size := by omega
  simp only [ite_eq_left h1]
  have h2 : 0x014E < (rom.set! 0x014D (calcHeaderChecksum rom)).size := by
    rw [ByteArray.size_set!]; omega
  simp only [ite_eq_left h2]
  have h3 : 0x014F < ((rom.set! 0x014D (calcHeaderChecksum rom)).set! 0x014E
      (UInt8.ofNat ((calcGlobalChecksum (rom.set! 0x014D (calcHeaderChecksum rom))).toNat / 256))).size := by
    rw [ByteArray.size_set!, ByteArray.size_set!]; omega
  simp only [ite_eq_left h3]
  rw [calcHeaderChecksum_set!_ge _ 0x014F _ (by omega)]
  rw [calcHeaderChecksum_set!_ge _ 0x014E _ (by omega)]
  rw [calcHeaderChecksum_set!_ge _ 0x014D _ (by omega)]
  rw [byteArray_get!_set!_ne _ 0x014F 0x014D _ (by omega)]
  rw [byteArray_get!_set!_ne _ 0x014E 0x014D _ (by omega)]
  exact (byteArray_get!_set!_eq rom 0x014D (calcHeaderChecksum rom) h1).symm

/-- Pure assembler state tracking address and emitted bytes. -/
structure Asm where
  base  : Nat
  bytes : Array UInt8
  labels : List (String × Nat) := []

def Asm.mkAt (base : Nat) : Asm :=
  { base := base, bytes := #[], labels := [] }

def Asm.pc (a : Asm) : Nat :=
  a.base + a.bytes.size

def Asm.emit (a : Asm) (bs : List UInt8) : Asm :=
  { a with bytes := bs.foldl (fun acc b => acc.push b) a.bytes }

def Asm.label (a : Asm) (name : String) : Asm :=
  { a with labels := (name, a.pc) :: a.labels }

def Asm.lookupLabel (a : Asm) (name : String) : Nat :=
  match a.labels.find? (fun p => p.1 == name) with
  | some (_, addr) => addr
  | none => 0

def u16le (v : Nat) : List UInt8 :=
  [UInt8.ofNat (v % 256), UInt8.ofNat ((v / 256) % 256)]

/-- Build a relative offset byte from `nextPc` to `target`. -/
def relByte (nextPc target : Nat) : UInt8 :=
  let diff : Int := Int.ofNat target - Int.ofNat nextPc
  UInt8.ofNat ((diff % 256 + 256) % 256).toNat

/-- Structured LR35902 code builder supporting two-pass label fixups (`JR` and `JP`/`CALL`/`LD d16`). -/
structure Fixup where
  offset : Nat    -- byte offset inside `bytes`
  target : String -- target label name
  isRel  : Bool   -- true = 1-byte JR rel8 from nextPc, false = 2-byte u16le
  deriving Repr

structure Builder where
  base   : Nat
  bytes  : Array UInt8 := #[]
  labels : List (String × Nat) := []
  fixups : List Fixup := []

def Builder.pc (b : Builder) : Nat := b.base + b.bytes.size
def Builder.emit (b : Builder) (bs : List UInt8) : Builder :=
  { b with bytes := bs.foldl (fun acc x => acc.push x) b.bytes }
def Builder.lbl (b : Builder) (name : String) : Builder :=
  { b with labels := (name, b.pc) :: b.labels }

def Builder.lookup (b : Builder) (name : String) : Nat :=
  match b.labels.find? (fun p => p.1 == name) with
  | some (_, a) => a
  | none => panic! s!"Unknown LR35902 label: {name}"

def Builder.jp (b : Builder) (name : String) : Builder :=
  let off := b.bytes.size + 1
  { b.emit [0xC3, 0, 0] with fixups := { offset := off, target := name, isRel := false } :: b.fixups }

def Builder.jpZ (b : Builder) (name : String) : Builder :=
  let off := b.bytes.size + 1
  { b.emit [0xCA, 0, 0] with fixups := { offset := off, target := name, isRel := false } :: b.fixups }

def Builder.jpNZ (b : Builder) (name : String) : Builder :=
  let off := b.bytes.size + 1
  { b.emit [0xC2, 0, 0] with fixups := { offset := off, target := name, isRel := false } :: b.fixups }

def Builder.jpC (b : Builder) (name : String) : Builder :=
  let off := b.bytes.size + 1
  { b.emit [0xDA, 0, 0] with fixups := { offset := off, target := name, isRel := false } :: b.fixups }

def Builder.jpNC (b : Builder) (name : String) : Builder :=
  let off := b.bytes.size + 1
  { b.emit [0xD2, 0, 0] with fixups := { offset := off, target := name, isRel := false } :: b.fixups }

def Builder.callLbl (b : Builder) (name : String) : Builder :=
  let off := b.bytes.size + 1
  { b.emit [0xCD, 0, 0] with fixups := { offset := off, target := name, isRel := false } :: b.fixups }

def Builder.callAddr (b : Builder) (addr : Nat) : Builder :=
  b.emit (0xCD :: u16le addr)

def Builder.ldHL_lbl (b : Builder) (name : String) : Builder :=
  let off := b.bytes.size + 1
  { b.emit [0x21, 0, 0] with fixups := { offset := off, target := name, isRel := false } :: b.fixups }

def Builder.ldDE_lbl (b : Builder) (name : String) : Builder :=
  let off := b.bytes.size + 1
  { b.emit [0x11, 0, 0] with fixups := { offset := off, target := name, isRel := false } :: b.fixups }

def Builder.jr (b : Builder) (name : String) : Builder :=
  let off := b.bytes.size + 1
  { b.emit [0x18, 0] with fixups := { offset := off, target := name, isRel := true } :: b.fixups }

def Builder.jrZ (b : Builder) (name : String) : Builder :=
  let off := b.bytes.size + 1
  { b.emit [0x28, 0] with fixups := { offset := off, target := name, isRel := true } :: b.fixups }

def Builder.jrNZ (b : Builder) (name : String) : Builder :=
  let off := b.bytes.size + 1
  { b.emit [0x20, 0] with fixups := { offset := off, target := name, isRel := true } :: b.fixups }

def Builder.jrC (b : Builder) (name : String) : Builder :=
  let off := b.bytes.size + 1
  { b.emit [0x38, 0] with fixups := { offset := off, target := name, isRel := true } :: b.fixups }

def Builder.jrNC (b : Builder) (name : String) : Builder :=
  let off := b.bytes.size + 1
  { b.emit [0x30, 0] with fixups := { offset := off, target := name, isRel := true } :: b.fixups }

def Builder.resolve (b : Builder) : List UInt8 :=
  Id.run do
    let mut arr := b.bytes
    for f in b.fixups do
      let tgt := b.lookup f.target
      if f.isRel then
        let nextPc := b.base + f.offset + 1
        let diff : Int := Int.ofNat tgt - Int.ofNat nextPc
        if diff < -128 || diff > 127 then
          panic! s!"JR out of range to {f.target}: diff={diff}"
        arr := arr.set! f.offset (relByte nextPc tgt)
      else
        arr := arr.set! f.offset (UInt8.ofNat (tgt % 256))
        arr := arr.set! (f.offset + 1) (UInt8.ofNat ((tgt / 256) % 256))
    return arr.toList

end LeanGB.Lr35902
