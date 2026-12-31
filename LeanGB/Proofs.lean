import LeanGB.Lr35902
import LeanGB.SolanaTx
import LeanGB.SignerRom

namespace LeanGB.Proofs

open LeanGB.Lr35902
open LeanGB.SolanaTx
open LeanGB.SignerRom

/-! ## 1. Cartridge Size & Header Checksum Proofs -/

theorem rom_size_32768 (txPayload walletPubkey walletSeed : ByteArray) :
    (buildSignerRomWithSeed txPayload walletPubkey walletSeed).size = 32768 := by
  unfold buildSignerRomWithSeed
  rw [finalizeHeader_size, normalizeRomSize_size]
  rfl

theorem rom_header_checksum_ok (txPayload walletPubkey walletSeed : ByteArray) :
    calcHeaderChecksum (buildSignerRomWithSeed txPayload walletPubkey walletSeed) =
      (buildSignerRomWithSeed txPayload walletPubkey walletSeed).get! 0x014D := by
  unfold buildSignerRomWithSeed
  exact finalizeHeader_header_checksum _ (by rw [normalizeRomSize_size]; decide)

/-! ## 2. Exact Verified LR35902 Subroutine Proofs -/

private theorem u8_eq_of_toNat {x y : UInt8} (h : x.toNat = y.toNat) : x = y :=
  UInt8.toNat_inj.mp h

private theorem runFuel_step_some (code : List UInt8) (n : Nat) (s s' : CpuState)
    (h : step code s = some s') :
    runFuel code (n + 1) s = runFuel code n s' := by
  simp [runFuel, h]

private theorem runFuel_step_none (code : List UInt8) (n : Nat) (s : CpuState)
    (h : step code s = none) :
    runFuel code (n + 1) s = s := by
  simp [runFuel, h]

private theorem fetch_in (code : List UInt8) (s : CpuState) (i : Nat) (h : i < code.length) :
    fetchByte code s i = code[i] := by
  unfold fetchByte
  exact dite_eq_left h

private theorem fetch_at (code : List UInt8) (s : CpuState) (i j : Nat) (hij : i = j)
    (h : j < code.length) : fetchByte code s i = code[j] := by
  subst hij; exact fetch_in code s i h

private theorem step_ld_a_hli (code : List UInt8) (s : CpuState) (pc1 : Nat)
    (hh : s.halted = false) (hpc : s.pc = pc1) (hop : fetchByte code s pc1 = 0x2A) :
    step code s = some { s.setHL (s.hl + 1) with a := s.mem s.hl, pc := (pc1 + 1) % 65536 } := by
  unfold step; simp [hh, hpc, hop]

private theorem step_ld_b_a (code : List UInt8) (s : CpuState) (pc1 : Nat)
    (hh : s.halted = false) (hpc : s.pc = pc1) (hop : fetchByte code s pc1 = 0x47) :
    step code s = some { s with b := s.a, pc := (pc1 + 1) % 65536 } := by
  unfold step; simp [hh, hpc, hop]

private theorem step_ld_c_a (code : List UInt8) (s : CpuState) (pc1 : Nat)
    (hh : s.halted = false) (hpc : s.pc = pc1) (hop : fetchByte code s pc1 = 0x4F) :
    step code s = some { s with c := s.a, pc := (pc1 + 1) % 65536 } := by
  unfold step; simp [hh, hpc, hop]

private theorem step_ld_a_b (code : List UInt8) (s : CpuState) (pc1 : Nat)
    (hh : s.halted = false) (hpc : s.pc = pc1) (hop : fetchByte code s pc1 = 0x78) :
    step code s = some { s with a := s.b, pc := (pc1 + 1) % 65536 } := by
  unfold step; simp [hh, hpc, hop]

private theorem step_ld_a_c (code : List UInt8) (s : CpuState) (pc1 : Nat)
    (hh : s.halted = false) (hpc : s.pc = pc1) (hop : fetchByte code s pc1 = 0x79) :
    step code s = some { s with a := s.c, pc := (pc1 + 1) % 65536 } := by
  unfold step; simp [hh, hpc, hop]

private theorem step_ld_c_d8 (code : List UInt8) (s : CpuState) (pc1 : Nat) (d : UInt8)
    (hh : s.halted = false) (hpc : s.pc = pc1) (hop : fetchByte code s pc1 = 0x0E)
    (hd : fetchByte code s ((pc1 + 1) % 65536) = d) :
    step code s = some { s with c := d, pc := ((pc1 + 1) % 65536 + 1) % 65536 } := by
  unfold step; simp [hh, hpc, hop, hd]

private theorem step_ld_a_d8 (code : List UInt8) (s : CpuState) (pc1 : Nat) (d : UInt8)
    (hh : s.halted = false) (hpc : s.pc = pc1) (hop : fetchByte code s pc1 = 0x3E)
    (hd : fetchByte code s ((pc1 + 1) % 65536) = d) :
    step code s = some { s with a := d, pc := ((pc1 + 1) % 65536 + 1) % 65536 } := by
  unfold step; simp [hh, hpc, hop, hd]

private theorem step_inc_hl (code : List UInt8) (s : CpuState) (pc1 : Nat)
    (hh : s.halted = false) (hpc : s.pc = pc1) (hop : fetchByte code s pc1 = 0x23) :
    step code s = some { s.setHL (s.hl + 1) with pc := (pc1 + 1) % 65536 } := by
  unfold step; simp [hh, hpc, hop]

private theorem step_or_hl (code : List UInt8) (s : CpuState) (pc1 : Nat)
    (hh : s.halted = false) (hpc : s.pc = pc1) (hop : fetchByte code s pc1 = 0xB6) :
    let res := s.a ||| s.mem s.hl
    step code s = some { s with a := res, flagZ := res == 0, flagN := false, flagH := false, flagC := false, pc := (pc1 + 1) % 65536 } := by
  unfold step; simp [hh, hpc, hop]

private theorem step_or_a (code : List UInt8) (s : CpuState) (pc1 : Nat)
    (hh : s.halted = false) (hpc : s.pc = pc1) (hop : fetchByte code s pc1 = 0xB7) :
    step code s = some { s with flagZ := s.a == 0, flagN := false, flagH := false, flagC := false, pc := (pc1 + 1) % 65536 } := by
  unfold step; simp [hh, hpc, hop]

private theorem step_xor_a (code : List UInt8) (s : CpuState) (pc1 : Nat)
    (hh : s.halted = false) (hpc : s.pc = pc1) (hop : fetchByte code s pc1 = 0xAF) :
    step code s = some { s with a := 0, flagZ := true, flagN := false, flagH := false, flagC := false, pc := (pc1 + 1) % 65536 } := by
  unfold step; simp [hh, hpc, hop]

private theorem step_and_d8 (code : List UInt8) (s : CpuState) (pc1 : Nat) (d : UInt8)
    (hh : s.halted = false) (hpc : s.pc = pc1) (hop : fetchByte code s pc1 = 0xE6)
    (hd : fetchByte code s ((pc1 + 1) % 65536) = d) :
    let res := s.a &&& d
    step code s = some { s with a := res, flagZ := res == 0, flagN := false, flagH := true, flagC := false, pc := ((pc1 + 1) % 65536 + 1) % 65536 } := by
  unfold step; simp [hh, hpc, hop, hd]

private theorem step_add_d8 (code : List UInt8) (s : CpuState) (pc1 : Nat) (d : UInt8)
    (hh : s.halted = false) (hpc : s.pc = pc1) (hop : fetchByte code s pc1 = 0xC6)
    (hd : fetchByte code s ((pc1 + 1) % 65536) = d) :
    let (z, n, h, c) := addFlags s.a d
    step code s = some { s with a := s.a + d, flagZ := z, flagN := n, flagH := h, flagC := c, pc := ((pc1 + 1) % 65536 + 1) % 65536 } := by
  unfold step; simp [hh, hpc, hop, hd]

private theorem step_sub_d8 (code : List UInt8) (s : CpuState) (pc1 : Nat) (d : UInt8)
    (hh : s.halted = false) (hpc : s.pc = pc1) (hop : fetchByte code s pc1 = 0xD6)
    (hd : fetchByte code s ((pc1 + 1) % 65536) = d) :
    let (z, n, h, c) := subFlags s.a d
    step code s = some { s with a := s.a - d, flagZ := z, flagN := n, flagH := h, flagC := c, pc := ((pc1 + 1) % 65536 + 1) % 65536 } := by
  unfold step; simp [hh, hpc, hop, hd]

private theorem step_cp_d8 (code : List UInt8) (s : CpuState) (pc1 : Nat) (d : UInt8)
    (hh : s.halted = false) (hpc : s.pc = pc1) (hop : fetchByte code s pc1 = 0xFE)
    (hd : fetchByte code s ((pc1 + 1) % 65536) = d) :
    let (z, n, h, c) := subFlags s.a d
    step code s = some { s with flagZ := z, flagN := n, flagH := h, flagC := c, pc := ((pc1 + 1) % 65536 + 1) % 65536 } := by
  unfold step; simp [hh, hpc, hop, hd]

private theorem step_scf (code : List UInt8) (s : CpuState) (pc1 : Nat)
    (hh : s.halted = false) (hpc : s.pc = pc1) (hop : fetchByte code s pc1 = 0x37) :
    step code s = some { s with flagN := false, flagH := false, flagC := true, pc := (pc1 + 1) % 65536 } := by
  unfold step; simp [hh, hpc, hop]

private theorem step_ret (code : List UInt8) (s : CpuState) (pc1 : Nat)
    (hh : s.halted = false) (hpc : s.pc = pc1) (hop : fetchByte code s pc1 = 0xC9) :
    step code s = none := by
  unfold step; simp [hh, hpc, hop]

private theorem step_jr_nc (code : List UInt8) (s : CpuState) (pc1 : Nat) (rel : UInt8)
    (hh : s.halted = false) (hpc : s.pc = pc1) (hop : fetchByte code s pc1 = 0x30)
    (hr : fetchByte code s ((pc1 + 1) % 65536) = rel) :
    let nextPc := ((pc1 + 1) % 65536 + 1) % 65536
    step code s = some { s with pc := if !s.flagC then applyRel nextPc rel else nextPc } := by
  unfold step; simp [hh, hpc, hop, hr]

private theorem step_jr_nz (code : List UInt8) (s : CpuState) (pc1 : Nat) (rel : UInt8)
    (hh : s.halted = false) (hpc : s.pc = pc1) (hop : fetchByte code s pc1 = 0x20)
    (hr : fetchByte code s ((pc1 + 1) % 65536) = rel) :
    let nextPc := ((pc1 + 1) % 65536 + 1) % 65536
    step code s = some { s with pc := if !s.flagZ then applyRel nextPc rel else nextPc } := by
  unfold step; simp [hh, hpc, hop, hr]

private theorem step_jr_z (code : List UInt8) (s : CpuState) (pc1 : Nat) (rel : UInt8)
    (hh : s.halted = false) (hpc : s.pc = pc1) (hop : fetchByte code s pc1 = 0x28)
    (hr : fetchByte code s ((pc1 + 1) % 65536) = rel) :
    let nextPc := ((pc1 + 1) % 65536 + 1) % 65536
    step code s = some { s with pc := if s.flagZ then applyRel nextPc rel else nextPc } := by
  unfold step; simp [hh, hpc, hop, hr]

private theorem step_cb_bit (code : List UInt8) (s : CpuState) (pc1 : Nat) (cb mask : UInt8)
    (hcbm : (cb = 0x50 ∧ mask = 0x04) ∨ (cb = 0x58 ∧ mask = 0x08) ∨ (cb = 0x60 ∧ mask = 0x10))
    (hh : s.halted = false) (hpc : s.pc = pc1) (hop : fetchByte code s pc1 = 0xCB)
    (hcb : fetchByte code s ((pc1 + 1) % 65536) = cb) :
    step code s = some { s with flagZ := (s.b &&& mask) == 0, flagN := false, flagH := true, pc := ((pc1 + 1) % 65536 + 1) % 65536 } := by
  rcases hcbm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
  · unfold step; simp [hh, hpc, hop, hcb]

macro "vdf" i:num : tactic =>
  `(tactic| (rw [fetch_at emitVersionDispatch _ _ $i (by decide) (by decide)]; rfl))
macro "cmf" i:num : tactic =>
  `(tactic| (rw [fetch_at emitConfigMaskCheck _ _ $i (by decide) (by decide)]; rfl))

/-- Executing the exact emitted LR35902 bytes of `emitVersionDispatch` matches
`SolanaTx.classifyVersion` for ALL 256 possible leading bytes `b : UInt8`. -/
theorem versionDispatch_rom_bytes_correct :
    ∀ b : UInt8,
      let s0 : CpuState := { a := b, pc := 0 }
      let s1 := runFuel emitVersionDispatch 16 s0
      s1.a = (classifyVersion b).toTag ∧
      s1.flagC = (classifyVersion b == .invalid) := by
  intro b
  by_cases h80 : b.toNat < 0x80
  · have hlt : b < (0x80 : UInt8) := h80
    have hlt_eq : decide (b < 0x80) = true := decide_eq_true hlt
    have hcl : classifyVersion b = .legacy := by simp [classifyVersion, h80]
    dsimp only; rw [hcl]
    rw [runFuel_step_some _ _ _ _ (step_cp_d8 emitVersionDispatch _ 0 0x80 rfl rfl (by vdf 0) (by vdf 1))]
    dsimp only [subFlags]; simp only [hlt_eq]
    rw [runFuel_step_some _ _ _ _ (step_jr_nc emitVersionDispatch _ 2 0x02 rfl rfl (by vdf 2) (by vdf 3))]
    dsimp only [Bool.not_true, Bool.false_eq_true, ite_false]
    rw [runFuel_step_some _ _ _ _ (step_xor_a emitVersionDispatch _ 4 rfl rfl (by vdf 4))]
    rw [runFuel_step_none _ _ _ (step_ret emitVersionDispatch _ 5 rfl rfl (by vdf 5))]
    exact ⟨rfl, rfl⟩
  · by_cases heq80 : b = 0x80
    · subst heq80; decide
    · by_cases heq81 : b = 0x81
      · subst heq81; decide
      · by_cases heq82 : b = 0x82
        · subst heq82; decide
        · have hb_lt : b.toNat < 256 := b.toNat_lt
          have hge83 : b.toNat ≥ 0x83 := by
            have h1 : b.toNat ≠ 0x80 := fun h => heq80 (u8_eq_of_toNat h)
            have h2 : b.toNat ≠ 0x81 := fun h => heq81 (u8_eq_of_toNat h)
            have h3 : b.toNat ≠ 0x82 := fun h => heq82 (u8_eq_of_toNat h)
            omega
          have hnlt80 : ¬(b < (0x80 : UInt8)) := by intro h; have : b.toNat < 0x80 := h; omega
          have hsub_ge3 : (b - 0x80).toNat ≥ 3 := by
            have hle : (0x80 : UInt8) ≤ b := by show (0x80 : Nat) ≤ b.toNat; omega
            have hsub := UInt8.toNat_sub_of_le b 0x80 hle
            have h128 : (0x80 : UInt8).toNat = 128 := rfl
            omega
          have hnlt3 : ¬((b - 0x80) < (0x03 : UInt8)) := by intro h; have : (b - 0x80).toNat < 3 := h; omega
          have hlt80_f : decide (b < 0x80) = false := decide_eq_false hnlt80
          have hlt3_f : decide ((b - 0x80) < 0x03) = false := decide_eq_false hnlt3
          have hcl : classifyVersion b = .invalid := by
            simp [classifyVersion, h80, heq80, heq81, heq82]
          dsimp only; rw [hcl]
          rw [runFuel_step_some _ _ _ _ (step_cp_d8 emitVersionDispatch _ 0 0x80 rfl rfl (by vdf 0) (by vdf 1))]
          dsimp only [subFlags]; simp only [hlt80_f]
          rw [runFuel_step_some _ _ _ _ (step_jr_nc emitVersionDispatch _ 2 0x02 rfl rfl (by vdf 2) (by vdf 3))]
          dsimp only [Bool.not_false, ite_true, applyRel, signExtend]
          rw [runFuel_step_some _ _ _ _ (step_sub_d8 emitVersionDispatch _ 6 0x80 rfl rfl (by vdf 6) (by vdf 7))]
          dsimp only [subFlags]; simp only [hlt80_f]
          rw [runFuel_step_some _ _ _ _ (step_cp_d8 emitVersionDispatch _ 8 0x03 rfl rfl (by vdf 8) (by vdf 9))]
          dsimp only [subFlags]; simp only [hlt3_f]
          rw [runFuel_step_some _ _ _ _ (step_jr_nc emitVersionDispatch _ 10 0x03 rfl rfl (by vdf 10) (by vdf 11))]
          dsimp only [Bool.not_false, ite_true, applyRel, signExtend]
          rw [runFuel_step_some _ _ _ _ (step_ld_a_d8 emitVersionDispatch _ 15 0xFF rfl rfl (by vdf 15) (by vdf 16))]
          rw [runFuel_step_some _ _ _ _ (step_scf emitVersionDispatch _ 17 rfl rfl (by vdf 17))]
          rw [runFuel_step_none _ _ _ (step_ret emitVersionDispatch _ 18 rfl rfl (by vdf 18))]
          exact ⟨rfl, rfl⟩

/-- Helper memory placing 4 mask bytes `[m0, m1, m2, m3]` at address `0x4004`. -/
def maskMem (m0 m1 m2 m3 : UInt8) : Nat → UInt8
  | 0x4004 => m0
  | 0x4005 => m1
  | 0x4006 => m2
  | 0x4007 => m3
  | _      => 0

set_option maxRecDepth 2048 in
private theorem cfg_blk_invalid (a b c : UInt8) (fz fn fh fc : Bool) (mem : Nat → UInt8) (n : Nat) :
    let s : CpuState := { a := a, b := b, c := c, h := 0x40, l := 0x08,
                          flagZ := fz, flagN := fn, flagH := fh, flagC := fc, pc := 54, mem := mem }
    let r := runFuel emitConfigMaskCheck (n + 3) s
    r.flagC = true ∧ r.a = 0xFF ∧ r.hl = 0x4008 := by
  dsimp only
  rw [runFuel_step_some _ _ _ _ (step_ld_a_d8 emitConfigMaskCheck _ 54 0xFF rfl rfl (by cmf 54) (by cmf 55))]
  rw [runFuel_step_some _ _ _ _ (step_scf emitConfigMaskCheck _ 56 rfl rfl (by cmf 56))]
  rw [runFuel_step_none _ _ _ (step_ret emitConfigMaskCheck _ 57 rfl rfl (by cmf 57))]
  exact ⟨rfl, rfl, by simp [CpuState.hl]⟩

set_option maxRecDepth 2048 in
private theorem cfg_blk_done (a b c : UInt8) (fz fn fh fc : Bool) (mem : Nat → UInt8) (n : Nat) :
    let s : CpuState := { a := a, b := b, c := c, h := 0x40, l := 0x08,
                          flagZ := fz, flagN := fn, flagH := fh, flagC := fc, pc := 51, mem := mem }
    let r := runFuel emitConfigMaskCheck (n + 3) s
    r.flagC = false ∧ r.a = c ∧ r.hl = 0x4008 := by
  dsimp only
  rw [runFuel_step_some _ _ _ _ (step_ld_a_c emitConfigMaskCheck _ 51 rfl rfl (by cmf 51))]
  rw [runFuel_step_some _ _ _ _ (step_or_a emitConfigMaskCheck _ 52 rfl rfl (by cmf 52))]
  rw [runFuel_step_none _ _ _ (step_ret emitConfigMaskCheck _ 53 rfl rfl (by cmf 53))]
  exact ⟨rfl, rfl, by simp [CpuState.hl]⟩

private theorem cfg_blk_bit (pcStart : Nat) (cb bitMask : UInt8)
    (hpc : (pcStart = 27 ∧ cb = 0x50 ∧ bitMask = 0x04) ∨
           (pcStart = 35 ∧ cb = 0x58 ∧ bitMask = 0x08) ∨
           (pcStart = 43 ∧ cb = 0x60 ∧ bitMask = 0x10))
    (a b c : UInt8) (fz fn fh fc : Bool) (mem : Nat → UInt8) (n : Nat) :
    let nextC := if (b &&& bitMask) != 0 then c + 4 else c
    let s : CpuState := { a := a, b := b, c := c, h := 0x40, l := 0x08,
                          flagZ := fz, flagN := fn, flagH := fh, flagC := fc, pc := pcStart, mem := mem }
    ∃ a' fz' fn' fh' fc',
      runFuel emitConfigMaskCheck (n + 6) s =
      runFuel emitConfigMaskCheck (if (b &&& bitMask) != 0 then n + 1 else n + 4)
        { a := a', b := b, c := nextC, h := 0x40, l := 0x08,
          flagZ := fz', flagN := fn', flagH := fh', flagC := fc', pc := pcStart + 8, mem := mem } := by
  rcases hpc with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · dsimp only
    rw [runFuel_step_some _ _ _ _ (step_cb_bit emitConfigMaskCheck _ 27 0x50 0x04 (Or.inl ⟨rfl, rfl⟩) rfl rfl (by cmf 27) (by cmf 28))]
    rw [runFuel_step_some _ _ _ _ (step_jr_z emitConfigMaskCheck _ 29 0x04 rfl rfl (by cmf 29) (by cmf 30))]
    cases hbt : (b &&& 0x04 == 0)
    · have hne : (b &&& 0x04 != 0) = true := by simp [bne, hbt]
      simp only [hne, Bool.false_eq_true, ite_false, ite_true]
      rw [runFuel_step_some _ _ _ _ (step_ld_a_c emitConfigMaskCheck _ 31 rfl rfl (by cmf 31))]
      rw [runFuel_step_some _ _ _ _ (step_add_d8 emitConfigMaskCheck _ 32 0x04 rfl rfl (by cmf 32) (by cmf 33))]
      rw [runFuel_step_some _ _ _ _ (step_ld_c_a emitConfigMaskCheck _ 34 rfl rfl (by cmf 34))]
      refine ⟨_, _, _, _, _, rfl⟩
    · have heq : (b &&& 0x04 != 0) = false := by simp [bne, hbt]
      simp only [heq, ite_true, applyRel, signExtend]
      refine ⟨_, _, _, _, _, rfl⟩
  · dsimp only
    rw [runFuel_step_some _ _ _ _ (step_cb_bit emitConfigMaskCheck _ 35 0x58 0x08 (Or.inr (Or.inl ⟨rfl, rfl⟩)) rfl rfl (by cmf 35) (by cmf 36))]
    rw [runFuel_step_some _ _ _ _ (step_jr_z emitConfigMaskCheck _ 37 0x04 rfl rfl (by cmf 37) (by cmf 38))]
    cases hbt : (b &&& 0x08 == 0)
    · have hne : (b &&& 0x08 != 0) = true := by simp [bne, hbt]
      simp only [hne, Bool.false_eq_true, ite_false, ite_true]
      rw [runFuel_step_some _ _ _ _ (step_ld_a_c emitConfigMaskCheck _ 39 rfl rfl (by cmf 39))]
      rw [runFuel_step_some _ _ _ _ (step_add_d8 emitConfigMaskCheck _ 40 0x04 rfl rfl (by cmf 40) (by cmf 41))]
      rw [runFuel_step_some _ _ _ _ (step_ld_c_a emitConfigMaskCheck _ 42 rfl rfl (by cmf 42))]
      refine ⟨_, _, _, _, _, rfl⟩
    · have heq : (b &&& 0x08 != 0) = false := by simp [bne, hbt]
      simp only [heq, ite_true, applyRel, signExtend]
      refine ⟨_, _, _, _, _, rfl⟩
  · dsimp only
    rw [runFuel_step_some _ _ _ _ (step_cb_bit emitConfigMaskCheck _ 43 0x60 0x10 (Or.inr (Or.inr ⟨rfl, rfl⟩)) rfl rfl (by cmf 43) (by cmf 44))]
    rw [runFuel_step_some _ _ _ _ (step_jr_z emitConfigMaskCheck _ 45 0x04 rfl rfl (by cmf 45) (by cmf 46))]
    cases hbt : (b &&& 0x10 == 0)
    · have hne : (b &&& 0x10 != 0) = true := by simp [bne, hbt]
      simp only [hne, Bool.false_eq_true, ite_false, ite_true]
      rw [runFuel_step_some _ _ _ _ (step_ld_a_c emitConfigMaskCheck _ 47 rfl rfl (by cmf 47))]
      rw [runFuel_step_some _ _ _ _ (step_add_d8 emitConfigMaskCheck _ 48 0x04 rfl rfl (by cmf 48) (by cmf 49))]
      rw [runFuel_step_some _ _ _ _ (step_ld_c_a emitConfigMaskCheck _ 50 rfl rfl (by cmf 50))]
      refine ⟨_, _, _, _, _, rfl⟩
    · have heq : (b &&& 0x10 != 0) = false := by simp [bne, hbt]
      simp only [heq, ite_true, applyRel, signExtend]
      refine ⟨_, _, _, _, _, rfl⟩

private theorem cfg_blk_bit_go (pcStart : Nat) (cb bitMask : UInt8)
    (hpc : (pcStart = 27 ∧ cb = 0x50 ∧ bitMask = 0x04) ∨
           (pcStart = 35 ∧ cb = 0x58 ∧ bitMask = 0x08) ∨
           (pcStart = 43 ∧ cb = 0x60 ∧ bitMask = 0x10))
    (a b c : UInt8) (fz fn fh fc : Bool) (mem : Nat → UInt8) (n : Nat) :
    let nextC := if (b &&& bitMask) != 0 then c + 4 else c
    let s : CpuState := { a := a, b := b, c := c, h := 0x40, l := 0x08,
                          flagZ := fz, flagN := fn, flagH := fh, flagC := fc, pc := pcStart, mem := mem }
    ∃ a' fz' fn' fh' fc',
      runFuel emitConfigMaskCheck (n + 6) s =
      runFuel emitConfigMaskCheck (if (b &&& bitMask) != 0 then n + 1 else n + 4)
        { a := a', b := b, c := nextC, h := 0x40, l := 0x08,
          flagZ := fz', flagN := fn', flagH := fh', flagC := fc', pc := pcStart + 8, mem := mem } := by
  exact cfg_blk_bit pcStart cb bitMask hpc a b c fz fn fh fc mem n

private theorem cfg_run_bits (m0 : UInt8) (base : UInt8) (a : UInt8) (fz fn fh fc : Bool)
    (mem : Nat → UInt8) (k : Nat) (hk : k ≥ 24) :
    let s : CpuState := { a := a, b := m0, c := base, h := 0x40, l := 0x08,
                          flagZ := fz, flagN := fn, flagH := fh, flagC := fc, pc := 27, mem := mem }
    let r := runFuel emitConfigMaskCheck k s
    r.flagC = false ∧
    r.a = base + (if (m0 &&& 4) != 0 then 4 else 0) +
                 (if (m0 &&& 8) != 0 then 4 else 0) +
                 (if (m0 &&& 16) != 0 then 4 else 0) ∧
    r.hl = 0x4008 := by
  obtain ⟨k1, rfl⟩ : ∃ k1, k = k1 + 6 := ⟨k - 6, by omega⟩
  dsimp only
  rcases cfg_blk_bit_go 27 0x50 0x04 (Or.inl ⟨rfl, rfl, rfl⟩) a m0 base fz fn fh fc mem k1 with ⟨a2, z2, n2, h2, c2, hb2⟩
  rw [hb2]
  have ht2 : (if (m0 &&& 4) != 0 then k1 + 1 else k1 + 4) ≥ 18 := by
    cases (m0 &&& 4 != 0) <;> dsimp <;> omega
  obtain ⟨k2, hk2⟩ : ∃ k2, (if (m0 &&& 4) != 0 then k1 + 1 else k1 + 4) = k2 + 6 :=
    ⟨(if (m0 &&& 4) != 0 then k1 + 1 else k1 + 4) - 6, by omega⟩
  rw [hk2]
  rcases cfg_blk_bit_go 35 0x58 0x08 (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)) a2 m0 _ z2 n2 h2 c2 mem k2 with ⟨a3, z3, n3, h3, c3, hb3⟩
  rw [hb3]
  have ht3 : (if (m0 &&& 8) != 0 then k2 + 1 else k2 + 4) ≥ 12 := by
    cases (m0 &&& 8 != 0) <;> dsimp <;> omega
  obtain ⟨k3, hk3⟩ : ∃ k3, (if (m0 &&& 8) != 0 then k2 + 1 else k2 + 4) = k3 + 6 :=
    ⟨(if (m0 &&& 8) != 0 then k2 + 1 else k2 + 4) - 6, by omega⟩
  rw [hk3]
  rcases cfg_blk_bit_go 43 0x60 0x10 (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩)) a3 m0 _ z3 n3 h3 c3 mem k3 with ⟨a4, z4, n4, h4, c4, hb4⟩
  rw [hb4]
  have ht4 : (if (m0 &&& 16) != 0 then k3 + 1 else k3 + 4) ≥ 6 := by
    cases (m0 &&& 16 != 0) <;> dsimp <;> omega
  obtain ⟨k4, hk4⟩ : ∃ k4, (if (m0 &&& 16) != 0 then k3 + 1 else k3 + 4) = k4 + 3 :=
    ⟨(if (m0 &&& 16) != 0 then k3 + 1 else k3 + 4) - 3, by omega⟩
  rw [hk4]
  have hdone := cfg_blk_done a4 m0 (base + (if (m0 &&& 4) != 0 then 4 else 0) +
                                          (if (m0 &&& 8) != 0 then 4 else 0) +
                                          (if (m0 &&& 16) != 0 then 4 else 0)) z4 n4 h4 c4 mem k4
  cases h_4 : (m0 &&& 4 != 0) <;> cases h_8 : (m0 &&& 8 != 0) <;> cases h_16 : (m0 &&& 16 != 0) <;>
    (simp only [h_4, h_8, h_16, Bool.false_eq_true, ite_true, ite_false, UInt8.add_zero] at hdone ⊢
     exact hdone)

private theorem nat_or_eq_zero (a b : Nat) (h : a ||| b = 0) : a = 0 ∧ b = 0 := by
  constructor <;> apply Nat.eq_of_testBit_eq <;> intro i <;> rw [Nat.zero_testBit]
  · have := congrArg (fun n => Nat.testBit n i) h
    rw [Nat.testBit_or, Nat.zero_testBit] at this
    exact (Bool.or_eq_false_iff.mp this).1
  · have := congrArg (fun n => Nat.testBit n i) h
    rw [Nat.testBit_or, Nat.zero_testBit] at this
    exact (Bool.or_eq_false_iff.mp this).2

private theorem step_hli_40 (code : List UInt8) (s : CpuState) (pc1 : Nat) (lo : UInt8)
    (hh : s.halted = false) (hpc : s.pc = pc1) (hh' : s.h = 0x40) (hl' : s.l = lo)
    (hlo : lo.toNat < 255) (hop : fetchByte code s pc1 = 0x2A) :
    step code s = some { s with a := s.mem (0x4000 + lo.toNat), h := 0x40, l := lo + 1, pc := (pc1 + 1) % 65536 } := by
  have hhl : s.hl = 0x4000 + lo.toNat := by simp [CpuState.hl, hh', hl']
  have hh_new : (s.setHL (s.hl + 1)).h = 0x40 := by
    simp only [CpuState.setHL, hhl]
    apply u8_eq_of_toNat
    show ((16384 + lo.toNat + 1) % 65536 / 256) % 256 = 64
    omega
  have hl_new : (s.setHL (s.hl + 1)).l = lo + 1 := by
    simp only [CpuState.setHL, hhl]
    apply u8_eq_of_toNat
    have hadd : (lo + 1).toNat = lo.toNat + 1 := by
      show (lo.toNat + 1) % 256 = lo.toNat + 1; omega
    show ((16384 + lo.toNat + 1) % 65536 % 256) % 256 = (lo + 1).toNat
    omega
  rw [step_ld_a_hli code s pc1 hh hpc hop]
  congr 1
  dsimp only
  rw [hh_new, hl_new, hhl]
  cases s; rfl

private theorem step_inc_hl_40 (code : List UInt8) (s : CpuState) (pc1 : Nat) (lo : UInt8)
    (hh : s.halted = false) (hpc : s.pc = pc1) (hh' : s.h = 0x40) (hl' : s.l = lo)
    (hlo : lo.toNat < 255) (hop : fetchByte code s pc1 = 0x23) :
    step code s = some { s with h := 0x40, l := lo + 1, pc := (pc1 + 1) % 65536 } := by
  have hhl : s.hl = 0x4000 + lo.toNat := by simp [CpuState.hl, hh', hl']
  have hh_new : (s.setHL (s.hl + 1)).h = 0x40 := by
    simp only [CpuState.setHL, hhl]
    apply u8_eq_of_toNat
    show ((16384 + lo.toNat + 1) % 65536 / 256) % 256 = 64
    omega
  have hl_new : (s.setHL (s.hl + 1)).l = lo + 1 := by
    simp only [CpuState.setHL, hhl]
    apply u8_eq_of_toNat
    have hadd : (lo + 1).toNat = lo.toNat + 1 := by
      show (lo.toNat + 1) % 256 = lo.toNat + 1; omega
    show ((16384 + lo.toNat + 1) % 65536 % 256) % 256 = (lo + 1).toNat
    omega
  rw [step_inc_hl code s pc1 hh hpc hop]
  congr 1
  simp only [CpuState.mk.injEq]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first
    | exact hh_new
    | exact hl_new
    | trivial
    | rfl

/-- Executing the exact emitted LR35902 bytes of `emitConfigMaskCheck` matches
`SolanaTx.parseConfigMask` for ALL 2^32 possible 32-bit little-endian masks! -/
theorem configMask_rom_bytes_correct :
    ∀ m0 m1 m2 m3 : UInt8,
      let s0 : CpuState := { h := 0x40, l := 0x04, pc := 0, mem := maskMem m0 m1 m2 m3 }
      let s1 := runFuel emitConfigMaskCheck 48 s0
      match parseConfigMask m0 m1 m2 m3 with
      | some len => s1.flagC = false ∧ s1.a = len ∧ s1.hl = 0x4008
      | none     => s1.flagC = true  ∧ s1.a = 0xFF ∧ s1.hl = 0x4008 := by
  intro m0 m1 m2 m3
  dsimp only
  have hprefix : runFuel emitConfigMaskCheck 48
      { h := 0x40, l := 0x04, pc := 0, mem := maskMem m0 m1 m2 m3 } =
      runFuel emitConfigMaskCheck 40
        { a := m1 ||| m2 ||| m3, b := m0, c := 0, h := 0x40, l := 0x08,
          flagZ := (m1 ||| m2 ||| m3 == 0), flagN := false, flagH := false, flagC := false,
          pc := if !(m1 ||| m2 ||| m3 == 0) then 54 else 9, mem := maskMem m0 m1 m2 m3 } := by
    have hs0 := step_hli_40 emitConfigMaskCheck { h := 0x40, l := 0x04, pc := 0, mem := maskMem m0 m1 m2 m3 } 0 0x04 rfl rfl rfl rfl (by decide) (by cmf 0)
    rw [runFuel_step_some _ _ _ _ hs0]
    rw [runFuel_step_some _ _ _ _ (step_ld_b_a emitConfigMaskCheck _ 1 rfl rfl (by cmf 1))]
    rw [runFuel_step_some _ _ _ _ (step_hli_40 emitConfigMaskCheck _ 2 0x05 rfl rfl rfl rfl (by decide) (by cmf 2))]
    rw [runFuel_step_some _ _ _ _ (step_or_hl emitConfigMaskCheck _ 3 rfl rfl (by cmf 3))]
    rw [runFuel_step_some _ _ _ _ (step_inc_hl_40 emitConfigMaskCheck _ 4 0x06 rfl rfl rfl rfl (by decide) (by cmf 4))]
    rw [runFuel_step_some _ _ _ _ (step_or_hl emitConfigMaskCheck _ 5 rfl rfl (by cmf 5))]
    rw [runFuel_step_some _ _ _ _ (step_inc_hl_40 emitConfigMaskCheck _ 6 0x07 rfl rfl rfl rfl (by decide) (by cmf 6))]
    rw [runFuel_step_some _ _ _ _ (step_jr_nz emitConfigMaskCheck _ 7 0x2D rfl rfl (by cmf 7) (by cmf 8))]
    have hpc54 : applyRel (((7 + 1) % 65536 + 1) % 65536) 0x2D = 54 := by decide
    have hpc9 : ((7 + 1) % 65536 + 1) % 65536 = 9 := by decide
    have hlo5 : (0x05 : UInt8) + 1 = 0x06 := by decide
    have hlo6 : (0x06 : UInt8) + 1 = 0x07 := by decide
    have hlo7 : (0x07 : UInt8) + 1 = 0x08 := by decide
    have hm0' : maskMem m0 m1 m2 m3 (0x4000 + (0x04 : UInt8).toNat) = m0 := rfl
    have hm1' : maskMem m0 m1 m2 m3 (0x4000 + (0x05 : UInt8).toNat) = m1 := rfl
    have hhl6 : (0x40 : UInt8).toNat * 256 + (0x06 : UInt8).toNat = 0x4006 := by decide
    have hhl7 : (0x40 : UInt8).toNat * 256 + (0x07 : UInt8).toNat = 0x4007 := by decide
    have hm2' : maskMem m0 m1 m2 m3 0x4006 = m2 := rfl
    have hm3' : maskMem m0 m1 m2 m3 0x4007 = m3 := rfl
    simp only [CpuState.hl, hpc54, hpc9, hlo5, hlo6, hlo7, hhl6, hhl7, hm0', hm1', hm2', hm3']
  rw [hprefix]
  cases hhi : (m1 ||| m2 ||| m3 == 0)
  · have hnz : (m1 != 0 || m2 != 0 || m3 != 0) = true := by
      cases e1 : (m1 == 0) <;> cases e2 : (m2 == 0) <;> cases e3 : (m3 == 0) <;>
        simp [bne, e1, e2, e3]
      have v1 := eq_of_beq e1; have v2 := eq_of_beq e2; have v3 := eq_of_beq e3
      subst v1; subst v2; subst v3; simp at hhi
    simp only [parseConfigMask, hnz, ite_true, Bool.not_false]
    exact cfg_blk_invalid _ _ _ _ _ _ _ _ 37
  · have hm123 : m1 = 0 ∧ m2 = 0 ∧ m3 = 0 := by
      have hn : m1.toNat ||| m2.toNat ||| m3.toNat = 0 := by
        have h := congrArg UInt8.toNat (eq_of_beq hhi)
        have h0 : (0 : UInt8).toNat = 0 := rfl
        simpa only [UInt8.toNat_or, h0] using h
      rcases nat_or_eq_zero _ _ hn with ⟨h12, h30⟩
      rcases nat_or_eq_zero _ _ h12 with ⟨h10, h20⟩
      exact ⟨u8_eq_of_toNat h10, u8_eq_of_toNat h20, u8_eq_of_toNat h30⟩
    rcases hm123 with ⟨rfl, rfl, rfl⟩
    simp only [Bool.not_true, Bool.false_eq_true, ite_false]
    rw [runFuel_step_some _ _ _ _ (step_ld_a_b emitConfigMaskCheck _ 9 rfl rfl (by cmf 9))]
    rw [runFuel_step_some _ _ _ _ (step_and_d8 emitConfigMaskCheck _ 10 0xE0 rfl rfl (by cmf 10) (by cmf 11))]
    rw [runFuel_step_some _ _ _ _ (step_jr_nz emitConfigMaskCheck _ 12 0x28 rfl rfl (by cmf 12) (by cmf 13))]
    cases htop : (m0 &&& 0xE0 == 0)
    · have htop_ne : (m0 &&& 0xE0 != 0) = true := by simp [bne, htop]
      simp only [parseConfigMask, htop_ne, bne_self_eq_false, Bool.false_or, ite_true, Bool.not_false, applyRel, signExtend]
      exact cfg_blk_invalid _ _ _ _ _ _ _ _ 34
    · have htop_eq : (m0 &&& 0xE0 != 0) = false := by simp [bne, htop]
      simp only [parseConfigMask, htop_eq, bne_self_eq_false, Bool.false_or, ite_false, Bool.not_true, Bool.false_eq_true]
      rw [runFuel_step_some _ _ _ _ (step_ld_c_d8 emitConfigMaskCheck _ 14 0x00 rfl rfl (by cmf 14) (by cmf 15))]
      rw [runFuel_step_some _ _ _ _ (step_ld_a_b emitConfigMaskCheck _ 16 rfl rfl (by cmf 16))]
      rw [runFuel_step_some _ _ _ _ (step_and_d8 emitConfigMaskCheck _ 17 0x03 rfl rfl (by cmf 17) (by cmf 18))]
      rw [runFuel_step_some _ _ _ _ (step_jr_z emitConfigMaskCheck _ 19 0x06 rfl rfl (by cmf 19) (by cmf 20))]
      cases hl0 : (m0 &&& 0x03 == 0)
      · have hl0_ne : (m0 &&& 3).toNat ≠ 0 := by
          intro h; have := u8_eq_of_toNat (y := 0) h; simp [this] at hl0
        have hle4 : (m0 &&& 3).toNat < 4 := by
          simp only [UInt8.toNat_and]
          exact Nat.and_lt_two_pow m0.toNat (by decide : (3 : Nat) < 2 ^ 2)
        rcases (show (m0 &&& 3).toNat = 1 ∨ (m0 &&& 3).toNat = 2 ∨ (m0 &&& 3).toNat = 3 by omega) with h | h | h
        · have heq : m0 &&& 3 = 1 := u8_eq_of_toNat h
          simp only [heq, ite_false, Bool.false_eq_true]
          rw [runFuel_step_some _ _ _ _ (step_cp_d8 emitConfigMaskCheck _ 21 0x03 rfl rfl (by cmf 21) (by cmf 22))]
          rw [runFuel_step_some _ _ _ _ (step_jr_nz emitConfigMaskCheck _ 23 0x1D rfl rfl (by cmf 23) (by cmf 24))]
          dsimp only [subFlags]
          simp only [show (1 - 3 == (0 : UInt8)) = false by decide, Bool.not_false, ite_true, applyRel, signExtend]
          exact cfg_blk_invalid _ _ _ _ _ _ _ _ 28
        · have heq : m0 &&& 3 = 2 := u8_eq_of_toNat h
          simp only [heq, ite_false, Bool.false_eq_true]
          rw [runFuel_step_some _ _ _ _ (step_cp_d8 emitConfigMaskCheck _ 21 0x03 rfl rfl (by cmf 21) (by cmf 22))]
          rw [runFuel_step_some _ _ _ _ (step_jr_nz emitConfigMaskCheck _ 23 0x1D rfl rfl (by cmf 23) (by cmf 24))]
          dsimp only [subFlags]
          simp only [show (2 - 3 == (0 : UInt8)) = false by decide, Bool.not_false, ite_true, applyRel, signExtend]
          exact cfg_blk_invalid _ _ _ _ _ _ _ _ 28
        · have heq : m0 &&& 3 = 3 := u8_eq_of_toNat h
          have hb1 : ((m0 &&& 3) == 1) = false := by rw [heq]; decide
          have hb2 : ((m0 &&& 3) == 2) = false := by rw [heq]; decide
          have hb3 : ((m0 &&& 3) == 3) = true := by rw [heq]; decide
          simp only [hb1, hb2, hb3, Bool.false_or, Bool.false_eq_true, ite_false, ite_true]
          rw [runFuel_step_some _ _ _ _ (step_cp_d8 emitConfigMaskCheck _ 21 0x03 rfl rfl (by cmf 21) (by cmf 22))]
          rw [runFuel_step_some _ _ _ _ (step_jr_nz emitConfigMaskCheck _ 23 0x1D rfl rfl (by cmf 23) (by cmf 24))]
          dsimp only [subFlags]
          rw [heq]
          have hz3 : (3 - 3 == (0 : UInt8)) = true := rfl
          rw [hz3]
          simp only [Bool.not_true, Bool.false_eq_true, ite_false]
          rw [runFuel_step_some _ _ _ _ (step_ld_c_d8 emitConfigMaskCheck _ 25 0x08 rfl rfl (by cmf 25) (by cmf 26))]
          have h27 : ((25 + 1) % 65536 + 1) % 65536 = 27 := rfl
          rw [h27]
          have hbits := cfg_run_bits m0 8 3 true true (decide ((3 : UInt8) &&& 0x0F < 0x03 &&& 0x0F)) (decide ((3 : UInt8) < 0x03)) (maskMem m0 0 0 0) 30 (by omega)
          exact hbits
      · have heq0 : m0 &&& 3 = 0 := eq_of_beq hl0
        have hb1 : ((m0 &&& 3) == 1) = false := by rw [heq0]; decide
        have hb2 : ((m0 &&& 3) == 2) = false := by rw [heq0]; decide
        have hb3 : ((m0 &&& 3) == 3) = false := by rw [heq0]; decide
        simp only [hb1, hb2, hb3, Bool.false_or, Bool.false_eq_true, ite_false, ite_true]
        have hpc27 : applyRel (((19 + 1) % 65536 + 1) % 65536) 0x06 = 27 := by decide
        rw [hpc27]
        have hbits := cfg_run_bits m0 0 (m0 &&& 3) true false true false (maskMem m0 0 0 0) 33 (by omega)
        simpa only [UInt8.zero_add] using hbits

/-! ## 3. Canonical compact-u16 Spec Proofs -/

private theorem or_128_eq_add (x : Nat) (hx : x < 128) : x ||| 128 = x + 128 := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_or]
  by_cases hi : i < 7
  · have hb : Nat.testBit 128 i = false := by
      have : 128 = 2 ^ 7 := rfl
      rw [this]
      exact Nat.testBit_two_pow_of_ne (by omega)
    rw [hb, Bool.or_false]
    have hdiv : (x + 128) / 2 ^ i = x / 2 ^ i + 2 ^ (7 - i) := by
      have h7 : 7 - i + i = 7 := by omega
      have h128 : 128 = 2 ^ (7 - i) * 2 ^ i := by rw [← Nat.pow_add, h7]
      rw [h128, Nat.add_mul_div_right _ _ (Nat.two_pow_pos i)]
    simp only [Nat.testBit, Nat.shiftRight_eq_div_pow, hdiv]
    have hpow : 2 ^ (7 - i) % 2 = 0 := by
      have : 7 - i = (6 - i) + 1 := by omega
      rw [this, Nat.pow_succ]; omega
    simp [Nat.add_mod, hpow]
  · by_cases heq : i = 7
    · subst heq
      have h128 : Nat.testBit 128 7 = true := by decide
      rw [h128, Bool.or_true]
      simp only [Nat.testBit, Nat.shiftRight_eq_div_pow]
      have : (x + 128) / 2 ^ 7 = 1 := by omega
      rw [this]; rfl
    · have hgt : 8 ≤ i := by omega
      have hpow : 256 ≤ 2 ^ i := by
        calc 256 = 2 ^ 8 := by rfl
             _ ≤ 2 ^ i := Nat.pow_le_pow_right (by omega) hgt
      have h1 : x / 2 ^ i = 0 := Nat.div_eq_of_lt (by omega)
      have h2 : 128 / 2 ^ i = 0 := Nat.div_eq_of_lt (by omega)
      have h3 : (x + 128) / 2 ^ i = 0 := Nat.div_eq_of_lt (by omega)
      simp [Nat.testBit, Nat.shiftRight_eq_div_pow, h1, h2, h3]

private theorem u8_ofNat_toNat (x : Nat) (hx : x < 256) : (UInt8.ofNat x).toNat = x :=
  Nat.mod_eq_of_lt hx

theorem compactU16_roundtrip_65536 :
    ∀ n : Nat, n < 65536 →
      match encodeCompactU16 n with
      | some bs => decodeCompactU16 bs = some (n, bs.length)
      | none    => False := by
  intro n hn
  unfold encodeCompactU16
  by_cases h1 : n < 0x80
  · have hlt : (UInt8.ofNat n).toNat = n := u8_ofNat_toNat n (by omega)
    simp [h1, decodeCompactU16, hlt]
  · by_cases h2 : n < 16384
    · have hlow : n &&& 0x7F = n % 128 := Nat.and_two_pow_sub_one_eq_mod n 7
      have hb0v : (n &&& 0x7F) ||| 0x80 = n % 128 + 128 := by
        rw [hlow]; exact or_128_eq_add _ (Nat.mod_lt _ (by omega))
      have hb0 : (UInt8.ofNat ((n &&& 0x7F) ||| 0x80)).toNat = n % 128 + 128 := by
        rw [u8_ofNat_toNat _ (by omega), hb0v]
      have hb1 : (UInt8.ofNat (n >>> 7)).toNat = n / 128 := by
        rw [u8_ofNat_toNat _ (by omega), Nat.shiftRight_eq_div_pow]
      have hnotlt : ¬((UInt8.ofNat ((n &&& 0x7F) ||| 0x80)).toNat < 0x80) := by omega
      have hne0 : (UInt8.ofNat (n >>> 7) == 0) = false := by
        apply beq_false_of_ne; intro heq
        have : (UInt8.ofNat (n >>> 7)).toNat = 0 := by rw [heq]; rfl
        omega
      have hb1lt : (UInt8.ofNat (n >>> 7)).toNat < 0x80 := by omega
      have hmask : ((n % 128) + 128) &&& 0x7F = n % 128 := by
        rw [Nat.and_two_pow_sub_one_eq_mod _ 7]; omega
      simp only [h1, h2, ite_false, ite_true, decodeCompactU16, hnotlt, hne0, hb1lt,
        Bool.false_eq_true, ite_false]
      rw [hb0, hb1, hmask]
      have hsum : n % 128 + n / 128 * 128 = n := by omega
      rw [hsum]
      simp
    · have h3 : n < 65536 := hn
      have hlow : n &&& 0x7F = n % 128 := Nat.and_two_pow_sub_one_eq_mod n 7
      have hb0v : (n &&& 0x7F) ||| 0x80 = n % 128 + 128 := by
        rw [hlow]; exact or_128_eq_add _ (Nat.mod_lt _ (by omega))
      have hb0 : (UInt8.ofNat ((n &&& 0x7F) ||| 0x80)).toNat = n % 128 + 128 := by
        rw [u8_ofNat_toNat _ (by omega), hb0v]
      have hm1 : ((n >>> 7) &&& 0x7F) = (n / 128) % 128 := by
        rw [Nat.shiftRight_eq_div_pow]
        exact Nat.and_two_pow_sub_one_eq_mod _ 7
      have hb1v : (((n >>> 7) &&& 0x7F) ||| 0x80) = (n / 128) % 128 + 128 := by
        rw [hm1]; exact or_128_eq_add _ (Nat.mod_lt _ (by omega))
      have hb1 : (UInt8.ofNat (((n >>> 7) &&& 0x7F) ||| 0x80)).toNat = (n / 128) % 128 + 128 := by
        rw [u8_ofNat_toNat _ (by omega), hb1v]
      have hb2 : (UInt8.ofNat (n >>> 14)).toNat = n / 16384 := by
        rw [u8_ofNat_toNat _ (by omega), Nat.shiftRight_eq_div_pow]
      have hnotlt0 : ¬((UInt8.ofNat ((n &&& 0x7F) ||| 0x80)).toNat < 0x80) := by omega
      have hb1ge : ¬((UInt8.ofNat (((n >>> 7) &&& 0x7F) ||| 0x80)).toNat < 0x80) := by omega
      have hne2 : (UInt8.ofNat (n >>> 14) == 0) = false := by
        apply beq_false_of_ne; intro heq
        have : (UInt8.ofNat (n >>> 14)).toNat = 0 := by rw [heq]; rfl
        omega
      have hb2lt : ¬((UInt8.ofNat (n >>> 14)).toNat ≥ 4) := by omega
      have hmask1 : ((n / 128) % 128 + 128) &&& 0x7F = (n / 128) % 128 := by
        rw [Nat.and_two_pow_sub_one_eq_mod _ 7]; omega
      have hmask0 : ((n % 128) + 128) &&& 0x7F = n % 128 := by
        rw [Nat.and_two_pow_sub_one_eq_mod _ 7]; omega
      simp only [h1, h2, h3, ite_false, ite_true, decodeCompactU16, hnotlt0, hb1ge, hne2,
        hb2lt, Bool.false_eq_true, ite_false]
      rw [hb0, hb1, hb2, hmask0, hmask1]
      have hsum : n % 128 + (n / 128) % 128 * 128 + n / 16384 * 16384 = n := by omega
      rw [hsum]
      simp

theorem compactU16_rejects_overlong_2 :
    ∀ b0 : UInt8, b0.toNat ≥ 0x80 → decodeCompactU16 [b0, 0x00] = none := by
  intro b0 hb
  have hnotlt : ¬(b0.toNat < 0x80) := by omega
  simp [decodeCompactU16, hnotlt]

theorem compactU16_rejects_overlong_3 :
    ∀ b0 b1 : UInt8, b0.toNat ≥ 0x80 → b1.toNat ≥ 0x80 →
      decodeCompactU16 [b0, b1, 0x00] = none := by
  intro b0 b1 h0 h1
  have hn0 : ¬(b0.toNat < 0x80) := by omega
  have hn1 : ¬(b1.toNat < 0x80) := by omega
  simp [decodeCompactU16, hn0, hn1]

theorem compactU16_rejects_gt_65535 :
    ∀ b0 b1 b2 : UInt8, b0.toNat ≥ 0x80 → b1.toNat ≥ 0x80 → b2.toNat ≥ 4 →
      decodeCompactU16 [b0, b1, b2] = none := by
  intro b0 b1 b2 h0 h1 h2
  have hn0 : ¬(b0.toNat < 0x80) := by omega
  have hn1 : ¬(b1.toNat < 0x80) := by omega
  have hb2 : (b2 == 0 || b2.toNat ≥ 4) = true := by
    simp [h2]
  simp [decodeCompactU16, hn0, hn1, hb2]

theorem checkedAdvance_rejects_wraparound :
    ∀ pos len endOff : Nat, pos + len > 65535 → checkedAdvance pos len endOff = none := by
  intro pos len endOff h
  have hb : (pos + len ≤ 65535 && pos + len ≤ endOff) = false := by
    simp; omega
  simp [checkedAdvance, hb]






/-! ## 5. Clear-Signer State-Machine Safety Theorems -/

theorem cannot_approve_before_all_pages_viewed (st : ClearSignerState) (hr : st.status = .ready)
    (h : st.curPage + 1 ≠ st.numIx ∨ st.maxViewedPage + 1 ≠ st.numIx) :
    (stepClearSigner st .pressA).status ≠ .approved := by
  simp only [stepClearSigner]
  have h1 : (st.status != .ready) = false := by rw [hr]; decide
  simp only [h1, Bool.false_eq_true, ite_false]
  by_cases hg : (st.txValid && st.walletIsSigner && decide (0 < st.numIx) &&
      (st.curPage + 1 == st.numIx) && (st.maxViewedPage + 1 == st.numIx)) = true
  · have hc : (st.curPage + 1 == st.numIx) = true := by
      have := hg; simp only [Bool.and_eq_true] at this; exact this.1.2
    have hm : (st.maxViewedPage + 1 == st.numIx) = true := by
      have := hg; simp only [Bool.and_eq_true] at this; exact this.2
    rcases h with h | h
    · exact absurd (beq_iff_eq.mp hc) h
    · exact absurd (beq_iff_eq.mp hm) h
  · simp [hg, hr]

theorem cannot_approve_if_not_signer (st : ClearSignerState) (hr : st.status = .ready) (h : st.walletIsSigner = false) :
    (stepClearSigner st .pressA).status ≠ .approved := by
  simp only [stepClearSigner]
  have h1 : (st.status != .ready) = false := by rw [hr]; decide
  simp only [h1, Bool.false_eq_true, ite_false]
  by_cases hg : (st.txValid && st.walletIsSigner && decide (0 < st.numIx) &&
      (st.curPage + 1 == st.numIx) && (st.maxViewedPage + 1 == st.numIx)) = true
  · simp [h] at hg
  · simp [hg, hr]

theorem cannot_approve_invalid_tx (st : ClearSignerState) (hr : st.status = .ready) (h : st.txValid = false) :
    (stepClearSigner st .pressA).status ≠ .approved := by
  simp only [stepClearSigner]
  have h1 : (st.status != .ready) = false := by rw [hr]; decide
  simp only [h1, Bool.false_eq_true, ite_false]
  by_cases hg : (st.txValid && st.walletIsSigner && decide (0 < st.numIx) &&
      (st.curPage + 1 == st.numIx) && (st.maxViewedPage + 1 == st.numIx)) = true
  · simp [h] at hg
  · simp [hg, hr]

private theorem step_valid_preserved (st : ClearSignerState) (act : ClearAction) :
    (stepClearSigner st act).txValid = st.txValid := by
  cases act <;> simp only [stepClearSigner] <;>
    first
    | rfl
    | (split
       · rfl
       · rfl)
    | (split
       · rfl
       · split
         · rfl
         · rfl)

private theorem step_not_approved_preserved (st : ClearSignerState) (act : ClearAction)
    (h : st.status ≠ .approved) (hv : st.txValid = false) :
    (stepClearSigner st act).status ≠ .approved := by
  cases act with
  | pressA =>
    simp only [stepClearSigner]
    by_cases h1 : (st.status != .ready) = true
    · simp only [h1, ite_true]; exact h
    · simp only [h1, Bool.false_eq_true, ite_false]
      by_cases hg : (st.txValid && st.walletIsSigner && decide (0 < st.numIx) &&
          (st.curPage + 1 == st.numIx) && (st.maxViewedPage + 1 == st.numIx)) = true
      · simp [hv] at hg
      · simp [hg]; exact h
  | nextPage =>
    simp only [stepClearSigner]
    by_cases h1 : (st.status != .ready) = true
    · simp only [h1, ite_true]; exact h
    · simp only [h1, Bool.false_eq_true, ite_false]; exact h
  | prevPage =>
    simp only [stepClearSigner]
    by_cases h1 : (st.status != .ready) = true
    · simp only [h1, ite_true]; exact h
    · simp only [h1, Bool.false_eq_true, ite_false]; exact h
  | pressB =>
    simp only [stepClearSigner]
    by_cases h1 : (st.status == .ready) = true
    · simp only [h1, ite_true]
      intro he; exact h (by simp at he)
    · simp only [h1, ite_false]; exact h

theorem cannot_approve_invalid_tx_trace (st : ClearSignerState) (h : st.txValid = false) (hs : st.status ≠ .approved)
    (acts : List ClearAction) :
    (runClearSigner st acts).status ≠ .approved := by
  induction acts generalizing st with
  | nil => exact hs
  | cons a as ih =>
    simp only [runClearSigner]
    refine ih (stepClearSigner st a) ?_ ?_
    · rw [step_valid_preserved]; exact h
    · exact step_not_approved_preserved st a hs h

theorem danger_flag_sticky (st : ClearSignerState) (acts : List ClearAction) :
    (runClearSigner st acts).stickyDanger = st.stickyDanger := by
  induction acts generalizing st with
  | nil => rfl
  | cons a as ih =>
    simp only [runClearSigner]
    have := ih (stepClearSigner st a)
    rw [this]
    cases a <;> simp only [stepClearSigner] <;> (try split) <;> (try split) <;> rfl

end LeanGB.Proofs
