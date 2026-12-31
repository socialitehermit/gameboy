import LeanGB.SignerRom
import LeanGB.Proofs

namespace LeanGB.ProofsByte

open LeanGB.Lr35902
open LeanGB.SolanaTx
open LeanGB.SignerRom

/-! ## Shared LR35902 Step Lemmas -/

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

private theorem u8_sub_eq_zero_iff (a b : UInt8) : (a - b == 0) = true ↔ a = b := by
  rw [beq_iff_eq]
  constructor
  · intro h
    have h1 : (a - b).toNat = 0 := by rw [h]; rfl
    rw [UInt8.toNat_sub] at h1
    have ha := a.toNat_lt
    have hb := b.toNat_lt
    have h256 : (2 ^ 8 : Nat) = 256 := rfl
    rw [h256] at h1 ha hb
    apply UInt8.toNat_inj.mp
    have hmod : (256 - b.toNat + a.toNat) % 256 = 0 := h1
    omega
  · intro h; subst h
    simp

private theorem step_ld_a_h (code : List UInt8) (s : CpuState) (pc1 : Nat)
    (hh : s.halted = false) (hpc : s.pc = pc1) (hop : fetchByte code s pc1 = 0x7C) :
    step code s = some { s with a := s.h, pc := (pc1 + 1) % 65536 } := by
  unfold step; simp [hh, hpc, hop]

private theorem step_ld_a_l (code : List UInt8) (s : CpuState) (pc1 : Nat)
    (hh : s.halted = false) (hpc : s.pc = pc1) (hop : fetchByte code s pc1 = 0x7D) :
    step code s = some { s with a := s.l, pc := (pc1 + 1) % 65536 } := by
  unfold step; simp [hh, hpc, hop]

private theorem step_cp_d (code : List UInt8) (s : CpuState) (pc1 : Nat)
    (hh : s.halted = false) (hpc : s.pc = pc1) (hop : fetchByte code s pc1 = 0xBA) :
    let (z, n, h, c) := subFlags s.a s.d
    step code s = some { s with flagZ := z, flagN := n, flagH := h, flagC := c, pc := (pc1 + 1) % 65536 } := by
  unfold step; simp [hh, hpc, hop]

private theorem step_cp_e (code : List UInt8) (s : CpuState) (pc1 : Nat)
    (hh : s.halted = false) (hpc : s.pc = pc1) (hop : fetchByte code s pc1 = 0xBB) :
    let (z, n, h, c) := subFlags s.a s.e
    step code s = some { s with flagZ := z, flagN := n, flagH := h, flagC := c, pc := (pc1 + 1) % 65536 } := by
  unfold step; simp [hh, hpc, hop]

private theorem step_cp_b (code : List UInt8) (s : CpuState) (pc1 : Nat)
    (hh : s.halted = false) (hpc : s.pc = pc1) (hop : fetchByte code s pc1 = 0xB8) :
    let (z, n, h, c) := subFlags s.a s.b
    step code s = some { s with flagZ := z, flagN := n, flagH := h, flagC := c, pc := (pc1 + 1) % 65536 } := by
  unfold step; simp [hh, hpc, hop]

private theorem step_cp_d8 (code : List UInt8) (s : CpuState) (pc1 : Nat) (d : UInt8)
    (hh : s.halted = false) (hpc : s.pc = pc1) (hop : fetchByte code s pc1 = 0xFE)
    (hd : fetchByte code s ((pc1 + 1) % 65536) = d) :
    let (z, n, h, c) := subFlags s.a d
    step code s = some { s with flagZ := z, flagN := n, flagH := h, flagC := c, pc := ((pc1 + 1) % 65536 + 1) % 65536 } := by
  unfold step; simp [hh, hpc, hop, hd]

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

private theorem step_jr_c (code : List UInt8) (s : CpuState) (pc1 : Nat) (rel : UInt8)
    (hh : s.halted = false) (hpc : s.pc = pc1) (hop : fetchByte code s pc1 = 0x38)
    (hr : fetchByte code s ((pc1 + 1) % 65536) = rel) :
    let nextPc := ((pc1 + 1) % 65536 + 1) % 65536
    step code s = some { s with pc := if s.flagC then applyRel nextPc rel else nextPc } := by
  unfold step; simp [hh, hpc, hop, hr]

private theorem step_jr (code : List UInt8) (s : CpuState) (pc1 : Nat) (rel : UInt8)
    (hh : s.halted = false) (hpc : s.pc = pc1) (hop : fetchByte code s pc1 = 0x18)
    (hr : fetchByte code s ((pc1 + 1) % 65536) = rel) :
    let nextPc := ((pc1 + 1) % 65536 + 1) % 65536
    step code s = some { s with pc := applyRel nextPc rel } := by
  unfold step; simp [hh, hpc, hop, hr]

private theorem step_or_a (code : List UInt8) (s : CpuState) (pc1 : Nat)
    (hh : s.halted = false) (hpc : s.pc = pc1) (hop : fetchByte code s pc1 = 0xB7) :
    step code s = some { s with flagZ := s.a == 0, flagN := false, flagH := false, flagC := false, pc := (pc1 + 1) % 65536 } := by
  unfold step; simp [hh, hpc, hop]

private theorem step_scf (code : List UInt8) (s : CpuState) (pc1 : Nat)
    (hh : s.halted = false) (hpc : s.pc = pc1) (hop : fetchByte code s pc1 = 0x37) :
    step code s = some { s with flagN := false, flagH := false, flagC := true, pc := (pc1 + 1) % 65536 } := by
  unfold step; simp [hh, hpc, hop]

private theorem step_ret (code : List UInt8) (s : CpuState) (pc1 : Nat)
    (hh : s.halted = false) (hpc : s.pc = pc1) (hop : fetchByte code s pc1 = 0xC9) :
    step code s = none := by
  unfold step; simp [hh, hpc, hop]

private theorem step_add_hl_bc (code : List UInt8) (s : CpuState) (pc1 : Nat)
    (hh : s.halted = false) (hpc : s.pc = pc1) (hop : fetchByte code s pc1 = 0x09) :
    let hl := s.hl
    let bc := s.bc
    let sm := hl + bc
    step code s = some { s.setHL sm with flagN := false, flagH := (hl % 4096) + (bc % 4096) > 4095, flagC := sm >= 65536, pc := (pc1 + 1) % 65536 } := by
  unfold step; simp [hh, hpc, hop]

private theorem step_ld_a_a16 (code : List UInt8) (s : CpuState) (pc0 : Nat) (lo hi : UInt8) (addr : Nat)
    (hh : s.halted = false) (hpc : s.pc = pc0) (hop : fetchByte code s pc0 = 0xFA)
    (hlo : fetchByte code s ((pc0 + 1) % 65536) = lo)
    (hhi : fetchByte code s ((pc0 + 1 + 1) % 65536) = hi)
    (haddr : lo.toNat + hi.toNat * 256 = addr) :
    step code s = some { s with a := s.mem addr, pc := (pc0 + 1 + 2) % 65536 } := by
  unfold step; simp [hh, hpc, hop, hlo, hhi, haddr]

private theorem step_ld_b_a (code : List UInt8) (s : CpuState) (pc1 : Nat)
    (hh : s.halted = false) (hpc : s.pc = pc1) (hop : fetchByte code s pc1 = 0x47) :
    step code s = some { s with b := s.a, pc := (pc1 + 1) % 65536 } := by
  unfold step; simp [hh, hpc, hop]

private theorem step_dec_b (code : List UInt8) (s : CpuState) (pc1 : Nat)
    (hh : s.halted = false) (hpc : s.pc = pc1) (hop : fetchByte code s pc1 = 0x05) :
    let res := s.b - 1
    step code s = some { s with b := res, flagZ := res == 0, flagN := true, flagH := (s.b &&& 0x0F) == 0, pc := (pc1 + 1) % 65536 } := by
  unfold step; simp [hh, hpc, hop]

macro "cef" i:num : tactic =>
  `(tactic| (rw [fetch_at emitCheckExactEnd _ _ $i (by decide) (by decide)]; rfl))
macro "caf" i:num : tactic =>
  `(tactic| (rw [fetch_at emitCheckedAdvance _ _ $i (by decide) (by decide)]; rfl))
macro "agf" i:num : tactic =>
  `(tactic| (rw [fetch_at emitApprovalGate _ _ $i (by decide) (by decide)]; rfl))

/-! ## 1. CheckExactEnd -/

private theorem cee_fail (s : CpuState) (n : Nat) (hpc : s.pc = 10) (hh : s.halted = false) :
    (runFuel emitCheckExactEnd (n + 2) s).flagC = true := by
  rw [show n + 2 = (n + 1) + 1 from rfl]
  rw [runFuel_step_some _ _ _ _ (step_scf emitCheckExactEnd s 10 hh hpc (by cef 10))]
  exact (by
    have hs : step emitCheckExactEnd
        { a := s.a, b := s.b, c := s.c, d := s.d, e := s.e, h := s.h, l := s.l, flagZ := s.flagZ,
          flagN := false, flagH := false, flagC := true, pc := (10 + 1) % 65536,
          sp := s.sp, halted := s.halted, mem := s.mem } = none :=
      step_ret emitCheckExactEnd _ 11 hh rfl (by cef 11)
    rw [runFuel_step_none emitCheckExactEnd n _ hs])

private theorem cee_ok (s : CpuState) (n : Nat) (hpc : s.pc = 8) (hh : s.halted = false) :
    (runFuel emitCheckExactEnd (n + 2) s).flagC = false := by
  rw [show n + 2 = (n + 1) + 1 from rfl]
  rw [runFuel_step_some _ _ _ _ (step_or_a emitCheckExactEnd s 8 hh hpc (by cef 8))]
  exact (by
    have hs : step emitCheckExactEnd
        { a := s.a, b := s.b, c := s.c, d := s.d, e := s.e, h := s.h, l := s.l, flagZ := s.a == 0,
          flagN := false, flagH := false, flagC := false, pc := (8 + 1) % 65536,
          sp := s.sp, halted := s.halted, mem := s.mem } = none :=
      step_ret emitCheckExactEnd _ 9 hh rfl (by cef 9)
    rw [runFuel_step_none emitCheckExactEnd n _ hs])

private theorem hl_eq_de_iff (h l d e : UInt8) :
    h.toNat * 256 + l.toNat = d.toNat * 256 + e.toNat ↔ h = d ∧ l = e := by
  constructor
  · intro hh
    have hhlt := h.toNat_lt; have hllt := l.toNat_lt
    have hdlt := d.toNat_lt; have helt := e.toNat_lt
    have h1 : h.toNat = d.toNat := by omega
    have h2 : l.toNat = e.toNat := by omega
    exact ⟨UInt8.toNat_inj.mp h1, UInt8.toNat_inj.mp h2⟩
  · intro ⟨rfl, rfl⟩; rfl

theorem checkExactEnd_rom_bytes_correct (h l d e : UInt8) (mem : Nat → UInt8) :
    let s0 : CpuState := { h := h, l := l, d := d, e := e, mem := mem }
    let r := runFuel emitCheckExactEnd 16 s0
    r.flagC = false ↔ s0.hl = s0.de := by
  dsimp only
  rw [show ({ h := h, l := l, d := d, e := e, mem := mem } : CpuState).hl =
        h.toNat * 256 + l.toNat from rfl,
      show ({ h := h, l := l, d := d, e := e, mem := mem } : CpuState).de =
        d.toNat * 256 + e.toNat from rfl,
      hl_eq_de_iff]
  rw [runFuel_step_some _ _ _ _ (step_ld_a_h emitCheckExactEnd _ 0 rfl rfl (by cef 0))]
  rw [runFuel_step_some _ _ _ _ (step_cp_d emitCheckExactEnd _ 1 rfl rfl (by cef 1))]
  dsimp only [subFlags]
  rw [runFuel_step_some _ _ _ _ (step_jr_nz emitCheckExactEnd _ 2 0x06 rfl rfl (by cef 2) (by cef 3))]
  by_cases hd : h = d
  · have hz : (h - d == 0) = true := (u8_sub_eq_zero_iff h d).mpr hd
    simp only [hz, Bool.not_true, Bool.false_eq_true, ite_false]
    rw [runFuel_step_some _ _ _ _ (step_ld_a_l emitCheckExactEnd _ 4 rfl rfl (by cef 4))]
    rw [runFuel_step_some _ _ _ _ (step_cp_e emitCheckExactEnd _ 5 rfl rfl (by cef 5))]
    dsimp only [subFlags]
    rw [runFuel_step_some _ _ _ _ (step_jr_nz emitCheckExactEnd _ 6 0x02 rfl rfl (by cef 6) (by cef 7))]
    by_cases he : l = e
    · have hz2 : (l - e == 0) = true := (u8_sub_eq_zero_iff l e).mpr he
      simp only [hz2, Bool.not_true, Bool.false_eq_true, ite_false]
      rw [cee_ok _ 8 rfl rfl]
      simp [hd, he]
    · have hz2 : (l - e == 0) = false := by
        cases h : (l - e == 0) with
        | false => rfl
        | true => exact absurd ((u8_sub_eq_zero_iff l e).mp h) he
      simp only [hz2, Bool.not_false, ite_true, applyRel, signExtend]
      rw [cee_fail _ 8 rfl rfl]
      simp [hd, he]
  · have hz : (h - d == 0) = false := by
      cases hh : (h - d == 0) with
      | false => rfl
      | true => exact absurd ((u8_sub_eq_zero_iff h d).mp hh) hd
    simp only [hz, Bool.not_false, ite_true]
    have hp : applyRel (((2 + 1) % 65536 + 1) % 65536) 0x06 = 10 := by decide
    simp only [hp]
    rw [cee_fail _ 11 rfl rfl]
    simp [hd]

/-! ## 2. CheckedAdvance -/

private theorem setHL_hl (s : CpuState) (v : Nat) : (s.setHL v).hl = v % 65536 := by
  simp only [CpuState.hl, CpuState.setHL]
  have h1 : (UInt8.ofNat ((v % 65536) / 256)).toNat = ((v % 65536) / 256) % 256 := UInt8.toNat_ofNat
  have h2 : (UInt8.ofNat ((v % 65536) % 256)).toNat = ((v % 65536) % 256) % 256 := UInt8.toNat_ofNat
  rw [h1, h2]
  have hv := Nat.mod_lt v (by decide : 0 < 65536)
  have h3 : ((v % 65536) / 256) % 256 = (v % 65536) / 256 := Nat.mod_eq_of_lt (by omega)
  have h4 : ((v % 65536) % 256) % 256 = (v % 65536) % 256 := Nat.mod_eq_of_lt (Nat.mod_lt _ (by decide))
  rw [h3, h4]
  have := Nat.div_add_mod (v % 65536) 256
  omega

private theorem setHL_h_toNat (s : CpuState) (v : Nat) (hv : v < 65536) :
    (s.setHL v).h.toNat = v / 256 := by
  simp only [CpuState.setHL]
  rw [Nat.mod_eq_of_lt hv, UInt8.toNat_ofNat']
  exact Nat.mod_eq_of_lt (by omega)

private theorem setHL_l_toNat (s : CpuState) (v : Nat) (hv : v < 65536) :
    (s.setHL v).l.toNat = v % 256 := by
  simp only [CpuState.setHL]
  rw [Nat.mod_eq_of_lt hv, UInt8.toNat_ofNat']
  exact Nat.mod_eq_of_lt (Nat.mod_lt _ (by decide))

private theorem ca_ok (s : CpuState) (n : Nat) (hpc : s.pc = 17) (hh : s.halted = false) :
    let r := runFuel emitCheckedAdvance (n + 2) s
    r.flagC = false ∧ r.hl = s.hl := by
  rw [show n + 2 = (n + 1) + 1 from rfl]
  rw [runFuel_step_some _ _ _ _ (step_or_a emitCheckedAdvance s 17 hh hpc (by caf 17))]
  exact (by
    have hs : step emitCheckedAdvance
        { a := s.a, b := s.b, c := s.c, d := s.d, e := s.e, h := s.h, l := s.l, flagZ := s.a == 0,
          flagN := false, flagH := false, flagC := false, pc := (17 + 1) % 65536,
          sp := s.sp, halted := s.halted, mem := s.mem } = none :=
      step_ret emitCheckedAdvance _ 18 hh rfl (by caf 18)
    rw [runFuel_step_none emitCheckedAdvance n _ hs]
    exact ⟨rfl, rfl⟩)

private theorem ca_fail (s : CpuState) (n : Nat) (hpc : s.pc = 19) (hh : s.halted = false) :
    (runFuel emitCheckedAdvance (n + 2) s).flagC = true := by
  rw [show n + 2 = (n + 1) + 1 from rfl]
  rw [runFuel_step_some _ _ _ _ (step_scf emitCheckedAdvance s 19 hh hpc (by caf 19))]
  exact (by
    have hs : step emitCheckedAdvance
        { a := s.a, b := s.b, c := s.c, d := s.d, e := s.e, h := s.h, l := s.l, flagZ := s.flagZ,
          flagN := false, flagH := false, flagC := true, pc := (19 + 1) % 65536,
          sp := s.sp, halted := s.halted, mem := s.mem } = none :=
      step_ret emitCheckedAdvance _ 20 hh rfl (by caf 20)
    rw [runFuel_step_none emitCheckedAdvance n _ hs])

private theorem ca_ok_flagC (s : CpuState) (n : Nat) (hpc : s.pc = 17) (hh : s.halted = false) :
    (runFuel emitCheckedAdvance (n + 2) s).flagC = false := (ca_ok s n hpc hh).1

private theorem ca_ok_hl (s : CpuState) (n : Nat) (hpc : s.pc = 17) (hh : s.halted = false) :
    (runFuel emitCheckedAdvance (n + 2) s).hl = s.hl := (ca_ok s n hpc hh).2

private theorem ca_jr_fail (s : CpuState) (n : Nat) (hpc : s.pc = 15) (hh : s.halted = false) :
    (runFuel emitCheckedAdvance (n + 3) s).flagC = true := by
  rw [show n + 3 = (n + 2) + 1 from rfl]
  rw [runFuel_step_some _ _ _ _ (step_jr emitCheckedAdvance s 15 0x02 hh hpc (by caf 15) (by caf 16))]
  have hp : applyRel (((15 + 1) % 65536 + 1) % 65536) 0x02 = 19 := by decide
  simp only [hp]
  exact ca_fail _ n rfl hh

theorem checkedAdvance_rom_bytes_correct (h l b c d e : UInt8) (mem : Nat → UInt8) :
    let s0 : CpuState := { h := h, l := l, b := b, c := c, d := d, e := e, mem := mem }
    let r := runFuel emitCheckedAdvance 24 s0
    (r.flagC = false ↔ s0.hl + s0.bc < 65536 ∧ s0.hl + s0.bc ≤ s0.de) ∧
    (r.flagC = false → r.hl = s0.hl + s0.bc) := by
  dsimp only
  let s0 : CpuState := { h := h, l := l, b := b, c := c, d := d, e := e, mem := mem }
  change ((runFuel emitCheckedAdvance 24 s0).flagC = false ↔ (s0.hl + s0.bc) < 65536 ∧ (s0.hl + s0.bc) ≤ s0.de) ∧
    ((runFuel emitCheckedAdvance 24 s0).flagC = false → (runFuel emitCheckedAdvance 24 s0).hl = (s0.hl + s0.bc))
  have hde : s0.de = d.toNat * 256 + e.toNat := rfl
  rw [runFuel_step_some _ _ _ _ (step_add_hl_bc emitCheckedAdvance s0 0 rfl rfl (by caf 0))]
  -- state: s1 = { s0.setHL (s0.hl + s0.bc) with flagN := false, flagH := ..., flagC := decide ((s0.hl + s0.bc) ≥ 65536), pc := 1 }
  rw [runFuel_step_some _ _ _ _ (step_jr_c emitCheckedAdvance _ 1 0x10 rfl rfl (by caf 1) (by caf 2))]
  by_cases hge : (s0.hl + s0.bc) ≥ 65536
  · have hc : decide (s0.hl + s0.bc ≥ 65536) = true := decide_eq_true hge
    simp only [hc, ite_true, applyRel, signExtend]
    rw [ca_fail _ 20 rfl rfl]
    have hnotlt : ¬ (s0.hl + s0.bc) < 65536 := by omega
    have hrhs : ¬ ((s0.hl + s0.bc) < 65536 ∧ (s0.hl + s0.bc) ≤ s0.de) := by omega
    simp [hnotlt, hrhs]
  · have hc : decide (s0.hl + s0.bc ≥ 65536) = false := decide_eq_false hge
    have hsumlt : (s0.hl + s0.bc) < 65536 := by omega
    simp only [hc, Bool.false_eq_true, ite_false]
    -- pc = 3; h,l of state are (s0.setHL (s0.hl + s0.bc)).h/l
    have hhval : ((s0.setHL (s0.hl + s0.bc)).h).toNat = (s0.hl + s0.bc) / 256 := setHL_h_toNat s0 (s0.hl + s0.bc) hsumlt
    have hlval : ((s0.setHL (s0.hl + s0.bc)).l).toNat = (s0.hl + s0.bc) % 256 := setHL_l_toNat s0 (s0.hl + s0.bc) hsumlt
    have hhlval : (s0.setHL (s0.hl + s0.bc)).hl = (s0.hl + s0.bc) := by rw [setHL_hl, Nat.mod_eq_of_lt hsumlt]
    rw [runFuel_step_some _ _ _ _ (step_ld_a_h emitCheckedAdvance _ 3 rfl rfl (by caf 3))]
    rw [runFuel_step_some _ _ _ _ (step_cp_d emitCheckedAdvance _ 4 rfl rfl (by caf 4))]
    dsimp only [subFlags]
    rw [runFuel_step_some _ _ _ _ (step_jr_c emitCheckedAdvance _ 5 0x0A rfl rfl (by caf 5) (by caf 6))]
    -- flagC := (s0.setHL (s0.hl + s0.bc)).h < d
    by_cases hHlt : (s0.setHL (s0.hl + s0.bc)).h < d
    · -- jump ok to pc 17
      have hltb : decide ((s0.setHL (s0.hl + s0.bc)).h < (s0.setHL (s0.hl + s0.bc)).d) = true := decide_eq_true hHlt
      simp only [hltb, ite_true, applyRel, signExtend]
      have hle : (s0.hl + s0.bc) ≤ s0.de := by
        have h1 : ((s0.setHL (s0.hl + s0.bc)).h).toNat < d.toNat := hHlt
        rw [hhval] at h1
        rw [hde]
        omega
      rw [ca_ok_flagC _ 17 rfl rfl, ca_ok_hl _ 17 rfl rfl]
      refine ⟨?_, ?_⟩
      · simp [hsumlt, hle]
      · intro _; exact hhlval
    · have hltb : decide ((s0.setHL (s0.hl + s0.bc)).h < (s0.setHL (s0.hl + s0.bc)).d) = false := decide_eq_false hHlt
      simp only [hltb, Bool.false_eq_true, ite_false]
      rw [runFuel_step_some _ _ _ _ (step_jr_nz emitCheckedAdvance _ 7 0x0A rfl rfl (by caf 7) (by caf 8))]
      -- flagZ := ((s0.setHL (s0.hl + s0.bc)).h - (s0.setHL (s0.hl + s0.bc)).d == 0)
      by_cases hHeq : (s0.setHL (s0.hl + s0.bc)).h = d
      · have hz : ((s0.setHL (s0.hl + s0.bc)).h - (s0.setHL (s0.hl + s0.bc)).d == 0) = true := (u8_sub_eq_zero_iff _ _).mpr hHeq
        simp only [hz, Bool.not_true, Bool.false_eq_true, ite_false]
        rw [runFuel_step_some _ _ _ _ (step_ld_a_l emitCheckedAdvance _ 9 rfl rfl (by caf 9))]
        rw [runFuel_step_some _ _ _ _ (step_cp_e emitCheckedAdvance _ 10 rfl rfl (by caf 10))]
        dsimp only [subFlags]
        rw [runFuel_step_some _ _ _ _ (step_jr_z emitCheckedAdvance _ 11 0x04 rfl rfl (by caf 11) (by caf 12))]
        by_cases hLeq : (s0.setHL (s0.hl + s0.bc)).l = e
        · have hz2 : ((s0.setHL (s0.hl + s0.bc)).l - (s0.setHL (s0.hl + s0.bc)).e == 0) = true := (u8_sub_eq_zero_iff _ _).mpr hLeq
          simp only [hz2, ite_true, applyRel, signExtend]
          have hle : (s0.hl + s0.bc) ≤ s0.de := by
            have h1 : ((s0.setHL (s0.hl + s0.bc)).h).toNat = d.toNat := by rw [hHeq]
            have h2 : ((s0.setHL (s0.hl + s0.bc)).l).toNat = e.toNat := by rw [hLeq]
            rw [hhval, hlval, hde] at *
            omega
          rw [ca_ok_flagC _ 13 rfl rfl, ca_ok_hl _ 13 rfl rfl]
          refine ⟨?_, ?_⟩
          · simp [hsumlt, hle]
          · intro _; exact hhlval
        · have hz2 : ((s0.setHL (s0.hl + s0.bc)).l - (s0.setHL (s0.hl + s0.bc)).e == 0) = false := by
            cases h : ((s0.setHL (s0.hl + s0.bc)).l - (s0.setHL (s0.hl + s0.bc)).e == 0) with
            | false => rfl
            | true => exact absurd ((u8_sub_eq_zero_iff _ e).mp h) hLeq
          simp only [hz2, Bool.false_eq_true, ite_false]
          rw [runFuel_step_some _ _ _ _ (step_jr_c emitCheckedAdvance _ 13 0x02 rfl rfl (by caf 13) (by caf 14))]
          by_cases hLlt : (s0.setHL (s0.hl + s0.bc)).l < e
          · have hlt2 : decide ((s0.setHL (s0.hl + s0.bc)).l < (s0.setHL (s0.hl + s0.bc)).e) = true := decide_eq_true hLlt
            simp only [hlt2, ite_true, applyRel, signExtend]
            have hle : (s0.hl + s0.bc) ≤ s0.de := by
              have h1 : ((s0.setHL (s0.hl + s0.bc)).h).toNat = d.toNat := by rw [hHeq]
              have h2 : ((s0.setHL (s0.hl + s0.bc)).l).toNat < e.toNat := hLlt
              rw [hhval, hlval, hde] at *
              omega
            rw [ca_ok_flagC _ 12 rfl rfl, ca_ok_hl _ 12 rfl rfl]
            refine ⟨?_, ?_⟩
            · simp [hsumlt, hle]
            · intro _; exact hhlval
          · have hlt2 : decide ((s0.setHL (s0.hl + s0.bc)).l < (s0.setHL (s0.hl + s0.bc)).e) = false := decide_eq_false hLlt
            simp only [hlt2, Bool.false_eq_true, ite_false]
            rw [ca_jr_fail _ 11 rfl rfl]
            have hgt : (s0.hl + s0.bc) > s0.de := by
              have h1 : ((s0.setHL (s0.hl + s0.bc)).h).toNat = d.toNat := by rw [hHeq]
              have h2 : ¬ ((s0.setHL (s0.hl + s0.bc)).l).toNat < e.toNat := hLlt
              have h3 : ((s0.setHL (s0.hl + s0.bc)).l).toNat ≠ e.toNat := fun he => hLeq (u8_eq_of_toNat he)
              rw [hhval, hlval, hde] at *
              omega
            have hrhs : ¬ ((s0.hl + s0.bc) < 65536 ∧ (s0.hl + s0.bc) ≤ s0.de) := by omega
            simp [hrhs]
      · have hz : ((s0.setHL (s0.hl + s0.bc)).h - (s0.setHL (s0.hl + s0.bc)).d == 0) = false := by
          cases h : ((s0.setHL (s0.hl + s0.bc)).h - (s0.setHL (s0.hl + s0.bc)).d == 0) with
          | false => rfl
          | true => exact absurd ((u8_sub_eq_zero_iff _ d).mp h) hHeq
        simp only [hz, Bool.not_false, ite_true, applyRel, signExtend]
        rw [ca_fail _ 16 rfl rfl]
        have hgt : (s0.hl + s0.bc) > s0.de := by
          have h1 : ((s0.setHL (s0.hl + s0.bc)).h).toNat ≠ d.toNat := fun he => hHeq (u8_eq_of_toNat he)
          have h2 : ¬ ((s0.setHL (s0.hl + s0.bc)).h).toNat < d.toNat := hHlt
          rw [hhval, hde] at *
          have hl := hlval
          have hdec := Nat.div_add_mod (s0.hl + s0.bc) 256
          have he := e.toNat_lt
          omega
        have hrhs : ¬ ((s0.hl + s0.bc) < 65536 ∧ (s0.hl + s0.bc) ≤ s0.de) := by omega
        simp [hrhs]

private theorem u8_toNat_pos_of_ne_zero (n : UInt8) (h : n ≠ 0) : n.toNat > 0 := by
  have h0 : n.toNat ≠ 0 := fun hz => h (UInt8.toNat_inj.mp (by rw [hz]; rfl))
  omega

private theorem u8_eq_pred_iff (n x : UInt8) (hn : n.toNat > 0) :
    x = n - 1 ↔ x.toNat + 1 = n.toNat := by
  have hnlt := n.toNat_lt
  have hsub : (n - 1).toNat = n.toNat - 1 := by
    rw [UInt8.toNat_sub]
    have h1 : (1 : UInt8).toNat = 1 := rfl
    rw [h1]
    have h256 : (2 ^ 8 : Nat) = 256 := rfl
    rw [h256]
    have hk : n.toNat = (n.toNat - 1) + 1 := by omega
    rw [hk]
    have harith : 256 - 1 + ((n.toNat - 1) + 1) = 256 + (n.toNat - 1) := by omega
    rw [harith, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
    omega
  constructor
  · intro h; rw [h, hsub]; omega
  · intro h
    apply UInt8.toNat_inj.mp
    rw [hsub]
    omega

private theorem approval_fail (s : CpuState) (n : Nat) (hpc : s.pc = 36) (hh : s.halted = false) :
    (runFuel emitApprovalGate (n + 2) s).flagC = true := by
  rw [show n + 2 = (n + 1) + 1 from rfl]
  rw [runFuel_step_some _ _ _ _ (step_scf emitApprovalGate s 36 hh hpc (by agf 36))]
  exact (by
    have hs : step emitApprovalGate
        { a := s.a, b := s.b, c := s.c, d := s.d, e := s.e, h := s.h, l := s.l, flagZ := s.flagZ,
          flagN := false, flagH := false, flagC := true, pc := (36 + 1) % 65536,
          sp := s.sp, halted := s.halted, mem := s.mem } = none :=
      step_ret emitApprovalGate _ 37 hh rfl (by agf 37)
    rw [runFuel_step_none emitApprovalGate n _ hs])

private theorem approval_ok (s : CpuState) (n : Nat) (hpc : s.pc = 34) (hh : s.halted = false) :
    (runFuel emitApprovalGate (n + 2) s).flagC = false := by
  rw [show n + 2 = (n + 1) + 1 from rfl]
  rw [runFuel_step_some _ _ _ _ (step_or_a emitApprovalGate s 34 hh hpc (by agf 34))]
  exact (by
    have hs : step emitApprovalGate
        { a := s.a, b := s.b, c := s.c, d := s.d, e := s.e, h := s.h, l := s.l, flagZ := s.a == 0,
          flagN := false, flagH := false, flagC := false, pc := (34 + 1) % 65536,
          sp := s.sp, halted := s.halted, mem := s.mem } = none :=
      step_ret emitApprovalGate _ 35 hh rfl (by agf 35)
    rw [runFuel_step_none emitApprovalGate n _ hs])

theorem approvalGate_rom_bytes_correct
    (st wSig nIx cur maxV : UInt8) (mem : Nat → UInt8)
    (hSt : mem 0xC000 = st) (hSig : mem 0xC048 = wSig)
    (hNix : mem 0xC004 = nIx) (hCur : mem 0xC049 = cur)
    (hMax : mem 0xC04A = maxV) :
    let r := runFuel emitApprovalGate 32 { mem := mem }
    r.flagC = false ↔
      st = 0x01 ∧ wSig = 0x01 ∧ nIx.toNat > 0 ∧
      cur.toNat + 1 = nIx.toNat ∧ maxV.toNat + 1 = nIx.toNat := by
  dsimp only
  rw [runFuel_step_some _ _ _ _ (step_ld_a_a16 emitApprovalGate _ 0 0x00 0xC0 0xC000 rfl rfl (by agf 0) (by agf 1) (by agf 2) (by decide))]
  simp only [hSt]
  rw [runFuel_step_some _ _ _ _ (step_cp_d8 emitApprovalGate _ 3 0x01 rfl rfl (by agf 3) (by agf 4))]
  dsimp only [subFlags]
  rw [runFuel_step_some _ _ _ _ (step_jr_nz emitApprovalGate _ 5 0x1D rfl rfl (by agf 5) (by agf 6))]
  by_cases hst : st = 0x01
  · have hz : (st - 0x01 == 0) = true := (u8_sub_eq_zero_iff st 0x01).mpr hst
    simp only [hz, Bool.not_true, Bool.false_eq_true, ite_false]
    rw [runFuel_step_some _ _ _ _ (step_ld_a_a16 emitApprovalGate _ 7 0x48 0xC0 0xC048 rfl rfl (by agf 7) (by agf 8) (by agf 9) (by decide))]
    simp only [hSig]
    rw [runFuel_step_some _ _ _ _ (step_cp_d8 emitApprovalGate _ 10 0x01 rfl rfl (by agf 10) (by agf 11))]
    dsimp only [subFlags]
    rw [runFuel_step_some _ _ _ _ (step_jr_nz emitApprovalGate _ 12 0x16 rfl rfl (by agf 12) (by agf 13))]
    by_cases hsig : wSig = 0x01
    · have hz2 : (wSig - 0x01 == 0) = true := (u8_sub_eq_zero_iff wSig 0x01).mpr hsig
      simp only [hz2, Bool.not_true, Bool.false_eq_true, ite_false]
      rw [runFuel_step_some _ _ _ _ (step_ld_a_a16 emitApprovalGate _ 14 0x04 0xC0 0xC004 rfl rfl (by agf 14) (by agf 15) (by agf 16) (by decide))]
      simp only [hNix]
      rw [runFuel_step_some _ _ _ _ (step_or_a emitApprovalGate _ 17 rfl rfl (by agf 17))]
      rw [runFuel_step_some _ _ _ _ (step_jr_z emitApprovalGate _ 18 0x10 rfl rfl (by agf 18) (by agf 19))]
      by_cases hnix : nIx = 0
      · have hbeq : (nIx == 0) = true := by rw [beq_iff_eq]; exact hnix
        simp only [hbeq, ite_true]
        have hp : applyRel (((18 + 1) % 65536 + 1) % 65536) 0x10 = 36 := by decide
        simp only [hp]
        rw [approval_fail _ 21 rfl rfl]
        have h0 : nIx.toNat = 0 := by rw [hnix]; rfl
        simp [h0]
      · have hbeq : (nIx == 0) = false := by
          cases h : (nIx == 0) with
          | false => rfl
          | true => exact absurd (beq_iff_eq.mp h) hnix
        simp only [hbeq, Bool.false_eq_true, ite_false]
        rw [runFuel_step_some _ _ _ _ (step_ld_b_a emitApprovalGate _ 20 rfl rfl (by agf 20))]
        rw [runFuel_step_some _ _ _ _ (step_dec_b emitApprovalGate _ 21 rfl rfl (by agf 21))]
        dsimp only
        rw [runFuel_step_some _ _ _ _ (step_ld_a_a16 emitApprovalGate _ 22 0x49 0xC0 0xC049 rfl rfl (by agf 22) (by agf 23) (by agf 24) (by decide))]
        simp only [hCur]
        rw [runFuel_step_some _ _ _ _ (step_cp_b emitApprovalGate _ 25 rfl rfl (by agf 25))]
        dsimp only [subFlags]
        rw [runFuel_step_some _ _ _ _ (step_jr_nz emitApprovalGate _ 26 0x08 rfl rfl (by agf 26) (by agf 27))]
        by_cases hcurEq : cur = nIx - 1
        · have hz3 : (cur - (nIx - 1) == 0) = true := (u8_sub_eq_zero_iff cur (nIx - 1)).mpr hcurEq
          simp only [hz3, Bool.not_true, Bool.false_eq_true, ite_false]
          rw [runFuel_step_some _ _ _ _ (step_ld_a_a16 emitApprovalGate _ 28 0x4A 0xC0 0xC04A rfl rfl (by agf 28) (by agf 29) (by agf 30) (by decide))]
          simp only [hMax]
          rw [runFuel_step_some _ _ _ _ (step_cp_b emitApprovalGate _ 31 rfl rfl (by agf 31))]
          dsimp only [subFlags]
          rw [runFuel_step_some _ _ _ _ (step_jr_nz emitApprovalGate _ 32 0x02 rfl rfl (by agf 32) (by agf 33))]
          by_cases hmaxEq : maxV = nIx - 1
          · have hz4 : (maxV - (nIx - 1) == 0) = true := (u8_sub_eq_zero_iff maxV (nIx - 1)).mpr hmaxEq
            simp only [hz4, Bool.not_true, Bool.false_eq_true, ite_false]
            rw [approval_ok _ 13 rfl rfl]
            have hpos : nIx.toNat > 0 := u8_toNat_pos_of_ne_zero nIx hnix
            have hcurNat : cur.toNat + 1 = nIx.toNat := (u8_eq_pred_iff nIx cur hpos).mp hcurEq
            have hmaxNat : maxV.toNat + 1 = nIx.toNat := (u8_eq_pred_iff nIx maxV hpos).mp hmaxEq
            simp [hst, hsig, hpos, hcurNat, hmaxNat]
          · have hz4 : (maxV - (nIx - 1) == 0) = false := by
              cases h : (maxV - (nIx - 1) == 0) with
              | false => rfl
              | true => exact absurd ((u8_sub_eq_zero_iff maxV (nIx - 1)).mp h) hmaxEq
            simp only [hz4, Bool.not_false, ite_true]
            have hp : applyRel (((32 + 1) % 65536 + 1) % 65536) 0x02 = 36 := by decide
            simp only [hp]
            rw [approval_fail _ 13 rfl rfl]
            have hpos : nIx.toNat > 0 := u8_toNat_pos_of_ne_zero nIx hnix
            have hmaxNat : ¬ (maxV.toNat + 1 = nIx.toNat) := fun he => hmaxEq ((u8_eq_pred_iff nIx maxV hpos).mpr he)
            simp [hmaxNat]
        · have hz3 : (cur - (nIx - 1) == 0) = false := by
            cases h : (cur - (nIx - 1) == 0) with
            | false => rfl
            | true => exact absurd ((u8_sub_eq_zero_iff cur (nIx - 1)).mp h) hcurEq
          simp only [hz3, Bool.not_false, ite_true]
          have hp : applyRel (((26 + 1) % 65536 + 1) % 65536) 0x08 = 36 := by decide
          simp only [hp]
          rw [approval_fail _ 16 rfl rfl]
          have hpos : nIx.toNat > 0 := u8_toNat_pos_of_ne_zero nIx hnix
          have hcurNat : ¬ (cur.toNat + 1 = nIx.toNat) := fun he => hcurEq ((u8_eq_pred_iff nIx cur hpos).mpr he)
          simp [hcurNat]
    · have hz2 : (wSig - 0x01 == 0) = false := by
        cases h : (wSig - 0x01 == 0) with
        | false => rfl
        | true => exact absurd ((u8_sub_eq_zero_iff wSig 0x01).mp h) hsig
      simp only [hz2, Bool.not_false, ite_true]
      have hp : applyRel (((12 + 1) % 65536 + 1) % 65536) 0x16 = 36 := by decide
      simp only [hp]
      rw [approval_fail _ 24 rfl rfl]
      simp [hsig]
  · have hz : (st - 0x01 == 0) = false := by
      cases h : (st - 0x01 == 0) with
      | false => rfl
      | true => exact absurd ((u8_sub_eq_zero_iff st 0x01).mp h) hst
    simp only [hz, Bool.not_false, ite_true]
    have hp : applyRel (((5 + 1) % 65536 + 1) % 65536) 0x1D = 36 := by decide
    simp only [hp]
    rw [approval_fail _ 27 rfl rfl]
    simp [hst]

end LeanGB.ProofsByte
