import LeanGB.ScrubRom
import LeanGB.SignerRom

namespace LeanGB.ProofsWipe

open LeanGB.Lr35902
open LeanGB.ScrubRom
open LeanGB.SignerRom
open LeanGB.Field25519Rom
open LeanGB.Ed25519Tables

private theorem runFuel_zero (code : List UInt8) (s : CpuState) :
    runFuel code 0 s = s := rfl

/-! ## Core `runFuel` and fetch helpers -/

private theorem runFuel_step_some (code : List UInt8) (n : Nat) (s s' : CpuState)
    (h : step code s = some s') :
    runFuel code (n + 1) s = runFuel code n s' := by
  simp [runFuel, h]

private theorem runFuel_step_none (code : List UInt8) (n : Nat) (s : CpuState)
    (h : step code s = none) :
    runFuel code (n + 1) s = s := by
  simp [runFuel, h]

private theorem runFuel_none (code : List UInt8) (s : CpuState) (h : step code s = none) :
    ∀ n, runFuel code n s = s := by
  intro n
  cases n with
  | zero => rfl
  | succ n => simp [runFuel, h]

private theorem runFuel_add (code : List UInt8) (m n : Nat) (s : CpuState) :
    runFuel code (m + n) s = runFuel code n (runFuel code m s) := by
  induction m generalizing s with
  | zero => simp [runFuel]
  | succ m ih =>
    rw [Nat.succ_add]
    cases h : step code s with
    | none =>
      rw [runFuel_none code s h (m + n + 1), runFuel_none code s h (m + 1),
        runFuel_none code s h n]
    | some s' =>
      rw [runFuel_step_some code (m + n) s s' h,
        runFuel_step_some code m s s' h]
      exact ih s'

private theorem fetch_in (code : List UInt8) (s : CpuState) (i : Nat) (h : i < code.length) :
    fetchByte code s i = code[i] := by
  unfold fetchByte
  exact dite_eq_left h

private theorem fetch_at (code : List UInt8) (s : CpuState) (i j : Nat) (hij : i = j)
    (h : j < code.length) : fetchByte code s i = code[j] := by
  subst hij; exact fetch_in code s i h

macro "scf" i:num : tactic =>
  `(tactic| (rw [fetch_at emitScrubSigningRam _ _ $i (by decide) (by decide)]; rfl))

/-! ## UInt8 and arithmetic helpers -/

private theorem u8_sub_one_ofNat (n : Nat) (h1 : 1 ≤ n) (h2 : n ≤ 256) :
    (UInt8.ofNat (n % 256) - 1) = UInt8.ofNat ((n - 1) % 256) := by
  apply UInt8.toNat_inj.mp
  have hrhs : (UInt8.ofNat ((n - 1) % 256)).toNat = (n - 1) % 256 := by
    rw [UInt8.toNat_ofNat']; exact Nat.mod_eq_of_lt (Nat.mod_lt _ (by decide))
  rw [hrhs, UInt8.toNat_sub]
  have h1n : (1 : UInt8).toNat = 1 := by decide
  have h256 : (2 : Nat) ^ 8 = 256 := by decide
  rw [h1n, h256]
  simp only [UInt8.toNat_ofNat']
  rw [Nat.mod_mod]
  by_cases h256' : n = 256
  · subst h256'; decide
  · have hlt : n < 256 := by omega
    rw [Nat.mod_eq_of_lt hlt]
    have hdecomp : 256 - 1 + n = (n - 1) + 256 := by omega
    rw [hdecomp, Nat.add_mod_right]

private theorem u8_ofNat_eq_zero_iff (n : Nat) :
    (UInt8.ofNat n == 0) = true ↔ n % 256 = 0 := by
  rw [beq_iff_eq]
  constructor
  · intro h
    have hto : (UInt8.ofNat n).toNat = 0 := by rw [h]; rfl
    rw [UInt8.toNat_ofNat'] at hto
    exact hto
  · intro h
    apply UInt8.toNat_inj.mp
    rw [UInt8.toNat_ofNat']
    exact h

private theorem u8_ofNat_pred_eq_zero (p : Nat) (h1 : 1 ≤ p) (h2 : p ≤ 256) :
    (UInt8.ofNat ((p - 1) % 256) == 0) = true ↔ p = 1 := by
  rw [u8_ofNat_eq_zero_iff]
  omega

private theorem u8_ofNat_pred_ne_zero (p : Nat) (h1 : 2 ≤ p) (h2 : p ≤ 256) :
    (UInt8.ofNat ((p - 1) % 256) == 0) = false := by
  have hne : ¬ (p = 1) := by omega
  cases h : (UInt8.ofNat ((p - 1) % 256) == 0) with
  | false => rfl
  | true => exact absurd ((u8_ofNat_pred_eq_zero p (by omega) h2).mp h) hne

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

private theorem setHL_hl_of_lt (s : CpuState) (v : Nat) (hv : v < 65536) :
    (s.setHL v).hl = v := by
  rw [setHL_hl, Nat.mod_eq_of_lt hv]

private theorem hl_add_one_eq (h l : UInt8) (hv : h.toNat * 256 + l.toNat + 1 < 65536) :
    (h.toNat * 256 + l.toNat + 1) % 65536 / 256 % 256 * 256 +
      (h.toNat * 256 + l.toNat + 1) % 256 = h.toNat * 256 + l.toNat + 1 := by
  have hmod : (h.toNat * 256 + l.toNat + 1) % 65536 = h.toNat * 256 + l.toNat + 1 :=
    Nat.mod_eq_of_lt hv
  rw [hmod]
  have hdiv : (h.toNat * 256 + l.toNat + 1) / 256 < 256 := by
    rw [Nat.div_lt_iff_lt_mul (by decide : 0 < 256)]
    omega
  rw [Nat.mod_eq_of_lt hdiv]
  have := Nat.div_add_mod (h.toNat * 256 + l.toNat + 1) 256
  omega

private def rrcaU8 (a : UInt8) : UInt8 :=
  let cbit := (a &&& 1) != 0
  (a >>> 1) ||| (if cbit then 0x80 else 0)

private def byteStep (a : UInt8) : UInt8 := rrcaU8 a + 0x1D

private def mixVal (a : UInt8) : UInt8 := (rrcaU8 a + 0x37) ^^^ 0xA5

private def iterU8 (f : UInt8 → UInt8) : UInt8 → Nat → UInt8
  | a, 0 => a
  | a, n + 1 => f (iterU8 f a n)

private theorem iterU8_shift (f : UInt8 → UInt8) (a : UInt8) (n : Nat) :
    iterU8 f (f a) n = iterU8 f a (n + 1) := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih =>
    show f (iterU8 f (f a) n) = f (iterU8 f a (n + 1))
    rw [ih a]

private theorem iterU8_add (f : UInt8 → UInt8) (a : UInt8) (m n : Nat) :
    iterU8 f a (m + n) = iterU8 f (iterU8 f a m) n := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih =>
    rw [Nat.add_succ, iterU8, iterU8]
    rw [ih]

/-! ## LR35902 step lemmas for the scrub routine -/

private theorem step_ldh_a (code : List UInt8) (s : CpuState) (pc : Nat) (a8 : UInt8)
    (hh : s.halted = false) (hpc : s.pc = pc)
    (hop : fetchByte code s pc = 0xF0)
    (ha8 : fetchByte code s ((pc + 1) % 65536) = a8) :
    step code s = some { s with a := s.mem (0xFF00 + a8.toNat), pc := ((pc + 1) % 65536 + 1) % 65536 } := by
  unfold step; simp [hh, hpc, hop, ha8]

private theorem step_ld_b_a (code : List UInt8) (s : CpuState) (pc : Nat)
    (hh : s.halted = false) (hpc : s.pc = pc) (hop : fetchByte code s pc = 0x47) :
    step code s = some { s with b := s.a, pc := (pc + 1) % 65536 } := by
  unfold step; simp [hh, hpc, hop]

private theorem step_ld_a_a16 (code : List UInt8) (s : CpuState) (pc : Nat) (lo hi : UInt8) (addr : Nat)
    (hh : s.halted = false) (hpc : s.pc = pc)
    (hop : fetchByte code s pc = 0xFA)
    (hlo : fetchByte code s ((pc + 1) % 65536) = lo)
    (hhi : fetchByte code s ((pc + 1 + 1) % 65536) = hi)
    (haddr : lo.toNat + hi.toNat * 256 = addr) :
    step code s = some { s with a := s.mem addr, pc := (pc + 1 + 2) % 65536 } := by
  unfold step; simp [hh, hpc, hop, hlo, hhi, haddr]

private theorem step_or_b (code : List UInt8) (s : CpuState) (pc : Nat)
    (hh : s.halted = false) (hpc : s.pc = pc) (hop : fetchByte code s pc = 0xB0) :
    let res := s.a ||| s.b
    step code s = some { s with a := res, flagZ := res == 0, flagN := false, flagH := false, flagC := false, pc := (pc + 1) % 65536 } := by
  unfold step; simp [hh, hpc, hop]

private theorem step_rrca (code : List UInt8) (s : CpuState) (pc : Nat)
    (hh : s.halted = false) (hpc : s.pc = pc) (hop : fetchByte code s pc = 0x0F) :
    step code s = some { s with a := rrcaU8 s.a, flagZ := false, flagN := false, flagH := false, flagC := (s.a &&& 1) != 0, pc := (pc + 1) % 65536 } := by
  unfold step rrcaU8; simp [hh, hpc, hop]

private theorem step_add_d8 (code : List UInt8) (s : CpuState) (pc : Nat) (d : UInt8)
    (hh : s.halted = false) (hpc : s.pc = pc) (hop : fetchByte code s pc = 0xC6)
    (hd : fetchByte code s ((pc + 1) % 65536) = d) :
    let (z, n, h, c) := addFlags s.a d
    step code s = some { s with a := s.a + d, flagZ := z, flagN := n, flagH := h, flagC := c, pc := ((pc + 1) % 65536 + 1) % 65536 } := by
  unfold step; simp [hh, hpc, hop, hd]

private theorem step_xor_d8 (code : List UInt8) (s : CpuState) (pc : Nat) (d : UInt8)
    (hh : s.halted = false) (hpc : s.pc = pc) (hop : fetchByte code s pc = 0xEE)
    (hd : fetchByte code s ((pc + 1) % 65536) = d) :
    let res := s.a ^^^ d
    step code s = some { s with a := res, flagZ := res == 0, flagN := false, flagH := false, flagC := false, pc := ((pc + 1) % 65536 + 1) % 65536 } := by
  unfold step; simp [hh, hpc, hop, hd]

private theorem step_ld_a_d8 (code : List UInt8) (s : CpuState) (pc : Nat) (d : UInt8)
    (hh : s.halted = false) (hpc : s.pc = pc) (hop : fetchByte code s pc = 0x3E)
    (hd : fetchByte code s ((pc + 1) % 65536) = d) :
    step code s = some { s with a := d, pc := ((pc + 1) % 65536 + 1) % 65536 } := by
  unfold step; simp [hh, hpc, hop, hd]

private theorem step_ld_d_a (code : List UInt8) (s : CpuState) (pc : Nat)
    (hh : s.halted = false) (hpc : s.pc = pc) (hop : fetchByte code s pc = 0x57) :
    step code s = some { s with d := s.a, pc := (pc + 1) % 65536 } := by
  unfold step; simp [hh, hpc, hop]

private theorem step_ld_hl_d16 (code : List UInt8) (s : CpuState) (pc : Nat) (lo hi : UInt8)
    (hh : s.halted = false) (hpc : s.pc = pc) (hop : fetchByte code s pc = 0x21)
    (hlo : fetchByte code s ((pc + 1) % 65536) = lo)
    (hhi : fetchByte code s ((pc + 1 + 1) % 65536) = hi) :
    step code s = some { s with l := lo, h := hi, pc := (pc + 1 + 2) % 65536 } := by
  unfold step; simp [hh, hpc, hop, hlo, hhi]

private theorem step_ld_b_d8 (code : List UInt8) (s : CpuState) (pc : Nat) (d : UInt8)
    (hh : s.halted = false) (hpc : s.pc = pc) (hop : fetchByte code s pc = 0x06)
    (hd : fetchByte code s ((pc + 1) % 65536) = d) :
    step code s = some { s with b := d, pc := ((pc + 1) % 65536 + 1) % 65536 } := by
  unfold step; simp [hh, hpc, hop, hd]

private theorem step_ld_c_d8 (code : List UInt8) (s : CpuState) (pc : Nat) (d : UInt8)
    (hh : s.halted = false) (hpc : s.pc = pc) (hop : fetchByte code s pc = 0x0E)
    (hd : fetchByte code s ((pc + 1) % 65536) = d) :
    step code s = some { s with c := d, pc := ((pc + 1) % 65536 + 1) % 65536 } := by
  unfold step; simp [hh, hpc, hop, hd]

private theorem step_ld_hli_a (code : List UInt8) (s : CpuState) (pc : Nat)
    (hh : s.halted = false) (hpc : s.pc = pc) (hop : fetchByte code s pc = 0x22) :
    step code s = some { (s.setHL (s.hl + 1)) with mem := fun addr => if addr == s.hl then s.a else s.mem addr, pc := (pc + 1) % 65536 } := by
  unfold step; simp [hh, hpc, hop]

private theorem step_dec_c (code : List UInt8) (s : CpuState) (pc : Nat)
    (hh : s.halted = false) (hpc : s.pc = pc) (hop : fetchByte code s pc = 0x0D) :
    let res := s.c - 1
    step code s = some { s with c := res, flagZ := res == 0, flagN := true, flagH := (s.c &&& 0x0F) == 0, pc := (pc + 1) % 65536 } := by
  unfold step; simp [hh, hpc, hop]

private theorem step_dec_b (code : List UInt8) (s : CpuState) (pc : Nat)
    (hh : s.halted = false) (hpc : s.pc = pc) (hop : fetchByte code s pc = 0x05) :
    let res := s.b - 1
    step code s = some { s with b := res, flagZ := res == 0, flagN := true, flagH := (s.b &&& 0x0F) == 0, pc := (pc + 1) % 65536 } := by
  unfold step; simp [hh, hpc, hop]

private theorem step_dec_d (code : List UInt8) (s : CpuState) (pc : Nat)
    (hh : s.halted = false) (hpc : s.pc = pc) (hop : fetchByte code s pc = 0x15) :
    let res := s.d - 1
    step code s = some { s with d := res, flagZ := res == 0, flagN := true, flagH := (s.d &&& 0x0F) == 0, pc := (pc + 1) % 65536 } := by
  unfold step; simp [hh, hpc, hop]

private theorem step_jr_nz (code : List UInt8) (s : CpuState) (pc : Nat) (rel : UInt8)
    (hh : s.halted = false) (hpc : s.pc = pc)
    (hop : fetchByte code s pc = 0x20)
    (hr : fetchByte code s ((pc + 1) % 65536) = rel) :
    step code s = some { s with pc := if !s.flagZ then applyRel (((pc + 1) % 65536 + 1) % 65536) rel else ((pc + 1) % 65536 + 1) % 65536 } := by
  unfold step; simp [hh, hpc, hop, hr]

private theorem step_xor_a (code : List UInt8) (s : CpuState) (pc : Nat)
    (hh : s.halted = false) (hpc : s.pc = pc) (hop : fetchByte code s pc = 0xAF) :
    step code s = some { s with a := 0, flagZ := true, flagN := false, flagH := false, flagC := false, pc := (pc + 1) % 65536 } := by
  unfold step; simp [hh, hpc, hop]

private theorem step_ld_a16_a (code : List UInt8) (s : CpuState) (pc : Nat) (lo hi : UInt8) (addr : Nat)
    (hh : s.halted = false) (hpc : s.pc = pc)
    (hop : fetchByte code s pc = 0xEA)
    (hlo : fetchByte code s ((pc + 1) % 65536) = lo)
    (hhi : fetchByte code s ((pc + 1 + 1) % 65536) = hi)
    (haddr : lo.toNat + hi.toNat * 256 = addr) :
    step code s = some { s with mem := fun x => if x == addr then s.a else s.mem x, pc := (pc + 1 + 2) % 65536 } := by
  unfold step; simp [hh, hpc, hop, hlo, hhi, haddr]

private theorem step_ret (code : List UInt8) (s : CpuState) (pc : Nat)
    (hh : s.halted = false) (hpc : s.pc = pc) (hop : fetchByte code s pc = 0xC9) :
    step code s = none := by
  unfold step; simp [hh, hpc, hop]

/-! ## Noise fill loop (7-byte body at `0x1B` / `0x2A`) -/

set_option maxRecDepth 4096 in
private theorem noise_iter27 (s : CpuState) (a0 c : UInt8)
    (hh : s.halted = false) (hpc : s.pc = 27) (hA : s.a = a0) (hC : s.c = c)
    (hHL : s.hl + 1 < 65536) :
    let out := runFuel emitScrubSigningRam 5 s
    out.pc = (if (c - 1 == 0) then 34 else 27) ∧
    out.a = byteStep a0 ∧ out.c = c - 1 ∧ out.b = s.b ∧ out.d = s.d ∧ out.hl = s.hl + 1 ∧
    out.halted = false ∧
    out.mem = (fun x => if x == s.hl then byteStep a0 else s.mem x) := by
  dsimp only
  rw [runFuel_step_some emitScrubSigningRam 4 s _ (step_rrca emitScrubSigningRam s 27 hh hpc (by scf 27))]
  rw [runFuel_step_some emitScrubSigningRam 3 _ _ (step_add_d8 emitScrubSigningRam _ 28 0x1D (by simp [CpuState.setHL, hh]) rfl (by scf 28) (by scf 29))]
  rw [runFuel_step_some emitScrubSigningRam 2 _ _ (step_ld_hli_a emitScrubSigningRam _ 30 (by simp [CpuState.setHL, hh]) rfl (by scf 30))]
  rw [runFuel_step_some emitScrubSigningRam 1 _ _ (step_dec_c emitScrubSigningRam _ 31 (by simp [CpuState.setHL, hh]) rfl (by scf 31))]
  rw [runFuel_step_some emitScrubSigningRam 0 _ _ (step_jr_nz emitScrubSigningRam _ 32 0xF9 (by simp [CpuState.setHL, hh]) rfl (by scf 32) (by scf 33))]
  have hpc34 : ((32 + 1) % 65536 + 1) % 65536 = 34 := by decide
  have hback : applyRel (((32 + 1) % 65536 + 1) % 65536) 0xF9 = 27 := by decide
  rw [hback, hpc34]
  have hhl : (s.h.toNat * 256 + s.l.toNat + 1) % 65536 / 256 % 256 * 256 +
      (s.h.toNat * 256 + s.l.toNat + 1) % 256 = s.h.toNat * 256 + s.l.toNat + 1 :=
    hl_add_one_eq s.h s.l (by simpa [CpuState.hl] using hHL)
  by_cases hcz : (c - 1 == 0) = true
  · simp [runFuel, CpuState.setHL, CpuState.hl, hA, hC, byteStep, hhl, hcz, hh]
  · have hczf : (c - 1 == 0) = false := by
      cases h : (c - 1 == 0) <;> simp_all
    simp [runFuel, CpuState.setHL, CpuState.hl, hA, hC, byteStep, hhl, hczf, hh]


set_option maxRecDepth 4096 in
private theorem noise_iter42 (s : CpuState) (a0 c : UInt8)
    (hh : s.halted = false) (hpc : s.pc = 42) (hA : s.a = a0) (hC : s.c = c)
    (hHL : s.hl + 1 < 65536) :
    let out := runFuel emitScrubSigningRam 5 s
    out.pc = (if (c - 1 == 0) then 49 else 42) ∧
    out.a = byteStep a0 ∧ out.c = c - 1 ∧ out.b = s.b ∧ out.d = s.d ∧ out.hl = s.hl + 1 ∧
    out.halted = false ∧
    out.mem = (fun x => if x == s.hl then byteStep a0 else s.mem x) := by
  dsimp only
  rw [runFuel_step_some emitScrubSigningRam 4 s _ (step_rrca emitScrubSigningRam s 42 hh hpc (by scf 42))]
  rw [runFuel_step_some emitScrubSigningRam 3 _ _ (step_add_d8 emitScrubSigningRam _ 43 0x1D (by simp [CpuState.setHL, hh]) rfl (by scf 43) (by scf 44))]
  rw [runFuel_step_some emitScrubSigningRam 2 _ _ (step_ld_hli_a emitScrubSigningRam _ 45 (by simp [CpuState.setHL, hh]) rfl (by scf 45))]
  rw [runFuel_step_some emitScrubSigningRam 1 _ _ (step_dec_c emitScrubSigningRam _ 46 (by simp [CpuState.setHL, hh]) rfl (by scf 46))]
  rw [runFuel_step_some emitScrubSigningRam 0 _ _ (step_jr_nz emitScrubSigningRam _ 47 0xF9 (by simp [CpuState.setHL, hh]) rfl (by scf 47) (by scf 48))]
  have hpc34 : ((47 + 1) % 65536 + 1) % 65536 = 49 := by decide
  have hback : applyRel (((47 + 1) % 65536 + 1) % 65536) 0xF9 = 42 := by decide
  rw [hback, hpc34]
  have hhl : (s.h.toNat * 256 + s.l.toNat + 1) % 65536 / 256 % 256 * 256 +
      (s.h.toNat * 256 + s.l.toNat + 1) % 256 = s.h.toNat * 256 + s.l.toNat + 1 :=
    hl_add_one_eq s.h s.l (by simpa [CpuState.hl] using hHL)
  by_cases hcz : (c - 1 == 0) = true
  · simp [runFuel, CpuState.setHL, CpuState.hl, hA, hC, byteStep, hhl, hcz, hh]
  · have hczf : (c - 1 == 0) = false := by
      cases h : (c - 1 == 0) <;> simp_all
    simp [runFuel, CpuState.setHL, CpuState.hl, hA, hC, byteStep, hhl, hczf, hh]


set_option maxRecDepth 4096 in
private theorem zero_iter60 (s : CpuState) (a c : UInt8)
    (hh : s.halted = false) (hpc : s.pc = 60) (hA : s.a = a) (hC : s.c = c)
    (hHL : s.hl + 1 < 65536) :
    let out := runFuel emitScrubSigningRam 3 s
    out.pc = (if (c - 1 == 0) then 64 else 60) ∧
    out.a = a ∧ out.c = c - 1 ∧ out.b = s.b ∧ out.hl = s.hl + 1 ∧
    out.halted = false ∧
    out.mem = (fun x => if x == s.hl then a else s.mem x) := by
  dsimp only
  rw [runFuel_step_some emitScrubSigningRam 2 s _ (step_ld_hli_a emitScrubSigningRam s 60 hh hpc (by scf 60))]
  rw [runFuel_step_some emitScrubSigningRam 1 _ _ (step_dec_c emitScrubSigningRam _ 61 (by simp [CpuState.setHL, hh]) rfl (by scf 61))]
  rw [runFuel_step_some emitScrubSigningRam 0 _ _ (step_jr_nz emitScrubSigningRam _ 62 0xFC (by simp [CpuState.setHL, hh]) rfl (by scf 62) (by scf 63))]
  have hpc64 : ((62 + 1) % 65536 + 1) % 65536 = 64 := by decide
  have hback : applyRel (((62 + 1) % 65536 + 1) % 65536) 0xFC = 60 := by decide
  rw [hback, hpc64]
  have hhl : (s.h.toNat * 256 + s.l.toNat + 1) % 65536 / 256 % 256 * 256 +
      (s.h.toNat * 256 + s.l.toNat + 1) % 256 = s.h.toNat * 256 + s.l.toNat + 1 :=
    hl_add_one_eq s.h s.l (by simpa [CpuState.hl] using hHL)
  by_cases hcz : (c - 1 == 0) = true
  · simp [runFuel, CpuState.setHL, CpuState.hl, hA, hC, hhl, hcz, hh]
  · have hczf : (c - 1 == 0) = false := by
      cases h : (c - 1 == 0) <;> simp_all
    simp [runFuel, CpuState.setHL, CpuState.hl, hA, hC, hhl, hczf, hh]

set_option maxRecDepth 4096 in
private theorem zero_iter72 (s : CpuState) (a c : UInt8)
    (hh : s.halted = false) (hpc : s.pc = 72) (hA : s.a = a) (hC : s.c = c)
    (hHL : s.hl + 1 < 65536) :
    let out := runFuel emitScrubSigningRam 3 s
    out.pc = (if (c - 1 == 0) then 76 else 72) ∧
    out.a = a ∧ out.c = c - 1 ∧ out.b = s.b ∧ out.hl = s.hl + 1 ∧
    out.halted = false ∧
    out.mem = (fun x => if x == s.hl then a else s.mem x) := by
  dsimp only
  rw [runFuel_step_some emitScrubSigningRam 2 s _ (step_ld_hli_a emitScrubSigningRam s 72 hh hpc (by scf 72))]
  rw [runFuel_step_some emitScrubSigningRam 1 _ _ (step_dec_c emitScrubSigningRam _ 73 (by simp [CpuState.setHL, hh]) rfl (by scf 73))]
  rw [runFuel_step_some emitScrubSigningRam 0 _ _ (step_jr_nz emitScrubSigningRam _ 74 0xFC (by simp [CpuState.setHL, hh]) rfl (by scf 74) (by scf 75))]
  have hpc64 : ((74 + 1) % 65536 + 1) % 65536 = 76 := by decide
  have hback : applyRel (((74 + 1) % 65536 + 1) % 65536) 0xFC = 72 := by decide
  rw [hback, hpc64]
  have hhl : (s.h.toNat * 256 + s.l.toNat + 1) % 65536 / 256 % 256 * 256 +
      (s.h.toNat * 256 + s.l.toNat + 1) % 256 = s.h.toNat * 256 + s.l.toNat + 1 :=
    hl_add_one_eq s.h s.l (by simpa [CpuState.hl] using hHL)
  by_cases hcz : (c - 1 == 0) = true
  · simp [runFuel, CpuState.setHL, CpuState.hl, hA, hC, hhl, hcz, hh]
  · have hczf : (c - 1 == 0) = false := by
      cases h : (c - 1 == 0) <;> simp_all
    simp [runFuel, CpuState.setHL, CpuState.hl, hA, hC, hhl, hczf, hh]

private def noiseMem (base : Nat) (a0 : UInt8) (len : Nat) (old : Nat → UInt8) : Nat → UInt8 :=
  fun x => if base ≤ x ∧ x < base + len then iterU8 byteStep a0 (x - base + 1) else old x

private theorem noiseMem_one (base : Nat) (a0 : UInt8) (old : Nat → UInt8) :
    noiseMem base a0 1 old = (fun x => if x == base then byteStep a0 else old x) := by
  funext x
  unfold noiseMem
  by_cases hx : x = base
  · subst hx
    simp [iterU8]
  · have hiff : ¬(base ≤ x ∧ x < base + 1) := by omega
    have hne : (x == base) = false := by rw [beq_eq_false_iff_ne]; exact hx
    simp [hiff, hne]

private theorem noiseMem_step (base : Nat) (a0 : UInt8) (r : Nat) (old : Nat → UInt8) :
    noiseMem (base + 1) (byteStep a0) r (fun x => if x == base then byteStep a0 else old x)
      = noiseMem base a0 (r + 1) old := by
  funext x
  unfold noiseMem
  by_cases hx0 : x = base
  · subst x
    have h1 : ¬(base + 1 ≤ base ∧ base < base + 1 + r) := by omega
    have h2 : base ≤ base ∧ base < base + (r + 1) := by omega
    simp [h1, h2, iterU8]
  · by_cases hx : base + 1 ≤ x ∧ x < base + 1 + r
    · have hx' : base ≤ x ∧ x < base + (r + 1) := by omega
      have hne : (x == base) = false := by rw [beq_eq_false_iff_ne]; exact hx0
      simp only [hx, hx', ite_true, hne, ite_false]
      have hidx : x - base + 1 = (x - (base + 1) + 1) + 1 := by omega
      rw [hidx]
      exact iterU8_shift byteStep a0 (x - (base + 1) + 1)
    · have hx' : ¬(base ≤ x ∧ x < base + (r + 1)) := by omega
      have hne : (x == base) = false := by rw [beq_eq_false_iff_ne]; exact hx0
      simp only [hx, hx', ite_false, hne, ite_true]
      rfl

set_option maxRecDepth 4096 in
private theorem noise_loop27 (s : CpuState) (r : Nat) (hr1 : 1 ≤ r) (hr256 : r ≤ 256)
    (a0 : UInt8) (hh : s.halted = false) (hpc : s.pc = 27)
    (hA : s.a = a0) (hC : s.c = UInt8.ofNat (r % 256))
    (hHL : s.hl + r < 65536) :
    let out := runFuel emitScrubSigningRam (5 * r) s
    out.pc = 34 ∧ out.a = iterU8 byteStep a0 r ∧ out.c = 0 ∧ out.b = s.b ∧
    out.d = s.d ∧ out.hl = s.hl + r ∧ out.halted = false ∧
    out.mem = noiseMem s.hl a0 r s.mem := by
  obtain ⟨k, rfl⟩ : ∃ k, r = k + 1 := ⟨r - 1, by omega⟩
  induction k generalizing s a0 with
  | zero =>
    dsimp only
    have hout := noise_iter27 s a0 1 hh hpc hA (by rw [hC]; decide) (by omega)
    dsimp only at hout
    obtain ⟨hpc', ha', hc', hb', hd', hhl', hhal', hmem'⟩ := hout
    simp only [UInt8.sub_self, beq_self_eq_true, if_true] at hpc'
    rw [show 5 * (0 + 1) = 5 from rfl]
    simp only [Nat.zero_add, iterU8, noiseMem_one]
    exact ⟨hpc', ha', by simpa using hc', hb', hd', hhl', hhal', hmem'⟩
  | succ k ih =>
    dsimp only
    have hout := noise_iter27 s a0 (UInt8.ofNat ((k + 2) % 256)) hh hpc hA hC (by omega)
    dsimp only at hout
    obtain ⟨hpc', ha', hc', hb', hd', hhl', hhal', hmem'⟩ := hout
    have hc1 : UInt8.ofNat ((k + 2) % 256) - 1 = UInt8.ofNat ((k + 1) % 256) := by
      simpa using u8_sub_one_ofNat (k + 2) (by omega) (by omega)
    have hne0 : (UInt8.ofNat ((k + 1) % 256) == 0) = false := by
      cases h : (UInt8.ofNat ((k + 1) % 256) == 0) with
      | false => rfl
      | true =>
        have hz := (u8_ofNat_eq_zero_iff ((k + 1) % 256)).mp h
        omega
    have hcond : (UInt8.ofNat ((k + 2) % 256) - 1 == 0) = false := by
      rw [hc1]; exact hne0
    simp only [hcond, Bool.false_eq_true, ite_false] at hpc'
    have hfuel : 5 * (k + 1 + 1) = 5 + 5 * (k + 1) := by omega
    rw [hfuel, runFuel_add emitScrubSigningRam 5 (5 * (k + 1)) s]
    let s' := runFuel emitScrubSigningRam 5 s
    have hpcS : s'.pc = 27 := hpc'
    have haS : s'.a = byteStep a0 := ha'
    have hcS : s'.c = UInt8.ofNat ((k + 1) % 256) := by
      show s'.c = _
      rw [show s'.c = UInt8.ofNat ((k + 2) % 256) - 1 from hc', hc1]
    have hbS : s'.b = s.b := hb'
    have hdS : s'.d = s.d := hd'
    have hhlS : s'.hl = s.hl + 1 := hhl'
    have hhalS : s'.halted = false := hhal'
    have hmemS : s'.mem = (fun x => if x == s.hl then byteStep a0 else s.mem x) := hmem'
    have hHL' : s'.hl + (k + 1) < 65536 := by omega
    obtain ⟨hpc2, ha2, hc2, hb2, hd2, hhl2, hhal2, hmem2⟩ :=
      ih s' (byteStep a0) hhalS hpcS haS (by omega) (by omega) hcS hHL'
    dsimp only [s'] at *
    refine ⟨hpc2, ?_, hc2, ?_, ?_, ?_, hhal2, ?_⟩
    · rw [ha2]; exact iterU8_shift byteStep a0 (k + 1)
    · rw [hb2, hbS]
    · rw [hd2, hdS]
    · rw [hhl2, hhlS]; omega
    · rw [hmem2, hhlS, hmemS]; exact noiseMem_step s.hl a0 (k + 1) s.mem

set_option maxRecDepth 4096 in
private theorem noise_loop42 (s : CpuState) (r : Nat) (hr1 : 1 ≤ r) (hr256 : r ≤ 256)
    (a0 : UInt8) (hh : s.halted = false) (hpc : s.pc = 42)
    (hA : s.a = a0) (hC : s.c = UInt8.ofNat (r % 256))
    (hHL : s.hl + r < 65536) :
    let out := runFuel emitScrubSigningRam (5 * r) s
    out.pc = 49 ∧ out.a = iterU8 byteStep a0 r ∧ out.c = 0 ∧ out.b = s.b ∧
    out.d = s.d ∧ out.hl = s.hl + r ∧ out.halted = false ∧
    out.mem = noiseMem s.hl a0 r s.mem := by
  obtain ⟨k, rfl⟩ : ∃ k, r = k + 1 := ⟨r - 1, by omega⟩
  induction k generalizing s a0 with
  | zero =>
    dsimp only
    have hout := noise_iter42 s a0 1 hh hpc hA (by rw [hC]; decide) (by omega)
    dsimp only at hout
    obtain ⟨hpc', ha', hc', hb', hd', hhl', hhal', hmem'⟩ := hout
    simp only [UInt8.sub_self, beq_self_eq_true, if_true] at hpc'
    rw [show 5 * (0 + 1) = 5 from rfl]
    simp only [Nat.zero_add, iterU8, noiseMem_one]
    exact ⟨hpc', ha', by simpa using hc', hb', hd', hhl', hhal', hmem'⟩
  | succ k ih =>
    dsimp only
    have hout := noise_iter42 s a0 (UInt8.ofNat ((k + 2) % 256)) hh hpc hA hC (by omega)
    dsimp only at hout
    obtain ⟨hpc', ha', hc', hb', hd', hhl', hhal', hmem'⟩ := hout
    have hc1 : UInt8.ofNat ((k + 2) % 256) - 1 = UInt8.ofNat ((k + 1) % 256) := by
      simpa using u8_sub_one_ofNat (k + 2) (by omega) (by omega)
    have hne0 : (UInt8.ofNat ((k + 1) % 256) == 0) = false := by
      cases h : (UInt8.ofNat ((k + 1) % 256) == 0) with
      | false => rfl
      | true =>
        have hz := (u8_ofNat_eq_zero_iff ((k + 1) % 256)).mp h
        omega
    have hcond : (UInt8.ofNat ((k + 2) % 256) - 1 == 0) = false := by
      rw [hc1]; exact hne0
    simp only [hcond, Bool.false_eq_true, ite_false] at hpc'
    have hfuel : 5 * (k + 1 + 1) = 5 + 5 * (k + 1) := by omega
    rw [hfuel, runFuel_add emitScrubSigningRam 5 (5 * (k + 1)) s]
    let s' := runFuel emitScrubSigningRam 5 s
    have hpcS : s'.pc = 42 := hpc'
    have haS : s'.a = byteStep a0 := ha'
    have hcS : s'.c = UInt8.ofNat ((k + 1) % 256) := by
      show s'.c = _
      rw [show s'.c = UInt8.ofNat ((k + 2) % 256) - 1 from hc', hc1]
    have hbS : s'.b = s.b := hb'
    have hdS : s'.d = s.d := hd'
    have hhlS : s'.hl = s.hl + 1 := hhl'
    have hhalS : s'.halted = false := hhal'
    have hmemS : s'.mem = (fun x => if x == s.hl then byteStep a0 else s.mem x) := hmem'
    have hHL' : s'.hl + (k + 1) < 65536 := by omega
    obtain ⟨hpc2, ha2, hc2, hb2, hd2, hhl2, hhal2, hmem2⟩ :=
      ih s' (byteStep a0) hhalS hpcS haS (by omega) (by omega) hcS hHL'
    dsimp only [s'] at *
    refine ⟨hpc2, ?_, hc2, ?_, ?_, ?_, hhal2, ?_⟩
    · rw [ha2]; exact iterU8_shift byteStep a0 (k + 1)
    · rw [hb2, hbS]
    · rw [hd2, hdS]
    · rw [hhl2, hhlS]; omega
    · rw [hmem2, hhlS, hmemS]; exact noiseMem_step s.hl a0 (k + 1) s.mem

private def zeroMem (base : Nat) (len : Nat) (old : Nat → UInt8) : Nat → UInt8 :=
  fun x => if base ≤ x ∧ x < base + len then 0 else old x

private theorem zeroMem_one (base : Nat) (old : Nat → UInt8) :
    zeroMem base 1 old = (fun x => if x == base then 0 else old x) := by
  funext x
  unfold zeroMem
  by_cases hx : x = base
  · subst x
    simp
  · have hiff : ¬(base ≤ x ∧ x < base + 1) := by omega
    have hne : (x == base) = false := by rw [beq_eq_false_iff_ne]; exact hx
    simp [hiff, hne]

private theorem zeroMem_step (base : Nat) (r : Nat) (old : Nat → UInt8) :
    zeroMem (base + 1) r (fun x => if x == base then 0 else old x)
      = zeroMem base (r + 1) old := by
  funext x
  unfold zeroMem
  by_cases hx0 : x = base
  · subst x
    have h1 : ¬(base + 1 ≤ base ∧ base < base + 1 + r) := by omega
    have h2 : base ≤ base ∧ base < base + (r + 1) := by omega
    simp [h1, h2]
  · by_cases hx : base + 1 ≤ x ∧ x < base + 1 + r
    · have hx' : base ≤ x ∧ x < base + (r + 1) := by omega
      have hne : (x == base) = false := by rw [beq_eq_false_iff_ne]; exact hx0
      simp only [hx, hx', ite_true, hne, ite_false, and_self]
    · have hx' : ¬(base ≤ x ∧ x < base + (r + 1)) := by omega
      have hne : (x == base) = false := by rw [beq_eq_false_iff_ne]; exact hx0
      simp only [hx, hx', ite_false, hne, ite_true]
      rfl

set_option maxRecDepth 4096 in

set_option maxRecDepth 4096 in
private theorem zero_loop60 (s : CpuState) (r : Nat) (hr1 : 1 ≤ r) (hr256 : r ≤ 256)
    (hh : s.halted = false) (hpc : s.pc = 60)
    (hA : s.a = 0) (hC : s.c = UInt8.ofNat (r % 256))
    (hHL : s.hl + r < 65536) :
    let out := runFuel emitScrubSigningRam (3 * r) s
    out.pc = 64 ∧ out.a = 0 ∧ out.c = 0 ∧ out.b = s.b ∧
    out.hl = s.hl + r ∧ out.halted = false ∧
    out.mem = zeroMem s.hl r s.mem := by
  obtain ⟨k, rfl⟩ : ∃ k, r = k + 1 := ⟨r - 1, by omega⟩
  induction k generalizing s with
  | zero =>
    dsimp only
    have hout := zero_iter60 s 0 1 hh hpc hA (by rw [hC]; decide) (by omega)
    dsimp only at hout
    obtain ⟨hpc', ha', hc', hb', hhl', hhal', hmem'⟩ := hout
    simp only [UInt8.sub_self, beq_self_eq_true, ite_true] at hpc'
    rw [show 3 * (0 + 1) = 3 from rfl]
    simp only [Nat.zero_add, zeroMem_one]
    exact ⟨hpc', ha', by simpa using hc', hb', hhl', hhal', hmem'⟩
  | succ k ih =>
    dsimp only
    have hout := zero_iter60 s 0 (UInt8.ofNat ((k + 2) % 256)) hh hpc hA hC (by omega)
    dsimp only at hout
    obtain ⟨hpc', ha', hc', hb', hhl', hhal', hmem'⟩ := hout
    have hc1 : UInt8.ofNat ((k + 2) % 256) - 1 = UInt8.ofNat ((k + 1) % 256) := by
      simpa using u8_sub_one_ofNat (k + 2) (by omega) (by omega)
    have hne0 : (UInt8.ofNat ((k + 1) % 256) == 0) = false := by
      cases h : (UInt8.ofNat ((k + 1) % 256) == 0) with
      | false => rfl
      | true =>
        have hz := (u8_ofNat_eq_zero_iff ((k + 1) % 256)).mp h
        omega
    have hcond : (UInt8.ofNat ((k + 2) % 256) - 1 == 0) = false := by
      rw [hc1]; exact hne0
    simp only [hcond, Bool.false_eq_true, ite_false] at hpc'
    have hfuel : 3 * (k + 1 + 1) = 3 + 3 * (k + 1) := by omega
    rw [hfuel, runFuel_add emitScrubSigningRam 3 (3 * (k + 1)) s]
    let s' := runFuel emitScrubSigningRam 3 s
    have hpcS : s'.pc = 60 := hpc'
    have haS : s'.a = 0 := ha'
    have hcS : s'.c = UInt8.ofNat ((k + 1) % 256) := by
      show s'.c = _
      rw [show s'.c = UInt8.ofNat ((k + 2) % 256) - 1 from hc', hc1]
    have hbS : s'.b = s.b := hb'
    have hhlS : s'.hl = s.hl + 1 := hhl'
    have hhalS : s'.halted = false := hhal'
    have hmemS : s'.mem = (fun x => if x == s.hl then 0 else s.mem x) := hmem'
    have hHL' : s'.hl + (k + 1) < 65536 := by omega
    obtain ⟨hpc2, ha2, hc2, hb2, hhl2, hhal2, hmem2⟩ :=
      ih s' hhalS hpcS haS (by omega) (by omega) hcS hHL'
    dsimp only [s'] at *
    refine ⟨hpc2, ha2, hc2, ?_, ?_, hhal2, ?_⟩
    · rw [hb2, hbS]
    · rw [hhl2, hhlS]; omega
    · rw [hmem2, hhlS, hmemS]; exact zeroMem_step s.hl (k + 1) s.mem
private theorem zero_loop72 (s : CpuState) (r : Nat) (hr1 : 1 ≤ r) (hr256 : r ≤ 256)
    (hh : s.halted = false) (hpc : s.pc = 72)
    (hA : s.a = 0) (hC : s.c = UInt8.ofNat (r % 256))
    (hHL : s.hl + r < 65536) :
    let out := runFuel emitScrubSigningRam (3 * r) s
    out.pc = 76 ∧ out.a = 0 ∧ out.c = 0 ∧ out.b = s.b ∧
    out.hl = s.hl + r ∧ out.halted = false ∧
    out.mem = zeroMem s.hl r s.mem := by
  obtain ⟨k, rfl⟩ : ∃ k, r = k + 1 := ⟨r - 1, by omega⟩
  induction k generalizing s with
  | zero =>
    dsimp only
    have hout := zero_iter72 s 0 1 hh hpc hA (by rw [hC]; decide) (by omega)
    dsimp only at hout
    obtain ⟨hpc', ha', hc', hb', hhl', hhal', hmem'⟩ := hout
    simp only [UInt8.sub_self, beq_self_eq_true, ite_true] at hpc'
    rw [show 3 * (0 + 1) = 3 from rfl]
    simp only [Nat.zero_add, zeroMem_one]
    exact ⟨hpc', ha', by simpa using hc', hb', hhl', hhal', hmem'⟩
  | succ k ih =>
    dsimp only
    have hout := zero_iter72 s 0 (UInt8.ofNat ((k + 2) % 256)) hh hpc hA hC (by omega)
    dsimp only at hout
    obtain ⟨hpc', ha', hc', hb', hhl', hhal', hmem'⟩ := hout
    have hc1 : UInt8.ofNat ((k + 2) % 256) - 1 = UInt8.ofNat ((k + 1) % 256) := by
      simpa using u8_sub_one_ofNat (k + 2) (by omega) (by omega)
    have hne0 : (UInt8.ofNat ((k + 1) % 256) == 0) = false := by
      cases h : (UInt8.ofNat ((k + 1) % 256) == 0) with
      | false => rfl
      | true =>
        have hz := (u8_ofNat_eq_zero_iff ((k + 1) % 256)).mp h
        omega
    have hcond : (UInt8.ofNat ((k + 2) % 256) - 1 == 0) = false := by
      rw [hc1]; exact hne0
    simp only [hcond, Bool.false_eq_true, ite_false] at hpc'
    have hfuel : 3 * (k + 1 + 1) = 3 + 3 * (k + 1) := by omega
    rw [hfuel, runFuel_add emitScrubSigningRam 3 (3 * (k + 1)) s]
    let s' := runFuel emitScrubSigningRam 3 s
    have hpcS : s'.pc = 72 := hpc'
    have haS : s'.a = 0 := ha'
    have hcS : s'.c = UInt8.ofNat ((k + 1) % 256) := by
      show s'.c = _
      rw [show s'.c = UInt8.ofNat ((k + 2) % 256) - 1 from hc', hc1]
    have hbS : s'.b = s.b := hb'
    have hhlS : s'.hl = s.hl + 1 := hhl'
    have hhalS : s'.halted = false := hhal'
    have hmemS : s'.mem = (fun x => if x == s.hl then 0 else s.mem x) := hmem'
    have hHL' : s'.hl + (k + 1) < 65536 := by omega
    obtain ⟨hpc2, ha2, hc2, hb2, hhl2, hhal2, hmem2⟩ :=
      ih s' hhalS hpcS haS (by omega) (by omega) hcS hHL'
    dsimp only [s'] at *
    refine ⟨hpc2, ha2, hc2, ?_, ?_, hhal2, ?_⟩
    · rw [hb2, hbS]
    · rw [hhl2, hhlS]; omega
    · rw [hmem2, hhlS, hmemS]; exact zeroMem_step s.hl (k + 1) s.mem


private theorem noiseMem_append (base : Nat) (a : UInt8) (len1 len2 : Nat) (old : Nat → UInt8) :
    noiseMem (base + len1) (iterU8 byteStep a len1) len2 (noiseMem base a len1 old)
      = noiseMem base a (len1 + len2) old := by
  funext x
  unfold noiseMem
  by_cases h1 : base ≤ x ∧ x < base + len1
  · have h2 : ¬(base + len1 ≤ x ∧ x < base + len1 + len2) := by omega
    have h3 : base ≤ x ∧ x < base + (len1 + len2) := by omega
    simp only [h1, h2, h3, ite_true, ite_false, and_self]
  · by_cases h2 : base + len1 ≤ x ∧ x < base + len1 + len2
    · have h3 : base ≤ x ∧ x < base + (len1 + len2) := by omega
      simp only [h1, h2, h3, ite_true, ite_false, and_self]
      have hidx : x - base + 1 = len1 + (x - (base + len1) + 1) := by omega
      rw [hidx]
      exact (iterU8_add byteStep a len1 (x - (base + len1) + 1)).symm
    · have h3 : ¬(base ≤ x ∧ x < base + (len1 + len2)) := by omega
      simp only [h1, h2, h3, ite_false]

private theorem zeroMem_append (base : Nat) (len1 len2 : Nat) (old : Nat → UInt8) :
    zeroMem (base + len1) len2 (zeroMem base len1 old)
      = zeroMem base (len1 + len2) old := by
  funext x
  unfold zeroMem
  by_cases h1 : base ≤ x ∧ x < base + len1
  · have h2 : ¬(base + len1 ≤ x ∧ x < base + len1 + len2) := by omega
    have h3 : base ≤ x ∧ x < base + (len1 + len2) := by omega
    simp only [h1, h2, h3, ite_true, ite_false, and_self]
  · by_cases h2 : base + len1 ≤ x ∧ x < base + len1 + len2
    · have h3 : base ≤ x ∧ x < base + (len1 + len2) := by omega
      simp only [h1, h2, h3, ite_true, ite_false, and_self]
    · have h3 : ¬(base ≤ x ∧ x < base + (len1 + len2)) := by omega
      simp only [h1, h2, h3, ite_false]

set_option maxRecDepth 4096 in
private theorem noise_page_tail (s : CpuState) (p : Nat) (hp1 : 1 ≤ p) (hp9 : p ≤ 9)
    (hh : s.halted = false) (hpc : s.pc = 34) (hB : s.b = UInt8.ofNat p) :
    let out := runFuel emitScrubSigningRam 2 s
    out.pc = (if p = 1 then 37 else 27) ∧ out.b = UInt8.ofNat (p - 1) ∧
    out.a = s.a ∧ out.c = s.c ∧ out.d = s.d ∧ out.hl = s.hl ∧ out.halted = false ∧ out.mem = s.mem := by
  dsimp only
  rw [runFuel_step_some emitScrubSigningRam 1 s _ (step_dec_b emitScrubSigningRam s 34 hh hpc (by scf 34))]
  rw [runFuel_step_some emitScrubSigningRam 0 _ _ (step_jr_nz emitScrubSigningRam _ 35 0xF6 (by simp [CpuState.setHL, hh]) rfl (by scf 35) (by scf 36))]
  have hb1 : UInt8.ofNat p - 1 = UInt8.ofNat (p - 1) := by
    have hp256 : p % 256 = p := Nat.mod_eq_of_lt (by omega)
    have hp256' : (p - 1) % 256 = p - 1 := Nat.mod_eq_of_lt (by omega)
    simpa [hp256, hp256'] using u8_sub_one_ofNat p (by omega) (by omega)
  have hz : (UInt8.ofNat (p - 1) == 0) = (if p = 1 then true else false) := by
    by_cases hp : p = 1
    · subst hp; decide
    · have hf : (UInt8.ofNat (p - 1) == 0) = false := by
        cases h : (UInt8.ofNat (p - 1) == 0) with
        | false => rfl
        | true =>
          have hz' := (u8_ofNat_eq_zero_iff (p - 1)).mp h
          omega
      simp [hp, hf]
  have hback : applyRel (((35 + 1) % 65536 + 1) % 65536) 0xF6 = 27 := by decide
  have hnext : ((35 + 1) % 65536 + 1) % 65536 = 37 := by decide
  rw [hback, hnext]
  by_cases hp : p = 1
  · subst hp
    simp [runFuel, CpuState.setHL, CpuState.hl, hB, hb1, hz, hh]
  · have hpf : (if p = 1 then true else false) = false := by simp [hp]
    simp [runFuel, CpuState.setHL, CpuState.hl, hB, hb1, hz, hp, hpf, hh]

set_option maxRecDepth 4096 in
private theorem zero_page_tail (s : CpuState) (p : Nat) (hp1 : 1 ≤ p) (hp9 : p ≤ 9)
    (hh : s.halted = false) (hpc : s.pc = 64) (hB : s.b = UInt8.ofNat p) :
    let out := runFuel emitScrubSigningRam 2 s
    out.pc = (if p = 1 then 67 else 60) ∧ out.b = UInt8.ofNat (p - 1) ∧
    out.a = s.a ∧ out.c = s.c ∧ out.hl = s.hl ∧ out.halted = false ∧ out.mem = s.mem := by
  dsimp only
  rw [runFuel_step_some emitScrubSigningRam 1 s _ (step_dec_b emitScrubSigningRam s 64 hh hpc (by scf 64))]
  rw [runFuel_step_some emitScrubSigningRam 0 _ _ (step_jr_nz emitScrubSigningRam _ 65 0xF9 (by simp [CpuState.setHL, hh]) rfl (by scf 65) (by scf 66))]
  have hb1 : UInt8.ofNat p - 1 = UInt8.ofNat (p - 1) := by
    have hp256 : p % 256 = p := Nat.mod_eq_of_lt (by omega)
    have hp256' : (p - 1) % 256 = p - 1 := Nat.mod_eq_of_lt (by omega)
    simpa [hp256, hp256'] using u8_sub_one_ofNat p (by omega) (by omega)
  have hz : (UInt8.ofNat (p - 1) == 0) = (if p = 1 then true else false) := by
    by_cases hp : p = 1
    · subst hp; decide
    · have hf : (UInt8.ofNat (p - 1) == 0) = false := by
        cases h : (UInt8.ofNat (p - 1) == 0) with
        | false => rfl
        | true =>
          have hz' := (u8_ofNat_eq_zero_iff (p - 1)).mp h
          omega
      simp [hp, hf]
  have hback : applyRel (((65 + 1) % 65536 + 1) % 65536) 0xF9 = 60 := by decide
  have hnext : ((65 + 1) % 65536 + 1) % 65536 = 67 := by decide
  rw [hback, hnext]
  by_cases hp : p = 1
  · subst hp
    simp [runFuel, CpuState.setHL, CpuState.hl, hB, hb1, hz, hh]
  · have hpf : (if p = 1 then true else false) = false := by simp [hp]
    simp [runFuel, CpuState.setHL, CpuState.hl, hB, hb1, hz, hp, hpf, hh]

/-! ## Multi-page, 8-round Phase 1, Phase 2 zeroization, and final theorems -/

private def noiseRoundSeed (a : UInt8) : UInt8 :=
  iterU8 byteStep (mixVal a) 2336

private def noiseRoundWramSeed (a : UInt8) : UInt8 := mixVal a
private def noiseRoundHramSeed (a : UInt8) : UInt8 := iterU8 byteStep (mixVal a) 2304

private def noiseRoundMem (a : UInt8) (old : Nat → UInt8) : Nat → UInt8 :=
  noiseMem 0xFF80 (noiseRoundHramSeed a) 32 (noiseMem 0xC600 (noiseRoundWramSeed a) 2304 old)

private theorem noiseRoundMem_overwrite (a1 a2 : UInt8) (old : Nat → UInt8) :
    noiseRoundMem a2 (noiseRoundMem a1 old) = noiseRoundMem a2 old := by
  funext x
  unfold noiseRoundMem noiseMem
  by_cases hH : 0xFF80 ≤ x ∧ x < 0xFF80 + 32
  · simp [hH]
  · by_cases hW : 0xC600 ≤ x ∧ x < 0xC600 + 2304
    · simp [hH, hW]
    · simp [hH, hW]

set_option maxRecDepth 4096 in
private theorem noise_pages (s : CpuState) (p : Nat) (hp1 : 1 ≤ p) (hp9 : p ≤ 9)
    (a0 : UInt8) (hh : s.halted = false) (hpc : s.pc = 27)
    (hA : s.a = a0) (hB : s.b = UInt8.ofNat p) (hC : s.c = 0)
    (hHL : s.hl + 256 * p < 65536) :
    let out := runFuel emitScrubSigningRam (1282 * p) s
    out.pc = 37 ∧ out.a = iterU8 byteStep a0 (256 * p) ∧ out.b = 0 ∧ out.c = 0 ∧
    out.d = s.d ∧ out.hl = s.hl + 256 * p ∧ out.halted = false ∧
    out.mem = noiseMem s.hl a0 (256 * p) s.mem := by
  obtain ⟨k, rfl⟩ : ∃ k, p = k + 1 := ⟨p - 1, by omega⟩
  induction k generalizing s a0 with
  | zero =>
    dsimp only
    have hfuel : 1282 * (0 + 1) = 5 * 256 + 2 := by decide
    rw [hfuel, runFuel_add emitScrubSigningRam (5 * 256) 2 s]
    have hl := noise_loop27 s 256 (by decide) (by decide) a0 hh hpc hA (by simpa using hC) (by omega)
    dsimp only at hl
    obtain ⟨hpc1, ha1, hc1, hb1, hd1, hhl1, hhal1, hmem1⟩ := hl
    let s1 := runFuel emitScrubSigningRam (5 * 256) s
    have ht := noise_page_tail s1 1 (by decide) (by decide) hhal1 hpc1 (by rw [hb1, hB])
    dsimp only at ht
    obtain ⟨hpc2, hb2, ha2, hc2, hd2, hhl2, hhal2, hmem2⟩ := ht
    simp only [ite_true] at hpc2
    refine ⟨hpc2, ?_, ?_, ?_, ?_, ?_, hhal2, ?_⟩
    · rw [ha2, ha1]
    · rw [hb2]; rfl
    · rw [hc2, hc1]
    · rw [hd2, hd1]
    · rw [hhl2, hhl1]
    · rw [hmem2, hmem1]
  | succ k ih =>
    dsimp only
    have hfuel : 1282 * (k + 1 + 1) = (5 * 256 + 2) + 1282 * (k + 1) := by omega
    rw [hfuel, runFuel_add emitScrubSigningRam (5 * 256 + 2) (1282 * (k + 1)) s]
    rw [runFuel_add emitScrubSigningRam (5 * 256) 2 s]
    have hl := noise_loop27 s 256 (by decide) (by decide) a0 hh hpc hA (by simpa using hC) (by omega)
    dsimp only at hl
    obtain ⟨hpc1, ha1, hc1, hb1, hd1, hhl1, hhal1, hmem1⟩ := hl
    let s1 := runFuel emitScrubSigningRam (5 * 256) s
    have ht := noise_page_tail s1 (k + 2) (by omega) (by omega) hhal1 hpc1 (by rw [hb1, hB])
    dsimp only at ht
    obtain ⟨hpc2, hb2, ha2, hc2, hd2, hhl2, hhal2, hmem2⟩ := ht
    have hne1 : ¬(k + 2 = 1) := by omega
    simp only [hne1, ite_false] at hpc2
    let s2 := runFuel emitScrubSigningRam 2 s1
    have hA2 : s2.a = iterU8 byteStep a0 256 := by rw [ha2, ha1]
    have hB2 : s2.b = UInt8.ofNat (k + 1) := by simpa using hb2
    have hC2 : s2.c = 0 := by rw [hc2, hc1]
    have hD2 : s2.d = s.d := by rw [hd2, hd1]
    have hHL2 : s2.hl = s.hl + 256 := by rw [hhl2, hhl1]
    have hM2 : s2.mem = noiseMem s.hl a0 256 s.mem := by rw [hmem2, hmem1]
    have hrest := ih s2 (iterU8 byteStep a0 256) hhal2 hpc2 hA2 hC2 (by omega) (by omega) hB2 (by omega)
    dsimp only at hrest
    obtain ⟨hpc3, ha3, hb3, hc3, hd3, hhl3, hhal3, hmem3⟩ := hrest
    refine ⟨hpc3, ?_, hb3, hc3, ?_, ?_, hhal3, ?_⟩
    · rw [ha3, ← iterU8_add byteStep a0 256 (256 * (k + 1))]
      congr 1; omega
    · rw [hd3, hD2]
    · rw [hhl3, hHL2]; omega
    · rw [hmem3, hHL2, hM2, noiseMem_append]
      congr 1; omega

set_option maxRecDepth 4096 in
private theorem noise_one_round (s : CpuState) (d : Nat) (hd1 : 1 ≤ d) (hd8 : d ≤ 8)
    (a0 : UInt8) (hh : s.halted = false) (hpc : s.pc = 15)
    (hA : s.a = a0) (hD : s.d = UInt8.ofNat d) :
    let out := runFuel emitScrubSigningRam 11708 s
    out.pc = (if d = 1 then 52 else 15) ∧
    out.a = noiseRoundSeed a0 ∧ out.d = UInt8.ofNat (d - 1) ∧
    out.halted = false ∧
    out.mem = noiseRoundMem a0 s.mem := by
  dsimp only
  have hsplit : (11708 : Nat) = 6 + (1282 * 9 + (2 + (5 * 32 + 2))) := by decide
  rw [hsplit]
  rw [runFuel_add emitScrubSigningRam 6 _ s]
  have hsetup : runFuel emitScrubSigningRam 6 s =
      { s with a := mixVal a0, flagZ := mixVal a0 == 0, flagN := false, flagH := false, flagC := false,
               l := 0x00, h := 0xC6, b := 0x09, c := 0x00, pc := 27 } := by
    rw [runFuel_step_some emitScrubSigningRam 5 s _ (step_rrca emitScrubSigningRam s 15 hh hpc (by scf 15))]
    rw [runFuel_step_some emitScrubSigningRam 4 _ _ (step_add_d8 emitScrubSigningRam _ 16 0x37 (by simp [hh]) rfl (by scf 16) (by scf 17))]
    rw [runFuel_step_some emitScrubSigningRam 3 _ _ (step_xor_d8 emitScrubSigningRam _ 18 0xA5 (by simp [hh]) rfl (by scf 18) (by scf 19))]
    rw [runFuel_step_some emitScrubSigningRam 2 _ _ (step_ld_hl_d16 emitScrubSigningRam _ 20 0x00 0xC6 (by simp [hh]) rfl (by scf 20) (by scf 21) (by scf 22))]
    rw [runFuel_step_some emitScrubSigningRam 1 _ _ (step_ld_b_d8 emitScrubSigningRam _ 23 0x09 (by simp [hh]) rfl (by scf 23) (by scf 24))]
    rw [runFuel_step_some emitScrubSigningRam 0 _ _ (step_ld_c_d8 emitScrubSigningRam _ 25 0x00 (by simp [hh]) rfl (by scf 25) (by scf 26))]
    rw [runFuel_zero]
    simp [mixVal, hA]
  rw [hsetup]
  let s1 : CpuState := { s with a := mixVal a0, flagZ := mixVal a0 == 0, flagN := false, flagH := false, flagC := false,
                                l := 0x00, h := 0xC6, b := 0x09, c := 0x00, pc := 27 }
  show (runFuel emitScrubSigningRam (1282 * 9 + (2 + (5 * 32 + 2))) s1).pc = _ ∧ _
  rw [runFuel_add emitScrubSigningRam (1282 * 9) _ s1]
  have hp := noise_pages s1 9 (by decide) (by decide) (mixVal a0)
    (by simp [s1, hh]) rfl rfl rfl rfl (by simp [s1, CpuState.hl])
  dsimp only at hp
  obtain ⟨hpc1, ha1, hb1, hc1, hd1', hhl1, hhal1, hmem1⟩ := hp
  let s2 := runFuel emitScrubSigningRam (1282 * 9) s1
  rw [runFuel_add emitScrubSigningRam 2 _ s2]
  have hsetup2 : runFuel emitScrubSigningRam 2 s2 =
      { s2 with l := 0x80, h := 0xFF, c := 0x20, pc := 42 } := by
    rw [runFuel_step_some emitScrubSigningRam 1 s2 _ (step_ld_hl_d16 emitScrubSigningRam s2 37 0x80 0xFF hhal1 hpc1 (by scf 37) (by scf 38) (by scf 39))]
    rw [runFuel_step_some emitScrubSigningRam 0 _ _ (step_ld_c_d8 emitScrubSigningRam _ 40 0x20 (by simpa using hhal1) rfl (by scf 40) (by scf 41))]
    rw [runFuel_zero]
  rw [hsetup2]
  let s3 : CpuState := { s2 with l := 0x80, h := 0xFF, c := 0x20, pc := 42 }
  rw [runFuel_add emitScrubSigningRam (5 * 32) 2 s3]
  have hhr := noise_loop42 s3 32 (by decide) (by decide) (iterU8 byteStep (mixVal a0) 2304)
    hhal1 rfl ha1 rfl (by simp [s3, CpuState.hl])
  dsimp only at hhr
  obtain ⟨hpc2, ha2, hc2, hb2, hd2, hhl2, hhal2, hmem2⟩ := hhr
  let s4 := runFuel emitScrubSigningRam (5 * 32) s3
  rw [runFuel_step_some emitScrubSigningRam 1 s4 _ (step_dec_d emitScrubSigningRam s4 49 hhal2 hpc2 (by scf 49))]
  rw [runFuel_step_some emitScrubSigningRam 0 _ _ (step_jr_nz emitScrubSigningRam _ 50 0xDB (by simpa using hhal2) rfl (by scf 50) (by scf 51))]
  rw [runFuel_zero]
  have hd_eq : s4.d = UInt8.ofNat d := by
    rw [hd2]; simpa [s3, s2, s1, hD] using hd1'
  have hd_sub : UInt8.ofNat d - 1 = UInt8.ofNat (d - 1) := by
    have h1 : d % 256 = d := Nat.mod_eq_of_lt (by omega)
    have h2 : (d - 1) % 256 = d - 1 := Nat.mod_eq_of_lt (by omega)
    simpa [h1, h2] using u8_sub_one_ofNat d (by omega) (by omega)
  have hdz : (UInt8.ofNat (d - 1) == 0) = (if d = 1 then true else false) := by
    by_cases h : d = 1
    · subst h; decide
    · have hf : (UInt8.ofNat (d - 1) == 0) = false := by
        cases hq : (UInt8.ofNat (d - 1) == 0) with
        | false => rfl
        | true => have := (u8_ofNat_eq_zero_iff (d - 1)).mp hq; omega
      simp [h, hf]
  have hback : applyRel (((50 + 1) % 65536 + 1) % 65536) 0xDB = 15 := by decide
  have hnext : ((50 + 1) % 65536 + 1) % 65536 = 52 := by decide
  rw [hback, hnext]
  have ha_fin : iterU8 byteStep (iterU8 byteStep (mixVal a0) 2304) 32 = noiseRoundSeed a0 := by
    rw [← iterU8_add]; rfl
  have hmem_fin : s4.mem = noiseRoundMem a0 s.mem := by
    rw [hmem2]
    have h3hl : s3.hl = 0xFF80 := by simp [s3, CpuState.hl]
    have h3m : s3.mem = noiseMem 0xC600 (mixVal a0) 2304 s.mem := by
      show s2.mem = _
      rw [hmem1]
      have h1hl : s1.hl = 0xC600 := by simp [s1, CpuState.hl]
      rw [h1hl]
    rw [h3hl, h3m]; rfl
  by_cases hd_one : d = 1
  · subst hd_one
    refine ⟨?_, ?_, ?_, hhal2, hmem_fin⟩
    · simp only [hd_eq, hd_sub, hdz, ite_true, Bool.not_true, Bool.false_eq_true, ite_false]
    · rw [ha2, ha_fin]
    · simp only [hd_eq, hd_sub]
  · have hdf : (if d = 1 then true else false) = false := by simp [hd_one]
    refine ⟨?_, ?_, ?_, hhal2, hmem_fin⟩
    · simp only [hd_eq, hd_sub, hdz, hdf, hd_one, ite_false, Bool.not_false, ite_true]
    · rw [ha2, ha_fin]
    · simp only [hd_eq, hd_sub]

set_option maxRecDepth 4096 in
private theorem noise_rounds (s : CpuState) (d : Nat) (hd1 : 1 ≤ d) (hd8 : d ≤ 8)
    (a0 : UInt8) (hh : s.halted = false) (hpc : s.pc = 15)
    (hA : s.a = a0) (hD : s.d = UInt8.ofNat d) :
    let out := runFuel emitScrubSigningRam (11708 * d) s
    out.pc = 52 ∧ out.a = iterU8 noiseRoundSeed a0 d ∧ out.d = 0 ∧
    out.halted = false ∧
    out.mem = noiseRoundMem (iterU8 noiseRoundSeed a0 (d - 1)) s.mem := by
  obtain ⟨k, rfl⟩ : ∃ k, d = k + 1 := ⟨d - 1, by omega⟩
  induction k generalizing s a0 with
  | zero =>
    dsimp only
    rw [show 11708 * (0 + 1) = 11708 from rfl]
    have hr := noise_one_round s 1 (by decide) (by decide) a0 hh hpc hA hD
    dsimp only at hr
    obtain ⟨hpc1, ha1, hd1', hhal1, hmem1⟩ := hr
    simp only [ite_true] at hpc1
    exact ⟨hpc1, ha1, by simpa using hd1', hhal1, by simpa [iterU8] using hmem1⟩
  | succ k ih =>
    dsimp only
    have hfuel : 11708 * (k + 1 + 1) = 11708 + 11708 * (k + 1) := by omega
    rw [hfuel, runFuel_add emitScrubSigningRam 11708 (11708 * (k + 1)) s]
    have hr := noise_one_round s (k + 2) (by omega) (by omega) a0 hh hpc hA hD
    dsimp only at hr
    obtain ⟨hpc1, ha1, hd1', hhal1, hmem1⟩ := hr
    have hne1 : ¬(k + 2 = 1) := by omega
    simp only [hne1, ite_false] at hpc1
    let s1 := runFuel emitScrubSigningRam 11708 s
    have hrest := ih s1 (noiseRoundSeed a0) hhal1 hpc1 ha1 (by omega) (by omega) (by simpa using hd1')
    dsimp only at hrest
    obtain ⟨hpc2, ha2, hd2, hhal2, hmem2⟩ := hrest
    refine ⟨hpc2, ?_, hd2, hhal2, ?_⟩
    · rw [ha2]; exact iterU8_shift noiseRoundSeed a0 (k + 1)
    · rw [hmem2, hmem1, noiseRoundMem_overwrite]
      have hsh : iterU8 noiseRoundSeed (noiseRoundSeed a0) k = iterU8 noiseRoundSeed a0 (k + 1) :=
        iterU8_shift noiseRoundSeed a0 k
      simpa using congrArg (fun x => noiseRoundMem x s.mem) hsh

set_option maxRecDepth 4096 in
private theorem zero_pages (s : CpuState) (p : Nat) (hp1 : 1 ≤ p) (hp9 : p ≤ 9)
    (hh : s.halted = false) (hpc : s.pc = 60)
    (hA : s.a = 0) (hB : s.b = UInt8.ofNat p) (hC : s.c = 0)
    (hHL : s.hl + 256 * p < 65536) :
    let out := runFuel emitScrubSigningRam (770 * p) s
    out.pc = 67 ∧ out.a = 0 ∧ out.b = 0 ∧ out.c = 0 ∧
    out.hl = s.hl + 256 * p ∧ out.halted = false ∧
    out.mem = zeroMem s.hl (256 * p) s.mem := by
  obtain ⟨k, rfl⟩ : ∃ k, p = k + 1 := ⟨p - 1, by omega⟩
  induction k generalizing s with
  | zero =>
    dsimp only
    have hfuel : 770 * (0 + 1) = 3 * 256 + 2 := by decide
    rw [hfuel, runFuel_add emitScrubSigningRam (3 * 256) 2 s]
    have hl := zero_loop60 s 256 (by decide) (by decide) hh hpc hA (by simpa using hC) (by omega)
    dsimp only at hl
    obtain ⟨hpc1, ha1, hc1, hb1, hhl1, hhal1, hmem1⟩ := hl
    let s1 := runFuel emitScrubSigningRam (3 * 256) s
    have ht := zero_page_tail s1 1 (by decide) (by decide) hhal1 hpc1 (by rw [hb1, hB])
    dsimp only at ht
    obtain ⟨hpc2, hb2, ha2, hc2, hhl2, hhal2, hmem2⟩ := ht
    simp only [ite_true] at hpc2
    refine ⟨hpc2, ?_, ?_, ?_, ?_, hhal2, ?_⟩
    · rw [ha2, ha1]
    · rw [hb2]; rfl
    · rw [hc2, hc1]
    · rw [hhl2, hhl1]
    · rw [hmem2, hmem1]
  | succ k ih =>
    dsimp only
    have hfuel : 770 * (k + 1 + 1) = (3 * 256 + 2) + 770 * (k + 1) := by omega
    rw [hfuel, runFuel_add emitScrubSigningRam (3 * 256 + 2) (770 * (k + 1)) s]
    rw [runFuel_add emitScrubSigningRam (3 * 256) 2 s]
    have hl := zero_loop60 s 256 (by decide) (by decide) hh hpc hA (by simpa using hC) (by omega)
    dsimp only at hl
    obtain ⟨hpc1, ha1, hc1, hb1, hhl1, hhal1, hmem1⟩ := hl
    let s1 := runFuel emitScrubSigningRam (3 * 256) s
    have ht := zero_page_tail s1 (k + 2) (by omega) (by omega) hhal1 hpc1 (by rw [hb1, hB])
    dsimp only at ht
    obtain ⟨hpc2, hb2, ha2, hc2, hhl2, hhal2, hmem2⟩ := ht
    have hne1 : ¬(k + 2 = 1) := by omega
    simp only [hne1, ite_false] at hpc2
    let s2 := runFuel emitScrubSigningRam 2 s1
    have hA2 : s2.a = 0 := by rw [ha2, ha1]
    have hB2 : s2.b = UInt8.ofNat (k + 1) := by simpa using hb2
    have hC2 : s2.c = 0 := by rw [hc2, hc1]
    have hHL2 : s2.hl = s.hl + 256 := by rw [hhl2, hhl1]
    have hM2 : s2.mem = zeroMem s.hl 256 s.mem := by rw [hmem2, hmem1]
    have hrest := ih s2 hhal2 hpc2 hA2 hC2 (by omega) (by omega) hB2 (by omega)
    dsimp only at hrest
    obtain ⟨hpc3, ha3, hb3, hc3, hhl3, hhal3, hmem3⟩ := hrest
    refine ⟨hpc3, ha3, hb3, hc3, ?_, hhal3, ?_⟩
    · rw [hhl3, hHL2]; omega
    · rw [hmem3, hHL2, hM2, zeroMem_append]
      congr 1; omega

def scrubPhase1Fuel : Nat := 93673
def scrubFuel : Nat := 100709

set_option maxRecDepth 4096 in
/-- Phase 1 (prelude + 8 entropy-mixed noise rounds): overwrites every byte of
`[0xC600, 0xCF00)` and `[0xFF80, 0xFFA0)` with the `DIV | mem[0xC050]`-seeded
pseudorandom noise stream before Phase 2 zeroization begins. -/
theorem scrub_phase1_noise_writes_all (s0 : CpuState)
    (hh : s0.halted = false) (hpc : s0.pc = 0) :
    let seed0 := mixVal (s0.mem 0xC050 ||| s0.mem 0xFF04)
    let out := runFuel emitScrubSigningRam scrubPhase1Fuel s0
    out.pc = 52 ∧ out.halted = false ∧
    out.mem = noiseRoundMem (iterU8 noiseRoundSeed seed0 7) s0.mem := by
  dsimp only [scrubPhase1Fuel]
  rw [show (93673 : Nat) = 9 + 11708 * 8 from by decide]
  rw [runFuel_add emitScrubSigningRam 9 (11708 * 8) s0]
  have hpre : runFuel emitScrubSigningRam 9 s0 =
      { s0 with d := 0x08, b := s0.mem 0xFF04,
                a := mixVal (s0.mem 0xC050 ||| s0.mem 0xFF04),
                flagZ := mixVal (s0.mem 0xC050 ||| s0.mem 0xFF04) == 0,
                flagN := false, flagH := false, flagC := false, pc := 15 } := by
    rw [runFuel_step_some emitScrubSigningRam 8 s0 _ (step_ld_a_d8 emitScrubSigningRam s0 0 0x08 hh hpc (by scf 0) (by scf 1))]
    rw [runFuel_step_some emitScrubSigningRam 7 _ _ (step_ld_d_a emitScrubSigningRam _ 2 (by simp [hh]) rfl (by scf 2))]
    rw [runFuel_step_some emitScrubSigningRam 6 _ _ (step_ldh_a emitScrubSigningRam _ 3 0x04 (by simp [hh]) rfl (by scf 3) (by scf 4))]
    rw [runFuel_step_some emitScrubSigningRam 5 _ _ (step_ld_b_a emitScrubSigningRam _ 5 (by simp [hh]) rfl (by scf 5))]
    rw [runFuel_step_some emitScrubSigningRam 4 _ _ (step_ld_a_a16 emitScrubSigningRam _ 6 0x50 0xC0 0xC050 (by simp [hh]) rfl (by scf 6) (by scf 7) (by scf 8) (by decide))]
    rw [runFuel_step_some emitScrubSigningRam 3 _ _ (step_or_b emitScrubSigningRam _ 9 (by simp [hh]) rfl (by scf 9))]
    rw [runFuel_step_some emitScrubSigningRam 2 _ _ (step_rrca emitScrubSigningRam _ 10 (by simp [hh]) rfl (by scf 10))]
    rw [runFuel_step_some emitScrubSigningRam 1 _ _ (step_add_d8 emitScrubSigningRam _ 11 0x37 (by simp [hh]) rfl (by scf 11) (by scf 12))]
    rw [runFuel_step_some emitScrubSigningRam 0 _ _ (step_xor_d8 emitScrubSigningRam _ 13 0xA5 (by simp [hh]) rfl (by scf 13) (by scf 14))]
    rw [runFuel_zero]
    simp [mixVal]
  rw [hpre]
  let s1 : CpuState :=
    { s0 with d := 0x08, b := s0.mem 0xFF04,
              a := mixVal (s0.mem 0xC050 ||| s0.mem 0xFF04),
              flagZ := mixVal (s0.mem 0xC050 ||| s0.mem 0xFF04) == 0,
              flagN := false, flagH := false, flagC := false, pc := 15 }
  have hr := noise_rounds s1 8 (by decide) (by decide) (mixVal (s0.mem 0xC050 ||| s0.mem 0xFF04))
    (by simp [s1, hh]) rfl rfl rfl
  dsimp only at hr
  obtain ⟨hpc1, _, _, hhal1, hmem1⟩ := hr
  exact ⟨hpc1, hhal1, hmem1⟩

set_option maxRecDepth 4096 in
private theorem scrub_full_mem (s0 : CpuState)
    (hh : s0.halted = false) (hpc : s0.pc = 0) :
    let out := runFuel emitScrubSigningRam scrubFuel s0
    out.pc = 82 ∧ out.a = 0 ∧ out.halted = false ∧
    out.mem = (fun x =>
      if x == 0xC051 then 8
      else if 0xFF80 ≤ x ∧ x < 0xFFA0 then 0
      else if 0xC600 ≤ x ∧ x < 0xCF00 then 0
      else s0.mem x) := by
  dsimp only [scrubFuel]
  rw [show (100709 : Nat) = scrubPhase1Fuel + (4 + (770 * 9 + (2 + (3 * 32 + (3 + 1))))) from by decide]
  rw [runFuel_add emitScrubSigningRam scrubPhase1Fuel _ s0]
  have hp1 := scrub_phase1_noise_writes_all s0 hh hpc
  dsimp only at hp1
  obtain ⟨hpc1, hhal1, hmem1⟩ := hp1
  let s1 := runFuel emitScrubSigningRam scrubPhase1Fuel s0
  rw [runFuel_add emitScrubSigningRam 4 _ s1]
  have hsetup2 : runFuel emitScrubSigningRam 4 s1 =
      { s1 with a := 0, flagZ := true, flagN := false, flagH := false, flagC := false,
                l := 0x00, h := 0xC6, b := 0x09, c := 0x00, pc := 60 } := by
    rw [runFuel_step_some emitScrubSigningRam 3 s1 _ (step_xor_a emitScrubSigningRam s1 52 hhal1 hpc1 (by scf 52))]
    rw [runFuel_step_some emitScrubSigningRam 2 _ _ (step_ld_hl_d16 emitScrubSigningRam _ 53 0x00 0xC6 (by simpa using hhal1) rfl (by scf 53) (by scf 54) (by scf 55))]
    rw [runFuel_step_some emitScrubSigningRam 1 _ _ (step_ld_b_d8 emitScrubSigningRam _ 56 0x09 (by simpa using hhal1) rfl (by scf 56) (by scf 57))]
    rw [runFuel_step_some emitScrubSigningRam 0 _ _ (step_ld_c_d8 emitScrubSigningRam _ 58 0x00 (by simpa using hhal1) rfl (by scf 58) (by scf 59))]
    rw [runFuel_zero]
  rw [hsetup2]
  let s2 : CpuState := { s1 with a := 0, flagZ := true, flagN := false, flagH := false, flagC := false,
                                 l := 0x00, h := 0xC6, b := 0x09, c := 0x00, pc := 60 }
  rw [runFuel_add emitScrubSigningRam (770 * 9) _ s2]
  have hzp := zero_pages s2 9 (by decide) (by decide) hhal1 rfl rfl rfl rfl (by simp [s2, CpuState.hl])
  dsimp only at hzp
  obtain ⟨hpc2, ha2, _, _, _, hhal2, hmem2⟩ := hzp
  let s3 := runFuel emitScrubSigningRam (770 * 9) s2
  rw [runFuel_add emitScrubSigningRam 2 _ s3]
  have hsetup3 : runFuel emitScrubSigningRam 2 s3 =
      { s3 with l := 0x80, h := 0xFF, c := 0x20, pc := 72 } := by
    rw [runFuel_step_some emitScrubSigningRam 1 s3 _ (step_ld_hl_d16 emitScrubSigningRam s3 67 0x80 0xFF hhal2 hpc2 (by scf 67) (by scf 68) (by scf 69))]
    rw [runFuel_step_some emitScrubSigningRam 0 _ _ (step_ld_c_d8 emitScrubSigningRam _ 70 0x20 (by simpa using hhal2) rfl (by scf 70) (by scf 71))]
    rw [runFuel_zero]
  rw [hsetup3]
  let s4 : CpuState := { s3 with l := 0x80, h := 0xFF, c := 0x20, pc := 72 }
  rw [runFuel_add emitScrubSigningRam (3 * 32) _ s4]
  have hzh := zero_loop72 s4 32 (by decide) (by decide) hhal2 rfl ha2 rfl (by simp [s4, CpuState.hl])
  dsimp only at hzh
  obtain ⟨hpc3, _, _, _, _, hhal3, hmem3⟩ := hzh
  let s5 := runFuel emitScrubSigningRam (3 * 32) s4
  rw [runFuel_add emitScrubSigningRam 3 1 s5]
  have hsetup4 : runFuel emitScrubSigningRam 3 s5 =
      { s5 with a := 0, flagZ := true, flagN := false, flagH := false, flagC := false,
                pc := 82, mem := fun x => if x == 0xC051 then 8 else s5.mem x } := by
    rw [runFuel_step_some emitScrubSigningRam 2 s5 _ (step_ld_a_d8 emitScrubSigningRam s5 76 0x08 hhal3 hpc3 (by scf 76) (by scf 77))]
    rw [runFuel_step_some emitScrubSigningRam 1 _ _ (step_ld_a16_a emitScrubSigningRam _ 78 0x51 0xC0 0xC051 (by simpa using hhal3) rfl (by scf 78) (by scf 79) (by scf 80) (by decide))]
    rw [runFuel_step_some emitScrubSigningRam 0 _ _ (step_xor_a emitScrubSigningRam _ 81 (by simpa using hhal3) rfl (by scf 81))]
    rw [runFuel_zero]
  rw [hsetup4]
  rw [runFuel_step_none emitScrubSigningRam 0 _ (step_ret emitScrubSigningRam _ 82 (by simpa using hhal3) rfl (by scf 82))]
  refine ⟨rfl, rfl, hhal3, ?_⟩
  funext x
  have h4hl : s4.hl = 0xFF80 := by simp [s4, CpuState.hl]
  have h2hl : s2.hl = 0xC600 := by simp [s2, CpuState.hl]
  have h5m : s5.mem = zeroMem 0xFF80 32 (zeroMem 0xC600 2304 s1.mem) := by
    rw [hmem3, h4hl]
    show zeroMem 0xFF80 32 s3.mem = _
    rw [hmem2, h2hl]
  rw [h5m, hmem1]
  unfold zeroMem noiseRoundMem noiseMem
  by_cases hx51 : x = 0xC051
  · subst hx51; simp
  · have hb51 : (x == 0xC051) = false := by rw [beq_eq_false_iff_ne]; exact hx51
    simp only [hb51, Bool.false_eq_true, ite_false]
    by_cases hH : 0xFF80 ≤ x ∧ x < 0xFFA0
    · have hH' : 0xFF80 ≤ x ∧ x < 0xFF80 + 32 := by omega
      simp [hH, hH']
    · have hH' : ¬(0xFF80 ≤ x ∧ x < 0xFF80 + 32) := by omega
      by_cases hW : 0xC600 ≤ x ∧ x < 0xCF00
      · have hW' : 0xC600 ≤ x ∧ x < 0xC600 + 2304 := by omega
        simp [hH, hH', hW, hW']
      · have hW' : ¬(0xC600 ≤ x ∧ x < 0xC600 + 2304) := by omega
        simp [hH, hH', hW, hW']

/-! ## Public Verified Theorems -/

theorem scrub_rom_len_le_96 : emitScrubSigningRam.length ≤ 96 := by decide

theorem scrub_no_static_sram_writes : noStaticSramWrites emitScrubSigningRam = true := by decide

/-- Executing the exact emitted LR35902 scrub routine zeroes all 2,304 bytes of
signing WRAM (`0xC600..0xCEFF`) and all 32 bytes of signing HRAM (`0xFF80..0xFF9F`),
writes `8` to `0xC051`, and leaves every other address (including the 64-byte signature
at `0xC100..0xC13F`) untouched. -/
theorem scrub_rom_bytes_correct (s0 : CpuState)
    (hh : s0.halted = false) (hpc : s0.pc = 0) :
    let final := runFuel emitScrubSigningRam scrubFuel s0
    (∀ a, 0xC600 ≤ a ∧ a < 0xCF00 → final.mem a = 0) ∧
    (∀ a, 0xFF80 ≤ a ∧ a < 0xFFA0 → final.mem a = 0) ∧
    final.mem 0xC051 = 8 ∧
    (∀ a, ¬(0xC600 ≤ a ∧ a < 0xCF00) → ¬(0xFF80 ≤ a ∧ a < 0xFFA0) → a ≠ 0xC051 →
      final.mem a = s0.mem a) := by
  have hfull := scrub_full_mem s0 hh hpc
  dsimp only at hfull
  obtain ⟨_, _, _, hmem⟩ := hfull
  dsimp only
  rw [hmem]
  refine ⟨?_, ?_, by simp, ?_⟩
  · intro a ha
    have h1 : (a == 0xC051) = false := by rw [beq_eq_false_iff_ne]; omega
    have h2 : ¬(0xFF80 ≤ a ∧ a < 0xFFA0) := by omega
    simp [h1, h2, ha]
  · intro a ha
    have h1 : (a == 0xC051) = false := by rw [beq_eq_false_iff_ne]; omega
    simp [h1, ha]
  · intro a hW hH h51
    have h1 : (a == 0xC051) = false := by rw [beq_eq_false_iff_ne]; exact h51
    simp [h1, hH, hW]

/-- Byte-level non-interference: for ANY two initial memories agreeing outside the
signing workspace (`[0xC600, 0xCF00) ∪ [0xFF80, 0xFFA0)`), arbitrary secret keys in
signing RAM produce byte-for-byte identical final memory after running `emitScrubSigningRam`. -/
theorem scrub_rom_bytes_noninterference (s1 s2 : CpuState)
    (hh1 : s1.halted = false) (hpc1 : s1.pc = 0)
    (hh2 : s2.halted = false) (hpc2 : s2.pc = 0)
    (hagree : ∀ a, ¬(0xC600 ≤ a ∧ a < 0xCF00) → ¬(0xFF80 ≤ a ∧ a < 0xFFA0) → s1.mem a = s2.mem a) :
    ∀ a, (runFuel emitScrubSigningRam scrubFuel s1).mem a =
         (runFuel emitScrubSigningRam scrubFuel s2).mem a := by
  have h1 := scrub_full_mem s1 hh1 hpc1
  have h2 := scrub_full_mem s2 hh2 hpc2
  dsimp only at h1 h2
  intro a
  rw [h1.2.2.2, h2.2.2.2]
  by_cases h51 : a = 0xC051
  · subst h51; simp
  · have hb : (a == 0xC051) = false := by rw [beq_eq_false_iff_ne]; exact h51
    simp only [hb, Bool.false_eq_true, ite_false]
    by_cases hH : 0xFF80 ≤ a ∧ a < 0xFFA0
    · simp [hH]
    · by_cases hW : 0xC600 ≤ a ∧ a < 0xCF00
      · simp [hH, hW]
      · simp [hH, hW, hagree a hW hH]

/-! ## Cartridge Header Zero-SRAM & Keyless ROM Proofs -/

private theorem byteArray_get!_set!_ne' (rom : ByteArray) (k i : Nat) (v : UInt8) (hne : k ≠ i) :
    (rom.set! k v).get! i = rom.get! i := by
  simp only [ByteArray.set!, ByteArray.get!, Array.set!, Array.setIfInBounds]
  by_cases hk : k < rom.data.size
  · simp only [dite_eq_left hk, Array.getElem!_eq_getD, Array.getD, Array.size_set]
    by_cases hi : i < rom.data.size
    · simp only [dite_eq_left hi]
      exact Array.getElem_set_ne hk hi hne
    · simp only [dite_eq_right hi]
  · simp only [dite_eq_right hk]

private theorem byteArray_get!_set!_eq' (rom : ByteArray) (k : Nat) (v : UInt8) (hk : k < rom.size) :
    (rom.set! k v).get! k = v := by
  simp only [ByteArray.set!, ByteArray.get!, Array.set!, Array.setIfInBounds]
  have hkd : k < rom.data.size := hk
  simp only [dite_eq_left hkd, Array.getElem!_eq_getD, Array.getD, Array.size_set]
  exact Array.getElem_set_self hkd

private theorem patchBytes_get!_outside (rom : ByteArray) (addr : Nat) (bs : List UInt8)
    (i : Nat) (hout : i < addr ∨ addr + bs.length ≤ i) :
    (patchBytes rom addr bs).get! i = rom.get! i := by
  induction bs generalizing rom addr with
  | nil => rfl
  | cons b bs ih =>
    simp only [patchBytes, List.length_cons] at *
    rw [ih _ (addr + 1) (by omega)]
    split
    · exact byteArray_get!_set!_ne' rom addr i b (by omega)
    · rfl

private theorem patchBytes_replicate_zero (rom : ByteArray) (addr n i : Nat)
    (hi : i < n) (hsz : addr + n ≤ rom.size) :
    (patchBytes rom addr (List.replicate n (0 : UInt8))).get! (addr + i) = 0 := by
  induction n generalizing rom addr i with
  | zero => omega
  | succ n ih =>
    simp only [List.replicate_succ, patchBytes]
    have hlt : addr < rom.size := by omega
    simp only [hlt, ite_true]
    cases i with
    | zero =>
      simp only [Nat.zero_eq, Nat.add_zero]
      rw [patchBytes_get!_outside _ (addr + 1) _ addr (Or.inl (by omega))]
      exact byteArray_get!_set!_eq' rom addr 0 hlt
    | succ i =>
      have heq : addr + (i + 1) = (addr + 1) + i := by omega
      rw [heq]
      exact ih (rom.set! addr 0) (addr + 1) i (by omega) (by rw [ByteArray.size_set!]; omega)

private theorem patchByteArrayAux_size (rom : ByteArray) (addr : Nat) (src : ByteArray) (i rem : Nat) :
    (patchByteArrayAux rom addr src i rem).size = rom.size := by
  induction rem generalizing rom i with
  | zero => rfl
  | succ rem ih =>
    simp only [patchByteArrayAux]
    rw [ih]
    split
    · exact ByteArray.size_set! _ _ _
    · rfl

private theorem patchByteArray_size (rom : ByteArray) (addr : Nat) (src : ByteArray) :
    (patchByteArray rom addr src).size = rom.size :=
  patchByteArrayAux_size rom addr src 0 src.size

private theorem patchByteArrayAux_get!_outside (rom : ByteArray) (addr : Nat) (src : ByteArray)
    (i rem idx : Nat) (hout : idx < addr + i ∨ addr + i + rem ≤ idx) :
    (patchByteArrayAux rom addr src i rem).get! idx = rom.get! idx := by
  induction rem generalizing rom i with
  | zero => rfl
  | succ rem ih =>
    simp only [patchByteArrayAux]
    rw [ih _ (i + 1) (by omega)]
    split
    · exact byteArray_get!_set!_ne' rom (addr + i) idx (src.get! i) (by omega)
    · rfl

private theorem patchByteArray_get!_outside (rom : ByteArray) (addr : Nat) (src : ByteArray)
    (idx : Nat) (hout : idx < addr ∨ addr + src.size ≤ idx) :
    (patchByteArray rom addr src).get! idx = rom.get! idx :=
  patchByteArrayAux_get!_outside rom addr src 0 src.size idx (by omega)

private theorem normalizeRomSize_get! (rom : ByteArray) (i : Nat)
    (hsz : rom.size = romSize) (hi : i < romSize) :
    (normalizeRomSize rom).get! i = rom.get! i := by
  unfold normalizeRomSize
  simp [ByteArray.get!, hsz, hi]

private theorem finalizeHeader_get!_ne (rom : ByteArray) (i : Nat)
    (h1 : i ≠ 0x014D) (h2 : i ≠ 0x014E) (h3 : i ≠ 0x014F) :
    (finalizeHeader rom).get! i = rom.get! i := by
  unfold finalizeHeader
  dsimp only
  have sF : ∀ (r : ByteArray) (v : UInt8), (if 0x014F < r.size then r.set! 0x014F v else r).get! i = r.get! i := by
    intro r v; split
    · exact byteArray_get!_set!_ne' r 0x014F i v (Ne.symm h3)
    · rfl
  have sE : ∀ (r : ByteArray) (v : UInt8), (if 0x014E < r.size then r.set! 0x014E v else r).get! i = r.get! i := by
    intro r v; split
    · exact byteArray_get!_set!_ne' r 0x014E i v (Ne.symm h2)
    · rfl
  have sD : ∀ (r : ByteArray) (v : UInt8), (if 0x014D < r.size then r.set! 0x014D v else r).get! i = r.get! i := by
    intro r v; split
    · exact byteArray_get!_set!_ne' r 0x014D i v (Ne.symm h1)
    · rfl
  rw [sF, sE, sD]

private theorem patchBytes_3_get!_0 (rom : ByteArray) (addr : Nat) (b0 b1 b2 : UInt8)
    (h : addr < rom.size) :
    (patchBytes rom addr [b0, b1, b2]).get! addr = b0 := by
  have h1 : patchBytes rom addr [b0, b1, b2] =
      patchBytes (if addr < rom.size then rom.set! addr b0 else rom) (addr + 1) [b1, b2] := rfl
  rw [h1, patchBytes_get!_outside _ (addr + 1) [b1, b2] addr (Or.inl (by omega))]
  simp only [h, ite_true]
  exact byteArray_get!_set!_eq' rom addr b0 h

private theorem patchBytes_3_get!_2 (rom : ByteArray) (addr : Nat) (b0 b1 b2 : UInt8)
    (h : addr + 2 < rom.size) :
    (patchBytes rom addr [b0, b1, b2]).get! (addr + 2) = b2 := by
  have hstep : patchBytes rom addr [b0, b1, b2] =
      let r1 := if addr < rom.size then rom.set! addr b0 else rom
      let r2 := if addr + 1 < r1.size then r1.set! (addr + 1) b1 else r1
      if addr + 2 < r2.size then r2.set! (addr + 2) b2 else r2 := rfl
  rw [hstep]
  dsimp only
  have h0 : addr < rom.size := by omega
  simp only [h0, ite_true]
  have h1 : addr + 1 < (rom.set! addr b0).size := by rw [ByteArray.size_set!]; omega
  simp only [h1, ite_true]
  have h2 : addr + 2 < ((rom.set! addr b0).set! (addr + 1) b1).size := by
    rw [ByteArray.size_set!, ByteArray.size_set!]; omega
  simp only [h2, ite_true]
  exact byteArray_get!_set!_eq' _ (addr + 2) b2 h2

private theorem base_size_eq :
    (ByteArray.mk (Array.replicate romSize (0 : UInt8))).size = romSize :=
  Array.size_replicate

private theorem buildSignerRomWithSeed_pre_size (txPayload walletPubkey walletSeed : ByteArray) :
    let base := ByteArray.mk (Array.replicate romSize (0 : UInt8))
    let r1 := patchBytes base 0x0040 [0xD9]
    let r2 := patchBytes r1 0x0100 (0x00 :: 0xC3 :: u16le addrMain)
    let r3 := patchBytes r2 0x0104 nintendoLogo
    let titleBytes := "LEAN-GB SIGNER".toList.map (fun c => UInt8.ofNat c.toNat)
    let r4 := patchBytes r3 0x0134 titleBytes
    let r4b := patchBytes r4 0x0143 [0x80]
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
    let r14 := if walletSeed.size == 0 then patchBytes r13 SignerRom.addrWalletSeed (List.replicate 32 0)
               else patchByteArray r13 SignerRom.addrWalletSeed (walletSeed.extract 0 slen)
    let wlen := min walletPubkey.size 32
    let r15 := patchByteArray r14 addrWalletPubkey (walletPubkey.extract 0 wlen)
    let len := min txPayload.size maxTxPayloadLen
    let r16 := patchBytes r15 addrTxLen (u16le len)
    let r17 := patchByteArray r16 addrTxPayload (txPayload.extract 0 len)
    let r18 := patchByteArray r17 Ed25519SignRom.addrCombTable ed25519CombTable
    r18.size = romSize := by
  dsimp only
  rw [patchByteArray_size, patchByteArray_size, patchBytes_size, patchByteArray_size]
  have hr14 : ∀ (r : ByteArray),
      (if walletSeed.size == 0 then patchBytes r SignerRom.addrWalletSeed (List.replicate 32 0)
       else patchByteArray r SignerRom.addrWalletSeed (walletSeed.extract 0 (min walletSeed.size 32))).size =
      r.size := by
    intro r; split
    · exact patchBytes_size r _ _
    · exact patchByteArray_size r _ _
  rw [hr14]
  repeat rw [patchBytes_size]
  exact base_size_eq

/-- Every emitted 32 KB cartridge locks ROM-only hardware (`0x0147 = 0x00`) and
0 KB battery-backed cartridge Save RAM (`0x0149 = 0x00`). -/
theorem rom_no_sram_header (txPayload walletPubkey walletSeed : ByteArray) :
    (buildSignerRomWithSeed txPayload walletPubkey walletSeed).get! 0x0147 = 0 ∧
    (buildSignerRomWithSeed txPayload walletPubkey walletSeed).get! 0x0149 = 0 := by
  have hsz := buildSignerRomWithSeed_pre_size txPayload walletPubkey walletSeed
  unfold buildSignerRomWithSeed
  have hstep14 : ∀ (r : ByteArray) (idx : Nat), idx < SignerRom.addrWalletSeed →
      (if walletSeed.size == 0 then patchBytes r SignerRom.addrWalletSeed (List.replicate 32 0)
       else patchByteArray r SignerRom.addrWalletSeed (walletSeed.extract 0 (min walletSeed.size 32))).get! idx =
      r.get! idx := by
    intro r idx hlt; split
    · exact patchBytes_get!_outside r SignerRom.addrWalletSeed _ idx (Or.inl hlt)
    · exact patchByteArray_get!_outside r SignerRom.addrWalletSeed _ idx (Or.inl hlt)
  constructor
  · rw [finalizeHeader_get!_ne _ 0x0147 (by decide) (by decide) (by decide)]
    rw [normalizeRomSize_get! _ 0x0147 hsz (by decide)]
    rw [patchByteArray_get!_outside _ Ed25519SignRom.addrCombTable _ 0x0147 (Or.inl (by decide))]
    rw [patchByteArray_get!_outside _ addrTxPayload _ 0x0147 (Or.inl (by decide))]
    rw [patchBytes_get!_outside _ addrTxLen _ 0x0147 (Or.inl (by decide))]
    rw [patchByteArray_get!_outside _ addrWalletPubkey _ 0x0147 (Or.inl (by decide))]
    rw [hstep14 _ 0x0147 (by decide)]
    rw [patchBytes_get!_outside _ addrQuarterSquare _ 0x0147 (Or.inl (by decide))]
    rw [patchBytes_get!_outside _ addrMain _ 0x0147 (Or.inl (by decide))]
    rw [patchBytes_get!_outside _ addrScrubRam _ 0x0147 (Or.inl (by decide))]
    rw [patchBytes_get!_outside _ addrApprovalGate _ 0x0147 (Or.inl (by decide))]
    rw [patchBytes_get!_outside _ addrCompactU16 _ 0x0147 (Or.inl (by decide))]
    rw [patchBytes_get!_outside _ addrCheckExactEnd _ 0x0147 (Or.inl (by decide))]
    rw [patchBytes_get!_outside _ addrCheckedAdvance _ 0x0147 (Or.inl (by decide))]
    rw [patchBytes_get!_outside _ addrConfigMaskCheck _ 0x0147 (Or.inl (by decide))]
    rw [patchBytes_get!_outside _ addrVersionDispatch _ 0x0147 (Or.inl (by decide))]
    apply patchBytes_3_get!_0
    repeat rw [patchBytes_size]
    rw [base_size_eq]; decide
  · rw [finalizeHeader_get!_ne _ 0x0149 (by decide) (by decide) (by decide)]
    rw [normalizeRomSize_get! _ 0x0149 hsz (by decide)]
    rw [patchByteArray_get!_outside _ Ed25519SignRom.addrCombTable _ 0x0149 (Or.inl (by decide))]
    rw [patchByteArray_get!_outside _ addrTxPayload _ 0x0149 (Or.inl (by decide))]
    rw [patchBytes_get!_outside _ addrTxLen _ 0x0149 (Or.inl (by decide))]
    rw [patchByteArray_get!_outside _ addrWalletPubkey _ 0x0149 (Or.inl (by decide))]
    rw [hstep14 _ 0x0149 (by decide)]
    rw [patchBytes_get!_outside _ addrQuarterSquare _ 0x0149 (Or.inl (by decide))]
    rw [patchBytes_get!_outside _ addrMain _ 0x0149 (Or.inl (by decide))]
    rw [patchBytes_get!_outside _ addrScrubRam _ 0x0149 (Or.inl (by decide))]
    rw [patchBytes_get!_outside _ addrApprovalGate _ 0x0149 (Or.inl (by decide))]
    rw [patchBytes_get!_outside _ addrCompactU16 _ 0x0149 (Or.inl (by decide))]
    rw [patchBytes_get!_outside _ addrCheckExactEnd _ 0x0149 (Or.inl (by decide))]
    rw [patchBytes_get!_outside _ addrCheckedAdvance _ 0x0149 (Or.inl (by decide))]
    rw [patchBytes_get!_outside _ addrConfigMaskCheck _ 0x0149 (Or.inl (by decide))]
    rw [patchBytes_get!_outside _ addrVersionDispatch _ 0x0149 (Or.inl (by decide))]
    apply patchBytes_3_get!_2
    repeat rw [patchBytes_size]
    rw [base_size_eq]; decide

/-- In Stateless Keyless Mode (`walletSeed = ByteArray.empty`), all 32 bytes of the
seed slot `0x3FBC..0x3FDB` in the emitted 32 KB ROM are provably `0x00`. -/
theorem stateless_rom_zero_seed (txPayload walletPubkey : ByteArray) (i : Nat) (hi : i < 32) :
    (buildSignerRomWithSeed txPayload walletPubkey ByteArray.empty).get! (0x3FBC + i) = 0 := by
  have hsz := buildSignerRomWithSeed_pre_size txPayload walletPubkey ByteArray.empty
  have hltRom : 0x3FBC + i < romSize := by simp [romSize]; omega
  unfold buildSignerRomWithSeed
  rw [finalizeHeader_get!_ne _ (0x3FBC + i) (by omega) (by omega) (by omega)]
  rw [normalizeRomSize_get! _ (0x3FBC + i) hsz hltRom]
  rw [patchByteArray_get!_outside _ Ed25519SignRom.addrCombTable _ (0x3FBC + i) (Or.inl (by simp [Ed25519SignRom.addrCombTable]; omega))]
  rw [patchByteArray_get!_outside _ addrTxPayload _ (0x3FBC + i) (Or.inl (by simp [addrTxPayload]; omega))]
  rw [patchBytes_get!_outside _ addrTxLen _ (0x3FBC + i) (Or.inl (by simp [addrTxLen]; omega))]
  rw [patchByteArray_get!_outside _ addrWalletPubkey _ (0x3FBC + i) (Or.inl (by simp [addrWalletPubkey]; omega))]
  have hempty : (ByteArray.empty.size == 0) = true := rfl
  simp only [hempty, ite_true]
  apply patchBytes_replicate_zero _ SignerRom.addrWalletSeed 32 i hi
  repeat rw [patchBytes_size]
  rw [base_size_eq]; decide

end LeanGB.ProofsWipe
