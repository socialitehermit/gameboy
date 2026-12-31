import LeanGB.SignerRom
import LeanGB.Proofs

namespace LeanGB.ProofsCompactU16

open LeanGB.Lr35902
open LeanGB.SolanaTx
open LeanGB.SignerRom

def availBytesAt (mem : Nat → UInt8) (hl de : Nat) : List UInt8 :=
  if hl < de then
    let n := min 3 (de - hl)
    (List.range n).map (fun i => mem ((hl + i) % 65536))
  else []

/-! ## Fuel / fetch helpers -/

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

private theorem runFuel_none (code : List UInt8) (s : CpuState)
    (h : step code s = none) : ∀ n : Nat, runFuel code n s = s := by
  intro n
  cases n with
  | zero => rfl
  | succ n => exact runFuel_step_none code n s h

private theorem runFuel_add (code : List UInt8) (a b : Nat) (s : CpuState) :
    runFuel code (a + b) s = runFuel code b (runFuel code a s) := by
  induction a generalizing s with
  | zero => simp [runFuel]
  | succ a ih =>
    cases h : step code s with
    | none =>
      rw [Nat.succ_add, runFuel_step_none code (a + b) s h,
          runFuel_step_none code a s h, runFuel_none code s h b]
    | some s' =>
      rw [Nat.succ_add, runFuel_step_some code (a + b) s s' h,
          runFuel_step_some code a s s' h]
      exact ih s'

private theorem fetch_in (code : List UInt8) (s : CpuState) (i : Nat) (h : i < code.length) :
    fetchByte code s i = code[i] := by
  unfold fetchByte
  exact dite_eq_left h

private theorem fetch_at (code : List UInt8) (s : CpuState) (i j : Nat) (hij : i = j)
    (h : j < code.length) : fetchByte code s i = code[j] := by
  subst hij; exact fetch_in code s i h

macro "cuf" i:num : tactic =>
  `(tactic| (rw [fetch_at emitCompactU16 _ _ $i (by decide) (by decide)]; rfl))

/-! ## Exact single-instruction step lemmas -/

private theorem step_ld_a_h (code : List UInt8) (s : CpuState) (pc1 : Nat)
    (hh : s.halted = false) (hpc : s.pc = pc1) (hop : fetchByte code s pc1 = 0x7C) :
    step code s = some { s with a := s.h, pc := (pc1 + 1) % 65536 } := by
  unfold step; simp [hh, hpc, hop]

private theorem step_ld_a_l (code : List UInt8) (s : CpuState) (pc1 : Nat)
    (hh : s.halted = false) (hpc : s.pc = pc1) (hop : fetchByte code s pc1 = 0x7D) :
    step code s = some { s with a := s.l, pc := (pc1 + 1) % 65536 } := by
  unfold step; simp [hh, hpc, hop]

private theorem step_ld_a_b (code : List UInt8) (s : CpuState) (pc1 : Nat)
    (hh : s.halted = false) (hpc : s.pc = pc1) (hop : fetchByte code s pc1 = 0x78) :
    step code s = some { s with a := s.b, pc := (pc1 + 1) % 65536 } := by
  unfold step; simp [hh, hpc, hop]

private theorem step_ld_a_hli (code : List UInt8) (s : CpuState) (pc1 : Nat)
    (hh : s.halted = false) (hpc : s.pc = pc1) (hop : fetchByte code s pc1 = 0x2A) :
    step code s = some { s.setHL (s.hl + 1) with a := s.mem s.hl, pc := (pc1 + 1) % 65536 } := by
  unfold step; simp [hh, hpc, hop]

private theorem step_ld_c_a (code : List UInt8) (s : CpuState) (pc1 : Nat)
    (hh : s.halted = false) (hpc : s.pc = pc1) (hop : fetchByte code s pc1 = 0x4F) :
    step code s = some { s with c := s.a, pc := (pc1 + 1) % 65536 } := by
  unfold step; simp [hh, hpc, hop]

private theorem step_ld_b_a (code : List UInt8) (s : CpuState) (pc1 : Nat)
    (hh : s.halted = false) (hpc : s.pc = pc1) (hop : fetchByte code s pc1 = 0x47) :
    step code s = some { s with b := s.a, pc := (pc1 + 1) % 65536 } := by
  unfold step; simp [hh, hpc, hop]

private theorem step_ld_b_d8 (code : List UInt8) (s : CpuState) (pc1 : Nat) (d : UInt8)
    (hh : s.halted = false) (hpc : s.pc = pc1) (hop : fetchByte code s pc1 = 0x06)
    (hd : fetchByte code s ((pc1 + 1) % 65536) = d) :
    step code s = some { s with b := d, pc := ((pc1 + 1) % 65536 + 1) % 65536 } := by
  unfold step; simp [hh, hpc, hop, hd]

private theorem step_ld_bc_d16 (code : List UInt8) (s : CpuState) (pc1 : Nat) (lo hi : UInt8)
    (hh : s.halted = false) (hpc : s.pc = pc1) (hop : fetchByte code s pc1 = 0x01)
    (hlo : fetchByte code s ((pc1 + 1) % 65536) = lo)
    (hhi : fetchByte code s ((pc1 + 1 + 1) % 65536) = hi) :
    step code s = some { s with c := lo, b := hi, pc := ((pc1 + 1) % 65536 + 2) % 65536 } := by
  unfold step; simp [hh, hpc, hop, hlo, hhi]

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

private theorem step_cp_d8 (code : List UInt8) (s : CpuState) (pc1 : Nat) (d : UInt8)
    (hh : s.halted = false) (hpc : s.pc = pc1) (hop : fetchByte code s pc1 = 0xFE)
    (hd : fetchByte code s ((pc1 + 1) % 65536) = d) :
    let (z, n, h, c) := subFlags s.a d
    step code s = some { s with flagZ := z, flagN := n, flagH := h, flagC := c, pc := ((pc1 + 1) % 65536 + 1) % 65536 } := by
  unfold step; simp [hh, hpc, hop, hd]

private theorem step_or_a (code : List UInt8) (s : CpuState) (pc1 : Nat)
    (hh : s.halted = false) (hpc : s.pc = pc1) (hop : fetchByte code s pc1 = 0xB7) :
    step code s = some { s with flagZ := s.a == 0, flagN := false, flagH := false, flagC := false, pc := (pc1 + 1) % 65536 } := by
  unfold step; simp [hh, hpc, hop]

private theorem step_or_c (code : List UInt8) (s : CpuState) (pc1 : Nat)
    (hh : s.halted = false) (hpc : s.pc = pc1) (hop : fetchByte code s pc1 = 0xB1) :
    let res := s.a ||| s.c
    step code s = some { s with a := res, flagZ := res == 0, flagN := false, flagH := false, flagC := false, pc := (pc1 + 1) % 65536 } := by
  unfold step; simp [hh, hpc, hop]

private theorem step_or_b (code : List UInt8) (s : CpuState) (pc1 : Nat)
    (hh : s.halted = false) (hpc : s.pc = pc1) (hop : fetchByte code s pc1 = 0xB0) :
    let res := s.a ||| s.b
    step code s = some { s with a := res, flagZ := res == 0, flagN := false, flagH := false, flagC := false, pc := (pc1 + 1) % 65536 } := by
  unfold step; simp [hh, hpc, hop]

private theorem step_and_d8 (code : List UInt8) (s : CpuState) (pc1 : Nat) (d : UInt8)
    (hh : s.halted = false) (hpc : s.pc = pc1) (hop : fetchByte code s pc1 = 0xE6)
    (hd : fetchByte code s ((pc1 + 1) % 65536) = d) :
    let res := s.a &&& d
    step code s = some { s with a := res, flagZ := res == 0, flagN := false, flagH := true, flagC := false, pc := ((pc1 + 1) % 65536 + 1) % 65536 } := by
  unfold step; simp [hh, hpc, hop, hd]

private theorem step_rrca (code : List UInt8) (s : CpuState) (pc1 : Nat)
    (hh : s.halted = false) (hpc : s.pc = pc1) (hop : fetchByte code s pc1 = 0x0F) :
    let cbit := (s.a &&& 1) != 0
    let res := (s.a >>> 1) ||| (if cbit then 0x80 else 0)
    step code s = some { s with a := res, flagZ := false, flagN := false, flagH := false, flagC := cbit, pc := (pc1 + 1) % 65536 } := by
  unfold step; simp [hh, hpc, hop]

private theorem step_scf (code : List UInt8) (s : CpuState) (pc1 : Nat)
    (hh : s.halted = false) (hpc : s.pc = pc1) (hop : fetchByte code s pc1 = 0x37) :
    step code s = some { s with flagN := false, flagH := false, flagC := true, pc := (pc1 + 1) % 65536 } := by
  unfold step; simp [hh, hpc, hop]

private theorem step_ret (code : List UInt8) (s : CpuState) (pc1 : Nat)
    (hh : s.halted = false) (hpc : s.pc = pc1) (hop : fetchByte code s pc1 = 0xC9) :
    step code s = none := by
  unfold step; simp [hh, hpc, hop]

private theorem step_cb_bit7_a (code : List UInt8) (s : CpuState) (pc1 : Nat)
    (hh : s.halted = false) (hpc : s.pc = pc1)
    (hop : fetchByte code s pc1 = 0xCB)
    (hcb : fetchByte code s ((pc1 + 1) % 65536) = 0x7F) :
    step code s = some { s with flagZ := (s.a &&& 0x80) == 0, flagN := false, flagH := true, pc := ((pc1 + 1) % 65536 + 1) % 65536 } := by
  unfold step; simp [hh, hpc, hop, hcb]

private theorem step_cb_srl_b (code : List UInt8) (s : CpuState) (pc1 : Nat)
    (hh : s.halted = false) (hpc : s.pc = pc1)
    (hop : fetchByte code s pc1 = 0xCB)
    (hcb : fetchByte code s ((pc1 + 1) % 65536) = 0x38) :
    let cbit := (s.b &&& 1) != 0
    let res := s.b >>> 1
    step code s = some { s with b := res, flagZ := res == 0, flagN := false, flagH := false, flagC := cbit, pc := ((pc1 + 1) % 65536 + 1) % 65536 } := by
  unfold step; simp [hh, hpc, hop, hcb]

private theorem step_cb_srl_a (code : List UInt8) (s : CpuState) (pc1 : Nat)
    (hh : s.halted = false) (hpc : s.pc = pc1)
    (hop : fetchByte code s pc1 = 0xCB)
    (hcb : fetchByte code s ((pc1 + 1) % 65536) = 0x3F) :
    let cbit := (s.a &&& 1) != 0
    let res := s.a >>> 1
    step code s = some { s with a := res, flagZ := res == 0, flagN := false, flagH := false, flagC := cbit, pc := ((pc1 + 1) % 65536 + 1) % 65536 } := by
  unfold step; simp [hh, hpc, hop, hcb]

private theorem step_jr_c (code : List UInt8) (s : CpuState) (pc1 : Nat) (rel : UInt8)
    (hh : s.halted = false) (hpc : s.pc = pc1) (hop : fetchByte code s pc1 = 0x38)
    (hr : fetchByte code s ((pc1 + 1) % 65536) = rel) :
    let nextPc := ((pc1 + 1) % 65536 + 1) % 65536
    step code s = some { s with pc := if s.flagC then applyRel nextPc rel else nextPc } := by
  unfold step; simp [hh, hpc, hop, hr]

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

/-! ## Bit-packing helpers -/

private theorem or_two_pow_eq_add (n x : Nat) (hx : x < 2 ^ n) : x ||| 2 ^ n = x + 2 ^ n := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_or]
  by_cases hi : i < n
  · have hb : Nat.testBit (2 ^ n) i = false := by
      exact Nat.testBit_two_pow_of_ne (by omega)
    rw [hb, Bool.or_false]
    have hdiv : (x + 2 ^ n) / 2 ^ i = x / 2 ^ i + 2 ^ (n - i) := by
      have hn : n - i + i = n := by omega
      have hpow : 2 ^ n = 2 ^ (n - i) * 2 ^ i := by rw [← Nat.pow_add, hn]
      rw [hpow, Nat.add_mul_div_right _ _ (Nat.two_pow_pos i)]
    simp only [Nat.testBit, Nat.shiftRight_eq_div_pow, hdiv]
    have hp : 2 ^ (n - i) % 2 = 0 := by
      have : n - i = (n - i - 1) + 1 := by omega
      rw [this, Nat.pow_succ]; omega
    simp [Nat.add_mod, hp]
  · by_cases heq : i = n
    · rw [heq]
      rw [Nat.testBit_two_pow]
      have hdiv : (x + 2 ^ n) / 2 ^ n = 1 := by
        have hp : 0 < 2 ^ n := Nat.two_pow_pos n
        exact Nat.div_eq_of_lt_le (k := 1) (n := 2 ^ n) (m := x + 2 ^ n) (by omega) (by omega)
      have htb : (x + 2 ^ n).testBit n = true := by
        rw [Nat.testBit_eq_decide_div_mod_eq]
        simp [hdiv]
      rw [htb]
      simp [Nat.testBit_two_pow]
    · have hgt : n + 1 ≤ i := by omega
      have h2 : 2 ^ (n + 1) = 2 * 2 ^ n := by rw [Nat.pow_succ]; omega
      have hpowle : 2 ^ (n + 1) ≤ 2 ^ i := Nat.pow_le_pow_right (by omega : 0 < 2) hgt
      have hxi : x < 2 ^ i := by omega
      have h2ni : 2 ^ n < 2 ^ i := by omega
      have h1 : x / 2 ^ i = 0 := Nat.div_eq_of_lt hxi
      have h2n : 2 ^ n / 2 ^ i = 0 := Nat.div_eq_of_lt h2ni
      have h3 : (x + 2 ^ n) / 2 ^ i = 0 := Nat.div_eq_of_lt (by omega)
      simp [Nat.testBit, Nat.shiftRight_eq_div_pow, h1, h2n, h3]

private theorem or_128_eq_add (x : Nat) (hx : x < 128) : x ||| 128 = x + 128 := by
  have h := or_two_pow_eq_add 7 x (by omega)
  simpa using h

private theorem testBit_128 (i : Nat) : (128 : Nat).testBit i = decide (7 = i) := by
  have h2 : (128 : Nat) = 2 ^ 7 := rfl
  rw [h2, Nat.testBit_two_pow]

private theorem or_hi2_eq_add (k x : Nat)
    (hk : k = 64 ∨ k = 128 ∨ k = 192) (hx : x < 64) : k ||| x = k + x := by
  rcases hk with rfl | rfl | rfl
  · rw [Nat.or_comm 64 x]
    have h2 : (64 : Nat) = 2 ^ 6 := rfl
    rw [h2, or_two_pow_eq_add 6 x (by omega)]
    omega
  · rw [Nat.or_comm 128 x]
    have h2 : (128 : Nat) = 2 ^ 7 := rfl
    rw [h2, or_two_pow_eq_add 7 x (by omega)]
    omega
  · have hx64 : x ||| 64 = x + 64 := by
      have h2 : (64 : Nat) = 2 ^ 6 := rfl
      rw [h2, or_two_pow_eq_add 6 x (by omega)]
    have hx64lt : x ||| 64 < 128 := by omega
    have h2 : (x ||| 64) ||| 128 = (x ||| 64) + 128 := by
      have h3 := or_two_pow_eq_add 7 (x ||| 64) (by omega)
      simpa using h3
    have h192 : (64 : Nat) ||| 128 = 192 := by decide
    calc 192 ||| x = x ||| 192 := by rw [Nat.or_comm]
      _ = x ||| (64 ||| 128) := by rw [h192]
      _ = (x ||| 64) ||| 128 := (Nat.or_assoc x 64 128).symm
      _ = (x ||| 64) + 128 := h2
      _ = (x + 64) + 128 := by rw [hx64]
      _ = 192 + x := by omega

private theorem and_128_eq (n : Nat) (hn : n < 256) :
    n &&& 128 = if n < 128 then 0 else 128 := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and, testBit_128]
  by_cases hlt : n < 128
  · rw [if_pos hlt, Nat.zero_testBit]
    by_cases hi : i = 7
    · subst i
      have hbit : n.testBit 7 = false := by
        rw [Nat.testBit_eq_decide_div_mod_eq, Nat.div_eq_of_lt hlt]; decide
      simp [hbit]
    · have hneq : (7 : Nat) ≠ i := by omega
      simp [hneq]
  · rw [if_neg hlt, testBit_128]
    by_cases hi : i = 7
    · subst i
      have hdiv : n / 128 = 1 := Nat.div_eq_of_lt_le (by omega) (by omega)
      have hbit : n.testBit 7 = true := by
        rw [Nat.testBit_eq_decide_div_mod_eq]
        simp [hdiv]
      simp [hbit]
    · have hneq : (7 : Nat) ≠ i := by omega
      simp [hneq]


private theorem and_128_of_lt (n : Nat) (hn : n < 128) : n &&& 128 = 0 := by
  have h := and_128_eq n (by omega)
  simp [hn] at h
  exact h

private theorem and_128_of_ge (n : Nat) (h1 : 128 ≤ n) (h2 : n < 256) : n &&& 128 = 128 := by
  have h := and_128_eq n h2
  simp [Nat.not_lt.mpr h1] at h
  exact h

private theorem u8_shift1_toNat (b : UInt8) : (b >>> 1).toNat = b.toNat / 2 := by
  rw [UInt8.toNat_shiftRight]
  simp [Nat.shiftRight_eq_div_pow]

private theorem u8_and1_ne_iff (b : UInt8) :
    ((b &&& 1) != 0) = true ↔ b.toNat % 2 = 1 := by
  have h1 : (b &&& 1).toNat = b.toNat % 2 := by
    rw [UInt8.toNat_and]
    exact Nat.and_one_is_mod b.toNat
  constructor
  · intro hne
    have hne0 : (b &&& 1) ≠ 0 := by
      intro he; rw [he] at hne; simp at hne
    have hpos : (b &&& 1).toNat ≠ 0 := by
      intro h0; apply hne0; exact UInt8.toNat_inj.mp (by simpa using h0)
    rw [← h1]; omega
  · intro hmod
    have hne0 : (b &&& 1) ≠ 0 := by
      intro he; rw [he] at h1; simp at h1; omega
    have hpos : (b &&& 1).toNat ≠ 0 := by
      intro h0; apply hne0; exact UInt8.toNat_inj.mp (by simpa using h0)
    exact bne_iff_ne.mpr hne0

private theorem u8_rrca_and80_toNat (b : UInt8) :
    ((((b >>> 1) ||| (if (b &&& 1) != 0 then (0x80 : UInt8) else 0)) &&& 0x80).toNat)
      = (if b.toNat % 2 = 1 then 128 else 0) := by
  have hcond : ((b &&& 1) != 0) = decide (b.toNat % 2 = 1) := by
    by_cases h : b.toNat % 2 = 1
    · have hh : ((b &&& 1) != 0) = true := (u8_and1_ne_iff b).mpr h
      simp [h, hh]
    · have hbf : ((b &&& 1) != 0) = false := by
        apply Bool.eq_false_iff.mpr
        intro hh
        exact h ((u8_and1_ne_iff b).mp hh)
      simp [h, hbf]
  rw [hcond, UInt8.toNat_and, UInt8.toNat_or, u8_shift1_toNat]
  have hlt256 : b.toNat < 256 := b.toNat_lt
  have hdivlt : b.toNat / 2 < 128 := by omega
  have hof : (0x80 : UInt8).toNat = 128 := rfl
  have hzero : (0 : UInt8).toNat = 0 := rfl
  by_cases hb : b.toNat % 2 = 1
  · have hdec : decide (b.toNat % 2 = 1) = true := decide_eq_true hb
    simp only [hdec, hb, hof, hzero, ite_true, if_true, decide_true, Bool.true_eq]
    rw [or_128_eq_add _ hdivlt]
    exact and_128_of_ge (b.toNat / 2 + 128) (by omega) (by omega)
  · have hdec : decide (b.toNat % 2 = 1) = false := decide_eq_false hb
    simp only [hdec, hb, hof, hzero, Bool.false_eq_true, ite_false, if_false, decide_false]
    rw [Nat.or_zero]
    exact and_128_of_lt _ hdivlt

private theorem u8_and80_eq_zero_iff (b : UInt8) :
    ((b &&& 0x80) == 0) = true ↔ b.toNat < 128 := by
  have hto : ((b &&& 0x80) == 0) = true ↔ (b &&& 0x80) = 0 := beq_iff_eq
  rw [hto]
  constructor
  · intro heq
    have hnat : (b &&& 0x80).toNat = 0 := by rw [heq]; rfl
    rw [UInt8.toNat_and] at hnat
    have hof : (0x80 : UInt8).toNat = 128 := rfl
    rw [hof] at hnat
    have h := and_128_eq b.toNat b.toNat_lt
    by_cases hlt : b.toNat < 128
    · exact hlt
    · rw [if_neg hlt] at h
      omega
  · intro hlt
    apply UInt8.toNat_inj.mp
    rw [UInt8.toNat_and]
    have hof : (0x80 : UInt8).toNat = 128 := rfl
    rw [hof]
    have h := and_128_eq b.toNat b.toNat_lt
    rw [if_pos hlt] at h
    rw [h]
    rfl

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
  · intro h; subst h; simp

private theorem u8_and7f_toNat (b : UInt8) : (b &&& 0x7F).toNat = b.toNat % 128 := by
  rw [UInt8.toNat_and]
  have hof : (0x7F : UInt8).toNat = 127 := rfl
  rw [hof]
  have h127 : (127 : Nat) = 2 ^ 7 - 1 := rfl
  rw [h127]
  exact Nat.and_two_pow_sub_one_eq_mod b.toNat 7

private theorem range_succ1 (m : Nat) :
    List.range (m + 1) = 0 :: (List.range m).map (fun x => x + 1) := by
  simp [List.range_succ_eq_map]

private theorem range_succ2 (m : Nat) :
    List.range (m + 2) = 0 :: 1 :: (List.range m).map (fun x => x + 2) := by
  simp [List.range_succ_eq_map]

private theorem avail_empty (mem : Nat → UInt8) (hl de : Nat) (hge : ¬ hl < de) :
    availBytesAt mem hl de = [] := by
  simp [availBytesAt, hge]

private theorem avail_cons (mem : Nat → UInt8) (hl de : Nat)
    (hlt : hl < de) (hde : de < 65536) :
    ∃ rest, availBytesAt mem hl de = mem hl :: rest := by
  unfold availBytesAt
  rw [if_pos hlt]
  dsimp only
  have hn : 1 ≤ min 3 (de - hl) := Nat.le_min.mpr ⟨by omega, by omega⟩
  obtain ⟨m, hm⟩ : ∃ m, min 3 (de - hl) = m + 1 := ⟨min 3 (de - hl) - 1, by omega⟩
  rw [hm, range_succ1]
  refine ⟨List.map (fun i => mem ((hl + i) % 65536)) (List.map (fun x => x + 1) (List.range m)), ?_⟩
  simp [List.map, Nat.mod_eq_of_lt (by omega : hl < 65536)]

private theorem avail_ge_two (mem : Nat → UInt8) (hl de : Nat)
    (h2 : hl + 1 < de) (hde : de < 65536) :
    ∃ rest, availBytesAt mem hl de = mem hl :: mem (hl + 1) :: rest := by
  unfold availBytesAt
  rw [if_pos (by omega : hl < de)]
  dsimp only
  have hn : 2 ≤ min 3 (de - hl) := Nat.le_min.mpr ⟨by omega, by omega⟩
  obtain ⟨m, hm⟩ : ∃ m, min 3 (de - hl) = m + 2 := ⟨min 3 (de - hl) - 2, by omega⟩
  rw [hm, range_succ2]
  refine ⟨List.map (fun i => mem ((hl + i) % 65536)) (List.map (fun x => x + 2) (List.range m)), ?_⟩
  simp [List.map, Nat.mod_eq_of_lt (by omega : hl < 65536),
    Nat.mod_eq_of_lt (by omega : hl + 1 < 65536)]

private theorem avail_exact_one (mem : Nat → UInt8) (hl de : Nat)
    (hlt : hl < de) (hle : de ≤ hl + 1) (hde : de < 65536) :
    availBytesAt mem hl de = [mem hl] := by
  unfold availBytesAt
  rw [if_pos hlt]
  dsimp only
  have hd : de - hl = 1 := by omega
  rw [hd, Nat.min_eq_right (by omega : 1 ≤ 3)]
  have hrange : List.range 1 = [0] := by decide
  rw [hrange]
  simp [List.map, Nat.mod_eq_of_lt (by omega : hl < 65536)]

private theorem avail_exact_two (mem : Nat → UInt8) (hl de : Nat)
    (h2 : hl + 1 < de) (hle : de ≤ hl + 2) (hde : de < 65536) :
    availBytesAt mem hl de = [mem hl, mem (hl + 1)] := by
  unfold availBytesAt
  rw [if_pos (by omega : hl < de)]
  dsimp only
  have hd : de - hl = 2 := by omega
  rw [hd, Nat.min_eq_right (by omega : 2 ≤ 3)]
  have hrange : List.range 2 = [0, 1] := by decide
  rw [hrange]
  simp [List.map, Nat.mod_eq_of_lt (by omega : hl < 65536),
    Nat.mod_eq_of_lt (by omega : hl + 1 < 65536)]

private theorem avail_exact_three (mem : Nat → UInt8) (hl de : Nat)
    (h3 : hl + 2 < de) (hde : de < 65536) :
    availBytesAt mem hl de = [mem hl, mem (hl + 1), mem (hl + 2)] := by
  unfold availBytesAt
  rw [if_pos (by omega : hl < de)]
  dsimp only
  rw [Nat.min_eq_left (by omega : 3 ≤ de - hl)]
  have hrange : List.range 3 = [0, 1, 2] := by decide
  rw [hrange]
  simp [List.map, Nat.mod_eq_of_lt (by omega : hl < 65536),
    Nat.mod_eq_of_lt (by omega : hl + 1 < 65536),
    Nat.mod_eq_of_lt (by omega : hl + 2 < 65536)]

/-! ## State helpers -/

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

private theorem setHL_hl_lt (s : CpuState) (v : Nat) (hv : v < 65536) : (s.setHL v).hl = v := by
  rw [setHL_hl, Nat.mod_eq_of_lt hv]

private theorem hl_lt_65536 (s : CpuState) : s.hl < 65536 := by
  have hh : s.h.toNat < 256 := s.h.toNat_lt
  have hl : s.l.toNat < 256 := s.l.toNat_lt
  show s.h.toNat * 256 + s.l.toNat < 65536
  omega

private theorem setHL_h_toNat (s : CpuState) (v : Nat) (hv : v < 65536) :
    (s.setHL v).h.toNat = v / 256 := by
  simp only [CpuState.setHL, Nat.mod_eq_of_lt hv, UInt8.toNat_ofNat']
  exact Nat.mod_eq_of_lt (by omega)

private theorem setHL_l_toNat (s : CpuState) (v : Nat) (hv : v < 65536) :
    (s.setHL v).l.toNat = v % 256 := by
  simp only [CpuState.setHL, Nat.mod_eq_of_lt hv, UInt8.toNat_ofNat']
  exact Nat.mod_eq_of_lt (Nat.mod_lt _ (by decide))

private theorem de_lt_65536 (s : CpuState) : s.de < 65536 := by
  have hh : s.d.toNat < 256 := s.d.toNat_lt
  have hl : s.e.toNat < 256 := s.e.toNat_lt
  show s.d.toNat * 256 + s.e.toNat < 65536
  omega

private theorem fail86 (s : CpuState) (n : Nat)
    (hpc : s.pc = 86) (hh : s.halted = false) :
    let r := runFuel emitCompactU16 (n + 3) s
    r.flagC = true ∧ r.bc = 0xFFFF := by
  rw [show n + 3 = (n + 2) + 1 from rfl]
  rw [runFuel_step_some _ _ _ _
    (step_ld_bc_d16 emitCompactU16 s 86 0xFF 0xFF hh hpc (by cuf 86) (by cuf 87) (by cuf 88))]
  rw [show n + 2 = n + 1 + 1 from rfl]
  rw [runFuel_step_some _ _ _ _
    (step_scf emitCompactU16 _ 89 (by simp [hh]) rfl (by cuf 89))]
  rw [runFuel_step_none emitCompactU16 n _
    (step_ret emitCompactU16 _ 90 (by simp [hh]) rfl (by cuf 90))]
  constructor
  · rfl
  · show (0xFF : UInt8).toNat * 256 + (0xFF : UInt8).toNat = 65535
    decide

private theorem fail86_ge (s : CpuState) (k : Nat) (hk : 3 ≤ k)
    (hpc : s.pc = 86) (hh : s.halted = false) :
    let r := runFuel emitCompactU16 k s
    r.flagC = true ∧ r.bc = 0xFFFF := by
  obtain ⟨n, rfl⟩ : ∃ n, k = n + 3 := ⟨k - 3, by omega⟩
  exact fail86 s n hpc hh

/-- Generic reusable proof for the 10-byte `hl < de` bounds check at `pc0 ∈ {0, 23, 63}`. -/
private theorem bounds_ok (s : CpuState) (pc0 k : Nat) (rel1 rel2 : UInt8)
    (hpc : s.pc = pc0) (hh : s.halted = false) (hlt : s.hl < s.de)
    (hk : 7 ≤ k) (hpc_lt : pc0 + 10 < 65536)
    (h0 : ∀ st, fetchByte emitCompactU16 st pc0 = 0x7C)
    (h1 : ∀ st, fetchByte emitCompactU16 st (pc0 + 1) = 0xBA)
    (h2 : ∀ st, fetchByte emitCompactU16 st (pc0 + 2) = 0x38)
    (h3 : ∀ st, fetchByte emitCompactU16 st (pc0 + 3) = 0x06)
    (h4 : ∀ st, fetchByte emitCompactU16 st (pc0 + 4) = 0x20)
    (h5 : ∀ st, fetchByte emitCompactU16 st (pc0 + 5) = rel1)
    (h6 : ∀ st, fetchByte emitCompactU16 st (pc0 + 6) = 0x7D)
    (h7 : ∀ st, fetchByte emitCompactU16 st (pc0 + 7) = 0xBB)
    (h8 : ∀ st, fetchByte emitCompactU16 st (pc0 + 8) = 0x30)
    (h9 : ∀ st, fetchByte emitCompactU16 st (pc0 + 9) = rel2)
    (hskip : applyRel (pc0 + 4) 0x06 = pc0 + 10)
    (P : CpuState → Prop)
    (hcont : ∀ (s' : CpuState) (m : Nat),
      k - 7 ≤ m → s'.pc = pc0 + 10 → s'.halted = false →
      s'.b = s.b → s'.c = s.c → s'.d = s.d → s'.e = s.e →
      s'.h = s.h → s'.l = s.l → s'.mem = s.mem →
      P (runFuel emitCompactU16 m s')) :
    P (runFuel emitCompactU16 k s) := by
  have hm1 : (pc0 + 1) % 65536 = pc0 + 1 := Nat.mod_eq_of_lt (by omega)
  have hm2 : (pc0 + 1 + 1) % 65536 = pc0 + 2 := Nat.mod_eq_of_lt (by omega)
  have hm3 : (pc0 + 2 + 1) % 65536 = pc0 + 3 := Nat.mod_eq_of_lt (by omega)
  have hm4 : (pc0 + 3 + 1) % 65536 = pc0 + 4 := Nat.mod_eq_of_lt (by omega)
  have hm5 : (pc0 + 4 + 1) % 65536 = pc0 + 5 := Nat.mod_eq_of_lt (by omega)
  have hm6 : (pc0 + 5 + 1) % 65536 = pc0 + 6 := Nat.mod_eq_of_lt (by omega)
  have hm7 : (pc0 + 6 + 1) % 65536 = pc0 + 7 := Nat.mod_eq_of_lt (by omega)
  have hm8 : (pc0 + 7 + 1) % 65536 = pc0 + 8 := Nat.mod_eq_of_lt (by omega)
  have hm9 : (pc0 + 8 + 1) % 65536 = pc0 + 9 := Nat.mod_eq_of_lt (by omega)
  have hm10 : (pc0 + 9 + 1) % 65536 = pc0 + 10 := Nat.mod_eq_of_lt (by omega)
  obtain ⟨k1, rfl⟩ : ∃ k1, k = k1 + 7 := ⟨k - 7, by omega⟩
  rw [show k1 + 7 = (k1 + 6) + 1 from rfl]
  rw [runFuel_step_some _ _ _ _ (step_ld_a_h emitCompactU16 s pc0 hh hpc (h0 s))]
  simp only [hm1]
  rw [show k1 + 6 = (k1 + 5) + 1 from rfl]
  rw [runFuel_step_some _ _ _ _ (step_cp_d emitCompactU16 _ (pc0 + 1) (by simp [hh]) rfl (h1 _))]
  dsimp only [subFlags]; simp only [hm2]
  rw [show k1 + 5 = (k1 + 4) + 1 from rfl]
  rw [runFuel_step_some _ _ _ _ (step_jr_c emitCompactU16 _ (pc0 + 2) 0x06 (by simp [hh]) rfl (h2 _) (by rw [hm3]; exact h3 _))]
  dsimp only; simp only [hm3, hm4]
  by_cases hHd : s.h < s.d
  · have hct : decide (s.h < s.d) = true := decide_eq_true hHd
    simp only [hct, ite_true]
    exact hcont _ (k1 + 4) (by omega) hskip (by simp [hh]) rfl rfl rfl rfl rfl rfl rfl
  · have hcf : decide (s.h < s.d) = false := decide_eq_false hHd
    have hHeq : s.h = s.d := by
      have hhlt := s.h.toNat_lt; have hllt := s.l.toNat_lt
      have hdlt := s.d.toNat_lt; have helt := s.e.toNat_lt
      have hhl : s.h.toNat * 256 + s.l.toNat < s.d.toNat * 256 + s.e.toNat := hlt
      have hnot : ¬ s.h.toNat < s.d.toNat := by intro h; exact hHd (UInt8.lt_iff_toNat_lt.mpr h)
      exact UInt8.toNat_inj.mp (by omega)
    have hLlt : s.l < s.e := by
      have hhl : s.h.toNat * 256 + s.l.toNat < s.d.toNat * 256 + s.e.toNat := hlt
      rw [hHeq] at hhl
      exact UInt8.lt_iff_toNat_lt.mpr (by omega)
    simp only [hcf, Bool.false_eq_true, ite_false]
    rw [show k1 + 4 = (k1 + 3) + 1 from rfl]
    rw [runFuel_step_some _ _ _ _ (step_jr_nz emitCompactU16 _ (pc0 + 4) rel1 (by simp [hh]) rfl (h4 _) (by rw [hm5]; exact h5 _))]
    dsimp only; simp only [hm5, hm6]
    have hz : (s.h - s.d == 0) = true := (u8_sub_eq_zero_iff s.h s.d).mpr hHeq
    simp only [hz, Bool.not_true, Bool.false_eq_true, ite_false]
    rw [show k1 + 3 = (k1 + 2) + 1 from rfl]
    rw [runFuel_step_some _ _ _ _ (step_ld_a_l emitCompactU16 _ (pc0 + 6) (by simp [hh]) rfl (h6 _))]
    dsimp only; simp only [hm7]
    rw [show k1 + 2 = (k1 + 1) + 1 from rfl]
    rw [runFuel_step_some _ _ _ _ (step_cp_e emitCompactU16 _ (pc0 + 7) (by simp [hh]) rfl (h7 _))]
    dsimp only [subFlags]; simp only [hm8]
    rw [runFuel_step_some _ _ _ _ (step_jr_nc emitCompactU16 _ (pc0 + 8) rel2 (by simp [hh]) rfl (h8 _) (by rw [hm9]; exact h9 _))]
    dsimp only; simp only [hm9, hm10]
    have hct2 : decide (s.l < s.e) = true := decide_eq_true hLlt
    simp only [hct2, Bool.not_true, Bool.false_eq_true, ite_false]
    exact hcont _ k1 (by omega) rfl (by simp [hh]) rfl rfl rfl rfl rfl rfl rfl

private theorem bounds_fail (s : CpuState) (pc0 k : Nat) (rel1 rel2 : UInt8)
    (hpc : s.pc = pc0) (hh : s.halted = false) (hge : ¬ s.hl < s.de)
    (hk : 10 ≤ k) (hpc_lt : pc0 + 10 < 65536)
    (h0 : ∀ st, fetchByte emitCompactU16 st pc0 = 0x7C)
    (h1 : ∀ st, fetchByte emitCompactU16 st (pc0 + 1) = 0xBA)
    (h2 : ∀ st, fetchByte emitCompactU16 st (pc0 + 2) = 0x38)
    (h3 : ∀ st, fetchByte emitCompactU16 st (pc0 + 3) = 0x06)
    (h4 : ∀ st, fetchByte emitCompactU16 st (pc0 + 4) = 0x20)
    (h5 : ∀ st, fetchByte emitCompactU16 st (pc0 + 5) = rel1)
    (h6 : ∀ st, fetchByte emitCompactU16 st (pc0 + 6) = 0x7D)
    (h7 : ∀ st, fetchByte emitCompactU16 st (pc0 + 7) = 0xBB)
    (h8 : ∀ st, fetchByte emitCompactU16 st (pc0 + 8) = 0x30)
    (h9 : ∀ st, fetchByte emitCompactU16 st (pc0 + 9) = rel2)
    (hf1 : applyRel (pc0 + 6) rel1 = 86)
    (hf2 : applyRel (pc0 + 10) rel2 = 86) :
    let r := runFuel emitCompactU16 k s
    r.flagC = true ∧ r.bc = 0xFFFF := by
  dsimp only
  have hm1 : (pc0 + 1) % 65536 = pc0 + 1 := Nat.mod_eq_of_lt (by omega)
  have hm2 : (pc0 + 1 + 1) % 65536 = pc0 + 2 := Nat.mod_eq_of_lt (by omega)
  have hm3 : (pc0 + 2 + 1) % 65536 = pc0 + 3 := Nat.mod_eq_of_lt (by omega)
  have hm4 : (pc0 + 3 + 1) % 65536 = pc0 + 4 := Nat.mod_eq_of_lt (by omega)
  have hm5 : (pc0 + 4 + 1) % 65536 = pc0 + 5 := Nat.mod_eq_of_lt (by omega)
  have hm6 : (pc0 + 5 + 1) % 65536 = pc0 + 6 := Nat.mod_eq_of_lt (by omega)
  have hm7 : (pc0 + 6 + 1) % 65536 = pc0 + 7 := Nat.mod_eq_of_lt (by omega)
  have hm8 : (pc0 + 7 + 1) % 65536 = pc0 + 8 := Nat.mod_eq_of_lt (by omega)
  have hm9 : (pc0 + 8 + 1) % 65536 = pc0 + 9 := Nat.mod_eq_of_lt (by omega)
  have hm10 : (pc0 + 9 + 1) % 65536 = pc0 + 10 := Nat.mod_eq_of_lt (by omega)
  obtain ⟨k1, rfl⟩ : ∃ k1, k = k1 + 10 := ⟨k - 10, by omega⟩
  rw [show k1 + 10 = (k1 + 9) + 1 from rfl]
  rw [runFuel_step_some _ _ _ _ (step_ld_a_h emitCompactU16 s pc0 hh hpc (h0 s))]
  simp only [hm1]
  rw [show k1 + 9 = (k1 + 8) + 1 from rfl]
  rw [runFuel_step_some _ _ _ _ (step_cp_d emitCompactU16 _ (pc0 + 1) (by simp [hh]) rfl (h1 _))]
  dsimp only [subFlags]; simp only [hm2]
  rw [show k1 + 8 = (k1 + 7) + 1 from rfl]
  rw [runFuel_step_some _ _ _ _ (step_jr_c emitCompactU16 _ (pc0 + 2) 0x06 (by simp [hh]) rfl (h2 _) (by rw [hm3]; exact h3 _))]
  dsimp only; simp only [hm3, hm4]
  have hnotHd : ¬ s.h < s.d := by
    intro hlt
    apply hge
    have h1 := UInt8.lt_iff_toNat_lt.mp hlt
    have hllt := s.l.toNat_lt; have helt := s.e.toNat_lt
    show s.h.toNat * 256 + s.l.toNat < s.d.toNat * 256 + s.e.toNat
    omega
  have hcf : decide (s.h < s.d) = false := decide_eq_false hnotHd
  simp only [hcf, Bool.false_eq_true, ite_false]
  rw [show k1 + 7 = (k1 + 6) + 1 from rfl]
  rw [runFuel_step_some _ _ _ _ (step_jr_nz emitCompactU16 _ (pc0 + 4) rel1 (by simp [hh]) rfl (h4 _) (by rw [hm5]; exact h5 _))]
  dsimp only; simp only [hm5, hm6]
  by_cases hHeq : s.h = s.d
  · have hz : (s.h - s.d == 0) = true := (u8_sub_eq_zero_iff s.h s.d).mpr hHeq
    simp only [hz, Bool.not_true, Bool.false_eq_true, ite_false]
    rw [show k1 + 6 = (k1 + 5) + 1 from rfl]
    rw [runFuel_step_some _ _ _ _ (step_ld_a_l emitCompactU16 _ (pc0 + 6) (by simp [hh]) rfl (h6 _))]
    dsimp only; simp only [hm7]
    rw [show k1 + 5 = (k1 + 4) + 1 from rfl]
    rw [runFuel_step_some _ _ _ _ (step_cp_e emitCompactU16 _ (pc0 + 7) (by simp [hh]) rfl (h7 _))]
    dsimp only [subFlags]; simp only [hm8]
    rw [show k1 + 4 = (k1 + 3) + 1 from rfl]
    rw [runFuel_step_some _ _ _ _ (step_jr_nc emitCompactU16 _ (pc0 + 8) rel2 (by simp [hh]) rfl (h8 _) (by rw [hm9]; exact h9 _))]
    dsimp only; simp only [hm9, hm10]
    have hnotLe : ¬ s.l < s.e := by
      intro hlt
      apply hge
      have h1 := UInt8.lt_iff_toNat_lt.mp hlt
      show s.h.toNat * 256 + s.l.toNat < s.d.toNat * 256 + s.e.toNat
      rw [hHeq]; omega
    have hcf2 : decide (s.l < s.e) = false := decide_eq_false hnotLe
    simp only [hcf2, Bool.not_false, ite_true]
    exact fail86_ge _ (k1 + 3) (by omega) hf2 hh
  · have hzf : (s.h - s.d == 0) = false := by
      cases h : (s.h - s.d == 0) with
      | false => rfl
      | true => exact absurd ((u8_sub_eq_zero_iff s.h s.d).mp h) hHeq
    simp only [hzf, Bool.not_false, ite_true]
    exact fail86_ge _ (k1 + 6) (by omega) hf1 hh

private theorem from73 (s : CpuState) (k val : Nat)
    (hk : 10 ≤ k) (hpc : s.pc = 73) (hh : s.halted = false) (hlt : s.hl < s.de)
    (hb : s.b.toNat < 64) (hval : val = s.c.toNat + s.b.toNat * 256) :
    let b2 := s.mem s.hl
    let r := runFuel emitCompactU16 k s
    if b2 == 0 || b2.toNat ≥ 4 then
      r.flagC = true ∧ r.bc = 0xFFFF
    else
      r.flagC = false ∧ r.bc = val + b2.toNat * 16384 ∧ r.hl = (s.hl + 1) % 65536 := by
  dsimp only
  obtain ⟨n, rfl⟩ : ∃ n, k = n + 10 := ⟨k - 10, by omega⟩
  have hv1 : s.hl + 1 < 65536 := by have := de_lt_65536 s; omega
  have hset : (s.setHL (s.hl + 1)).hl = s.hl + 1 := setHL_hl_lt s (s.hl + 1) hv1
  have hset_h : (s.setHL (s.hl + 1)).halted = false := by simp [CpuState.setHL, hh]
  rw [show n + 10 = (n + 9) + 1 from rfl]
  rw [runFuel_step_some _ _ _ _ (step_ld_a_hli emitCompactU16 s 73 hh hpc (by cuf 73))]
  dsimp only
  rw [show n + 9 = (n + 8) + 1 from rfl]
  rw [runFuel_step_some _ _ _ _ (step_or_a emitCompactU16 _ 74 (by simp [hset_h]) rfl (by cuf 74))]
  dsimp only
  rw [show n + 8 = (n + 7) + 1 from rfl]
  rw [runFuel_step_some _ _ _ _ (step_jr_z emitCompactU16 _ 75 0x09 (by simp [hset_h]) rfl (by cuf 75) (by cuf 76))]
  dsimp only
  by_cases hz : ((s.mem s.hl) == 0) = true
  · simp only [hz, Bool.true_or, ite_true]
    have hp86 : applyRel (((75 + 1) % 65536 + 1) % 65536) 0x09 = 86 := by decide
    exact fail86_ge _ (n + 7) (by omega) hp86 hset_h
  · have hzf : ((s.mem s.hl) == 0) = false := by
      cases h : ((s.mem s.hl) == 0) <;> simp_all
    simp only [hzf, Bool.false_or, Bool.false_eq_true, ite_false]
    rw [show n + 7 = (n + 6) + 1 from rfl]
    rw [runFuel_step_some _ _ _ _ (step_cp_d8 emitCompactU16 _ 77 0x04 (by simp [hset_h]) rfl (by cuf 77) (by cuf 78))]
    dsimp only [subFlags]
    rw [show n + 6 = (n + 5) + 1 from rfl]
    rw [runFuel_step_some _ _ _ _ (step_jr_nc emitCompactU16 _ 79 0x05 (by simp [hset_h]) rfl (by cuf 79) (by cuf 80))]
    dsimp only
    by_cases hge4 : (s.mem s.hl).toNat ≥ 4
    · have hnotlt : ¬ (s.mem s.hl < (0x04 : UInt8)) := by
        rw [UInt8.lt_iff_toNat_lt]; show ¬ (s.mem s.hl).toNat < 4; omega
      have hcf : decide (s.mem s.hl < (0x04 : UInt8)) = false := decide_eq_false hnotlt
      have hdge : decide ((s.mem s.hl).toNat ≥ 4) = true := decide_eq_true hge4
      simp only [hdge, hcf, Bool.not_false, ite_true]
      have hp86 : applyRel (((79 + 1) % 65536 + 1) % 65536) 0x05 = 86 := by decide
      exact fail86_ge _ (n + 5) (by omega) hp86 hset_h
    · have hlt4 : s.mem s.hl < (0x04 : UInt8) := by
        rw [UInt8.lt_iff_toNat_lt]; show (s.mem s.hl).toNat < 4; omega
      have hct : decide (s.mem s.hl < (0x04 : UInt8)) = true := decide_eq_true hlt4
      have hdge : decide ((s.mem s.hl).toNat ≥ 4) = false := decide_eq_false hge4
      simp only [hdge, hct, Bool.not_true, Bool.false_eq_true, ite_false]
      have hne0 : (s.mem s.hl).toNat ≠ 0 := by
        intro h0
        have he : s.mem s.hl = 0 := UInt8.toNat_inj.mp (by simpa using h0)
        rw [he] at hzf; simp at hzf
      have hb2val : s.mem s.hl = 1 ∨ s.mem s.hl = 2 ∨ s.mem s.hl = 3 := by
        rcases (show (s.mem s.hl).toNat = 1 ∨ (s.mem s.hl).toNat = 2 ∨ (s.mem s.hl).toNat = 3 by omega) with h1 | h2 | h3
        · left; exact UInt8.toNat_inj.mp (by simpa using h1)
        · right; left; exact UInt8.toNat_inj.mp (by simpa using h2)
        · right; right; exact UInt8.toNat_inj.mp (by simpa using h3)
      rcases hb2val with hb2 | hb2 | hb2
      · rw [hb2]
        rw [show n + 5 = (n + 4) + 1 from rfl, runFuel_step_some _ _ _ _ (step_rrca emitCompactU16 _ 81 (by simp [hset_h]) rfl (by cuf 81))]
        dsimp only
        rw [show (((1 : UInt8) >>> 1) ||| (if ((1 : UInt8) &&& 1) != 0 then (0x80 : UInt8) else 0)) = (0x80 : UInt8) by decide]
        rw [show n + 4 = (n + 3) + 1 from rfl, runFuel_step_some _ _ _ _ (step_rrca emitCompactU16 _ 82 (by simp [hset_h]) rfl (by cuf 82))]
        dsimp only
        rw [show (((0x80 : UInt8) >>> 1) ||| (if ((0x80 : UInt8) &&& 1) != 0 then (0x80 : UInt8) else 0)) = (0x40 : UInt8) by decide]
        rw [show n + 3 = (n + 2) + 1 from rfl, runFuel_step_some _ _ _ _ (step_or_b emitCompactU16 _ 83 (by simp [hset_h]) rfl (by cuf 83))]
        dsimp only
        rw [show n + 2 = (n + 1) + 1 from rfl, runFuel_step_some _ _ _ _ (step_ld_b_a emitCompactU16 _ 84 (by simp [hset_h]) rfl (by cuf 84))]
        dsimp only
        rw [runFuel_none emitCompactU16 _ (step_ret emitCompactU16 _ 85 (by simp [hset_h]) rfl (by cuf 85))]
        refine ⟨rfl, ?_, ?_⟩
        · show ((0x40 : UInt8) ||| (s.setHL (s.hl + 1)).b).toNat * 256 + (s.setHL (s.hl + 1)).c.toNat = val + (1 : UInt8).toNat * 16384
          simp only [CpuState.setHL, UInt8.toNat_or]
          have hom : (0x40 : UInt8).toNat ||| s.b.toNat = 64 + s.b.toNat := or_hi2_eq_add 64 s.b.toNat (Or.inl rfl) hb
          rw [hom, hval]; show (64 + s.b.toNat) * 256 + s.c.toNat = s.c.toNat + s.b.toNat * 256 + 1 * 16384; omega
        · exact by show (s.setHL (s.hl + 1)).hl = (s.hl + 1) % 65536; rw [hset, Nat.mod_eq_of_lt hv1]
      · rw [hb2]
        rw [show n + 5 = (n + 4) + 1 from rfl, runFuel_step_some _ _ _ _ (step_rrca emitCompactU16 _ 81 (by simp [hset_h]) rfl (by cuf 81))]
        dsimp only
        rw [show (((2 : UInt8) >>> 1) ||| (if ((2 : UInt8) &&& 1) != 0 then (0x80 : UInt8) else 0)) = (0x01 : UInt8) by decide]
        rw [show n + 4 = (n + 3) + 1 from rfl, runFuel_step_some _ _ _ _ (step_rrca emitCompactU16 _ 82 (by simp [hset_h]) rfl (by cuf 82))]
        dsimp only
        rw [show (((0x01 : UInt8) >>> 1) ||| (if ((0x01 : UInt8) &&& 1) != 0 then (0x80 : UInt8) else 0)) = (0x80 : UInt8) by decide]
        rw [show n + 3 = (n + 2) + 1 from rfl, runFuel_step_some _ _ _ _ (step_or_b emitCompactU16 _ 83 (by simp [hset_h]) rfl (by cuf 83))]
        dsimp only
        rw [show n + 2 = (n + 1) + 1 from rfl, runFuel_step_some _ _ _ _ (step_ld_b_a emitCompactU16 _ 84 (by simp [hset_h]) rfl (by cuf 84))]
        dsimp only
        rw [runFuel_none emitCompactU16 _ (step_ret emitCompactU16 _ 85 (by simp [hset_h]) rfl (by cuf 85))]
        refine ⟨rfl, ?_, ?_⟩
        · show ((0x80 : UInt8) ||| (s.setHL (s.hl + 1)).b).toNat * 256 + (s.setHL (s.hl + 1)).c.toNat = val + (2 : UInt8).toNat * 16384
          simp only [CpuState.setHL, UInt8.toNat_or]
          have hom : (0x80 : UInt8).toNat ||| s.b.toNat = 128 + s.b.toNat := or_hi2_eq_add 128 s.b.toNat (Or.inr (Or.inl rfl)) hb
          rw [hom, hval]; show (128 + s.b.toNat) * 256 + s.c.toNat = s.c.toNat + s.b.toNat * 256 + 2 * 16384; omega
        · exact by show (s.setHL (s.hl + 1)).hl = (s.hl + 1) % 65536; rw [hset, Nat.mod_eq_of_lt hv1]
      · rw [hb2]
        rw [show n + 5 = (n + 4) + 1 from rfl, runFuel_step_some _ _ _ _ (step_rrca emitCompactU16 _ 81 (by simp [hset_h]) rfl (by cuf 81))]
        dsimp only
        rw [show (((3 : UInt8) >>> 1) ||| (if ((3 : UInt8) &&& 1) != 0 then (0x80 : UInt8) else 0)) = (0x81 : UInt8) by decide]
        rw [show n + 4 = (n + 3) + 1 from rfl, runFuel_step_some _ _ _ _ (step_rrca emitCompactU16 _ 82 (by simp [hset_h]) rfl (by cuf 82))]
        dsimp only
        rw [show (((0x81 : UInt8) >>> 1) ||| (if ((0x81 : UInt8) &&& 1) != 0 then (0x80 : UInt8) else 0)) = (0xC0 : UInt8) by decide]
        rw [show n + 3 = (n + 2) + 1 from rfl, runFuel_step_some _ _ _ _ (step_or_b emitCompactU16 _ 83 (by simp [hset_h]) rfl (by cuf 83))]
        dsimp only
        rw [show n + 2 = (n + 1) + 1 from rfl, runFuel_step_some _ _ _ _ (step_ld_b_a emitCompactU16 _ 84 (by simp [hset_h]) rfl (by cuf 84))]
        dsimp only
        rw [runFuel_none emitCompactU16 _ (step_ret emitCompactU16 _ 85 (by simp [hset_h]) rfl (by cuf 85))]
        refine ⟨rfl, ?_, ?_⟩
        · show ((0xC0 : UInt8) ||| (s.setHL (s.hl + 1)).b).toNat * 256 + (s.setHL (s.hl + 1)).c.toNat = val + (3 : UInt8).toNat * 16384
          simp only [CpuState.setHL, UInt8.toNat_or]
          have hom : (0xC0 : UInt8).toNat ||| s.b.toNat = 192 + s.b.toNat := or_hi2_eq_add 192 s.b.toNat (Or.inr (Or.inr rfl)) hb
          rw [hom, hval]; show (192 + s.b.toNat) * 256 + s.c.toNat = s.c.toNat + s.b.toNat * 256 + 3 * 16384; omega
        · exact by show (s.setHL (s.hl + 1)).hl = (s.hl + 1) % 65536; rw [hset, Nat.mod_eq_of_lt hv1]

/-- Helper for `((b1 >>> 1 ||| (if b1 &&& 1 != 0 then 0x80 else 0)) &&& 0x80) ||| c` when `c < 128`. -/
private theorem pack_low_byte (b1 c : UInt8) (hc : c.toNat < 128) :
    (((((b1 >>> 1) ||| (if (b1 &&& 1) != 0 then (0x80 : UInt8) else 0)) &&& 0x80) ||| c).toNat)
      = (if b1.toNat % 2 = 1 then 128 else 0) + c.toNat := by
  rw [UInt8.toNat_or, u8_rrca_and80_toNat b1]
  by_cases hodd : b1.toNat % 2 = 1
  · simp only [hodd, ite_true]
    rw [Nat.or_comm, or_128_eq_add c.toNat hc]; omega
  · simp only [hodd, ite_false, Nat.zero_or, Nat.zero_add]

private theorem from33 (s : CpuState) (k : Nat) (b0 : UInt8)
    (hk : 35 ≤ k) (hpc : s.pc = 33) (hh : s.halted = false)
    (hlt : s.hl < s.de) (hc : s.c = b0 &&& 0x7F) :
    let b1 := s.mem s.hl
    let r := runFuel emitCompactU16 k s
    if b1.toNat < 128 then
      if b1 == 0 then r.flagC = true ∧ r.bc = 0xFFFF
      else r.flagC = false ∧ r.bc = (b0.toNat &&& 0x7F) + b1.toNat * 128 ∧ r.hl = (s.hl + 1) % 65536
    else
      if s.hl + 1 < s.de then
        let b2 := s.mem (s.hl + 1)
        if b2 == 0 || b2.toNat ≥ 4 then r.flagC = true ∧ r.bc = 0xFFFF
        else r.flagC = false ∧ r.bc = (b0.toNat &&& 0x7F) + (b1.toNat &&& 0x7F) * 128 + b2.toNat * 16384 ∧ r.hl = (s.hl + 2) % 65536
      else r.flagC = true ∧ r.bc = 0xFFFF := by
  dsimp only
  obtain ⟨n, rfl⟩ : ∃ n, k = n + 35 := ⟨k - 35, by omega⟩
  have hde := de_lt_65536 s
  have hv1 : s.hl + 1 < 65536 := by omega
  have hset : (s.setHL (s.hl + 1)).hl = s.hl + 1 := setHL_hl_lt s (s.hl + 1) hv1
  have hset_h : (s.setHL (s.hl + 1)).halted = false := by simp [CpuState.setHL, hh]
  have hclt : s.c.toNat < 128 := by rw [hc, u8_and7f_toNat]; omega
  have hcval : s.c.toNat = b0.toNat &&& 0x7F := by
    rw [hc, UInt8.toNat_and]; rfl
  rw [show n + 35 = (n + 34) + 1 from rfl, runFuel_step_some _ _ _ _ (step_ld_a_hli emitCompactU16 s 33 hh hpc (by cuf 33))]
  dsimp only
  rw [show n + 34 = (n + 33) + 1 from rfl, runFuel_step_some _ _ _ _ (step_or_a emitCompactU16 _ 34 (by simp [hset_h]) rfl (by cuf 34))]
  dsimp only
  rw [show n + 33 = (n + 32) + 1 from rfl, runFuel_step_some _ _ _ _ (step_jr_z emitCompactU16 _ 35 0x31 (by simp [hset_h]) rfl (by cuf 35) (by cuf 36))]
  dsimp only
  by_cases hz1 : ((s.mem s.hl) == 0) = true
  · have hlt1 : (s.mem s.hl).toNat < 128 := by
      have he : s.mem s.hl = 0 := beq_iff_eq.mp hz1; rw [he]; decide
    simp only [hz1, hlt1, ite_true]
    have hp86 : applyRel (((35 + 1) % 65536 + 1) % 65536) 0x31 = 86 := by decide
    exact fail86_ge _ (n + 32) (by omega) hp86 hset_h
  · have hzf1 : ((s.mem s.hl) == 0) = false := by
      cases h : ((s.mem s.hl) == 0) <;> simp_all
    simp only [hzf1, Bool.false_eq_true, ite_false]
    rw [show n + 32 = (n + 31) + 1 from rfl, runFuel_step_some _ _ _ _ (step_cb_bit7_a emitCompactU16 _ 37 (by simp [hset_h]) rfl (by cuf 37) (by cuf 38))]
    dsimp only
    rw [show n + 31 = (n + 30) + 1 from rfl, runFuel_step_some _ _ _ _ (step_jr_nz emitCompactU16 _ 39 0x0A (by simp [hset_h]) rfl (by cuf 39) (by cuf 40))]
    dsimp only
    by_cases hlt1 : (s.mem s.hl).toNat < 128
    · have hbit : ((s.mem s.hl &&& 0x80) == 0) = true := (u8_and80_eq_zero_iff _).mpr hlt1
      simp only [hlt1, hbit, Bool.not_true, Bool.false_eq_true, ite_true, ite_false]
      -- 2-byte valid path: pc 41..50
      rw [show n + 30 = (n + 29) + 1 from rfl, runFuel_step_some _ _ _ _ (step_ld_b_a emitCompactU16 _ 41 (by simp [hset_h]) rfl (by cuf 41))]
      dsimp only
      rw [show n + 29 = (n + 28) + 1 from rfl, runFuel_step_some _ _ _ _ (step_rrca emitCompactU16 _ 42 (by simp [hset_h]) rfl (by cuf 42))]
      dsimp only
      rw [show n + 28 = (n + 27) + 1 from rfl, runFuel_step_some _ _ _ _ (step_and_d8 emitCompactU16 _ 43 0x80 (by simp [hset_h]) rfl (by cuf 43) (by cuf 44))]
      dsimp only
      rw [show n + 27 = (n + 26) + 1 from rfl, runFuel_step_some _ _ _ _ (step_or_c emitCompactU16 _ 45 (by simp [hset_h]) rfl (by cuf 45))]
      dsimp only
      rw [show n + 26 = (n + 25) + 1 from rfl, runFuel_step_some _ _ _ _ (step_ld_c_a emitCompactU16 _ 46 (by simp [hset_h]) rfl (by cuf 46))]
      dsimp only
      rw [show n + 25 = (n + 24) + 1 from rfl, runFuel_step_some _ _ _ _ (step_cb_srl_b emitCompactU16 _ 47 (by simp [hset_h]) rfl (by cuf 47) (by cuf 48))]
      dsimp only
      rw [show n + 24 = (n + 23) + 1 from rfl, runFuel_step_some _ _ _ _ (step_or_a emitCompactU16 _ 49 (by simp [hset_h]) rfl (by cuf 49))]
      dsimp only
      rw [runFuel_none emitCompactU16 _ (step_ret emitCompactU16 _ 50 (by simp [hset_h]) rfl (by cuf 50))]
      refine ⟨rfl, ?_, ?_⟩
      · show (s.mem s.hl >>> 1).toNat * 256 +
            (((((s.mem s.hl >>> 1) ||| (if (s.mem s.hl &&& 1) != 0 then (0x80 : UInt8) else 0)) &&& 0x80) ||| (s.setHL (s.hl + 1)).c).toNat)
            = (b0.toNat &&& 0x7F) + (s.mem s.hl).toNat * 128
        simp only [CpuState.setHL]
        rw [u8_shift1_toNat, pack_low_byte (s.mem s.hl) s.c hclt, hcval]
        have hdm := Nat.div_add_mod (s.mem s.hl).toNat 2
        by_cases hodd : (s.mem s.hl).toNat % 2 = 1
        · simp only [hodd, ite_true]; omega
        · simp only [hodd, ite_false]; omega
      · exact by show (s.setHL (s.hl + 1)).hl = (s.hl + 1) % 65536; rw [hset, Nat.mod_eq_of_lt hv1]
    · have hbit : ((s.mem s.hl &&& 0x80) == 0) = false := by
        cases h : ((s.mem s.hl &&& 0x80) == 0) with
        | false => rfl
        | true => exact absurd ((u8_and80_eq_zero_iff _).mp h) hlt1
      simp only [hlt1, hbit, Bool.not_false, ite_false, ite_true]
      have hpc51 : applyRel (((39 + 1) % 65536 + 1) % 65536) 0x0A = 51 := by decide
      simp only [hpc51]
      -- 3-byte prep: pc 51..62 -> pc 63
      rw [show n + 30 = (n + 29) + 1 from rfl, runFuel_step_some _ _ _ _ (step_ld_b_a emitCompactU16 _ 51 (by simp [hset_h]) rfl (by cuf 51))]
      dsimp only
      rw [show n + 29 = (n + 28) + 1 from rfl, runFuel_step_some _ _ _ _ (step_rrca emitCompactU16 _ 52 (by simp [hset_h]) rfl (by cuf 52))]
      dsimp only
      rw [show n + 28 = (n + 27) + 1 from rfl, runFuel_step_some _ _ _ _ (step_and_d8 emitCompactU16 _ 53 0x80 (by simp [hset_h]) rfl (by cuf 53) (by cuf 54))]
      dsimp only
      rw [show n + 27 = (n + 26) + 1 from rfl, runFuel_step_some _ _ _ _ (step_or_c emitCompactU16 _ 55 (by simp [hset_h]) rfl (by cuf 55))]
      dsimp only
      rw [show n + 26 = (n + 25) + 1 from rfl, runFuel_step_some _ _ _ _ (step_ld_c_a emitCompactU16 _ 56 (by simp [hset_h]) rfl (by cuf 56))]
      dsimp only
      rw [show n + 25 = (n + 24) + 1 from rfl, runFuel_step_some _ _ _ _ (step_ld_a_b emitCompactU16 _ 57 (by simp [hset_h]) rfl (by cuf 57))]
      dsimp only
      rw [show n + 24 = (n + 23) + 1 from rfl, runFuel_step_some _ _ _ _ (step_and_d8 emitCompactU16 _ 58 0x7F (by simp [hset_h]) rfl (by cuf 58) (by cuf 59))]
      dsimp only
      rw [show n + 23 = (n + 22) + 1 from rfl, runFuel_step_some _ _ _ _ (step_cb_srl_a emitCompactU16 _ 60 (by simp [hset_h]) rfl (by cuf 60) (by cuf 61))]
      dsimp only
      rw [show n + 22 = (n + 21) + 1 from rfl, runFuel_step_some _ _ _ _ (step_ld_b_a emitCompactU16 _ 62 (by simp [hset_h]) rfl (by cuf 62))]
      dsimp only
      -- Now at pc = 63, fuel = n + 21 >= 21, hl = s.hl + 1, de = s.de
      by_cases hlt2 : s.hl + 1 < s.de
      · simp only [hlt2, ite_true]
        refine bounds_ok _ 63 (n + 21) 0x11 0x0D rfl (by simp [hset_h]) (by show (s.setHL (s.hl + 1)).hl < (s.setHL (s.hl + 1)).de; rw [hset]; exact hlt2) (by omega) (by decide)
          (fun _ => by cuf 63) (fun _ => by cuf 64) (fun _ => by cuf 65) (fun _ => by cuf 66) (fun _ => by cuf 67)
          (fun _ => by cuf 68) (fun _ => by cuf 69) (fun _ => by cuf 70) (fun _ => by cuf 71) (fun _ => by cuf 72)
          (by decide)
          (fun r => if (s.mem (s.hl + 1) == 0 || decide ((s.mem (s.hl + 1)).toNat ≥ 4)) = true
            then r.flagC = true ∧ r.bc = 0xFFFF
            else r.flagC = false ∧ r.bc = (b0.toNat &&& 0x7F) + ((s.mem s.hl).toNat &&& 0x7F) * 128 + (s.mem (s.hl + 1)).toNat * 16384 ∧ r.hl = (s.hl + 2) % 65536) ?_
        intro s' m hm hpc' hh' hb' hc' hd' he' hh_eq hl_eq hmem'
        have hs'_hl : s'.hl = s.hl + 1 := by
          show s'.h.toNat * 256 + s'.l.toNat = s.hl + 1
          rw [hh_eq, hl_eq]; exact hset
        have hs'_de : s'.de = s.de := by
          show s'.d.toNat * 256 + s'.e.toNat = s.d.toNat * 256 + s.e.toNat
          rw [hd', he']; simp [CpuState.setHL]
        have hs'_b_lt : s'.b.toNat < 64 := by
          rw [hb', u8_shift1_toNat, u8_and7f_toNat]; omega
        have hs'_val : (b0.toNat &&& 0x7F) + (s.mem s.hl).toNat % 128 * 128 = s'.c.toNat + s'.b.toNat * 256 := by
          rw [hc', hb', u8_shift1_toNat, u8_and7f_toNat]
          simp only [CpuState.setHL]
          rw [pack_low_byte (s.mem s.hl) s.c hclt, hcval]
          have hdm := Nat.div_add_mod ((s.mem s.hl).toNat % 128) 2
          have hmod2 : (s.mem s.hl).toNat % 2 = ((s.mem s.hl).toNat % 128) % 2 := by omega
          by_cases hodd : (s.mem s.hl).toNat % 2 = 1
          · simp only [hodd, ite_true]; omega
          · simp only [hodd, ite_false]; omega
        have hres := from73 s' m ((b0.toNat &&& 0x7F) + ((s.mem s.hl).toNat &&& 0x7F) * 128)
          (by omega) hpc' hh' (by rw [hs'_hl, hs'_de]; exact hlt2) hs'_b_lt
          (by rw [Nat.and_two_pow_sub_one_eq_mod (s.mem s.hl).toNat 7]; exact hs'_val)
        have hmem_eq : s'.mem s'.hl = s.mem (s.hl + 1) := by rw [hmem', hs'_hl]; simp [CpuState.setHL]
        have hhl2 : (s'.hl + 1) % 65536 = (s.hl + 2) % 65536 := by rw [hs'_hl]
        simpa [hmem_eq, hhl2] using hres
      · simp only [hlt2, ite_false]
        exact bounds_fail _ 63 (n + 21) 0x11 0x0D rfl (by simp [hset_h]) (by show ¬ (s.setHL (s.hl + 1)).hl < (s.setHL (s.hl + 1)).de; rw [hset]; exact hlt2) (by omega) (by decide)
          (fun _ => by cuf 63) (fun _ => by cuf 64) (fun _ => by cuf 65) (fun _ => by cuf 66) (fun _ => by cuf 67)
          (fun _ => by cuf 68) (fun _ => by cuf 69) (fun _ => by cuf 70) (fun _ => by cuf 71) (fun _ => by cuf 72)
          (by decide) (by decide)

theorem compactU16_rom_bytes_correct
    (h l d e : UInt8) (mem : Nat → UInt8) :
    let s0 : CpuState := { h := h, l := l, d := d, e := e, mem := mem }
    let r := runFuel emitCompactU16 64 s0
    match decodeCompactU16 (availBytesAt mem s0.hl s0.de) with
    | some (val, consumed) =>
      r.flagC = false ∧ r.bc = val ∧ r.hl = (s0.hl + consumed) % 65536
    | none =>
      r.flagC = true ∧ r.bc = 0xFFFF := by
  dsimp only
  let s0 : CpuState := { h := h, l := l, d := d, e := e, mem := mem }
  have hde : s0.de < 65536 := de_lt_65536 s0
  by_cases hlt0 : s0.hl < s0.de
  · refine bounds_ok s0 0 64 0x50 0x4C rfl rfl hlt0 (by omega) (by decide)
      (fun _ => by cuf 0) (fun _ => by cuf 1) (fun _ => by cuf 2) (fun _ => by cuf 3) (fun _ => by cuf 4)
      (fun _ => by cuf 5) (fun _ => by cuf 6) (fun _ => by cuf 7) (fun _ => by cuf 8) (fun _ => by cuf 9)
      (by decide)
      (fun r => match decodeCompactU16 (availBytesAt mem s0.hl s0.de) with
        | some (val, consumed) => r.flagC = false ∧ r.bc = val ∧ r.hl = (s0.hl + consumed) % 65536
        | none => r.flagC = true ∧ r.bc = 0xFFFF) ?_
    intro s1 m1 hm1 hpc1 hh1 _ _ hd1 he1 hh1_eq hl1_eq hmem1
    have hs1_hl : s1.hl = s0.hl := by show s1.h.toNat * 256 + s1.l.toNat = s0.h.toNat * 256 + s0.l.toNat; rw [hh1_eq, hl1_eq]
    have hs1_de : s1.de = s0.de := by show s1.d.toNat * 256 + s1.e.toNat = s0.d.toNat * 256 + s0.e.toNat; rw [hd1, he1]
    have hv1 : s0.hl + 1 < 65536 := by omega
    have hset1 : (s1.setHL (s1.hl + 1)).hl = s0.hl + 1 := by rw [hs1_hl]; exact setHL_hl_lt s1 (s0.hl + 1) hv1
    have hset1_h : (s1.setHL (s1.hl + 1)).halted = false := by simp [CpuState.setHL, hh1]
    obtain ⟨m2, rfl⟩ : ∃ m2, m1 = m2 + 50 := ⟨m1 - 50, by omega⟩
    rw [show m2 + 50 = (m2 + 49) + 1 from rfl, runFuel_step_some _ _ _ _ (step_ld_a_hli emitCompactU16 s1 10 hh1 hpc1 (by cuf 10))]
    dsimp only
    rw [show m2 + 49 = (m2 + 48) + 1 from rfl, runFuel_step_some _ _ _ _ (step_cb_bit7_a emitCompactU16 _ 11 (by simp [hset1_h]) rfl (by cuf 11) (by cuf 12))]
    dsimp only
    rw [show m2 + 48 = (m2 + 47) + 1 from rfl, runFuel_step_some _ _ _ _ (step_jr_nz emitCompactU16 _ 13 0x05 (by simp [hset1_h]) rfl (by cuf 13) (by cuf 14))]
    dsimp only
    have hb0_eq : s1.mem s1.hl = mem s0.hl := by rw [hmem1, hs1_hl]
    by_cases hltb0 : (mem s0.hl).toNat < 128
    · -- 1-byte valid path: pc 15..19
      obtain ⟨rest, hAv⟩ := avail_cons mem s0.hl s0.de hlt0 hde
      rw [hAv]
      have hbit0 : ((s1.mem s1.hl &&& 0x80) == 0) = true := by rw [hb0_eq]; exact (u8_and80_eq_zero_iff _).mpr hltb0
      simp only [hbit0, Bool.not_true, Bool.false_eq_true, ite_false, decodeCompactU16, hltb0, ite_true]
      rw [show m2 + 47 = (m2 + 46) + 1 from rfl, runFuel_step_some _ _ _ _ (step_ld_c_a emitCompactU16 _ 15 (by simp [hset1_h]) rfl (by cuf 15))]
      dsimp only
      rw [show m2 + 46 = (m2 + 45) + 1 from rfl, runFuel_step_some _ _ _ _ (step_ld_b_d8 emitCompactU16 _ 16 0x00 (by simp [hset1_h]) rfl (by cuf 16) (by cuf 17))]
      dsimp only
      rw [show m2 + 45 = (m2 + 44) + 1 from rfl, runFuel_step_some _ _ _ _ (step_or_a emitCompactU16 _ 18 (by simp [hset1_h]) rfl (by cuf 18))]
      dsimp only
      rw [runFuel_none emitCompactU16 _ (step_ret emitCompactU16 _ 19 (by simp [hset1_h]) rfl (by cuf 19))]
      refine ⟨rfl, ?_, ?_⟩
      · show (0 : UInt8).toNat * 256 + (s1.mem s1.hl).toNat = (mem s0.hl).toNat
        rw [hb0_eq]; simp
      · show (s1.setHL (s1.hl + 1)).hl = (s0.hl + 1) % 65536
        rw [hset1, Nat.mod_eq_of_lt hv1]
    · -- b0 >= 128: pc 20..22 -> pc 23
      have hbit0 : ((s1.mem s1.hl &&& 0x80) == 0) = false := by
        rw [hb0_eq]
        cases h : ((mem s0.hl &&& 0x80) == 0) with
        | false => rfl
        | true => exact absurd ((u8_and80_eq_zero_iff _).mp h) hltb0
      simp only [hbit0, Bool.not_false, ite_true]
      have hpc20 : applyRel (((13 + 1) % 65536 + 1) % 65536) 0x05 = 20 := by decide
      simp only [hpc20]
      rw [show m2 + 47 = (m2 + 46) + 1 from rfl, runFuel_step_some _ _ _ _ (step_and_d8 emitCompactU16 _ 20 0x7F (by simp [hset1_h]) rfl (by cuf 20) (by cuf 21))]
      dsimp only
      rw [show m2 + 46 = (m2 + 45) + 1 from rfl, runFuel_step_some _ _ _ _ (step_ld_c_a emitCompactU16 _ 22 (by simp [hset1_h]) rfl (by cuf 22))]
      dsimp only
      -- Now at pc = 23, fuel = m2 + 45 >= 45
      have hde1 : (s1.setHL (s1.hl + 1)).de = s0.de := by
        show (s1.setHL (s1.hl + 1)).d.toNat * 256 + (s1.setHL (s1.hl + 1)).e.toNat = s0.de
        simp only [CpuState.setHL]; exact hs1_de
      by_cases hlt1 : s0.hl + 1 < s0.de
      · refine bounds_ok _ 23 (m2 + 45) 0x39 0x35 rfl (by simp [hset1_h]) (by show (s1.setHL (s1.hl + 1)).hl < (s1.setHL (s1.hl + 1)).de; rw [hset1, hde1]; exact hlt1) (by omega) (by decide)
          (fun _ => by cuf 23) (fun _ => by cuf 24) (fun _ => by cuf 25) (fun _ => by cuf 26) (fun _ => by cuf 27)
          (fun _ => by cuf 28) (fun _ => by cuf 29) (fun _ => by cuf 30) (fun _ => by cuf 31) (fun _ => by cuf 32)
          (by decide)
          (fun r => match decodeCompactU16 (availBytesAt mem s0.hl s0.de) with
            | some (val, consumed) => r.flagC = false ∧ r.bc = val ∧ r.hl = (s0.hl + consumed) % 65536
            | none => r.flagC = true ∧ r.bc = 0xFFFF) ?_
        intro s2 m3 hm3 hpc2 hh2 _ hc2 hd2 he2 hh2_eq hl2_eq hmem2
        have hs2_hl : s2.hl = s0.hl + 1 := by
          show s2.h.toNat * 256 + s2.l.toNat = s0.hl + 1
          rw [hh2_eq, hl2_eq]; exact hset1
        have hs2_de : s2.de = s0.de := by
          show s2.d.toNat * 256 + s2.e.toNat = s0.de
          rw [hd2, he2]; simp [CpuState.setHL]; exact hs1_de
        have hmem2_eq : s2.mem = mem := by
          rw [hmem2]; show (s1.setHL (s1.hl + 1)).mem = s0.mem; simp [CpuState.setHL, hmem1]
        have h33 := from33 s2 m3 (mem s0.hl) (by omega) hpc2 hh2 (by rw [hs2_hl, hs2_de]; exact hlt1) (by rw [hc2, hb0_eq])
        simp only [hmem2_eq, hs2_hl, hs2_de] at h33
        by_cases hltb1 : (mem (s0.hl + 1)).toNat < 128
        · obtain ⟨rest2, hAv2⟩ := avail_ge_two mem s0.hl s0.de hlt1 hde
          rw [hAv2]
          simp only [decodeCompactU16, hltb0, hltb1, ite_false, ite_true] at h33 ⊢
          by_cases hz1 : (mem (s0.hl + 1) == 0) = true
          · simpa [hz1] using h33
          · have hzf1 : (mem (s0.hl + 1) == 0) = false := by cases h : (mem (s0.hl + 1) == 0) <;> simp_all
            simpa [hzf1, Nat.add_assoc] using h33
        · by_cases hlt2 : s0.hl + 2 < s0.de
          · rw [avail_exact_three mem s0.hl s0.de hlt2 hde]
            have hlt1_2 : s0.hl + 1 + 1 < s0.de := by omega
            simp only [decodeCompactU16, hltb0, hltb1, hlt1_2, ite_false, ite_true] at h33 ⊢
            by_cases hbad2 : (mem (s0.hl + 2) == 0 || decide ((mem (s0.hl + 2)).toNat ≥ 4)) = true
            · simpa [hbad2, Nat.add_assoc] using h33
            · have hgood2 : (mem (s0.hl + 2) == 0 || decide ((mem (s0.hl + 2)).toNat ≥ 4)) = false := by
                cases h : (mem (s0.hl + 2) == 0 || decide ((mem (s0.hl + 2)).toNat ≥ 4)) with
                | false => rfl
                | true => exact absurd h hbad2
              simpa [hgood2, Nat.add_assoc] using h33
          · rw [avail_exact_two mem s0.hl s0.de hlt1 (by omega) hde]
            have hnot1_2 : ¬ (s0.hl + 1 + 1 < s0.de) := by omega
            simp only [decodeCompactU16, hltb0, hltb1, hnot1_2, ite_false] at h33 ⊢
            exact h33
      · -- Only 1 byte available, b0 >= 128 -> decodeCompactU16 [b0] = none, ROM fails at bounds2
        rw [avail_exact_one mem s0.hl s0.de hlt0 (by omega) hde]
        simp only [decodeCompactU16, hltb0, ite_false]
        exact bounds_fail _ 23 (m2 + 45) 0x39 0x35 rfl (by simp [hset1_h]) (by show ¬ (s1.setHL (s1.hl + 1)).hl < (s1.setHL (s1.hl + 1)).de; rw [hset1, hde1]; exact hlt1) (by omega) (by decide)
          (fun _ => by cuf 23) (fun _ => by cuf 24) (fun _ => by cuf 25) (fun _ => by cuf 26) (fun _ => by cuf 27)
          (fun _ => by cuf 28) (fun _ => by cuf 29) (fun _ => by cuf 30) (fun _ => by cuf 31) (fun _ => by cuf 32)
          (by decide) (by decide)
  · -- Empty input: hl >= de -> decodeCompactU16 [] = none, ROM fails at bounds1
    rw [avail_empty mem s0.hl s0.de hlt0]
    simp only [decodeCompactU16]
    exact bounds_fail s0 0 64 0x50 0x4C rfl rfl hlt0 (by omega) (by decide)
      (fun _ => by cuf 0) (fun _ => by cuf 1) (fun _ => by cuf 2) (fun _ => by cuf 3) (fun _ => by cuf 4)
      (fun _ => by cuf 5) (fun _ => by cuf 6) (fun _ => by cuf 7) (fun _ => by cuf 8) (fun _ => by cuf 9)
      (by decide) (by decide)

end LeanGB.ProofsCompactU16
