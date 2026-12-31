import LeanGB.SolanaTx

namespace LeanGB.ProofsTrailing

open LeanGB.SolanaTx

/-! ## ByteArray `push` lemmas -/

theorem push_size (data : ByteArray) (b : UInt8) : (data.push b).size = data.size + 1 :=
  ByteArray.size_push

theorem push_get! (data : ByteArray) (b : UInt8) (i : Nat) (hi : i < data.size) :
    (data.push b).get! i = data.get! i := by
  have h' : i < data.data.size := hi
  simp only [ByteArray.get!, ByteArray.data_push]
  rw [Array.getElem!_eq_getD (xs := data.data.push b), Array.getElem!_eq_getD (xs := data.data)]
  rw [Array.getD_eq_getD_getElem?, Array.getD_eq_getD_getElem?]
  simp only [Array.getElem?_push]
  have hs : data.size = data.data.size := rfl
  have hne : i ≠ data.size := by omega
  simp [hne, Array.getElem?_eq_getElem h']

theorem push_get!_self (data : ByteArray) (b : UInt8) :
    (data.push b).get! data.size = b := by
  simp only [ByteArray.get!, ByteArray.data_push]
  rw [Array.getElem!_eq_getD (xs := data.data.push b)]
  rw [Array.getD_eq_getD_getElem?]
  simp only [Array.getElem?_push]
  have hs : data.size = data.data.size := rfl
  rw [hs]
  simp

/-! ## Compact-u16 decoding ignores trailing bytes -/

theorem decodeCompactU16_append (xs ys : List UInt8) (v k : Nat)
    (h : decodeCompactU16 xs = some (v, k)) :
    decodeCompactU16 (xs ++ ys) = some (v, k) := by
  cases xs with
  | nil => simp [decodeCompactU16] at h
  | cons b0 rest =>
    cases rest with
    | nil =>
      simp only [List.cons_append, List.nil_append]
      simp only [decodeCompactU16] at h ⊢
      by_cases h0 : b0.toNat < 0x80
      · simp only [h0, ite_true] at h ⊢; exact h
      · simp only [h0, ite_false] at h; simp at h
    | cons b1 rest2 =>
      cases rest2 with
      | nil =>
        simp only [List.cons_append, List.nil_append]
        simp only [decodeCompactU16] at h ⊢
        by_cases h0 : b0.toNat < 0x80
        · simp only [h0, ite_true] at h ⊢; exact h
        · simp only [h0, ite_false] at h ⊢
          by_cases h1 : b1.toNat < 0x80
          · simp only [h1, ite_true] at h ⊢
            by_cases hz : b1 == 0
            · simp [hz] at h
            · simp only [hz] at h ⊢; exact h
          · simp only [h1, ite_false] at h; simp at h
      | cons b2 rest3 =>
        simp only [List.cons_append]
        simp only [decodeCompactU16] at h ⊢
        by_cases h0 : b0.toNat < 0x80
        · simp only [h0, ite_true] at h ⊢; exact h
        · simp only [h0, ite_false] at h ⊢
          by_cases h1 : b1.toNat < 0x80
          · simp only [h1, ite_true] at h ⊢
            by_cases hz : b1 == 0
            · simp [hz] at h
            · simp only [hz] at h ⊢; exact h
          · simp only [h1, ite_false] at h ⊢
            by_cases h2 : (b2 == 0 || decide (b2.toNat ≥ 4)) = true
            · simp [h2] at h
            · simp only [h2] at h ⊢; exact h

/-! ## Bounds-checked cursor advance -/

theorem checkedAdvance_mono (pos len endOff endOff' : Nat) (hle : endOff ≤ endOff')
    (h : checkedAdvance pos len endOff = some k) :
    checkedAdvance pos len endOff' = some k := by
  unfold checkedAdvance at h ⊢
  by_cases hb : (decide (pos + len ≤ 65535) && decide (pos + len ≤ endOff)) = true
  · have hb2 : (decide (pos + len ≤ 65535) && decide (pos + len ≤ endOff')) = true := by
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hb ⊢
      exact ⟨hb.1, Nat.le_trans hb.2 hle⟩
    simp only [hb, hb2] at h ⊢
    simpa using h
  · simp [hb] at h

/-! ## Reader prefix-invariance -/

theorem readSlice_push (data : ByteArray) (extra : UInt8) (off len : Nat) (xs : List UInt8)
    (h : readSlice data off len = some xs) :
    readSlice (data.push extra) off len = some xs := by
  unfold readSlice at h ⊢
  by_cases hle : off + len ≤ data.size
  · have hle' : off + len ≤ (data.push extra).size := by rw [push_size]; omega
    simp only [hle, hle', ite_true] at h ⊢
    have hm : (List.range len).map (fun i => (data.push extra).get! (off + i))
        = (List.range len).map (fun i => data.get! (off + i)) := by
      apply List.map_congr_left
      intro i hi
      rw [List.mem_range] at hi
      exact push_get! data extra (off + i) (by omega)
    rw [hm]
    exact h
  · simp [hle] at h

theorem readSliceEq_push (data : ByteArray) (extra : UInt8) (off : Nat) (target : ByteArray)
    (h : readSliceEq data off target = true) :
    readSliceEq (data.push extra) off target = true := by
  unfold readSliceEq at h ⊢
  by_cases hle : off + target.size ≤ data.size
  · have hle' : off + target.size ≤ (data.push extra).size := by rw [push_size]; omega
    simp only [hle, hle', ite_true] at h ⊢
    rw [List.all_eq_true] at h ⊢
    intro x hx
    rw [List.mem_range] at hx
    rw [push_get! data extra (off + x) (by omega)]
    exact h x (by rw [List.mem_range]; exact hx)
  · simp [hle] at h

theorem readCompactAt_push (data : ByteArray) (extra : UInt8) (off v k : Nat)
    (h : readCompactAt data off = some (v, k)) :
    readCompactAt (data.push extra) off = some (v, k) := by
  unfold readCompactAt at h ⊢
  have hoff : off < data.size := by
    by_cases hlt : off < data.size
    · exact hlt
    · simp [hlt] at h
  have hoff' : off < (data.push extra).size := by rw [push_size]; omega
  simp only [hoff, hoff', ite_true] at h ⊢
  by_cases h3 : 3 ≤ data.size - off
  · have ha : min 3 (data.size - off) = 3 := by omega
    have ha' : min 3 ((data.push extra).size - off) = 3 := by rw [push_size]; omega
    rw [ha] at h
    rw [ha']
    have hm : List.map (fun i => (data.push extra).get! (off + i)) (List.range 3)
        = List.map (fun i => data.get! (off + i)) (List.range 3) := by
      apply List.map_congr_left
      intro i hi
      rw [List.mem_range] at hi
      exact push_get! data extra (off + i) (by omega)
    rw [hm]
    exact h
  · have ha : min 3 (data.size - off) = data.size - off := by omega
    have ha' : min 3 ((data.push extra).size - off) = data.size + 1 - off := by
      rw [push_size]; omega
    have hbytes' : (List.range (data.size + 1 - off)).map
          (fun i => (data.push extra).get! (off + i))
        = (List.range (data.size - off)).map (fun i => data.get! (off + i)) ++ [extra] := by
      have hsucc : data.size + 1 - off = (data.size - off) + 1 := by omega
      rw [hsucc, List.range_succ, List.map_append]
      simp only [List.map_singleton]
      congr 1
      · apply List.map_congr_left
        intro i hi
        rw [List.mem_range] at hi
        exact push_get! data extra (off + i) (by omega)
      · congr 1
        rw [show off + (data.size - off) = data.size from by omega]
        exact push_get!_self data extra
    rw [ha']
    rw [hbytes']
    rw [ha] at h
    exact decodeCompactU16_append _ _ v k h

theorem readU16LE_eq (data : ByteArray) (extra : UInt8) (off : Nat)
    (h : off + 2 ≤ data.size) :
    readU16LE (data.push extra) off = readU16LE data off := by
  unfold readU16LE
  have h' : off + 2 ≤ (data.push extra).size := by rw [push_size]; omega
  simp only [h, h', ite_true]
  rw [push_get! data extra off (by omega), push_get! data extra (off + 1) (by omega)]

theorem readU16LE_push (data : ByteArray) (extra : UInt8) (off v : Nat)
    (h : readU16LE data off = some v) :
    readU16LE (data.push extra) off = some v := by
  have hle : off + 2 ≤ data.size := by
    by_cases hlt : off + 2 ≤ data.size
    · exact hlt
    · simp [readU16LE, hlt] at h
  rw [readU16LE_eq data extra off hle]
  exact h

theorem readU32LE_eq (data : ByteArray) (extra : UInt8) (off : Nat)
    (h : off + 4 ≤ data.size) :
    readU32LE (data.push extra) off = readU32LE data off := by
  unfold readU32LE
  have h' : off + 4 ≤ (data.push extra).size := by rw [push_size]; omega
  simp only [h, h', ite_true]
  rw [push_get! data extra off (by omega), push_get! data extra (off + 1) (by omega),
      push_get! data extra (off + 2) (by omega), push_get! data extra (off + 3) (by omega)]

theorem readU32LE_push (data : ByteArray) (extra : UInt8) (off : Nat) (v : UInt32)
    (h : readU32LE data off = some v) :
    readU32LE (data.push extra) off = some v := by
  have hle : off + 4 ≤ data.size := by
    by_cases hlt : off + 4 ≤ data.size
    · exact hlt
    · simp [readU32LE, hlt] at h
  rw [readU32LE_eq data extra off hle]
  exact h

theorem readU64LE_eq (data : ByteArray) (extra : UInt8) (off : Nat)
    (h : off + 8 ≤ data.size) :
    readU64LE (data.push extra) off = readU64LE data off := by
  unfold readU64LE
  have h' : off + 8 ≤ (data.push extra).size := by rw [push_size]; omega
  simp only [h, h', ite_true, Nat.add_zero]
  rw [push_get! data extra off (by omega), push_get! data extra (off + 1) (by omega),
      push_get! data extra (off + 2) (by omega), push_get! data extra (off + 3) (by omega),
      push_get! data extra (off + 4) (by omega), push_get! data extra (off + 5) (by omega),
      push_get! data extra (off + 6) (by omega), push_get! data extra (off + 7) (by omega)]

theorem readU64LE_push (data : ByteArray) (extra : UInt8) (off : Nat) (v : UInt64)
    (h : readU64LE data off = some v) :
    readU64LE (data.push extra) off = some v := by
  have hle : off + 8 ≤ data.size := by
    by_cases hlt : off + 8 ≤ data.size
    · exact hlt
    · simp [readU64LE, hlt] at h
  rw [readU64LE_eq data extra off hle]
  exact h

/-! ## Instruction classification, amounts, summaries, addresses -/

theorem classifyIxKind_push (progId : List UInt8) (data : ByteArray) (extra : UInt8)
    (dataOff dLen : Nat) (hd : dataOff + dLen ≤ data.size) :
    classifyIxKind progId (data.push extra) dataOff dLen =
      classifyIxKind progId data dataOff dLen := by
  unfold classifyIxKind
  by_cases hsys : progId == systemProgramId
  · simp only [hsys, ite_true]
    by_cases h4 : dLen < 4
    · simp [h4]
    · simp only [h4, ite_false]
      have hb : dataOff + 4 ≤ data.size := by omega
      rw [readU32LE_eq data extra dataOff hb]
  · simp only [hsys, Bool.false_eq_true, ite_false]
    by_cases hspl : (progId == splTokenProgramId || progId == token2022ProgramId)
    · simp only [hspl, ite_true]
      by_cases hc : decide (dLen ≥ 1) && decide (dataOff < data.size)
      · have hc' : (decide (dLen ≥ 1) && decide (dataOff < (data.push extra).size)) = true := by
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hc ⊢
          refine ⟨hc.1, ?_⟩
          rw [push_size]; omega
        simp only [hc, hc', ite_true]
        have hlt : dataOff < data.size := by
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hc; exact hc.2
        rw [push_get! data extra dataOff hlt]
      · have hc' : ¬ ((decide (dLen ≥ 1) && decide (dataOff < (data.push extra).size)) = true) := by
          intro hcontra
          apply hc
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hcontra ⊢
          refine ⟨hcontra.1, ?_⟩
          rw [push_size] at hcontra; omega
        simp only [hc, hc', Bool.false_eq_true, ite_false]
    · simp only [hspl, Bool.false_eq_true, ite_false]
      by_cases hcb : progId == computeBudgetProgramId
      · simp only [hcb, ite_true]
        by_cases hc : decide (dLen ≥ 1) && decide (dataOff < data.size)
        · have hc' : (decide (dLen ≥ 1) && decide (dataOff < (data.push extra).size)) = true := by
            simp only [Bool.and_eq_true, decide_eq_true_eq] at hc ⊢
            refine ⟨hc.1, ?_⟩
            rw [push_size]; omega
          simp only [hc, hc', ite_true]
          have hlt : dataOff < data.size := by
            simp only [Bool.and_eq_true, decide_eq_true_eq] at hc; exact hc.2
          rw [push_get! data extra dataOff hlt]
        · have hc' : ¬ ((decide (dLen ≥ 1) && decide (dataOff < (data.push extra).size)) = true) := by
            intro hcontra
            apply hc
            simp only [Bool.and_eq_true, decide_eq_true_eq] at hcontra ⊢
            refine ⟨hcontra.1, ?_⟩
            rw [push_size] at hcontra; omega
          simp only [hc, hc', Bool.false_eq_true, ite_false]
      · simp only [hcb, Bool.false_eq_true, ite_false]

theorem ixAmount_push (kind : IxKind) (data : ByteArray) (extra : UInt8)
    (dataOff dLen : Nat) (hd : dataOff + dLen ≤ data.size) :
    ixAmount kind (data.push extra) dataOff dLen =
      ixAmount kind data dataOff dLen := by
  unfold ixAmount
  split <;> try rfl
  · by_cases h12 : dLen ≥ 12
    · have hb : dataOff + 4 + 8 ≤ data.size := by omega
      simp only [h12, ite_true]
      rw [readU64LE_eq data extra (dataOff + 4) hb]
    · simp [h12]
  all_goals
    by_cases h9 : dLen ≥ 9
    · have hb : dataOff + 1 + 8 ≤ data.size := by omega
      simp only [h9, ite_true]
      rw [readU64LE_eq data extra (dataOff + 1) hb]
    · simp [h9]

theorem summarizeIx_push (ixIndex progIdx : UInt8) (progId : List UInt8)
    (acctIdxs : List UInt8) (data : ByteArray) (extra : UInt8) (dataOff dLen : Nat)
    (numReqSigs numRoSigned numRoUnsigned numStaticKeys : Nat)
    (hd : dataOff + dLen ≤ data.size) :
    summarizeIx ixIndex progIdx progId acctIdxs (data.push extra) dataOff dLen
        numReqSigs numRoSigned numRoUnsigned numStaticKeys =
      summarizeIx ixIndex progIdx progId acctIdxs data dataOff dLen
        numReqSigs numRoSigned numRoUnsigned numStaticKeys := by
  unfold summarizeIx
  have hprev : (List.range (min dLen 8)).map (fun j =>
        if dataOff + j < (data.push extra).size then (data.push extra).get! (dataOff + j) else 0)
      = (List.range (min dLen 8)).map (fun j =>
        if dataOff + j < data.size then data.get! (dataOff + j) else 0) := by
    apply List.map_congr_left
    intro j hj
    rw [List.mem_range] at hj
    have hlt : dataOff + j < data.size := by omega
    have hlt' : dataOff + j < (data.push extra).size := by rw [push_size]; omega
    simp only [hlt, hlt', ite_true]
    exact push_get! data extra (dataOff + j) hlt
  rw [classifyIxKind_push progId data extra dataOff dLen hd]
  rw [hprev]
  dsimp only
  rw [ixAmount_push (classifyIxKind progId data dataOff dLen) data extra dataOff dLen hd]

theorem ixToAddr8_push (data : ByteArray) (extra : UInt8) (keysOff numStaticKeys : Nat)
    (s : IxSummary) (hb : keysOff + numStaticKeys * 32 ≤ data.size) :
    ixToAddr8 (data.push extra) keysOff numStaticKeys s =
      ixToAddr8 data keysOff numStaticKeys s := by
  unfold ixToAddr8
  cases s.acctIdxs with
  | nil => rfl
  | cons a rest =>
    cases rest with
    | nil => rfl
    | cons toIdx rest2 =>
      by_cases h : toIdx.toNat < numStaticKeys
      · have hle : keysOff + toIdx.toNat * 32 + 8 ≤ data.size := by
          have h1 : toIdx.toNat + 1 ≤ numStaticKeys := by omega
          have h2 : toIdx.toNat * 32 + 8 ≤ numStaticKeys * 32 := by
            have hmul : (toIdx.toNat + 1) * 32 ≤ numStaticKeys * 32 :=
              Nat.mul_le_mul_right 32 h1
            rw [Nat.succ_mul] at hmul
            omega
          omega
        simp only [h, ite_true]
        have hsome : readSlice data (keysOff + toIdx.toNat * 32) 8 =
            some ((List.range 8).map (fun i => data.get! (keysOff + toIdx.toNat * 32 + i))) := by
          unfold readSlice; simp [hle]
        rw [readSlice_push data extra (keysOff + toIdx.toNat * 32) 8 _ hsome, hsome]
      · simp only [h, ite_false]

theorem buildParsedTx_push (ver : TxVersion) (numReqSigs numRoSigned numRoUnsigned : UInt8)
    (numStaticKeys numAltKeys : Nat) (m0 cfgLen : UInt8) (bh8 : List UInt8)
    (ixSummaries : List IxSummary) (keysOff : Nat) (data : ByteArray) (extra : UInt8)
    (hb : keysOff + numStaticKeys * 32 ≤ data.size) :
    buildParsedTx ver numReqSigs numRoSigned numRoUnsigned numStaticKeys numAltKeys m0 cfgLen bh8
        ixSummaries keysOff (data.push extra) =
      buildParsedTx ver numReqSigs numRoSigned numRoUnsigned numStaticKeys numAltKeys m0 cfgLen bh8
        ixSummaries keysOff data := by
  have hfun : ixToAddr8 (data.push extra) keysOff numStaticKeys =
      ixToAddr8 data keysOff numStaticKeys := by
    funext s
    exact ixToAddr8_push data extra keysOff numStaticKeys s hb
  unfold buildParsedTx
  rw [hfun]

theorem checkedAdvance_some {pos len endOff k : Nat}
    (h : checkedAdvance pos len endOff = some k) :
    k = pos + len ∧ pos + len ≤ endOff := by
  unfold checkedAdvance at h
  by_cases hc : (decide (pos + len ≤ 65535) && decide (pos + len ≤ endOff)) = true
  · have hb : pos + len ≤ 65535 ∧ pos + len ≤ endOff := by
      simpa [Bool.and_eq_true, decide_eq_true_eq] using hc
    have hk : k = pos + len := by
      simp only [hc] at h
      simp at h
      omega
    exact ⟨hk, hb.2⟩
  · simp [hc] at h

theorem listMap_get!_push (data : ByteArray) (extra : UInt8) (base len : Nat)
    (hb : base + len ≤ data.size) :
    (List.range len).map (fun j => (data.push extra).get! (base + j)) =
      (List.range len).map (fun j => data.get! (base + j)) := by
  apply List.map_congr_left
  intro j hj
  rw [List.mem_range] at hj
  exact push_get! data extra (base + j) (by omega)

theorem parseIxLoop_push (data : ByteArray) (extra : UInt8)
    (keysOff numStaticKeys numReqSigs numRoSigned numRoUnsigned : Nat)
    (cur remaining ixIndex : Nat) (acc : List IxSummary) (res : Nat × List IxSummary)
    (h : parseIxLoop data keysOff numStaticKeys numReqSigs numRoSigned numRoUnsigned
          cur remaining ixIndex acc = some res) :
    parseIxLoop (data.push extra) keysOff numStaticKeys numReqSigs numRoSigned numRoUnsigned
      cur remaining ixIndex acc = some res := by
  induction remaining generalizing cur ixIndex acc with
  | zero =>
    simp only [parseIxLoop] at h ⊢
    exact h
  | succ n ih =>
    simp only [parseIxLoop] at h ⊢
    cases hca : checkedAdvance cur 1 data.size with
    | none => simp [hca] at h
    | some n1 =>
      have hca_b := checkedAdvance_some hca
      have hcurlt : cur < data.size := by omega
      have hcur_eq : (data.push extra).get! cur = data.get! cur :=
        push_get! data extra cur hcurlt
      have hca' : checkedAdvance cur 1 (data.size + 1) = some n1 :=
        checkedAdvance_mono cur 1 data.size (data.size + 1) (Nat.le_succ data.size) hca
      simp only [push_size, hcur_eq] at h ⊢
      simp [hca, hca'] at h
      simp [hca']
      rcases h with ⟨hlt, hrest⟩
      constructor
      · exact hlt
      · cases hr1 : readCompactAt data (cur + 1) with
        | none => simp [hr1] at hrest
        | some p1 =>
          rcases p1 with ⟨nAccts, naLen⟩
          simp only [hr1, Option.bind_some] at hrest
          have hr1' : readCompactAt (data.push extra) (cur + 1) = some (nAccts, naLen) :=
            readCompactAt_push data extra (cur + 1) nAccts naLen hr1
          simp only [hr1', Option.bind_some]
          cases hc1 : checkedAdvance (cur + 1) naLen data.size with
          | none => simp [hc1] at hrest
          | some a1 =>
            simp only [hc1, Option.bind_some] at hrest
            have hc1' : checkedAdvance (cur + 1) naLen (data.size + 1) = some a1 :=
              checkedAdvance_mono _ _ _ _ (Nat.le_succ _) hc1
            simp only [hc1', Option.bind_some]
            cases hc2 : checkedAdvance (cur + 1 + naLen) nAccts data.size with
            | none => simp [hc2] at hrest
            | some a2 =>
              simp only [hc2, Option.bind_some] at hrest
              have hc2' : checkedAdvance (cur + 1 + naLen) nAccts (data.size + 1) = some a2 :=
                checkedAdvance_mono _ _ _ _ (Nat.le_succ _) hc2
              simp only [hc2', Option.bind_some]
              cases hr2 : readCompactAt data (cur + 1 + naLen + nAccts) with
              | none => simp [hr2] at hrest
              | some p2 =>
                rcases p2 with ⟨dLen, dlLen⟩
                simp only [hr2, Option.bind_some] at hrest
                have hr2' : readCompactAt (data.push extra) (cur + 1 + naLen + nAccts) =
                    some (dLen, dlLen) :=
                  readCompactAt_push data extra (cur + 1 + naLen + nAccts) dLen dlLen hr2
                simp only [hr2', Option.bind_some]
                cases hc3 : checkedAdvance (cur + 1 + naLen + nAccts) dlLen data.size with
                | none => simp [hc3] at hrest
                | some a3 =>
                  simp only [hc3, Option.bind_some] at hrest
                  have hc3' : checkedAdvance (cur + 1 + naLen + nAccts) dlLen (data.size + 1) = some a3 :=
                    checkedAdvance_mono _ _ _ _ (Nat.le_succ _) hc3
                  simp only [hc3', Option.bind_some]
                  cases hc4 : checkedAdvance (cur + 1 + naLen + nAccts + dlLen) dLen data.size with
                  | none => simp [hc4] at hrest
                  | some a4 =>
                    simp only [hc4, Option.bind_some] at hrest
                    have hc4' : checkedAdvance (cur + 1 + naLen + nAccts + dlLen) dLen (data.size + 1) = some a4 :=
                      checkedAdvance_mono _ _ _ _ (Nat.le_succ _) hc4
                    simp only [hc4', Option.bind_some]
                    cases hs : readSlice data (keysOff + (data.get! cur).toNat * 32) 32 with
                    | none => simp [hs] at hrest
                    | some progId =>
                      simp only [hs, Option.bind_some] at hrest
                      have hs' : readSlice (data.push extra)
                          (keysOff + (data.get! cur).toNat * 32) 32 = some progId :=
                        readSlice_push data extra (keysOff + (data.get! cur).toNat * 32) 32 progId hs
                      simp only [hs', Option.bind_some]
                      have hb2 : cur + 1 + naLen + nAccts ≤ data.size := by
                        have := (checkedAdvance_some hc2).2
                        omega
                      have hb4 : cur + 1 + naLen + nAccts + dlLen + dLen ≤ data.size := by
                        have := (checkedAdvance_some hc4).2
                        omega
                      have hacc : (List.range nAccts).map
                            (fun j => (data.push extra).get! (cur + 1 + naLen + j)) =
                          (List.range nAccts).map
                            (fun j => data.get! (cur + 1 + naLen + j)) :=
                        listMap_get!_push data extra (cur + 1 + naLen) nAccts hb2
                      have hsum : summarizeIx (UInt8.ofNat ixIndex) (data.get! cur) progId
                            ((List.range nAccts).map (fun j => data.get! (cur + 1 + naLen + j)))
                            (data.push extra) (cur + 1 + naLen + nAccts + dlLen) dLen
                            numReqSigs numRoSigned numRoUnsigned numStaticKeys =
                          summarizeIx (UInt8.ofNat ixIndex) (data.get! cur) progId
                            ((List.range nAccts).map (fun j => data.get! (cur + 1 + naLen + j)))
                            data (cur + 1 + naLen + nAccts + dlLen) dLen
                            numReqSigs numRoSigned numRoUnsigned numStaticKeys := by
                        apply summarizeIx_push _ _ progId _ data extra _ _ _ _ _ _ hb4
                      rw [hacc, hsum]
                      exact ih _ _ _ hrest

theorem parseAltLoop_push (data : ByteArray) (extra : UInt8)
    (cur remaining altCount numStaticKeys : Nat) (res : Nat × Nat)
    (h : parseAltLoop data cur remaining altCount numStaticKeys = some res) :
    parseAltLoop (data.push extra) cur remaining altCount numStaticKeys = some res := by
  induction remaining generalizing cur altCount with
  | zero =>
    simp only [parseAltLoop] at h ⊢
    exact h
  | succ n ih =>
    simp only [parseAltLoop, push_size] at h ⊢
    cases hca : checkedAdvance cur 32 data.size with
    | none => simp [hca] at h
    | some a0 =>
      have hca' : checkedAdvance cur 32 (data.size + 1) = some a0 :=
        checkedAdvance_mono _ _ _ _ (Nat.le_succ _) hca
      simp [hca, hca'] at h
      simp [hca']
      cases hr1 : readCompactAt data (cur + 32) with
      | none => simp [hr1] at h
      | some p1 =>
        rcases p1 with ⟨nW, nwLen⟩
        simp only [hr1, Option.bind_some] at h
        have hr1' : readCompactAt (data.push extra) (cur + 32) = some (nW, nwLen) :=
          readCompactAt_push data extra (cur + 32) nW nwLen hr1
        simp only [hr1', Option.bind_some]
        cases hc1 : checkedAdvance (cur + 32) nwLen data.size with
        | none => simp [hc1] at h
        | some a1 =>
          simp only [hc1, Option.bind_some] at h
          have hc1' : checkedAdvance (cur + 32) nwLen (data.size + 1) = some a1 :=
            checkedAdvance_mono _ _ _ _ (Nat.le_succ _) hc1
          simp only [hc1', Option.bind_some]
          cases hc2 : checkedAdvance (cur + 32 + nwLen) nW data.size with
          | none => simp [hc2] at h
          | some a2 =>
            simp only [hc2, Option.bind_some] at h
            have hc2' : checkedAdvance (cur + 32 + nwLen) nW (data.size + 1) = some a2 :=
              checkedAdvance_mono _ _ _ _ (Nat.le_succ _) hc2
            simp only [hc2', Option.bind_some]
            cases hr2 : readCompactAt data (cur + 32 + nwLen + nW) with
            | none => simp [hr2] at h
            | some p2 =>
              rcases p2 with ⟨nR, nrLen⟩
              simp only [hr2, Option.bind_some] at h
              have hr2' : readCompactAt (data.push extra) (cur + 32 + nwLen + nW) =
                  some (nR, nrLen) :=
                readCompactAt_push data extra (cur + 32 + nwLen + nW) nR nrLen hr2
              simp only [hr2', Option.bind_some]
              cases hc3 : checkedAdvance (cur + 32 + nwLen + nW) nrLen data.size with
              | none => simp [hc3] at h
              | some a3 =>
                simp only [hc3, Option.bind_some] at h
                have hc3' : checkedAdvance (cur + 32 + nwLen + nW) nrLen (data.size + 1) = some a3 :=
                  checkedAdvance_mono _ _ _ _ (Nat.le_succ _) hc3
                simp only [hc3', Option.bind_some]
                cases hc4 : checkedAdvance (cur + 32 + nwLen + nW + nrLen) nR data.size with
                | none => simp [hc4] at h
                | some a4 =>
                  simp only [hc4, Option.bind_some] at h
                  have hc4' : checkedAdvance (cur + 32 + nwLen + nW + nrLen) nR (data.size + 1) = some a4 :=
                    checkedAdvance_mono _ _ _ _ (Nat.le_succ _) hc4
                  simp only [hc4', Option.bind_some]
                  by_cases hcond : numStaticKeys + (altCount + nW + nR) > 256
                  · simp [hcond] at h
                  · simp only [hcond, ite_false] at h ⊢
                    exact ih _ _ h

theorem readU16LE_some {data : ByteArray} {off v : Nat}
    (h : readU16LE data off = some v) : off + 2 ≤ data.size := by
  unfold readU16LE at h
  by_cases hle : off + 2 ≤ data.size
  · exact hle
  · simp [hle] at h

theorem parseV1V2IxLoop_push (data : ByteArray) (extra : UInt8)
    (keysOff hdrBase numKeysN numReqSigs numRoSigned numRoUnsigned : Nat)
    (remaining ixIndex cur : Nat) (acc : List IxSummary) (res : Nat × List IxSummary)
    (h : parseV1V2IxLoop data keysOff hdrBase numKeysN numReqSigs numRoSigned numRoUnsigned
          remaining ixIndex cur acc = some res) :
    parseV1V2IxLoop (data.push extra) keysOff hdrBase numKeysN numReqSigs numRoSigned numRoUnsigned
      remaining ixIndex cur acc = some res := by
  induction remaining generalizing ixIndex cur acc with
  | zero =>
    simp only [parseV1V2IxLoop] at h ⊢
    exact h
  | succ n ih =>
    simp only [parseV1V2IxLoop, push_size] at h ⊢
    cases hd : readU16LE data (hdrBase + ixIndex * 4 + 2) with
    | none => simp [hd] at h
    | some dLen =>
      have hd_bound : hdrBase + ixIndex * 4 + 2 + 2 ≤ data.size := readU16LE_some hd
      have hd' : readU16LE (data.push extra) (hdrBase + ixIndex * 4 + 2) = some dLen :=
        readU16LE_push data extra _ dLen hd
      have hget0 : (data.push extra).get! (hdrBase + ixIndex * 4) =
          data.get! (hdrBase + ixIndex * 4) := push_get! data extra _ (by omega)
      have hget1 : (data.push extra).get! (hdrBase + ixIndex * 4 + 1) =
          data.get! (hdrBase + ixIndex * 4 + 1) := push_get! data extra _ (by omega)
      simp only [hd, hd', Option.bind_some, hget0, hget1] at h ⊢
      by_cases hge : (data.get! (hdrBase + ixIndex * 4)).toNat ≥ numKeysN
      · simp [hge] at h
      · simp [hge] at h ⊢
        cases hc1 : checkedAdvance cur (data.get! (hdrBase + ixIndex * 4 + 1)).toNat data.size with
        | none => simp [hc1] at h
        | some a1 =>
          simp only [hc1, Option.bind_some] at h
          have hc1' : checkedAdvance cur (data.get! (hdrBase + ixIndex * 4 + 1)).toNat (data.size + 1) = some a1 :=
            checkedAdvance_mono _ _ _ _ (Nat.le_succ _) hc1
          simp only [hc1', Option.bind_some]
          cases hc2 : checkedAdvance (cur + (data.get! (hdrBase + ixIndex * 4 + 1)).toNat) dLen data.size with
          | none => simp [hc2] at h
          | some a2 =>
            simp only [hc2, Option.bind_some] at h
            have hc2' : checkedAdvance (cur + (data.get! (hdrBase + ixIndex * 4 + 1)).toNat) dLen (data.size + 1) = some a2 :=
              checkedAdvance_mono _ _ _ _ (Nat.le_succ _) hc2
            simp only [hc2', Option.bind_some]
            cases hs : readSlice data (keysOff + (data.get! (hdrBase + ixIndex * 4)).toNat * 32) 32 with
            | none => simp [hs] at h
            | some progId =>
              simp only [hs, Option.bind_some] at h
              have hs' : readSlice (data.push extra)
                  (keysOff + (data.get! (hdrBase + ixIndex * 4)).toNat * 32) 32 = some progId :=
                readSlice_push data extra _ 32 progId hs
              simp only [hs', Option.bind_some]
              have hb1 : cur + (data.get! (hdrBase + ixIndex * 4 + 1)).toNat ≤ data.size :=
                (checkedAdvance_some hc1).2
              have hb2 : cur + (data.get! (hdrBase + ixIndex * 4 + 1)).toNat + dLen ≤ data.size := by
                have := (checkedAdvance_some hc2).2
                omega
              have hacc : (List.range (data.get! (hdrBase + ixIndex * 4 + 1)).toNat).map
                    (fun j => (data.push extra).get! (cur + j)) =
                  (List.range (data.get! (hdrBase + ixIndex * 4 + 1)).toNat).map
                    (fun j => data.get! (cur + j)) :=
                listMap_get!_push data extra cur _ hb1
              have hsum : summarizeIx (UInt8.ofNat ixIndex)
                    (data.get! (hdrBase + ixIndex * 4)) progId
                    ((List.range (data.get! (hdrBase + ixIndex * 4 + 1)).toNat).map (fun j => data.get! (cur + j)))
                    (data.push extra) (cur + (data.get! (hdrBase + ixIndex * 4 + 1)).toNat) dLen
                    numReqSigs numRoSigned numRoUnsigned numKeysN =
                  summarizeIx (UInt8.ofNat ixIndex)
                    (data.get! (hdrBase + ixIndex * 4)) progId
                    ((List.range (data.get! (hdrBase + ixIndex * 4 + 1)).toNat).map (fun j => data.get! (cur + j)))
                    data (cur + (data.get! (hdrBase + ixIndex * 4 + 1)).toNat) dLen
                    numReqSigs numRoSigned numRoUnsigned numKeysN := by
                apply summarizeIx_push _ _ progId _ data extra _ _ _ _ _ _ hb2
              rw [hacc, hsum]
              exact ih _ _ _ h

theorem readSliceEq_eq_push (data : ByteArray) (extra : UInt8) (off : Nat) (target : ByteArray)
    (hb : off + target.size ≤ data.size) :
    readSliceEq (data.push extra) off target = readSliceEq data off target := by
  have hb' : off + target.size ≤ (data.push extra).size := by rw [push_size]; omega
  have hall : ((List.range target.size).all (fun i => (data.push extra).get! (off + i) == target.get! i))
      = ((List.range target.size).all (fun i => data.get! (off + i) == target.get! i)) := by
    apply Bool.eq_iff_iff.mpr
    rw [List.all_eq_true, List.all_eq_true]
    constructor
    · intro h i hi
      have hi' : i < target.size := List.mem_range.mp hi
      have := h i hi
      rwa [push_get! data extra (off + i) (by omega)] at this
    · intro h i hi
      have hi' : i < target.size := List.mem_range.mp hi
      rw [push_get! data extra (off + i) (by omega)]
      exact h i hi
  unfold readSliceEq
  simp only [hb, hb', ite_true]
  exact hall

theorem parseLegacyOrV0_push_none (data walletPk : ByteArray) (ver : TxVersion) (extra : UInt8) (tx : ParsedTx)
    (h : parseLegacyOrV0 data walletPk ver = some tx) :
    parseLegacyOrV0 (data.push extra) walletPk ver = none := by
  unfold parseLegacyOrV0 at h ⊢
  simp only [bind, Option.bind, pure, push_size] at h ⊢
  by_cases hw : walletPk.size != 32
  · simp [hw] at h
  · simp only [hw, Bool.false_eq_true, ite_false] at h ⊢
    have hsz : walletPk.size = 32 := by simpa using hw
    let hdrOff := if (ver == TxVersion.v0) = true then 1 else 0
    have hdrOff_eq : hdrOff = (if (ver == TxVersion.v0) = true then 1 else 0) := rfl
    simp only [← hdrOff_eq] at h ⊢
    cases hca : checkedAdvance hdrOff 3 data.size with
    | none => simp [hca] at h
    | some a0 =>
      simp only [hca] at h
      have hb0 : hdrOff + 3 ≤ data.size := (checkedAdvance_some hca).2
      have hget0 : (data.push extra).get! hdrOff = data.get! hdrOff := push_get! data extra hdrOff (by omega)
      have hget1 : (data.push extra).get! (hdrOff + 1) = data.get! (hdrOff + 1) :=
        push_get! data extra (hdrOff + 1) (by omega)
      have hget2 : (data.push extra).get! (hdrOff + 2) = data.get! (hdrOff + 2) :=
        push_get! data extra (hdrOff + 2) (by omega)
      have hca' : checkedAdvance hdrOff 3 (data.size + 1) = some a0 :=
        checkedAdvance_mono _ _ _ _ (Nat.le_succ _) hca
      simp only [hget0, hget1, hget2, hca'] at ⊢
      by_cases c1 : (data.get! hdrOff == 0) = true
      · simp [c1] at h
      · simp only [c1, ite_false] at h ⊢
        by_cases c2 : data.get! (hdrOff + 1) > data.get! hdrOff
        · simp [c2] at h
        · simp only [c2, ite_false] at h ⊢
          cases hrc1 : readCompactAt data (hdrOff + 3) with
          | none => simp [hrc1] at h
          | some p1 =>
            rcases p1 with ⟨nStatic, nkLen⟩
            simp only [hrc1, Option.bind_some] at h
            have hrc1' : readCompactAt (data.push extra) (hdrOff + 3) = some (nStatic, nkLen) :=
              readCompactAt_push data extra (hdrOff + 3) nStatic nkLen hrc1
            simp only [hrc1', Option.bind_some]
            cases hc1 : checkedAdvance (hdrOff + 3) nkLen data.size with
            | none => simp [hc1] at h
            | some a1 =>
              simp only [hc1, Option.bind_some] at h
              have hc1' : checkedAdvance (hdrOff + 3) nkLen (data.size + 1) = some a1 :=
                checkedAdvance_mono _ _ _ _ (Nat.le_succ _) hc1
              simp only [hc1', Option.bind_some] at ⊢
              by_cases c3 : ((nStatic == 0) || decide (nStatic > 256)) = true
              · simp [c3] at h
              · simp only [c3, Bool.false_eq_true, ite_false] at h ⊢
                by_cases c4 : (data.get! hdrOff).toNat + (data.get! (hdrOff + 2)).toNat > nStatic
                · simp [c4] at h
                · simp only [c4, ite_false] at h ⊢
                  cases hc2 : checkedAdvance (hdrOff + 3 + nkLen) (nStatic * 32) data.size with
                  | none => simp [hc2] at h
                  | some a2 =>
                    simp only [hc2, Option.bind_some] at h
                    have hc2' : checkedAdvance (hdrOff + 3 + nkLen) (nStatic * 32) (data.size + 1) = some a2 :=
                      checkedAdvance_mono _ _ _ _ (Nat.le_succ _) hc2
                    simp only [hc2', Option.bind_some] at ⊢
                    cases hc3 : checkedAdvance (hdrOff + 3 + nkLen + nStatic * 32) 32 data.size with
                    | none => simp [hc3] at h
                    | some a3 =>
                      simp only [hc3, Option.bind_some] at h
                      have hc3' : checkedAdvance (hdrOff + 3 + nkLen + nStatic * 32) 32 (data.size + 1) = some a3 :=
                        checkedAdvance_mono _ _ _ _ (Nat.le_succ _) hc3
                      simp only [hc3', Option.bind_some] at ⊢
                      cases hbh : readSlice data (hdrOff + 3 + nkLen + nStatic * 32) 8 with
                      | none => simp [hbh] at h
                      | some bh8 =>
                        simp only [hbh, Option.bind_some] at h
                        have hbh' : readSlice (data.push extra) (hdrOff + 3 + nkLen + nStatic * 32) 8 = some bh8 :=
                          readSlice_push data extra (hdrOff + 3 + nkLen + nStatic * 32) 8 bh8 hbh
                        simp only [hbh', Option.bind_some] at ⊢
                        cases hrc2 : readCompactAt data (hdrOff + 3 + nkLen + nStatic * 32 + 32) with
                        | none => simp [hrc2] at h
                        | some p2 =>
                          rcases p2 with ⟨numIx, niLen⟩
                          simp only [hrc2, Option.bind_some] at h
                          have hrc2' : readCompactAt (data.push extra)
                              (hdrOff + 3 + nkLen + nStatic * 32 + 32) = some (numIx, niLen) :=
                            readCompactAt_push data extra (hdrOff + 3 + nkLen + nStatic * 32 + 32) numIx niLen hrc2
                          simp only [hrc2', Option.bind_some] at ⊢
                          cases hc4 : checkedAdvance (hdrOff + 3 + nkLen + nStatic * 32 + 32) niLen data.size with
                          | none => simp [hc4] at h
                          | some a4 =>
                            simp only [hc4, Option.bind_some] at h
                            have hc4' : checkedAdvance (hdrOff + 3 + nkLen + nStatic * 32 + 32) niLen (data.size + 1) = some a4 :=
                              checkedAdvance_mono _ _ _ _ (Nat.le_succ _) hc4
                            simp only [hc4', Option.bind_some] at ⊢
                            by_cases c5 : (decide (numIx < 1) || decide (numIx > 16)) = true
                            · simp at c5 h; omega
                            · simp only [c5, Bool.false_eq_true, ite_false] at h ⊢
                              by_cases hany : ((List.range (data.get! hdrOff).toNat).any (fun i =>
                                  readSliceEq data (hdrOff + 3 + nkLen + i * 32) walletPk)) = true
                              · have hany_push : ((List.range (data.get! hdrOff).toNat).any (fun i =>
                                    readSliceEq (data.push extra) (hdrOff + 3 + nkLen + i * 32) walletPk)) = true := by
                                  rw [List.any_eq_true] at hany ⊢
                                  rcases hany with ⟨i, hi, heq⟩
                                  exact ⟨i, hi, readSliceEq_push data extra (hdrOff + 3 + nkLen + i * 32) walletPk heq⟩
                                simp only [hany, Bool.not_true, Bool.false_eq_true, ite_false] at h
                                simp only [hany_push, Bool.not_true, Bool.false_eq_true, ite_false]
                                cases hpi : parseIxLoop data (hdrOff + 3 + nkLen) nStatic
                                    (data.get! hdrOff).toNat (data.get! (hdrOff + 1)).toNat
                                    (data.get! (hdrOff + 2)).toNat
                                    (hdrOff + 3 + nkLen + nStatic * 32 + 32 + niLen) numIx 0 [] with
                                | none => simp [hpi] at h
                                | some r1 =>
                                  rcases r1 with ⟨curAfterIx, ixs⟩
                                  simp only [hpi] at h
                                  have hpi' := parseIxLoop_push data extra (hdrOff + 3 + nkLen) nStatic
                                    (data.get! hdrOff).toNat (data.get! (hdrOff + 1)).toNat
                                    (data.get! (hdrOff + 2)).toNat
                                    (hdrOff + 3 + nkLen + nStatic * 32 + 32 + niLen) numIx 0 []
                                    (curAfterIx, ixs) hpi
                                  simp only [hpi'] at ⊢
                                  by_cases hv : (ver == TxVersion.v0) = true
                                  · simp only [hv, ite_true] at h ⊢
                                    cases hrc3 : readCompactAt data curAfterIx with
                                    | none => simp [hrc3] at h
                                    | some p3 =>
                                      rcases p3 with ⟨numAlts, nalLen⟩
                                      simp only [hrc3] at h
                                      have hrc3' : readCompactAt (data.push extra) curAfterIx = some (numAlts, nalLen) :=
                                        readCompactAt_push data extra curAfterIx numAlts nalLen hrc3
                                      simp only [hrc3'] at ⊢
                                      cases hc5 : checkedAdvance curAfterIx nalLen data.size with
                                      | none => simp [hc5] at h
                                      | some a5 =>
                                        simp only [hc5] at h
                                        have hc5' : checkedAdvance curAfterIx nalLen (data.size + 1) = some a5 :=
                                          checkedAdvance_mono _ _ _ _ (Nat.le_succ _) hc5
                                        simp only [hc5'] at ⊢
                                        by_cases c6 : 256 < numAlts
                                        · simp [c6] at h
                                        · simp only [c6, ite_false] at h ⊢
                                          cases hpa : parseAltLoop data (curAfterIx + nalLen) numAlts 0 nStatic with
                                          | none => simp [hpa] at h
                                          | some q1 =>
                                            rcases q1 with ⟨curAfterAlt, altKeys⟩
                                            simp only [hpa] at h
                                            have hpa' := parseAltLoop_push data extra (curAfterIx + nalLen) numAlts 0 nStatic
                                              (curAfterAlt, altKeys) hpa
                                            simp only [hpa'] at ⊢
                                            by_cases c7 : 256 < nStatic + altKeys
                                            · simp [c7] at h
                                            · simp only [c7, ite_false] at h ⊢
                                              by_cases hcur : curAfterAlt = data.size
                                              · have hcur' : ¬ (curAfterAlt = data.size + 1) := by omega
                                                simp [hcur']
                                              · simp [hcur] at h
                                  · simp only [hv, Bool.false_eq_true, ite_false] at h ⊢
                                    have c6 : ¬ (nStatic + 0 > 256) := by simp at c3; omega
                                    simp only [c6, ite_false] at h ⊢
                                    by_cases hcur : curAfterIx = data.size
                                    · have hcur' : ¬ (curAfterIx = data.size + 1) := by omega
                                      simp [hcur']
                                    · simp [hcur] at h
                              · have hf : ((List.range (data.get! hdrOff).toNat).any (fun i =>
                                    readSliceEq data (hdrOff + 3 + nkLen + i * 32) walletPk)) = false := by
                                  cases hb : ((List.range (data.get! hdrOff).toNat).any (fun i =>
                                    readSliceEq data (hdrOff + 3 + nkLen + i * 32) walletPk)) <;> simp_all
                                simp [hf] at h

theorem parseV1V2_push_none (data walletPk : ByteArray) (ver : TxVersion) (extra : UInt8) (tx : ParsedTx)
    (h : parseV1V2 data walletPk ver = some tx) :
    parseV1V2 (data.push extra) walletPk ver = none := by
  unfold parseV1V2 at h ⊢
  simp only [bind, Option.bind, pure, push_size] at h ⊢
  by_cases hw : walletPk.size != 32
  · simp [hw] at h
  · simp only [hw, Bool.false_eq_true, ite_false] at h ⊢
    have hsz : walletPk.size = 32 := by simpa using hw
    by_cases h42 : data.size < 42
    · simp [h42] at h
    · have h42' : ¬ (data.size + 1 < 42) := by omega
      simp only [h42, h42', ite_false] at h ⊢
      simp only [push_get! data extra 1 (by omega), push_get! data extra 2 (by omega),
        push_get! data extra 3 (by omega), push_get! data extra 4 (by omega),
        push_get! data extra 5 (by omega), push_get! data extra 6 (by omega),
        push_get! data extra 7 (by omega), push_get! data extra 40 (by omega),
        push_get! data extra 41 (by omega)] at ⊢
      cases hcfg : parseConfigMask (data.get! 4) (data.get! 5) (data.get! 6) (data.get! 7) with
      | none => simp [hcfg] at h
      | some cfgLen =>
        simp only [hcfg, Option.bind_some] at h
        simp only [hcfg, Option.bind_some] at ⊢
        by_cases c1 : (data.get! 1 == 0) = true
        · simp [c1] at h
        · simp only [c1, ite_false] at h ⊢
          by_cases c2 : data.get! 2 > data.get! 1
          · simp [c2] at h
          · simp only [c2, ite_false] at h ⊢
            cases hbh : readSlice data 8 8 with
            | none => simp [hbh] at h
            | some bh8 =>
              simp only [hbh, Option.bind_some] at h
              have hbh' : readSlice (data.push extra) 8 8 = some bh8 := readSlice_push data extra 8 8 bh8 hbh
              simp only [hbh', Option.bind_some] at ⊢
              by_cases c3 : (decide ((data.get! 40).toNat < 1) || decide ((data.get! 40).toNat > 16)) = true
              · simp at c3 h; omega
              · simp only [c3, Bool.false_eq_true, ite_false] at h ⊢
                by_cases c4 : (((data.get! 41).toNat == 0) || decide ((data.get! 41).toNat > 256)) = true
                · simp at c4 h; omega
                · simp only [c4, Bool.false_eq_true, ite_false] at h ⊢
                  by_cases c5 : (data.get! 1).toNat + (data.get! 3).toNat > (data.get! 41).toNat
                  · simp [c5] at h
                  · simp only [c5, ite_false] at h ⊢
                    cases hca1 : checkedAdvance 42 ((data.get! 41).toNat * 32) data.size with
                    | none => simp [hca1] at h
                    | some a1 =>
                      simp only [hca1, Option.bind_some] at h
                      have hca1' : checkedAdvance 42 ((data.get! 41).toNat * 32) (data.size + 1) = some a1 :=
                        checkedAdvance_mono _ _ _ _ (Nat.le_succ _) hca1
                      simp only [hca1', Option.bind_some] at ⊢
                      cases hca2 : checkedAdvance (42 + (data.get! 41).toNat * 32) cfgLen.toNat data.size with
                      | none => simp [hca2] at h
                      | some a2 =>
                        simp only [hca2, Option.bind_some] at h
                        have hca2' : checkedAdvance (42 + (data.get! 41).toNat * 32) cfgLen.toNat (data.size + 1) = some a2 :=
                          checkedAdvance_mono _ _ _ _ (Nat.le_succ _) hca2
                        simp only [hca2', Option.bind_some] at ⊢
                        cases hca3 : checkedAdvance (42 + (data.get! 41).toNat * 32 + cfgLen.toNat)
                            ((data.get! 40).toNat * 4) data.size with
                        | none => simp [hca3] at h
                        | some a3 =>
                          simp only [hca3, Option.bind_some] at h
                          have hca3' : checkedAdvance (42 + (data.get! 41).toNat * 32 + cfgLen.toNat)
                              ((data.get! 40).toNat * 4) (data.size + 1) = some a3 :=
                            checkedAdvance_mono _ _ _ _ (Nat.le_succ _) hca3
                          simp only [hca3', Option.bind_some] at ⊢
                          by_cases hany : ((List.range (data.get! 1).toNat).any (fun i =>
                              readSliceEq data (42 + i * 32) walletPk)) = true
                          · have hany_push : ((List.range (data.get! 1).toNat).any (fun i =>
                                readSliceEq (data.push extra) (42 + i * 32) walletPk)) = true := by
                              rw [List.any_eq_true] at hany ⊢
                              rcases hany with ⟨i, hi, heq⟩
                              exact ⟨i, hi, readSliceEq_push data extra (42 + i * 32) walletPk heq⟩
                            simp only [hany, Bool.not_true, Bool.false_eq_true, ite_false] at h
                            simp only [hany_push, Bool.not_true, Bool.false_eq_true, ite_false]
                            cases hpi : parseV1V2IxLoop data 42
                                (42 + (data.get! 41).toNat * 32 + cfgLen.toNat) (data.get! 41).toNat
                                (data.get! 1).toNat (data.get! 2).toNat (data.get! 3).toNat
                                (data.get! 40).toNat 0
                                (42 + (data.get! 41).toNat * 32 + cfgLen.toNat + (data.get! 40).toNat * 4) [] with
                            | none => simp [hpi] at h
                            | some r1 =>
                              rcases r1 with ⟨cur, ixs⟩
                              simp only [hpi] at h
                              have hpi' := parseV1V2IxLoop_push data extra 42
                                (42 + (data.get! 41).toNat * 32 + cfgLen.toNat) (data.get! 41).toNat
                                (data.get! 1).toNat (data.get! 2).toNat (data.get! 3).toNat
                                (data.get! 40).toNat 0
                                (42 + (data.get! 41).toNat * 32 + cfgLen.toNat + (data.get! 40).toNat * 4) []
                                (cur, ixs) hpi
                              simp only [hpi'] at ⊢
                              by_cases hcur : cur = data.size
                              · have hcur' : ¬ (cur = data.size + 1) := by omega
                                simp [hcur']
                              · simp [hcur] at h
                          · have hf : ((List.range (data.get! 1).toNat).any (fun i =>
                                readSliceEq data (42 + i * 32) walletPk)) = false := by
                              cases hb : ((List.range (data.get! 1).toNat).any (fun i =>
                                readSliceEq data (42 + i * 32) walletPk)) <;> simp_all
                            simp [hf] at h

theorem parseTxMessage_rejects_trailing_bytes
    (data walletPk : ByteArray) (extra : UInt8) (tx : ParsedTx)
    (h : parseTxMessage data walletPk = some tx) :
    parseTxMessage (data.push extra) walletPk = none := by
  unfold parseTxMessage at h ⊢
  by_cases h4 : data.size < 4
  · simp [h4] at h
  · have h4' : ¬ ((data.push extra).size < 4) := by rw [push_size]; omega
    simp only [h4, h4', ite_false] at h ⊢
    have hget0 : (data.push extra).get! 0 = data.get! 0 := push_get! data extra 0 (by omega)
    simp only [hget0]
    cases hv : classifyVersion (data.get! 0) with
    | invalid => simp [hv] at h
    | legacy => simp only [hv] at h ⊢; exact parseLegacyOrV0_push_none data walletPk .legacy extra tx h
    | v0 => simp only [hv] at h ⊢; exact parseLegacyOrV0_push_none data walletPk .v0 extra tx h
    | v1 => simp only [hv] at h ⊢; exact parseV1V2_push_none data walletPk .v1 extra tx h
    | v2 => simp only [hv] at h ⊢; exact parseV1V2_push_none data walletPk .v2 extra tx h

end LeanGB.ProofsTrailing
