import Feas.Exec

/-! Generic facts about the model's 32-bit SVE lanes, predicates and little-endian memory, for any vector length. -/

set_option linter.deprecated false
set_option linter.unusedSimpArgs false

namespace Feas
open Arm64 Arm64.Sve Arm64.Sve.Arith

/-- 32-bit lane `e` of a `Z` value, zero-extended, as the model reads it. -/
abbrev lane (z : BitVec 2048) (e : Nat) : BitVec 64 := getZLane64 z e 32
/-- Predicate bit governing 32-bit lane `e`. -/
abbrev act (p : BitVec 256) (e : Nat) : Bool := activePredElem p e 4
/-- Number of 32-bit lanes. -/
abbrev lanesS (sve : SveState) : Nat := SveElemSize.S32.lanes sve.vlBytes

theorem lanesS_eq (sve : SveState) : lanesS sve = 4 * (sve.vlLen.toNat + 1) := by
  simp only [lanesS, SveElemSize.lanes, SveElemSize.bytes, SveState.vlBytes, SveState.vlQuads]; omega
theorem lanesS_le (sve : SveState) : lanesS sve ≤ 64 := by have := sve.vlLen.isLt; rw [lanesS_eq]; omega
theorem lanesS_pos (sve : SveState) : 0 < lanesS sve := by rw [lanesS_eq]; omega

theorem allOnes32 : BitVec.allOnes 64 >>> (64 - 32) = 0xffffffff#64 := by decide

theorem getLsbD_m32 (i : Nat) : (0xffffffff#64).getLsbD i = decide (i < 32) := by
  rw [← allOnes32, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_allOnes]
  congr 1; apply propext; omega

theorem lane_bit (z : BitVec 2048) (e i : Nat) : (lane z e).getLsbD i = (decide (i < 32) && z.getLsbD (e * 32 + i)) := by
  simp only [lane, getZLane64, allOnes32, BitVec.getLsbD_and, getLsbD_m32, BitVec.getLsbD_extractLsb']
  by_cases h : i < 32 <;> simp [h]; omega

theorem setLane_bit (z : BitVec 2048) (e i : Nat) (v : BitVec 64) (hi : i < 2048) :
    (setZLane64 z e 32 v).getLsbD i =
      if e * 32 ≤ i ∧ i < e * 32 + 32 then v.getLsbD (i - e * 32) else z.getLsbD i := by
  simp only [setZLane64, allOnes32, BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_shiftLeft,
    BitVec.truncate, BitVec.zeroExtend, BitVec.getLsbD_setWidth, getLsbD_m32]
  by_cases h1 : e * 32 ≤ i
  · by_cases h2 : i < e * 32 + 32
    · have : i - e * 32 < 32 := by omega
      have : i - e * 32 < 2048 := by omega
      have : ¬ i < e * 32 := by omega
      simp [*]
    · have : ¬ i - e * 32 < 32 := by omega
      simp [*]
  · have : i < e * 32 := by omega
    simp [*]

theorem lane_set (z : BitVec 2048) (e e' : Nat) (v : BitVec 64) (he' : e' < 64) :
    lane (setZLane64 z e 32 v) e' = if e' = e then v &&& 0xffffffff#64 else lane z e' := by
  apply BitVec.eq_of_getLsbD_eq
  intro i _
  rw [lane_bit]
  by_cases h : i < 32
  · rw [setLane_bit _ _ _ _ (by omega)]
    by_cases hee : e' = e
    · subst hee
      have h1 : e' * 32 ≤ e' * 32 + i ∧ e' * 32 + i < e' * 32 + 32 := by omega
      have h2 : e' * 32 + i - e' * 32 = i := by omega
      rw [if_pos h1, if_pos rfl, h2, BitVec.getLsbD_and, getLsbD_m32]; simp [h]
    · have h1 : ¬ (e * 32 ≤ e' * 32 + i ∧ e' * 32 + i < e * 32 + 32) := by omega
      rw [if_neg h1, if_neg hee, lane_bit]
  · by_cases hee : e' = e
    · rw [if_pos hee, BitVec.getLsbD_and, getLsbD_m32]; simp [h]
    · rw [if_neg hee, lane_bit]; simp [h]

theorem lane_zero (e : Nat) : lane 0#2048 e = 0#64 := by
  apply BitVec.eq_of_getLsbD_eq; intro i _; rw [lane_bit]; simp

theorem lane_and (z : BitVec 2048) (e : Nat) : lane z e &&& 0xffffffff#64 = lane z e := by
  apply BitVec.eq_of_getLsbD_eq; intro i _; rw [BitVec.getLsbD_and, lane_bit, getLsbD_m32]
  by_cases h : i < 32 <;> simp [h]

theorem zext_and (w : BitVec 32) : w.zeroExtend 64 &&& 0xffffffff#64 = w.zeroExtend 64 := by
  apply BitVec.eq_of_getLsbD_eq; intro i _
  simp only [BitVec.getLsbD_and, getLsbD_m32, BitVec.zeroExtend, BitVec.getLsbD_setWidth]
  by_cases h : i < 32
  · simp [h]
  · have := w.getLsbD_of_ge i (by omega); simp [this]

theorem setPred_bit (p : BitVec 256) (e i : Nat) (b : Bool) (hi : i < 256) :
    (setPredElem p e 4 b).getLsbD i = if e * 4 ≤ i ∧ i < e * 4 + 4 then b && decide (i = e * 4) else p.getLsbD i := by
  have hm : ∀ j, (BitVec.allOnes 256 >>> (256 - 4)).getLsbD j = decide (j < 4) := by
    intro j; rw [BitVec.getLsbD_ushiftRight, BitVec.getLsbD_allOnes]; congr 1; apply propext; omega
  have h1 : ∀ j, (1#256).getLsbD j = decide (j = 0) := by
    intro j; rw [BitVec.getLsbD_one]; simp
  simp only [setPredElem]
  by_cases hl : e * 4 ≤ i
  · have hl' : ¬ i < e * 4 := by omega
    by_cases hu : i < e * 4 + 4
    · have h4 : i - e * 4 < 4 := by omega
      have h0 : (i - e * 4 = 0) = (i = e * 4) := by apply propext; omega
      have hc : (e * 4 ≤ i ∧ i < e * 4 + 4) = True := by simp [hl, hu]
      cases b <;> simp only [hc, if_true, Bool.false_eq_true, if_false, BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not,
        BitVec.getLsbD_shiftLeft, hm, h1, h0, hi, hl', h4] <;> simp
    · have h4 : ¬ i - e * 4 < 4 := by omega
      have h0 : ¬ i - e * 4 = 0 := by omega
      have hc : (e * 4 ≤ i ∧ i < e * 4 + 4) = False := by simp [hu]
      cases b <;> simp only [hc, if_true, Bool.false_eq_true, if_false, BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not,
        BitVec.getLsbD_shiftLeft, hm, h1, h0, hi, hl', h4] <;> simp
  · have hl' : i < e * 4 := by omega
    have hc : (e * 4 ≤ i ∧ i < e * 4 + 4) = False := by simp [hl]
    cases b <;> simp only [hc, if_true, Bool.false_eq_true, if_false, BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not,
      BitVec.getLsbD_shiftLeft, hm, h1, hi, hl'] <;> simp

theorem act_set (p : BitVec 256) (e e' : Nat) (b : Bool) (he' : e' < 64) :
    act (setPredElem p e 4 b) e' = if e' = e then b else act p e' := by
  simp only [act, activePredElem]
  rw [setPred_bit _ _ _ _ (by omega)]
  by_cases hee : e' = e
  · subst hee; simp
  · rw [if_neg (by omega), if_neg hee]

theorem act_zero (e : Nat) : act 0#256 e = false := by simp [act, activePredElem]

theorem pMask_bit (sve : SveState) (i : Nat) : sve.pMask.getLsbD i = decide (i < 16 * (sve.vlLen.toNat + 1)) := by
  have := sve.vlLen.isLt
  simp only [SveState.pMask, SveState.plBits, SveState.vlQuads, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_allOnes]
  congr 1; apply propext; omega

theorem zMask_bit (sve : SveState) (i : Nat) : sve.zMask.getLsbD i = decide (i < 128 * (sve.vlLen.toNat + 1)) := by
  have := sve.vlLen.isLt
  simp only [SveState.zMask, SveState.vlBits, SveState.vlQuads, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_allOnes]
  congr 1; apply propext; omega

theorem act_pMask (sve : SveState) (e : Nat) (he : e < lanesS sve) : act sve.pMask e = true := by
  rw [lanesS_eq] at he; simp only [act, activePredElem, pMask_bit]; simp; omega

theorem act_and_pMask (sve : SveState) (p : BitVec 256) (e : Nat) (he : e < lanesS sve) :
    act (p &&& sve.pMask) e = act p e := by
  have := act_pMask sve e he
  simp only [act, activePredElem] at *; simp [this]

theorem lane_and_zMask (sve : SveState) (z : BitVec 2048) (e : Nat) (he : e < lanesS sve) :
    lane (z &&& sve.zMask) e = lane z e := by
  rw [lanesS_eq] at he
  apply BitVec.eq_of_getLsbD_eq; intro i _
  rw [lane_bit, lane_bit, BitVec.getLsbD_and, zMask_bit]
  by_cases h : i < 32
  · have : e * 32 + i < 128 * (sve.vlLen.toNat + 1) := by omega
    simp [h, this]
  · simp [h]

/-! ### Register file read-over-write -/

/-- A `Z` register as the model assembles it: low 128 bits, upper bits, vector-length mask. -/
def zval (lo : BitVec 128) (hi : BitVec 1920) (m : BitVec 2048) : BitVec 2048 :=
  (hi.zeroExtend 2048 <<< 128 ||| lo.zeroExtend 2048) &&& m

theorem readZ_eq (s : St) (r : BitVec 5) : s.readZReg r = zval (s.vregs.regs r) (s.sve.zHigh.regs r) s.sve.zMask := rfl

theorem writeZ_lo (s : St) (r r' : BitVec 5) (v : BitVec 2048) :
    (s.writeZReg r v).vregs.regs r' = if r' = r then (v &&& s.sve.zMask).setWidth 128 else s.vregs.regs r' := rfl
theorem writeZ_hi (s : St) (r r' : BitVec 5) (v : BitVec 2048) :
    (s.writeZReg r v).sve.zHigh.regs r' =
      if r' = r then ((v &&& s.sve.zMask) >>> 128).setWidth 1920 else s.sve.zHigh.regs r' := rfl
theorem writeZ_mask (s : St) (r : BitVec 5) (v : BitVec 2048) : (s.writeZReg r v).sve.zMask = s.sve.zMask := rfl

theorem readZ_writeZ_same (s : St) (r : BitVec 5) (v : BitVec 2048) :
    (s.writeZReg r v).readZReg r = v &&& s.sve.zMask := by
  rw [readZ_eq, writeZ_lo, writeZ_hi, writeZ_mask, if_pos rfl, if_pos rfl]
  generalize s.sve.zMask = m
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [zval, BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.zeroExtend,
    BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight]
  by_cases h : i < 128
  · simp [h, hi]
  · have h2 : 128 + (i - 128) = i := by omega
    have h3 : i - 128 < 1920 := by omega
    have h4 : i - 128 < 2048 := by omega
    simp [h, hi, h2, h3, h4]

theorem readZ_writeZ_ne (s : St) (r r' : BitVec 5) (v : BitVec 2048) (h : r' ≠ r) :
    (s.writeZReg r v).readZReg r' = s.readZReg r' := by
  rw [readZ_eq, writeZ_lo, writeZ_hi, writeZ_mask, if_neg h, if_neg h, readZ_eq]

theorem pMask_writeP (s : St) (r : BitVec 4) (v : BitVec 256) : (s.writePReg r v).sve.pMask = s.sve.pMask := rfl

theorem readP_eq (s : St) (r : BitVec 4) : s.readPReg r = s.sve.pregs.regs r &&& s.sve.pMask := rfl
theorem writeP_reg (s : St) (r r' : BitVec 4) (v : BitVec 256) :
    (s.writePReg r v).sve.pregs.regs r' = if r' = r then v &&& s.sve.pMask else s.sve.pregs.regs r' := rfl

theorem readP_writeP_same (s : St) (r : BitVec 4) (v : BitVec 256) :
    (s.writePReg r v).readPReg r = v &&& s.sve.pMask := by
  rw [readP_eq, writeP_reg, pMask_writeP, if_pos rfl, BitVec.and_assoc, BitVec.and_self]

theorem readP_writeP_ne (s : St) (r r' : BitVec 4) (v : BitVec 256) (h : r' ≠ r) :
    (s.writePReg r v).readPReg r' = s.readPReg r' := by
  rw [readP_eq, writeP_reg, pMask_writeP, if_neg h, readP_eq]

/-! ### The model's lane loops -/

theorem foldNat_ind {α : Type} (P : Nat → α → Prop) (f : Nat → α → α) (n : Nat) (a : α) (h0 : P 0 a)
    (hs : ∀ e x, e < n → P e x → P (e + 1) (f e x)) : P n (foldNat n a f) := by
  have go : ∀ rem i x, i + rem = n → P i x → P n (foldNat.go f rem i x) := by
    intro rem; induction rem with
    | zero => intro i x h hp; have : i = n := by omega
              subst this; exact hp
    | succ k ih => intro i x h hp; exact ih (i + 1) _ (by omega) (hs i x (by omega) hp)
  exact go n 0 a (by omega) h0

theorem predTest_go (m r : BitVec 256) : ∀ (rem e : Nat) (a b c d : Bool),
    (predTestPState.go m r 4 rem e a b c d).z = true ↔
      c = false ∧ ∀ j, e ≤ j → j < e + rem → ¬ (act m j = true ∧ act r j = true) := by
  intro rem; induction rem with
  | zero => intro e a b c d; simp [predTestPState.go]; intro _ j h1 h2; omega
  | succ k ih =>
    intro e a b c d
    have split : (∀ j, e ≤ j → j < e + (k + 1) → ¬ (act m j = true ∧ act r j = true)) ↔
        ¬ (act m e = true ∧ act r e = true) ∧ ∀ j, e + 1 ≤ j → j < e + 1 + k → ¬ (act m j = true ∧ act r j = true) := by
      constructor
      · intro h; exact ⟨h e (by omega) (by omega), fun j h1 h2 => h j (by omega) (by omega)⟩
      · rintro ⟨h0, h⟩ j h1 h2
        by_cases hj : j = e
        · exact hj ▸ h0
        · exact h j (by omega) (by omega)
    rw [split]
    simp only [predTestPState.go]
    by_cases hm : activePredElem m e 4 = true
    · rw [if_pos hm, ih]; simp only [act, hm]
      cases c <;> cases activePredElem r e 4 <;> simp
    · rw [if_neg hm, ih]; simp only [act, hm]; simp

theorem predTest_z (m r : BitVec 256) (n : Nat) :
    (predTestPState m r n 4).z = true ↔ ∀ j, j < n → ¬ (act m j = true ∧ act r j = true) := by
  have h := predTest_go m r n 0 false false false false
  simp only [Nat.zero_le, true_and, Nat.zero_add, forall_const] at h
  exact h

/-- `whilelo` on 64-bit operands: lane `e` is active iff `i + e < n`. -/
theorem whilelo_act (i n L : Nat) (hL : L ≤ 64) (hi : i + 64 < 2 ^ 64) (hn : n < 2 ^ 64) (e : Nat) (he : e < L) :
    act (evalWhileBits .S32 .lo (BitVec.ofNat 64 i) (BitVec.ofNat 64 n) L) e = decide (i + e < n) := by
  have go : ∀ rem e0 last acc, e0 + rem = L → (last = true ↔ (e0 = 0 ∨ i + e0 - 1 < n)) →
      (∀ j, j < e0 → act acc j = decide (i + j < n)) → ∀ j, j < L →
      act (evalWhileBits.goAsc .S32 .lo (BitVec.ofNat 64 n) rem e0 (BitVec.ofNat 64 (i + e0)) last acc) j =
        decide (i + j < n) := by
    intro rem; induction rem with
    | zero => intro e0 last acc h _ ha j hj; exact ha j (by omega)
    | succ k ih =>
      intro e0 last acc h hl ha j hj
      simp only [evalWhileBits.goAsc]
      have hc : (last && whileCond .lo (BitVec.ofNat 64 (i + e0)) (BitVec.ofNat 64 n)) = decide (i + e0 < n) := by
        have h1 : (BitVec.ofNat 64 (i + e0)).toNat = i + e0 := by simp; omega
        have h2 : (BitVec.ofNat 64 n).toNat = n := by simp; omega
        simp only [whileCond, h1, h2]
        cases last
        · have := mt hl.mpr (by simp); simp; omega
        · simp
      have hs : BitVec.ofNat 64 (i + e0) + BitVec.ofNat 64 1 = BitVec.ofNat 64 (i + (e0 + 1)) := by
        rw [← BitVec.ofNat_add, Nat.add_assoc]
      rw [hc, hs]
      refine ih (e0 + 1) _ _ (by omega) (by simp) ?_ j hj
      intro j' hj'
      rw [show SveElemSize.S32.bytes = 4 from rfl, act_set _ _ _ _ (by omega)]
      by_cases hje : j' = e0
      · simp [hje]
      · rw [if_neg hje]; exact ha j' (by omega)
  exact go L 0 true 0#256 (by omega) (by simp) (fun j hj => by omega) e he

/-- `incp`/`cntp`-style count of the active lanes. -/
theorem countActive_eq (p : BitVec 256) (f : Nat → Nat) (n : Nat) (h0 : f 0 = 0)
    (hs : ∀ e, e < n → f (e + 1) = if act p e then f e + 1 else f e) : countActivePred p n 4 = f n := by
  have go : ∀ rem e, e + rem = n → countActivePred.go p 4 rem e (f e) = f n := by
    intro rem; induction rem with
    | zero => intro e h; have : e = n := by omega
              subst this; rfl
    | succ k ih =>
      intro e h; simp only [countActivePred.go]
      rw [← ih (e + 1) (by omega), hs e (by omega)]
  have := go n 0 (by omega)
  rw [h0] at this; exact this

end Feas
