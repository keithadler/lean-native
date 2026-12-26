import ArmLower.Lanes
import Feas.Lanes

/-!
# `COMPACT` on the first 128 bits

Three SVE instructions compute `VRhs.compress`, for every vector length: `PTRUE` with a fixed number of
lanes, a comparison of the mask with 0, and `COMPACT`.
-/

namespace ArmLower

open Arm64 Arm64.Sve Arm64.Sve.Arith AsmCore Feas LeanNative.Loop.Mach

variable {k : Nat}

theorem elem_bits (h : k = 32 ∨ k = 64) : (elem k).bits = k := by rcases h with rfl | rfl <;> rfl
theorem elem_bytes (h : k = 32 ∨ k = 64) : (elem k).bytes = k / 8 := by rcases h with rfl | rfl <;> rfl

/-- The number of lanes of the machine. -/
def count (k : Nat) (s : St) : Nat := (elem k).lanes s.sve.vlBytes

theorem count_eq (h : k = 32 ∨ k = 64) (s : St) : count k s = 128 / k * (s.sve.vlLen.toNat + 1) := by
  rw [count, SveElemSize.lanes, elem_bytes h]
  simp only [SveState.vlBytes, SveState.vlQuads]
  rcases h with rfl | rfl <;> omega

/-- The lanes of the machine lie in its registers and cover 128 bits. -/
theorem count_le (h : k = 32 ∨ k = 64) (s : St) : count k s * k ≤ 2048 ∧ 128 / k ≤ count k s := by
  have := s.sve.vlLen.isLt
  rw [count_eq h]
  rcases h with rfl | rfl <;> omega

/-! ## Lanes of a `Z` register -/

theorem mask_bits (h : k = 32 ∨ k = 64) (i : Nat) :
    (BitVec.allOnes 64 >>> (64 - k)).getLsbD i = decide (i < k) := by
  rw [BitVec.getLsbD_ushiftRight, BitVec.getLsbD_allOnes]
  congr 1; apply propext; omega

theorem get_bit (h : k = 32 ∨ k = 64) (z : BitVec 2048) (e i : Nat) :
    (getZLane64 z e k).getLsbD i = (decide (i < k) && z.getLsbD (e * k + i)) := by
  rw [getZLane64, BitVec.getLsbD_and, mask_bits h, BitVec.getLsbD_extractLsb']
  by_cases hi : i < k
  · simp [hi, show i < 64 by omega]
  · simp [hi]

theorem get_set (h : k = 32 ∨ k = 64) (z : BitVec 2048) (e j : Nat) (v : BitVec 64) (hj : j * k + k ≤ 2048) :
    getZLane64 (setZLane64 z e k v) j k = if j = e then v &&& laneMask64 k else getZLane64 z j k := by
  apply BitVec.eq_of_getLsbD_eq
  intro i _
  rw [get_bit h]
  simp only [setZLane64, BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_shiftLeft,
    BitVec.zeroExtend, BitVec.getLsbD_setWidth, mask_bits h]
  by_cases hi : i < k
  · have h1 : j * k + i < 2048 := by omega
    by_cases e1 : j = e
    · subst e1
      rw [ite_eq_left rfl, BitVec.getLsbD_and, laneMask64, mask_bits h]
      simp [hi, h1, show i < 2048 by omega, show ¬ j * k + i < j * k by omega]
    · have h2 : (decide (j * k + i < e * k) || !decide (j * k + i - e * k < k)) = true := by
        rcases h with rfl | rfl <;> simp <;> omega
      rw [ite_eq_right e1, get_bit h]
      by_cases h3 : j * k + i < e * k
      · simp [h3, h1]
      · have h4 : ¬ j * k + i - e * k < k := by simpa [h3] using h2
        simp [h4, h1]
  · by_cases e1 : j = e
    · rw [ite_eq_left e1, BitVec.getLsbD_and, laneMask64, mask_bits h]; simp [hi]
    · simp [hi, e1, get_bit h]

theorem wide_mask (h : k = 32 ∨ k = 64) (x : BitVec k) : x.setWidth 64 &&& laneMask64 k = x.setWidth 64 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hj
  rw [BitVec.getLsbD_and, laneMask64, mask_bits h, BitVec.getLsbD_setWidth]
  by_cases hi : i < k
  · simp [hi]
  · simp [hi, x.getLsbD_of_ge i (by omega)]

theorem get_read (h : k = 32 ∨ k = 64) (s : St) (r : BitVec 5) (i : Nat) (hi : i < 128 / k) :
    getZLane64 (s.readZReg r) i k = (laneAt k (s.vregs.regs r) i).setWidth 64 := by
  apply BitVec.eq_of_getLsbD_eq
  intro j _
  rw [get_bit h, readZ_eq, zval, BitVec.getLsbD_and, zMask_bit, BitVec.getLsbD_setWidth, laneAt,
    BitVec.getLsbD_extractLsb', BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.zeroExtend, BitVec.getLsbD_setWidth]
  by_cases hj : j < k
  · have : i * k + j < 128 := by rcases h with rfl | rfl <;> omega
    simp [hj, this, show i * k + j < 2048 by omega, show j < 64 by omega,
      show i * k + j < 128 * (s.sve.vlLen.toNat + 1) by omega]
  · simp [hj]

/-! ## Predicates -/

theorem act_set' {b : Nat} (hb : 0 < b) (hb' : b ≤ 256) (p : BitVec 256) (e j : Nat) (x : Bool) (hj : j * b < 256) :
    activePredElem (setPredElem p e b x) j b = if j = e then x else activePredElem p j b := by
  have hm : ∀ j, (BitVec.allOnes 256 >>> (256 - b)).getLsbD j = decide (j < b) := by
    intro j; rw [BitVec.getLsbD_ushiftRight, BitVec.getLsbD_allOnes]; congr 1; apply propext; omega
  simp only [activePredElem, setPredElem]
  by_cases e1 : j = e
  · subst e1
    cases x <;> simp only [Bool.false_eq_true, ite_false, ite_true, BitVec.getLsbD_or, BitVec.getLsbD_and,
      BitVec.getLsbD_not, BitVec.getLsbD_shiftLeft, hm] <;> simp [hj, hb]
  · have h2 : j * b < e * b ∨ e * b + b ≤ j * b := by
      rcases Nat.lt_or_gt_of_ne e1 with h | h
      · exact .inl (Nat.mul_lt_mul_of_pos_right h hb)
      · refine .inr ?_
        rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right b h
    rcases h2 with h | h
    · cases x <;> simp [e1, h, hj]
    · have h3 : ¬ j * b - e * b < b := by omega
      have h4 : ¬ j * b - e * b = 0 := by omega
      cases x <;> simp only [Bool.false_eq_true, ite_false, ite_true, BitVec.getLsbD_or, BitVec.getLsbD_and,
        BitVec.getLsbD_not, BitVec.getLsbD_shiftLeft, hm] <;> simp [e1, h3, h4, hj]

theorem act_mask (h : k = 32 ∨ k = 64) (s : St) (p : BitVec 256) (e : Nat) (he : e < count k s) :
    activePredElem (p &&& s.sve.pMask) e (k / 8) = activePredElem p e (k / 8) := by
  rw [count_eq h] at he
  simp only [activePredElem, BitVec.getLsbD_and, pMask_bit]
  have : e * (k / 8) < 16 * (s.sve.vlLen.toNat + 1) := by rcases h with rfl | rfl <;> omega
  simp [this]

/-- A loop that sets one predicate element after the other. -/
theorem pred_fold {b n : Nat} (hb : 0 < b) (hb' : b ≤ 256) (hn : n * b ≤ 256) (f : Nat → Bool) (e : Nat) (he : e < n) :
    activePredElem (foldNat n 0#256 fun e acc => setPredElem acc e b (f e)) e b = f e := by
  refine foldNat_ind (fun i c => ∀ j, j < i → activePredElem c j b = f j) _ n 0#256 (fun j hj => by omega) ?_ e he
  intro i c hi ih j hj
  have : j * b < 256 := Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right (by omega) hb) hn
  rw [act_set' hb hb' _ _ _ _ this]
  by_cases h : j = i
  · rw [ite_eq_left h, h]
  · rw [ite_eq_right h]; exact ih j (by omega)

theorem ptrue_fold (es : SveElemSize) (n c : Nat) :
    evalPtrue es n c = foldNat n 0#256 fun e acc => setPredElem acc e es.bytes (decide (e < c)) := by
  have go : ∀ rem e acc, evalPtrue.go es c rem e acc =
      foldNat.go (fun e acc => setPredElem acc e es.bytes (decide (e < c))) rem e acc := by
    intro rem
    induction rem with
    | zero => intro e acc; rfl
    | succ r ih => intro e acc; exact ih _ _
  exact go n 0 _

/-! ## The three instructions -/

theorem x_ptrue (h : k = 32 ∨ k = 64) (s : St) : ∃ p,
    execInstPure (.sve (.ptrue (elem k) false (if k = 64 then 2 else 4) 0)) s = (s.writePReg 0 p).advancePC ∧
      ∀ e, e < count k s → activePredElem p e (k / 8) = decide (e < 128 / k) := by
  refine ⟨_, rfl, fun e he => ?_⟩
  have hc := count_le h s
  have hd : decodePredCount (if k = 64 then 2 else 4) (count k s) = 128 / k := by
    rcases h with rfl | rfl
    · exact ite_eq_left hc.2
    · exact ite_eq_left hc.2
  change activePredElem (evalPtrue (elem k) (count k s) (decodePredCount _ (count k s))) e (k / 8) = _
  rw [hd, ptrue_fold, elem_bytes h]
  exact pred_fold (by omega) (by omega) (by rcases h with rfl | rfl <;> omega) _ e he

theorem sint_zero (h : k = 32 ∨ k = 64) (x : BitVec k) :
    evalIntCmpCond .ne (laneSInt k (x.setWidth 64)) (laneSInt 5 ((0#7).zeroExtend 64)) = decide (x ≠ 0) := by
  have hu : laneUInt k (x.setWidth 64) = x.toNat := by
    have hx := x.isLt
    have : 2 ^ k ≤ 2 ^ 64 := Nat.pow_le_pow_right (by omega) (by omega)
    rw [laneUInt, wide_mask h, BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega)]
  have hx := x.isLt
  have e0 : laneSInt 5 ((0#7).zeroExtend 64) = 0 := by decide
  have ex : x = 0 ↔ x.toNat = 0 := ⟨fun h => by rw [h]; rfl, fun h => BitVec.eq_of_toNat_eq h⟩
  rw [e0, laneSInt, hu]
  simp only [evalIntCmpCond, bne]
  rw [Bool.not_eq_eq_eq_not, ← decide_not, Bool.beq_eq_decide_eq, decide_eq_decide, ne_eq, Classical.not_not, ex]
  rcases h with rfl | rfl <;> simp <;> split <;> omega

theorem x_cmpne (h : k = 32 ∨ k = 64) (s : St) (c : BitVec 5)
    (hp : ∀ e, e < count k s → activePredElem (s.readPReg 0) e (k / 8) = decide (e < 128 / k)) : ∃ p ps,
    execInstPure (.sve (.intCmpImm (elem k) .ne 0 c 0 1)) s = ((s.writePReg 1 p).setPState ps).advancePC ∧
      ∀ e, e < count k s → activePredElem p e (k / 8) = decide (e < 128 / k ∧ laneAt k (s.vregs.regs c) e ≠ 0) := by
  refine ⟨_, _, rfl, fun e he => ?_⟩
  have hc := count_le h s
  rw [elem_bytes h, elem_bits h]
  refine (pred_fold (by omega) (by omega) (by change count k s * _ ≤ _; rcases h with rfl | rfl <;> omega) _ e he).trans ?_
  change (if activePredElem (s.readPReg 0) e (k / 8) = true then _ else false) = _
  rw [hp e he]
  by_cases h1 : e < 128 / k
  · simp only [h1, decide_true, ite_true, true_and, isUnsignedCmp, Bool.false_eq_true, ite_false]
    rw [get_read h s c e h1]
    exact sint_zero h _
  · simp [h1]

/-- The kept lanes among the first `e`. -/
def keptN (k : Nat) (c a : BitVec 128) (e : Nat) : List (BitVec k) :=
  (List.range (min e (128 / k))).filterMap fun i => if laneAt k c i = 0 then none else some (laneAt k a i)

theorem x_compact (h : k = 32 ∨ k = 64) (s : St) (c : BitVec 128) (a d : BitVec 5)
    (hp : ∀ e, e < count k s → activePredElem (s.readPReg 1) e (k / 8) = decide (e < 128 / k ∧ laneAt k c e ≠ 0)) :
    ∃ z, execInstPure (.sve (.compact (k = 64) 1 a d)) s = (s.writeZReg d z).advancePC ∧
      ∀ j, j < 128 / k → getZLane64 z j k = ((kept k c (s.vregs.regs a)).getD j 0).setWidth 64 := by
  have hs : (if decide (k = 64) = true then SveElemSize.D64 else .S32) = elem k := by
    rcases h with rfl | rfl <;> rfl
  have hc := count_le h s
  refine ⟨_, rfl, ?_⟩
  rw [hs, elem_bits h, elem_bytes h]
  have key := foldNat_ind (fun e (st : BitVec 2048 × Nat) => st.2 = (keptN k c (s.vregs.regs a) e).length ∧
      ∀ j, j < 128 / k → getZLane64 st.1 j k = ((keptN k c (s.vregs.regs a) e).getD j 0).setWidth 64)
    (fun e (st : BitVec 2048 × Nat) => if activePredElem (s.readPReg 1) e (k / 8) then
          (setZLane64 st.1 st.2 k (getZLane64 (s.readZReg a) e k), st.2 + 1)
        else (st.1, st.2)) (count k s) (0#2048, 0) ?_ ?_
  · intro j hj
    have := key.2 j hj
    rwa [keptN, Nat.min_eq_right hc.2] at this
  · refine ⟨by simp [keptN], fun j _ => ?_⟩
    apply BitVec.eq_of_getLsbD_eq; intro i _
    rw [get_bit h]; simp [keptN]
  · rintro e ⟨acc, x⟩ he ⟨hx, hl⟩
    simp only at hx hl
    simp only [hp e he]
    by_cases h1 : e < 128 / k
    · have hk : keptN k c (s.vregs.regs a) (e + 1) = keptN k c (s.vregs.regs a) e ++
          (if laneAt k c e = 0 then none else some (laneAt k (s.vregs.regs a) e)).toList := by
        rw [keptN, keptN, Nat.min_eq_left (by omega), Nat.min_eq_left (by omega), List.range_succ,
          List.filterMap_append]
        congr 1
      rw [hk]
      by_cases h2 : laneAt k c e = 0
      · simpa [h2] using ⟨hx, hl⟩
      · simp only [h1, h2, ne_eq, not_false_eq_true, and_self, decide_true, ite_true, ite_false, Option.toList_some]
        refine ⟨by simp [hx], fun j hj => ?_⟩
        rw [get_set h _ _ _ _ (by rcases h with rfl | rfl <;> omega), get_read h s a e h1]
        by_cases h3 : j = x
        · rw [ite_eq_left h3, h3, hx]
          rw [wide_mask h]; simp
        · rw [ite_eq_right h3, hl j hj]
          simp only [List.getD_eq_getElem?_getD]
          by_cases h4 : j < (keptN k c (s.vregs.regs a) e).length
          · rw [List.getElem?_append_left h4]
          · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by simp; omega)]
    · have hk : keptN k c (s.vregs.regs a) (e + 1) = keptN k c (s.vregs.regs a) e := by
        rw [keptN, keptN, Nat.min_eq_right (by omega), Nat.min_eq_right (by omega)]
      rw [hk]
      simpa [h1] using ⟨hx, hl⟩

theorem writeZ_vec (h : k = 32 ∨ k = 64) (s : St) (d : BitVec 5) (z : BitVec 2048) (f : Nat → BitVec k)
    (hz : ∀ j, j < 128 / k → getZLane64 z j k = (f j).setWidth 64) :
    (s.writeZReg d z).vregs.regs d = vec k f := by
  rw [writeZ_lo, ite_eq_left rfl]
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  have hk : 0 < k := by omega
  have hm := Nat.mod_lt j hk
  have hq : j / k < 128 / k := by rcases h with rfl | rfl <;> omega
  have := congrArg (·.getLsbD (j % k)) (hz _ hq)
  simp only [get_bit h, BitVec.getLsbD_setWidth, hm, show j % k < 64 by omega, decide_true, Bool.true_and,
    Nat.mul_comm (j / k) k, Nat.div_add_mod] at this
  rw [BitVec.getLsbD_setWidth, BitVec.getLsbD_and, zMask_bit, vec_bit, this]
  simp [hj]; omega

end ArmLower
