module

public import Kernels.Arrays

/-! Masks made by comparisons, and the lanes that a compress keeps. -/

@[expose] public section
namespace Kernels
open X86 X86.User X86.Insn
variable {n w : Nat}

theorem getLsbD_setBit (x : Bits n) (k : Nat) (b : Bool) (i : Nat) :
    (Bits.setBit x k b).getLsbD i = if i = k ∧ i < n then b else x.getLsbD i := by
  rw [Bits.setBit, getLsbD_splice]
  by_cases e : i = k
  · subst e
    by_cases lt : i < n <;> cases b <;> simp [lt, Bits.ofBool, Bits.ofNat]
  · rw [ite_eq_right (by omega), ite_eq_right (by simp [e])]

/-- The mask with bit `i` equal to `p i` for the listed `i`, and zero elsewhere. -/
theorem getLsbD_ofFlags (p : Nat → Bool) (lanes : List Nat) (i : Nat) :
    (Bits.ofFlags n (lanes.map fun k => (k, p k))).getLsbD i =
      (decide (i < n) && decide (i ∈ lanes) && p i) := by
  have go (x : Bits n) : ((lanes.map fun k => (k, p k)).foldl
      (fun x q => Bits.setBit x q.1 q.2) x).getLsbD i =
      if i < n ∧ i ∈ lanes then p i else x.getLsbD i := by
    induction lanes generalizing x with
    | nil => simp
    | cons k lanes ih =>
      rw [List.map_cons, List.foldl_cons, ih, getLsbD_setBit]
      by_cases a : i < n
      · by_cases b : i ∈ lanes
        · simp only [a, b, List.mem_cons, or_true, and_self, ite_true]
        · by_cases c : i = k
          · subst c; simp only [a, b, List.mem_cons, true_or, and_self, and_false, ite_true, ite_false]
          · simp only [a, b, c, List.mem_cons, or_self, and_false, false_and, ite_false]
      · simp only [a, and_false, false_and, ite_false]
  rw [Bits.ofFlags, go]
  by_cases a : i < n <;> by_cases b : i ∈ lanes <;> simp [a, b]

/-- Consecutive lanes from lane `k` on, written over `rest`. -/
theorem getLsbD_consecutive (pos : 0 < w) (ys : List (Bits w)) (rest : Bits n) (k i : Nat) :
    (setLanes rest ((ys.zipIdx k).map fun y => (y.2, y.1))).getLsbD i =
      if k ≤ i / w ∧ i / w < k + ys.length ∧ i < n then
        (ys.getD (i / w - k) 0#w).getLsbD (i % w) else rest.getLsbD i := by
  rw [setLanes, List.foldl_map]
  induction ys generalizing rest k with
  | nil => rw [ite_eq_right (by rw [List.length_nil]; omega)]; rfl
  | cons y ys ih =>
    rw [List.zipIdx_cons, List.foldl_cons, ih, getLsbD_splice, List.length_cons]
    have split := Nat.div_add_mod i w
    have small := Nat.mod_lt i pos
    by_cases here : i / w = k
    · subst here
      rw [ite_eq_right (by omega)]
      by_cases lt : i < n
      · rw [ite_eq_left (by dsimp only; omega), ite_eq_left (by omega), Nat.sub_self]
        dsimp only
        rw [show i - w * (i / w) = i % w by omega]; rfl
      · rw [ite_eq_right (by omega), ite_eq_right (by omega)]
    · have out : ¬ (w * k ≤ i ∧ i < w * k + w ∧ i < n) := by
        rintro ⟨lo, hi, _⟩
        exact here (by rw [Nat.div_eq_iff pos]; rw [Nat.mul_comm]; omega)
      dsimp only
      rw [ite_eq_right out]
      by_cases past : k + 1 ≤ i / w ∧ i / w < k + 1 + ys.length ∧ i < n
      · rw [ite_eq_left past, ite_eq_left (by omega), show i / w - k = i / w - (k + 1) + 1 by omega,
          List.getD_cons_succ]
      · rw [ite_eq_right past, ite_eq_right (by omega)]

/-- A compress with zeroing holds the chosen lanes in order, and then zeros. -/
theorem compressLanes_zero (pos : 0 < w) (lanes : List Nat) (x : Bits n) :
    compressLanes w lanes (0#n) x = Bits.ofList n (lanes.map (x.lane w)) := by
  refine BitVec.eq_of_getLsbD_eq fun i lt => ?_
  have e : lanes.zipIdx.map (fun l => (l.2, x.lane w l.1)) =
      ((lanes.map (x.lane w)).zipIdx 0).map fun y => (y.2, y.1) := by
    rw [List.zipIdx_map, List.map_map]; rfl
  rw [compressLanes, e, getLsbD_consecutive pos, getLsbD_ofList pos lt]
  by_cases inside : i / w < (lanes.map (x.lane w)).length
  · rw [ite_eq_left ⟨Nat.zero_le _, by omega, lt⟩, Nat.sub_zero]
  · rw [ite_eq_right (by omega)]
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_lt inside)]

theorem ofList_zeros (pos : 0 < w) (xs : List (Bits w)) (k : Nat) :
    Bits.ofList n (xs ++ List.replicate k 0#w) = Bits.ofList n xs := by
  refine BitVec.eq_of_getLsbD_eq fun i lt => ?_
  rw [getLsbD_ofList pos lt, getLsbD_ofList pos lt]
  congr 1
  simp only [List.getD_eq_getElem?_getD]
  by_cases inside : i / w < xs.length
  · rw [List.getElem?_append_left inside]
  · rw [List.getElem?_append_right (by omega), List.getElem?_eq_none (Nat.le_of_not_lt inside),
      List.getElem?_replicate]
    split <;> rfl

/-- The lanes of an array whose element satisfies `p`, read in order, are the filtered array. -/
theorem filter_lanes (p : Bits w → Bool) (xs : List (Bits w)) :
    ((List.range xs.length).filter fun i => p (xs.getD i 0#w)).map (xs.getD · 0#w) =
      xs.filter p := by
  have e : (List.range xs.length).map (xs.getD · 0#w) = xs := by
    refine List.ext_getElem (by simp) fun i h _ => ?_
    simp at h ⊢
    simp [List.getElem?_eq_getElem h]
  conv => rhs; rw [← e]
  rw [List.filter_map]; rfl

/-- The lanes that a mask from a comparison of `xs` keeps. -/
theorem compress_filter (pos : 0 < w) (xs : List (Bits w)) (size : n = w * xs.length) (p : Bits w → Bool)
    (k : Nat → Bool) (mask : ∀ i < xs.length, k i = p (xs.getD i 0#w)) :
    compressLanes w ((List.range xs.length).filter k) (0#n) (Bits.ofList n xs) =
      Bits.ofList n (xs.filter p) := by
  have count : n / w = xs.length := by rw [size, Nat.mul_div_cancel_left _ pos]
  rw [compressLanes_zero pos, ← filter_lanes p xs]
  congr 1
  rw [List.filter_congr fun i m => mask i (List.mem_range.1 m)]
  refine List.map_congr_left fun i m => ?_
  exact lane_ofList pos (count ▸ List.mem_range.1 (List.mem_filter.1 m).1)

/-- The number of ones in such a mask is the number of kept elements. -/
theorem ones_filter {m : Nat} (xs : List (Bits w)) (p : Bits w → Bool) (k : Bits m)
    (fits : xs.length ≤ m)
    (mask : ∀ i, k.getLsbD i = (decide (i < xs.length) && p (xs.getD i 0#w))) :
    (Bits.onePositions k).length = (xs.filter p).length := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le fits
  rw [← filter_lanes p xs, List.length_map, Bits.onePositions, List.range_add, List.filter_append,
    List.length_append]
  have none : ((List.range d).map (xs.length + ·)).filter (Bits.bit k) = [] := by
    refine List.filter_eq_nil_iff.2 fun i m => ?_
    obtain ⟨j, _, rfl⟩ := List.mem_map.1 m
    show ¬ BitVec.getLsbD k _ = true
    simp [mask, show ¬ xs.length + j < xs.length by omega]
  rw [none, List.length_nil, Nat.add_zero]
  congr 1
  refine List.filter_congr fun i m => ?_
  show BitVec.getLsbD k i = _
  simp [mask, List.mem_range.1 m]

end Kernels
