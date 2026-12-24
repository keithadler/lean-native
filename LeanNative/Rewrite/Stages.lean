import Init
/-!
# Map, filter, map and fold in one loop

Every element passes through the same functions in the same order, so nothing is asked of the functions, the predicate
or the operator. No intermediate array is built.
-/
namespace LeanNative.Rules.Stages

variable {α β γ δ : Type}

/-- One element. As a function of its own it leaves the loop with a single recursive call: Lean's compiler would copy
the call into both branches, and clang then no longer vectorises the loop. -/
@[specialize] def step (f : α → β) (p : β → Bool) (g : β → γ) (op : δ → γ → δ) (acc : δ) (x : α) : δ :=
  let y := f x
  if p y then op acc (g y) else acc

@[specialize] def fusedLoop (f : α → β) (p : β → Bool) (g : β → γ) (op : δ → γ → δ) (a : Array α) (n : USize)
    (hn : n.toNat = a.size) (i : USize) (acc : δ) : δ :=
  if h : i < n then
    fusedLoop f p g op a n hn (i + 1) (step f p g op acc (a.uget i (hn ▸ USize.lt_iff_toNat_lt.mp h)))
  else acc
termination_by n.toNat - i.toNat
decreasing_by
  have h1 := USize.lt_iff_toNat_lt.mp h
  have h2 := n.toNat_lt_size
  have h3 : (i + 1).toNat = i.toNat + 1 := by
    rw [USize.toNat_add, USize.toNat_one]; exact Nat.mod_eq_of_lt (by unfold USize.size at h2; omega)
  omega

/-- The size test succeeds on all real arrays. Neither branch consumes `a`, so its owner frees it, not this function. -/
@[inline] def fused (f : α → β) (p : β → Bool) (g : β → γ) (op : δ → γ → δ) (b0 : δ) (a : Array α) : δ :=
  if h : a.usize.toNat = a.size then fusedLoop f p g op a a.usize h 0 b0
  else a.foldl (step f p g op) b0

theorem fusedLoop_eq (f : α → β) (p : β → Bool) (g : β → γ) (op : δ → γ → δ) (a : Array α) (n : USize)
    (hn : n.toNat = a.size) (i : USize) (acc : δ) :
    fusedLoop f p g op a n hn i acc =
      (a.toList.drop i.toNat).foldl (fun acc x => if p (f x) then op acc (g (f x)) else acc) acc := by
  fun_induction fusedLoop f p g op a n hn i acc with
  | case1 i acc h ih =>
    have h1 := USize.lt_iff_toNat_lt.mp h
    have h2 := n.toNat_lt_size
    have h3 : (i + 1).toNat = i.toNat + 1 := by
      rw [USize.toNat_add, USize.toNat_one]; exact Nat.mod_eq_of_lt (by unfold USize.size at h2; omega)
    have h4 : i.toNat < a.toList.length := by rw [Array.length_toList]; omega
    rw [ih, h3, List.drop_eq_getElem_cons h4, List.foldl_cons]
    rfl
  | case2 i acc h =>
    have h1 := mt USize.lt_iff_toNat_lt.mpr h
    rw [List.drop_eq_nil_of_le (by rw [Array.length_toList]; omega)]
    rfl

theorem rule {f : α → β} {p : β → Bool} {g : β → γ} {op : δ → γ → δ} {b0 : δ} {a : Array α} :
    (((a.map f).filter p).map g).foldl op b0 = fused f p g op b0 a := by
  have e : (((a.map f).filter p).map g).foldl op b0 = a.toList.foldl (step f p g op) b0 := by
    rw [← Array.foldl_toList, Array.toList_map, Array.toList_filter, Array.toList_map, List.foldl_map,
      List.foldl_filter, List.foldl_map]
    rfl
  rw [e]
  unfold fused
  split
  · rw [fusedLoop_eq, USize.toNat_zero, List.drop_zero]
    rfl
  · rw [Array.foldl_toList]

end LeanNative.Rules.Stages
