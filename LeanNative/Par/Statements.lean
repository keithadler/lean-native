/-! # Source-level laws behind the parallel rules

These are facts about the source programs only. Nothing here says that the recogniser, the emitted
LNIR0 or the thread functions compute them. -/
namespace LeanNative.Par.Statements

/-! ## Rule R1: reductions may be cut into chunks -/

theorem foldl_from {α} (op : α → α → α) (z : α) (assoc : ∀ a b c, op (op a b) c = op a (op b c))
    (left : ∀ a, op z a = a) (right : ∀ a, op a z = a) (f : Nat → α) (l : List Nat) (a : α) :
    l.foldl (fun acc i => op acc (f i)) a = op a (l.foldl (fun acc i => op acc (f i)) z) := by
  induction l generalizing a with
  | nil => simp [right]
  | cons x xs ih =>
    simp only [List.foldl_cons]
    rw [ih (op a (f x)), ih (op z (f x)), left, assoc]

/-- The fold over two adjacent ranges is the combination of the two folds from the identity. -/
theorem reduce_split {α} (op : α → α → α) (z : α) (assoc : ∀ a b c, op (op a b) c = op a (op b c))
    (left : ∀ a, op z a = a) (right : ∀ a, op a z = a) (f : Nat → α) (lo len more : Nat) :
    (List.range' lo (len + more)).foldl (fun acc i => op acc (f i)) z =
      op ((List.range' lo len).foldl (fun acc i => op acc (f i)) z)
        ((List.range' (lo + len) more).foldl (fun acc i => op acc (f i)) z) := by
  rw [← List.range'_append_1, List.foldl_append, foldl_from op z assoc left right]

/-! ## Rules R2, R3: each slot depends on its index only -/

/-- A push loop whose element reads only the index is `Array.ofFn`: slots may be written in any order. -/
theorem push_loop {α} (f : Nat → α) (n : Nat) :
    n.fold (fun i _ out => out.push (f i)) #[] = Array.ofFn (fun i : Fin n => f i) := by
  induction n with
  | zero => simp
  | succ n ih => rw [Nat.fold_succ, ih, Array.ofFn_succ]; rfl

/-- Nested push loops: slot `s` holds `f (s / m) (s % m)`. Stated, not proved. -/
def NestedPushLoop : Prop :=
  ∀ (α : Type) (f : Nat → Nat → α) (n m : Nat),
    n.fold (fun i _ out => m.fold (fun j _ out => out.push (f i j)) out) #[] =
      Array.ofFn (fun s : Fin (n * m) => f (s / m) (s % m))

/-- R1 over a `map`/`filter` chain: the chain is one fold with the test and the element inlined. -/
theorem chain_fuse {α β γ} (a : Array α) (h : α → β) (p : β → Bool) (g : γ → β → γ) (z : γ) :
    ((a.map h).filter p).foldl g z = a.foldl (fun acc x => if p (h x) then g acc (h x) else acc) z := by
  rw [← Array.foldl_toList, ← Array.foldl_toList, Array.toList_filter, Array.toList_map,
    List.foldl_filter, List.foldl_map]

/-- R3: slot `i` of a mapped array reads element `i` only. -/
theorem map_slots {α β} (f : α → β) (a : Array α) :
    a.map f = Array.ofFn (fun i : Fin a.size => f a[i]) := by
  apply Array.ext <;> simp

/-! ## Rule R4: a forward key search over sorted keys is a binary search -/

def firstGE (keys : Array UInt32) (q : UInt32) (i : Nat) : Nat :=
  if h : i < keys.size then
    if keys[i] ≥ q then i else firstGE keys q (i + 1)
  else keys.size
termination_by keys.size - i

/-- The loop the emitter writes for `Exp.lowerBound`. -/
def bsearch (keys : Array UInt32) (q : UInt32) (lo hi : Nat) : Nat :=
  if h : lo < hi then
    let mid := (lo + hi) / 2
    if hm : mid < keys.size then
      if q ≤ keys[mid] then bsearch keys q lo mid else bsearch keys q (mid + 1) hi
    else lo
  else lo
termination_by hi - lo
decreasing_by all_goals omega

def Sorted (keys : Array UInt32) : Prop := ∀ i, (h : i + 1 < keys.size) → keys[i] ≤ keys[i + 1]

theorem sorted_le {keys : Array UInt32} (s : Sorted keys) (i d : Nat) (h : i + d < keys.size) :
    keys[i]'(by omega) ≤ keys[i + d] := by
  induction d with
  | zero => exact UInt32.le_refl _
  | succ d ih => exact UInt32.le_trans (ih (by omega)) (s (i + d) h)

/-- `r` is the first position whose key is at least `q`. -/
def First (keys : Array UInt32) (q : UInt32) (r : Nat) : Prop :=
  r ≤ keys.size ∧ (∀ j, (h : j < keys.size) → j < r → ¬ q ≤ keys[j]) ∧
    ((h : r < keys.size) → q ≤ keys[r])

theorem first_unique {keys q a b} (x : First keys q a) (y : First keys q b) : a = b := by
  obtain ⟨xa, xb, xc⟩ := x
  obtain ⟨ya, yb, yc⟩ := y
  rcases Nat.lt_trichotomy a b with h | h | h
  · exact absurd (xc (by omega)) (yb a (by omega) h)
  · exact h
  · exact absurd (yc (by omega)) (xb b (by omega) h)

theorem firstGE_first (keys : Array UInt32) (q : UInt32) (i : Nat) (hi : i ≤ keys.size)
    (below : ∀ j, (h : j < keys.size) → j < i → ¬ q ≤ keys[j]) : First keys q (firstGE keys q i) := by
  unfold firstGE
  split
  · rename_i h
    split
    · rename_i hit
      exact ⟨hi, below, fun _ => hit⟩
    · rename_i miss
      refine firstGE_first keys q (i + 1) h fun j hj lt => ?_
      rcases Nat.lt_succ_iff_lt_or_eq.mp lt with l | e
      · exact below j hj l
      · subst e; exact miss
  · exact ⟨Nat.le_refl _, fun j hj _ => below j hj (by omega), fun h => absurd h (Nat.lt_irrefl _)⟩
termination_by keys.size - i

theorem bsearch_first {keys : Array UInt32} (s : Sorted keys) (q : UInt32) (lo hi : Nat)
    (le : lo ≤ hi) (top : hi ≤ keys.size)
    (below : ∀ j, (h : j < keys.size) → j < lo → ¬ q ≤ keys[j])
    (above : (h : hi < keys.size) → q ≤ keys[hi]) : First keys q (bsearch keys q lo hi) := by
  unfold bsearch
  split
  · rename_i h
    have hm : (lo + hi) / 2 < keys.size := by omega
    simp only [hm, ↓reduceDIte]
    split
    · rename_i hit
      exact bsearch_first s q lo _ (by omega) (by omega) below (fun _ => hit)
    · rename_i miss
      refine bsearch_first s q _ hi (by omega) top (fun j hj lt hit => miss ?_) above
      have := sorted_le s j ((lo + hi) / 2 - j) (by omega)
      have e : j + ((lo + hi) / 2 - j) = (lo + hi) / 2 := by omega
      simp only [e] at this
      exact UInt32.le_trans hit this
  · have e : lo = hi := by omega
    subst e
    exact ⟨top, below, above⟩
termination_by hi - lo

theorem search_eq {keys : Array UInt32} (s : Sorted keys) (q : UInt32) :
    firstGE keys q 0 = bsearch keys q 0 keys.size :=
  first_unique (firstGE_first keys q 0 (Nat.zero_le _) (fun _ _ h => absurd h (Nat.not_lt_zero _)))
    (bsearch_first s q 0 keys.size (Nat.zero_le _) (Nat.le_refl _)
      (fun _ _ h => absurd h (Nat.not_lt_zero _)) (fun h => absurd h (Nat.lt_irrefl _)))

end LeanNative.Par.Statements
