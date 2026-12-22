/-!
# Maximum subarray in linear time

`max_subarray_rewrite`: a loop over all starts, each scanning all ends and keeping the best sum,
returns what one linear pass returns. `seg_cat` and `join_seg`: that pass may be cut into consecutive
segments that are summarized independently, which is what the generated SIMD and threaded code does.
-/

namespace LeanNative.Rewrite.MaxSubarray

/-- State after `n` elements: best sum ending here (or 0 for the empty one), and best so far. -/
def scan (x : Nat → Int) (n : Nat) (init : Int) : Int × Int :=
  n.fold (fun k _ s => (max 0 (s.1 + x k), max s.2 (s.1 + x k))) (0, init)

/-! ## Segments -/

structure Seg where
  sum : Int
  pre : Int
  suf : Int
  best : Int

/-- Summary of `x k, …, x (k + m - 1)`: total, best nonempty prefix, best suffix or 0, best. -/
def seg (x : Nat → Int) (k m : Nat) : Seg :=
  m.fold (fun i _ s =>
    ⟨s.sum + x (k + i), max s.pre (s.sum + x (k + i)), max 0 (s.suf + x (k + i)), max s.best (s.suf + x (k + i))⟩)
    ⟨0, x k, 0, x k⟩

/-- Continue a scan with a whole segment. -/
def join (s : Int × Int) (t : Seg) : Int × Int :=
  (max t.suf (s.1 + t.sum), max s.2 (max t.best (s.1 + t.pre)))

/-- Summary of two adjacent segments. -/
def cat (a b : Seg) : Seg :=
  ⟨a.sum + b.sum, max a.pre (a.sum + b.pre), max b.suf (a.suf + b.sum), max (max a.best b.best) (a.suf + b.pre)⟩

theorem seg_succ (x : Nat → Int) (k m : Nat) : seg x k (m + 1) =
    ⟨(seg x k m).sum + x (k + m), max (seg x k m).pre ((seg x k m).sum + x (k + m)),
     max 0 ((seg x k m).suf + x (k + m)), max (seg x k m).best ((seg x k m).suf + x (k + m))⟩ := by
  rw [seg, Nat.fold_succ]; rfl

theorem seg_zero (x : Nat → Int) (k : Nat) : seg x k 0 = ⟨0, x k, 0, x k⟩ := rfl

theorem suf_nonneg (x : Nat → Int) (k m : Nat) : 0 ≤ (seg x k m).suf := by
  cases m with
  | zero => exact Int.le_refl _
  | succ m => rw [seg_succ]; exact Int.le_max_left _ _

theorem seg_cat (x : Nat → Int) (k m m' : Nat) (hm : 0 < m') :
    seg x k (m + m') = cat (seg x k m) (seg x (k + m) m') := by
  have h0 := suf_nonneg x k m
  induction m' with
  | zero => omega
  | succ n ih =>
    rw [← Nat.add_assoc, seg_succ, seg_succ x (k + m)]
    by_cases h : n = 0
    · subst h
      simp only [Nat.add_zero, seg_zero, cat, Seg.mk.injEq]
      refine ⟨?_, ?_, ?_, ?_⟩ <;> omega
    · rw [ih (by omega)]
      simp only [cat, Nat.add_assoc, Seg.mk.injEq]
      refine ⟨?_, ?_, ?_, ?_⟩ <;> omega

theorem scan_nonneg (x : Nat → Int) (n : Nat) (init : Int) : 0 ≤ (scan x n init).1 := by
  cases n with
  | zero => simp [scan]
  | succ n => rw [scan, Nat.fold_succ]; exact Int.le_max_left _ _

theorem join_seg (x : Nat → Int) (init : Int) (k m : Nat) (hm : 0 < m) :
    join (scan x k init) (seg x k m) = scan x (k + m) init := by
  have h0 := scan_nonneg x k init
  induction m with
  | zero => omega
  | succ m ih =>
    have e : scan x (k + (m + 1)) init = (max 0 ((scan x (k + m) init).1 + x (k + m)), max (scan x (k + m) init).2 ((scan x (k + m) init).1 + x (k + m))) := by
      rw [← Nat.add_assoc, scan, Nat.fold_succ]; rfl
    rw [e]
    by_cases h : m = 0
    · subst h
      simp only [seg_succ, seg_zero, join, Nat.add_zero]
      apply Prod.ext <;> simp only <;> omega
    · rw [← ih (by omega), seg_succ]
      simp only [join]
      apply Prod.ext <;> simp only <;> omega

/-! ## What the result is -/

def pre (x : Nat → Int) : Nat → Int
  | 0 => 0
  | n + 1 => pre x n + x n

/-- `r` is the largest of `init` and the sums from a start `< m` to an end `≤ n`. -/
structure IsBest (x : Nat → Int) (m n : Nat) (init r : Int) : Prop where
  init_le : init ≤ r
  le : ∀ i j, i < j → i < m → j ≤ n → pre x j - pre x i ≤ r
  mem : r = init ∨ ∃ i j, i < j ∧ i < m ∧ j ≤ n ∧ r = pre x j - pre x i

theorem IsBest.unique {x m n init r s} (h : IsBest x m n init r) (k : IsBest x m n init s) : r = s := by
  have a : ∀ {r s}, IsBest x m n init r → IsBest x m n init s → r ≤ s := by
    intro r s h k
    rcases h.mem with e | ⟨i, j, h1, h2, h3, e⟩
    · rw [e]; exact k.init_le
    · rw [e]; exact k.le i j h1 h2 h3
  exact Int.le_antisymm (a h k) (a k h)

theorem scan_isBest (x : Nat → Int) (n : Nat) (init : Int) :
    ((∀ i, i ≤ n → pre x n - pre x i ≤ (scan x n init).1) ∧ ∃ i, i ≤ n ∧ (scan x n init).1 = pre x n - pre x i)
    ∧ IsBest x n n init (scan x n init).2 := by
  induction n with
  | zero =>
    refine ⟨⟨fun i hi => ?_, 0, Nat.le_refl _, by simp [scan]⟩, ⟨by simp [scan], by omega, .inl (by simp [scan])⟩⟩
    have : i = 0 := by omega
    subst this; simp [scan]
  | succ n ih =>
    obtain ⟨⟨h1, i0, h2, h3⟩, h4, h5, h6⟩ := ih
    have e : scan x (n + 1) init = (max 0 ((scan x n init).1 + x n), max (scan x n init).2 ((scan x n init).1 + x n)) := by
      rw [scan, Nat.fold_succ]; rfl
    have p : pre x (n + 1) = pre x n + x n := rfl
    rw [e]
    refine ⟨⟨fun i hi => ?_, ?_⟩, ⟨?_, fun i j hij hi hj => ?_, ?_⟩⟩
    · by_cases hn : i = n + 1
      · subst hn; simp only; omega
      · have := h1 i (by omega); simp only; omega
    · by_cases hs : 0 ≤ (scan x n init).1 + x n
      · exact ⟨i0, by omega, by simp only; omega⟩
      · exact ⟨n + 1, Nat.le_refl _, by simp only; omega⟩
    · simp only; omega
    · by_cases hn : j = n + 1
      · subst hn; have := h1 i (by omega); simp only; omega
      · have := h5 i j hij (by omega) (by omega); simp only; omega
    · by_cases hs : (scan x n init).2 ≤ (scan x n init).1 + x n
      · exact .inr ⟨i0, n + 1, by omega, by omega, Nat.le_refl _, by simp only; omega⟩
      · rcases h6 with h | ⟨i, j, a, b, c, d⟩
        · exact .inl (by simp only; omega)
        · exact .inr ⟨i, j, a, by omega, by omega, by simp only; omega⟩

/-! ## The user's program -/

/-- Element `k` as an integer. -/
def elem {α : Type} (a : Array α) (f : α → Int64) (k : Nat) : Int := if h : k < a.size then (f a[k]).toInt else 0

/-- Reference meaning of the generated code. -/
def best {α : Type} (f : α → Int64) (a : Array α) (init : Int64) (_ : a.size < 2 ^ 30) : Int64 :=
  Int64.ofInt (scan (elem a f) a.size init.toInt).2

theorem pre_bound (x : Nat → Int) (hx : ∀ k, -2 ^ 32 ≤ x k ∧ x k ≤ 2 ^ 32) (i j : Nat) (h : i ≤ j) :
    -2 ^ 32 * (j - i : Int) ≤ pre x j - pre x i ∧ pre x j - pre x i ≤ 2 ^ 32 * (j - i : Int) := by
  induction j with
  | zero => have : i = 0 := by omega
            subst this; simp
  | succ j ih =>
    by_cases hj : i = j + 1
    · subst hj; simp
    · have := ih (by omega); have := hx j; simp only [pre]; omega

theorem max_subarray_rewrite {α : Type} (a : Array α) (f : α → Int64)
    (hf : ∀ x, -2 ^ 32 ≤ (f x).toInt ∧ (f x).toInt ≤ 2 ^ 32) (g : Nat → Int64 → Int64 → Int64)
    (hstep : ∀ j s b, (h : j < a.size) → g j s b = g (j + 1) (s + f a[j]) (if b < s + f a[j] then s + f a[j] else b))
    (hstop : ∀ j s b, ¬ j < a.size → g j s b = b) (init : Int64) (hn : a.size < 2 ^ 30) :
    a.size.fold (fun i _ b => g i 0 b) init = best f a init hn := by
  have hx : ∀ k, -2 ^ 32 ≤ elem a f k ∧ elem a f k ≤ 2 ^ 32 := by
    intro k; unfold elem; split
    · exact hf _
    · omega
  -- one inner loop
  have inner : ∀ d i j s b, i ≤ j → j + d = a.size → s.toInt = pre (elem a f) j - pre (elem a f) i →
      b.toInt ≤ (g j s b).toInt
      ∧ (∀ j', j < j' → j' ≤ a.size → pre (elem a f) j' - pre (elem a f) i ≤ (g j s b).toInt)
      ∧ ((g j s b).toInt = b.toInt ∨ ∃ j', j < j' ∧ j' ≤ a.size ∧ (g j s b).toInt = pre (elem a f) j' - pre (elem a f) i) := by
    intro d
    induction d with
    | zero =>
      intro i j s b _ hj _
      rw [hstop j s b (by omega)]
      exact ⟨Int.le_refl _, by omega, .inl rfl⟩
    | succ d ih =>
      intro i j s b hij hj hs
      have hlt : j < a.size := by omega
      have he : elem a f j = (f a[j]).toInt := by simp [elem, hlt]
      have hp : pre (elem a f) (j + 1) = pre (elem a f) j + elem a f j := rfl
      have hb := pre_bound _ hx i (j + 1) (by omega)
      have hs' : (s + f a[j]).toInt = pre (elem a f) (j + 1) - pre (elem a f) i := by
        rw [Int64.toInt_add, Int.bmod_eq_of_le (by omega) (by omega)]; omega
      rw [hstep j s b hlt]
      obtain ⟨h1, h2, h3⟩ := ih i (j + 1) (s + f a[j]) (if b < s + f a[j] then s + f a[j] else b) (by omega) (by omega) hs'
      generalize g (j + 1) (s + f a[j]) (if b < s + f a[j] then s + f a[j] else b) = r at *
      have hm : (if b < s + f a[j] then s + f a[j] else b).toInt = max b.toInt (s + f a[j]).toInt := by
        split <;> rename_i hc <;> rw [Int64.lt_iff_toInt_lt] at hc <;> omega
      rw [hm] at h1 h3
      refine ⟨by omega, fun j' h h' => ?_, ?_⟩
      · by_cases hj' : j' = j + 1
        · subst hj'; omega
        · exact h2 j' (by omega) h'
      · rcases h3 with h3 | ⟨j', a1, a2, a3⟩
        · by_cases hc : b.toInt ≤ (s + f a[j]).toInt
          · exact .inr ⟨j + 1, by omega, by omega, by omega⟩
          · exact .inl (by omega)
        · exact .inr ⟨j', by omega, a2, a3⟩
  -- all starts below `m`
  have outer : ∀ m, m ≤ a.size → IsBest (elem a f) m a.size init.toInt (m.fold (fun i _ b => g i 0 b) init).toInt := by
    intro m
    induction m with
    | zero => exact fun _ => ⟨by simp, by omega, .inl (by simp)⟩
    | succ m ih =>
      intro hm
      obtain ⟨h1, h2, h3⟩ := ih (by omega)
      rw [Nat.fold_succ]
      generalize m.fold (fun i _ b => g i 0 b) init = b at *
      obtain ⟨k1, k2, k3⟩ := inner (a.size - m) m m 0 b (Nat.le_refl _) (by omega) (by simp)
      refine ⟨by omega, fun i j hij hi hj => ?_, ?_⟩
      · by_cases him : i = m
        · subst him; exact k2 j hij hj
        · have := h2 i j hij (by omega) hj; omega
      · rcases k3 with k3 | ⟨j, a1, a2, a3⟩
        · rw [k3]
          rcases h3 with h3 | ⟨i, j, b1, b2, b3, b4⟩
          · exact .inl h3
          · exact .inr ⟨i, j, b1, by omega, b3, b4⟩
        · exact .inr ⟨m, j, a1, by omega, a2, a3⟩
  have h := (outer a.size (Nat.le_refl _)).unique (scan_isBest (elem a f) a.size init.toInt).2
  rw [best, ← h, Int64.ofInt_toInt]

/-- The rewrite, with the size check that rules out overflow done at run time. -/
theorem max_subarray_guarded {α : Type} (a : Array α) (f : α → Int64)
    (hf : ∀ x, -2 ^ 32 ≤ (f x).toInt ∧ (f x).toInt ≤ 2 ^ 32) (g : Nat → Int64 → Int64 → Int64)
    (hstep : ∀ j s b, (h : j < a.size) → g j s b = g (j + 1) (s + f a[j]) (if b < s + f a[j] then s + f a[j] else b))
    (hstop : ∀ j s b, ¬ j < a.size → g j s b = b) (init : Int64) :
    a.size.fold (fun i _ b => g i 0 b) init
      = if h : a.size < 2 ^ 30 then best f a init h else a.size.fold (fun i _ b => g i 0 b) init := by
  split
  · exact max_subarray_rewrite a f hf g hstep hstop init _
  · rfl

/-! ## Side conditions -/

theorem bound_int32 (x : Int32) : -2 ^ 32 ≤ x.toInt64.toInt ∧ x.toInt64.toInt ≤ 2 ^ 32 := by
  have := x.le_toInt; have := x.toInt_lt; rw [Int32.toInt_toInt64]; omega
theorem bound_int16 (x : Int16) : -2 ^ 32 ≤ x.toInt64.toInt ∧ x.toInt64.toInt ≤ 2 ^ 32 := by
  have := x.le_toInt; have := x.toInt_lt; rw [Int16.toInt_toInt64]; omega
theorem bound_int8 (x : Int8) : -2 ^ 32 ≤ x.toInt64.toInt ∧ x.toInt64.toInt ≤ 2 ^ 32 := by
  have := x.le_toInt; have := x.toInt_lt; rw [Int8.toInt_toInt64]; omega

theorem pick_le (b t : Int64) : (if b ≤ t then t else b) = if b < t then t else b := by
  rw [← Int64.toInt_inj]; simp only [Int64.le_iff_toInt_le, Int64.lt_iff_toInt_lt]; split <;> split <;> omega
theorem pick_lt' (b t : Int64) : (if t < b then b else t) = if b < t then t else b := by
  rw [← Int64.toInt_inj]; simp only [Int64.lt_iff_toInt_lt]; split <;> split <;> omega
theorem pick_le' (b t : Int64) : (if t ≤ b then b else t) = if b < t then t else b := by
  rw [← Int64.toInt_inj]; simp only [Int64.le_iff_toInt_le, Int64.lt_iff_toInt_lt]; split <;> split <;> omega
theorem pick_max (b t : Int64) : max b t = if b < t then t else b := pick_le b t
theorem pick_max' (b t : Int64) : max t b = if b < t then t else b := pick_le' b t

end LeanNative.Rewrite.MaxSubarray

namespace LeanNative.Rewrite
open MaxSubarray

/-- The recursion `g` takes one element, updates the running sum and keeps the larger value. -/
macro "max_step" g:ident : tactic => `(tactic| (
  intro j s b h
  rw [$g:ident]
  first
  | (simp only [h, ↓reduceDIte, ↓reduceIte, getElem!_pos]; done)
  | (simp only [h, ↓reduceDIte, ↓reduceIte, getElem!_pos, gt_iff_lt, ge_iff_le, Int64.add_comm _ s]
     first
     | done
     | rfl
     | (rw [pick_le]; done)
     | (rw [pick_lt']; done)
     | (rw [pick_le']; done)
     | (rw [pick_max]; done)
     | (rw [pick_max']; done))))

/-- The recursion `g` returns its best value at the end of the array. -/
macro "max_stop" g:ident : tactic => `(tactic| (
  intro j s b h
  rw [$g:ident]
  simp only [h, ↓reduceDIte, ↓reduceIte]
  try rfl
  done))

end LeanNative.Rewrite
