/-!
# Best sum of a contiguous part: all pairs of end points to one pass

The naive form tries every start and every end. The fast form keeps the best sum that ends at the current element
and takes eight elements at once when two sums over them show that nothing else can happen; an array that fits in the
cache is cut into eight parts that are summarised together.
The equation needs that no partial sum wraps: the elements are below `2^35` in size (side condition, proved from the
source) and there are at most `2^28` of them (tested at run time).
-/
namespace LeanNative.Rules.Subarray

universe u
variable {α : Type u}

/-! ## The general pattern: element function `f`, start value `b0` -/

def bestFromG (f : α → Int64) (a : Array α) (j : Nat) (s best : Int64) : Int64 :=
  if h : j < a.size then
    let s := s + f a[j]
    bestFromG f a (j + 1) s (if s > best then s else best)
  else best

def maxSubG (f : α → Int64) (b0 : Int64) (a : Array α) : Int64 :=
  a.size.fold (fun i _ best => bestFromG f a i 0 best) b0

/-! ## The efficient program -/

/-- Kadane with a `Nat` index. -/
@[specialize] def kadaneNat (f : α → Int64) (a : Array α) (i : Nat) (cur best : Int64) : Int64 :=
  if h : i < a.size then
    let x := f a[i]
    let cur := if cur > 0 then cur + x else x
    kadaneNat f a (i + 1) cur (if cur > best then cur else best)
  else best

/-- `max x 0`. The test looks at the sign bit as a `UInt64`: Lean compiles `Int64` literals to globals set at start-up,
which hide the constant from the C compiler. -/
@[inline] def pos (x : Int64) : Int64 := if x.toUInt64 < 9223372036854775808 then x else x - x
@[inline] def larger (b x : Int64) : Int64 := if x > b then x else b

theorem toInt_of_sign (x : Int64) : x.toUInt64 < 9223372036854775808 ↔ 0 ≤ x.toInt := by
  have h : x.toInt = (x.toUInt64.toNat : Int).bmod (2 ^ 64) := by
    show x.toBitVec.toInt = (x.toBitVec.toNat : Int).bmod (2 ^ 64)
    rw [BitVec.toInt_eq_toNat_bmod]
  have hl := x.toUInt64.toNat_lt
  rw [UInt64.lt_iff_toNat_lt, h, Int.bmod_def]
  show x.toUInt64.toNat < 9223372036854775808 ↔ _
  split <;> omega

theorem pos_toInt (x : Int64) : 0 ≤ (pos x).toInt ∧ x.toInt ≤ (pos x).toInt ∧ ((pos x).toInt = 0 ∨ (pos x).toInt = x.toInt) := by
  unfold pos
  split
  · rename_i h
    have h := (toInt_of_sign x).mp h
    omega
  · rename_i h
    have h := mt (toInt_of_sign x).mpr h
    rw [Int64.sub_self, Int64.toInt_zero]
    omega

theorem pos_add (cur x : Int64) : pos cur + x = if cur > 0 then cur + x else x := by
  have h := pos_toInt cur
  by_cases hc : cur > 0
  · rw [ite_eq_left hc]
    have hc := Int64.lt_iff_toInt_lt.mp hc
    rw [Int64.toInt_zero] at hc
    have : pos cur = cur := by apply Int64.toInt_inj.mp; omega
    rw [this]
  · rw [ite_eq_right hc]
    have hc : ¬ (0 : Int64).toInt < cur.toInt := fun h' => hc (Int64.lt_iff_toInt_lt.mpr h')
    rw [Int64.toInt_zero] at hc
    have : pos cur = 0 := by apply Int64.toInt_inj.mp; rw [Int64.toInt_zero]; omega
    rw [this, Int64.zero_add]

/-- Kadane with a machine word index; `n` is the size. -/
@[specialize] def kadaneLoop (f : α → Int64) (a : Array α) (n : USize) (hn : n.toNat = a.size)
    (i : USize) (cur best : Int64) : Int64 :=
  if h : i < n then
    let x := f (a.uget i (hn ▸ USize.lt_iff_toNat_lt.mp h))
    kadaneLoop f a n hn (i + 1) (pos cur + x) (larger best (pos cur + x))
  else best
termination_by n.toNat - i.toNat
decreasing_by
  have h1 := USize.lt_iff_toNat_lt.mp h
  have h2 := n.toNat_lt_size
  have h3 : (i + 1).toNat = i.toNat + 1 := by
    rw [USize.toNat_add, USize.toNat_one]; exact Nat.mod_eq_of_lt (by unfold USize.size at h2; omega)
  omega

/-- The size test succeeds on every real array; it replaces the unprovable fact that sizes fit in a word. -/
@[inline] def kadaneG (f : α → Int64) (b0 : Int64) (a : Array α) : Int64 :=
  if h : a.usize.toNat = a.size then kadaneLoop f a a.usize h 0 0 b0 else kadaneNat f a 0 0 b0

theorem kadaneLoop_eq (f : α → Int64) (a : Array α) (n : USize) (hn : n.toNat = a.size) (i : USize)
    (cur best : Int64) : kadaneLoop f a n hn i cur best = kadaneNat f a i.toNat cur best := by
  fun_induction kadaneLoop f a n hn i cur best with
  | case1 i cur best h x ih =>
    have h1 := USize.lt_iff_toNat_lt.mp h
    have h2 := n.toNat_lt_size
    have h3 : (i + 1).toNat = i.toNat + 1 := by
      rw [USize.toNat_add, USize.toNat_one]; exact Nat.mod_eq_of_lt (by unfold USize.size at h2; omega)
    rw [ih, h3, pos_add]
    conv => rhs; unfold kadaneNat
    rw [dite_eq_left (hn ▸ h1)]
    rfl
  | case2 i cur best h =>
    have h1 : ¬ i.toNat < a.size := fun h' => h (USize.lt_iff_toNat_lt.mpr (hn ▸ h'))
    unfold kadaneNat
    rw [dite_eq_right h1]

theorem kadaneG_eq (f : α → Int64) (b0 : Int64) (a : Array α) : kadaneG f b0 a = kadaneNat f a 0 0 b0 := by
  unfold kadaneG
  split
  · rw [kadaneLoop_eq, USize.toNat_zero]
  · rfl

/-! ## Exact prefix sums -/

/-- Sum of the first `k` elements in `Int`. -/
def pre (f : α → Int64) (a : Array α) : Nat → Int
  | 0 => 0
  | k + 1 => pre f a k + if h : k < a.size then (f a[k]).toInt else 0

/-- The condition: every subarray sum fits in `Int64`. -/
def Fits (f : α → Int64) (a : Array α) : Prop :=
  ∀ i j, i ≤ j → j ≤ a.size → -2 ^ 63 ≤ pre f a j - pre f a i ∧ pre f a j - pre f a i < 2 ^ 63

/-- `r` is the largest of `b0` and the sums from `s` to `e` with `D s e`. -/
def IsBest (f : α → Int64) (a : Array α) (b0 : Int64) (D : Nat → Nat → Prop) (r : Int64) : Prop :=
  b0.toInt ≤ r.toInt ∧ (r = b0 ∨ ∃ s e, D s e ∧ r.toInt = pre f a e - pre f a s) ∧
    ∀ s e, D s e → pre f a e - pre f a s ≤ r.toInt

theorem IsBest.unique {f : α → Int64} {a : Array α} {b0 : Int64} {D D' : Nat → Nat → Prop} {r r' : Int64}
    (h : IsBest f a b0 D r) (h' : IsBest f a b0 D' r') (hD : ∀ s e, D s e ↔ D' s e) : r = r' := by
  obtain ⟨h1, h2, h3⟩ := h
  obtain ⟨h1', h2', h3'⟩ := h'
  apply Int64.toInt_inj.mp
  apply Int.le_antisymm
  · rcases h2 with rfl | ⟨s, e, hd, he⟩
    · exact h1'
    · rw [he]; exact h3' s e ((hD s e).mp hd)
  · rcases h2' with rfl | ⟨s, e, hd, he⟩
    · exact h1
    · rw [he]; exact h3 s e ((hD s e).mpr hd)

/-- One more candidate sum. -/
theorem IsBest.step {f : α → Int64} {a : Array α} {b0 : Int64} {D D' : Nat → Nat → Prop} {best c : Int64}
    (h : IsBest f a b0 D best) (hsub : ∀ s e, D s e → D' s e)
    (hc : ∃ s e, D' s e ∧ c.toInt = pre f a e - pre f a s)
    (hnew : ∀ s e, D' s e → D s e ∨ pre f a e - pre f a s ≤ c.toInt) :
    IsBest f a b0 D' (if c > best then c else best) := by
  obtain ⟨h1, h2, h3⟩ := h
  split
  · rename_i hlt
    have hlt := Int64.lt_iff_toInt_lt.mp hlt
    refine ⟨by omega, Or.inr hc, fun s e hd => ?_⟩
    rcases hnew s e hd with hd | hd
    · have := h3 s e hd; omega
    · exact hd
  · rename_i hlt
    have hlt : ¬ best.toInt < c.toInt := fun h => hlt (Int64.lt_iff_toInt_lt.mpr h)
    refine ⟨h1, ?_, fun s e hd => ?_⟩
    · rcases h2 with h2 | ⟨s, e, hd, he⟩
      · exact Or.inl h2
      · exact Or.inr ⟨s, e, hsub s e hd, he⟩
    · rcases hnew s e hd with hd | hd
      · exact h3 s e hd
      · omega

theorem toInt_add_of_fits {x y : Int64} (h1 : -2 ^ 63 ≤ x.toInt + y.toInt) (h2 : x.toInt + y.toInt < 2 ^ 63) :
    (x + y).toInt = x.toInt + y.toInt := by
  rw [Int64.toInt_add]
  exact Int.bmod_eq_of_le (by omega) (by omega)

theorem pre_succ (f : α → Int64) (a : Array α) (k : Nat) (h : k < a.size) :
    pre f a (k + 1) = pre f a k + (f a[k]).toInt := by simp [pre, h]

/-! ## Both programs compute the best sum -/

theorem bestFromG_isBest (f : α → Int64) (a : Array α) (b0 : Int64) (hf : Fits f a) (i j : Nat) (s best : Int64)
    (hij : i ≤ j) (hj : j ≤ a.size) (hs : s.toInt = pre f a j - pre f a i)
    (h : IsBest f a b0 (fun s e => s < e ∧ e ≤ a.size ∧ (s < i ∨ s = i ∧ e ≤ j)) best) :
    IsBest f a b0 (fun s e => s < e ∧ e ≤ a.size ∧ s < i + 1) (bestFromG f a j s best) := by
  fun_induction bestFromG f a j s best with
  | case1 j s best hlt s' ih =>
    have hp := pre_succ f a j hlt
    have hb := hf i (j + 1) (by omega) hlt
    have hs' : s'.toInt = pre f a (j + 1) - pre f a i := by
      have : s'.toInt = s.toInt + (f a[j]).toInt := toInt_add_of_fits (by omega) (by omega)
      omega
    refine ih (by omega) hlt hs' (h.step ?_ ⟨i, j + 1, ⟨by omega, hlt, Or.inr ⟨rfl, Nat.le_refl _⟩⟩, hs'⟩ ?_)
    · intro s e hd; exact ⟨hd.1, hd.2.1, by omega⟩
    · intro s e hd
      by_cases he : s = i ∧ e = j + 1
      · right; rw [he.1, he.2, hs']; exact Int.le_refl _
      · left; exact ⟨hd.1, hd.2.1, by omega⟩
  | case2 j s best hlt =>
    refine ⟨h.1, ?_, fun s e hd => h.2.2 s e ⟨hd.1, hd.2.1, by omega⟩⟩
    rcases h.2.1 with h2 | ⟨s, e, hd, he⟩
    · exact Or.inl h2
    · exact Or.inr ⟨s, e, ⟨hd.1, hd.2.1, by omega⟩, he⟩

theorem fold_isBest (f : α → Int64) (a : Array α) (b0 : Int64) (hf : Fits f a) (m : Nat) (hm : m ≤ a.size) :
    IsBest f a b0 (fun s e => s < e ∧ e ≤ a.size ∧ s < m) (m.fold (fun i _ best => bestFromG f a i 0 best) b0) := by
  induction m with
  | zero => exact ⟨Int.le_refl _, Or.inl rfl, fun s e hd => absurd hd.2.2 (Nat.not_lt_zero _)⟩
  | succ m ih =>
    rw [Nat.fold_succ]
    have ih := ih (by omega)
    refine bestFromG_isBest f a b0 hf m m 0 _ (Nat.le_refl _) (by omega) (by simp) ?_
    refine ⟨ih.1, ?_, fun s e hd => ih.2.2 s e ⟨hd.1, hd.2.1, by omega⟩⟩
    rcases ih.2.1 with h2 | ⟨s, e, hd, he⟩
    · exact Or.inl h2
    · exact Or.inr ⟨s, e, ⟨hd.1, hd.2.1, Or.inl hd.2.2⟩, he⟩

/-- `cur` is the best sum of a nonempty subarray ending at `i`. -/
def IsCur (f : α → Int64) (a : Array α) (i : Nat) (cur : Int64) : Prop :=
  (i = 0 ∧ cur = 0) ∨
    (∃ s, s < i ∧ cur.toInt = pre f a i - pre f a s) ∧ ∀ s, s < i → pre f a i - pre f a s ≤ cur.toInt

theorem kadaneNat_isBest (f : α → Int64) (a : Array α) (b0 : Int64) (hf : Fits f a) (i : Nat) (cur best : Int64)
    (hi : i ≤ a.size) (hc : IsCur f a i cur) (h : IsBest f a b0 (fun s e => s < e ∧ e ≤ i) best) :
    IsBest f a b0 (fun s e => s < e ∧ e ≤ a.size) (kadaneNat f a i cur best) := by
  fun_induction kadaneNat f a i cur best with
  | case1 i cur best hlt x cur' ih =>
    have hp : pre f a (i + 1) = pre f a i + x.toInt := pre_succ f a i hlt
    have hc' : (∃ s, s < i + 1 ∧ cur'.toInt = pre f a (i + 1) - pre f a s) ∧
        ∀ s, s < i + 1 → pre f a (i + 1) - pre f a s ≤ cur'.toInt := by
      by_cases h0 : cur > 0
      · have e : cur' = cur + x := ite_eq_left h0
        have h0 := Int64.lt_iff_toInt_lt.mp h0
        rw [Int64.toInt_zero] at h0
        rcases hc with ⟨_, rfl⟩ | ⟨⟨s, hs, hcs⟩, hmax⟩
        · simp at h0
        · have hb := hf s (i + 1) (by omega) hlt
          have hadd : cur'.toInt = cur.toInt + x.toInt := by
            rw [e]; exact toInt_add_of_fits (by omega) (by omega)
          refine ⟨⟨s, by omega, by omega⟩, fun t ht => ?_⟩
          by_cases hti : t = i
          · subst hti; omega
          · have := hmax t (by omega); omega
      · have e : cur' = x := ite_eq_right h0
        have h0 : ¬ (0 : Int64).toInt < cur.toInt := fun h => h0 (Int64.lt_iff_toInt_lt.mpr h)
        rw [Int64.toInt_zero] at h0
        rw [e]
        refine ⟨⟨i, by omega, by omega⟩, fun t ht => ?_⟩
        by_cases hti : t = i
        · subst hti; omega
        · rcases hc with ⟨rfl, _⟩ | ⟨_, hmax⟩
          · omega
          · have := hmax t (by omega); omega
    refine ih hlt (Or.inr hc') (h.step ?_ ?_ ?_)
    · intro s e hd; exact ⟨hd.1, by omega⟩
    · obtain ⟨⟨s, hs, he⟩, _⟩ := hc'
      exact ⟨s, i + 1, ⟨hs, Nat.le_refl _⟩, he⟩
    · intro s e hd
      by_cases he : e = i + 1
      · right; rw [he]; exact hc'.2 s (by omega)
      · left; exact ⟨hd.1, by omega⟩
  | case2 i cur best hlt =>
    have : i = a.size := by omega
    exact this ▸ h

/-! ## General theorems -/

/-- General lemma, unguarded: whenever no subarray sum wraps, the quadratic program is Kadane's. -/
theorem maxSubG_eq_kadaneG (f : α → Int64) (b0 : Int64) (a : Array α) (hf : Fits f a) :
    maxSubG f b0 a = kadaneG f b0 a := by
  rw [kadaneG_eq]
  refine (fold_isBest f a b0 hf a.size (Nat.le_refl _)).unique
    (kadaneNat_isBest f a b0 hf 0 0 b0 (Nat.zero_le _) (Or.inl ⟨rfl, rfl⟩) ?_) (fun s e => by omega)
  exact ⟨Int.le_refl _, Or.inl rfl, fun s e hd => by omega⟩

/-- Element bounds `lo ≤ f x ≤ hi` turn the condition into a test of the size against a constant `N`. -/
theorem fits_of_size (f : α → Int64) (lo hi : Int) (hlo : ∀ x, lo ≤ (f x).toInt) (hhi : ∀ x, (f x).toInt ≤ hi)
    (N : Nat) (h0 : lo ≤ 0) (h0' : 0 ≤ hi) (hN : -2 ^ 63 ≤ N * lo) (hN' : N * hi < 2 ^ 63)
    (a : Array α) (ha : a.size ≤ N) : Fits f a := by
  have key : ∀ i d, i + d ≤ a.size →
      d * lo ≤ pre f a (i + d) - pre f a i ∧ pre f a (i + d) - pre f a i ≤ d * hi := by
    intro i d
    induction d with
    | zero => intro _; simp
    | succ d ih =>
      intro hd
      have ih := ih (by omega)
      have hp := pre_succ f a (i + d) (by omega)
      have h1 := hlo a[i + d]
      have h2 := hhi a[i + d]
      rw [← Nat.add_assoc, hp, Int.natCast_succ, Int.add_mul, Int.add_mul]
      omega
  intro i j hij hj
  have hk := key i (j - i) (by omega)
  rw [show i + (j - i) = j by omega] at hk
  have hdN : ((j - i : Nat) : Int) ≤ N := by omega
  have h1 : (N : Int) * lo ≤ ((j - i : Nat) : Int) * lo := Int.mul_le_mul_of_nonpos_right hdN h0
  have h2 : ((j - i : Nat) : Int) * hi ≤ N * hi := Int.mul_le_mul_of_nonneg_right hdN h0'
  omega

/-- General lemma, guarded form. -/
theorem maxSubG_eq_guarded (f : α → Int64) (b0 : Int64) (lo hi : Int) (hlo : ∀ x, lo ≤ (f x).toInt)
    (hhi : ∀ x, (f x).toInt ≤ hi) (N : Nat) (h0 : lo ≤ 0) (h0' : 0 ≤ hi) (hN : -2 ^ 63 ≤ N * lo)
    (hN' : N * hi < 2 ^ 63) (a : Array α) :
    maxSubG f b0 a = if a.size ≤ N then kadaneG f b0 a else maxSubG f b0 a := by
  split
  · rename_i h
    exact maxSubG_eq_kadaneG f b0 a (fits_of_size f lo hi hlo hhi N h0 h0' hN hN' a h)
  · rfl


/-! ## Eight elements at a time

For eight elements with sum `s` and sum of the positive parts `p`: if `p - s ≤ c`, the best sum ending here never drops
below zero inside the block, and if also `c + p ≤ best` the best sum does not change. Both sums vectorise. -/

theorem pos_of_nonneg {x : Int64} (h : 0 ≤ x.toInt) : pos x = x := by
  apply Int64.toInt_inj.mp; have := pos_toInt x; omega

theorem larger_of_le {b x : Int64} (h : x.toInt ≤ b.toInt) : larger b x = b := by
  unfold larger; rw [ite_eq_right]; intro h'; have := Int64.lt_iff_toInt_lt.mp h'; omega

theorem kadaneNat_step (f : α → Int64) (a : Array α) (i : Nat) (cur best : Int64) (h : i < a.size) :
    kadaneNat f a i cur best = kadaneNat f a (i + 1) (pos cur + f a[i]) (larger best (pos cur + f a[i])) := by
  have e := pos_add cur (f a[i])
  conv => lhs; unfold kadaneNat
  rw [dite_eq_left h, e]; rfl

theorem idx {n i : USize} (h : i ≤ n ∧ 8 ≤ n - i) (k : Nat) (hk : k ≤ 8) :
    (i + USize.ofNat k).toNat = i.toNat + k ∧ i.toNat + 8 ≤ n.toNat := by
  have h1 := USize.le_iff_toNat_le.mp h.1
  have h2 := USize.le_iff_toNat_le.mp h.2
  rw [USize.toNat_sub_of_le _ _ h.1] at h2
  have h8 : (8 : USize).toNat = 8 := by
    show (USize.ofNat 8).toNat = 8
    rw [USize.toNat_ofNat']; rcases System.Platform.numBits_eq with e | e <;> rw [e] <;> rfl
  have hn := n.toNat_lt_size
  unfold USize.size at hn
  rw [h8] at h2
  refine ⟨?_, by omega⟩
  rw [USize.toNat_add, USize.toNat_ofNat', Nat.mod_eq_of_lt (a := k) (by omega)]
  exact Nat.mod_eq_of_lt (by omega)

theorem idx_lt {a : Array α} {n i : USize} (hn : n.toNat = a.size) (h : i ≤ n ∧ 8 ≤ n - i) (k : Nat) (hk : k < 8) :
    (i + USize.ofNat k).toNat < a.size := by
  have := idx h k (by omega); omega

/-- One block; `next` continues with the best sum ending here and the best sum. -/
@[inline] def block (next : Int64 → Int64 → Int64) (x0 x1 x2 x3 x4 x5 x6 x7 cur best : Int64) : Int64 :=
  let s := x0 + x1 + x2 + x3 + x4 + x5 + x6 + x7
  let p := pos x0 + pos x1 + pos x2 + pos x3 + pos x4 + pos x5 + pos x6 + pos x7
  let c := pos cur
  if p - s ≤ c then
    if c + p ≤ best then next (c + s) best
    else
      let c0 := c + x0; let c1 := c0 + x1; let c2 := c1 + x2; let c3 := c2 + x3
      let c4 := c3 + x4; let c5 := c4 + x5; let c6 := c5 + x6; let c7 := c6 + x7
      next c7 (larger (larger (larger (larger (larger (larger (larger
        (larger best c0) c1) c2) c3) c4) c5) c6) c7)
  else
    let c0 := c + x0; let c1 := pos c0 + x1; let c2 := pos c1 + x2; let c3 := pos c2 + x3
    let c4 := pos c3 + x4; let c5 := pos c4 + x5; let c6 := pos c5 + x6; let c7 := pos c6 + x7
    next c7 (larger (larger (larger (larger (larger (larger (larger
        (larger best c0) c1) c2) c3) c4) c5) c6) c7)

/-- Eight steps of the simple loop. -/
def eight (next : Int64 → Int64 → Int64) (x0 x1 x2 x3 x4 x5 x6 x7 cur best : Int64) : Int64 :=
  let c0 := pos cur + x0; let c1 := pos c0 + x1; let c2 := pos c1 + x2; let c3 := pos c2 + x3
  let c4 := pos c3 + x4; let c5 := pos c4 + x5; let c6 := pos c5 + x6; let c7 := pos c6 + x7
  next c7 (larger (larger (larger (larger (larger (larger (larger
        (larger best c0) c1) c2) c3) c4) c5) c6) c7)

@[specialize] def blockLoop (f : α → Int64) (a : Array α) (n : USize) (hn : n.toNat = a.size)
    (i : USize) (cur best : Int64) : Int64 :=
  if h : i ≤ n ∧ 8 ≤ n - i then
    block (fun c b => blockLoop f a n hn (i + USize.ofNat 8) c b)
      (f (a.uget (i + USize.ofNat 0) (idx_lt hn h 0 (by decide))))
      (f (a.uget (i + USize.ofNat 1) (idx_lt hn h 1 (by decide))))
      (f (a.uget (i + USize.ofNat 2) (idx_lt hn h 2 (by decide))))
      (f (a.uget (i + USize.ofNat 3) (idx_lt hn h 3 (by decide))))
      (f (a.uget (i + USize.ofNat 4) (idx_lt hn h 4 (by decide))))
      (f (a.uget (i + USize.ofNat 5) (idx_lt hn h 5 (by decide))))
      (f (a.uget (i + USize.ofNat 6) (idx_lt hn h 6 (by decide))))
      (f (a.uget (i + USize.ofNat 7) (idx_lt hn h 7 (by decide))))
      cur best
  else kadaneLoop f a n hn i cur best
termination_by n.toNat - i.toNat
decreasing_by all_goals (have := idx h 8 (Nat.le_refl _); omega)

theorem kadaneNat_eight (f : α → Int64) (a : Array α) (i : Nat) (cur best : Int64) (h : i + 8 ≤ a.size) :
    kadaneNat f a i cur best = eight (kadaneNat f a (i + 8)) (f (a[i]'(by omega))) (f (a[i + 1]'(by omega)))
      (f (a[i + 2]'(by omega))) (f (a[i + 3]'(by omega))) (f (a[i + 4]'(by omega))) (f (a[i + 5]'(by omega)))
      (f (a[i + 6]'(by omega))) (f (a[i + 7]'(by omega))) cur best := by
  rw [kadaneNat_step f a i _ _ (by omega), kadaneNat_step f a (i + 1) _ _ (by omega),
    kadaneNat_step f a (i + 2) _ _ (by omega), kadaneNat_step f a (i + 3) _ _ (by omega),
    kadaneNat_step f a (i + 4) _ _ (by omega), kadaneNat_step f a (i + 5) _ _ (by omega),
    kadaneNat_step f a (i + 6) _ _ (by omega), kadaneNat_step f a (i + 7) _ _ (by omega)]
  rfl

theorem add_exact {x y : Int64} (h1 : -4611686018427387904 ≤ x.toInt + y.toInt)
    (h2 : x.toInt + y.toInt < 9223372036854775808) : (x + y).toInt = x.toInt + y.toInt :=
  toInt_add_of_fits (by omega) (by omega)

/-- The arithmetic of one block. `B` bounds the elements, `c` is not negative. -/
theorem block_facts (x0 x1 x2 x3 x4 x5 x6 x7 c : Int64)
    (h0 : -34359738368 ≤ x0.toInt ∧ x0.toInt < 34359738368) (h1 : -34359738368 ≤ x1.toInt ∧ x1.toInt < 34359738368)
    (h2 : -34359738368 ≤ x2.toInt ∧ x2.toInt < 34359738368) (h3 : -34359738368 ≤ x3.toInt ∧ x3.toInt < 34359738368)
    (h4 : -34359738368 ≤ x4.toInt ∧ x4.toInt < 34359738368) (h5 : -34359738368 ≤ x5.toInt ∧ x5.toInt < 34359738368)
    (h6 : -34359738368 ≤ x6.toInt ∧ x6.toInt < 34359738368) (h7 : -34359738368 ≤ x7.toInt ∧ x7.toInt < 34359738368)
    (hc : 0 ≤ c.toInt ∧ c.toInt + 274877906944 ≤ 9223372036854775808)
    (hs : pos x0 + pos x1 + pos x2 + pos x3 + pos x4 + pos x5 + pos x6 + pos x7 -
      (x0 + x1 + x2 + x3 + x4 + x5 + x6 + x7) ≤ c) :
    let p := pos x0 + pos x1 + pos x2 + pos x3 + pos x4 + pos x5 + pos x6 + pos x7
    let c0 := c + x0; let c1 := c0 + x1; let c2 := c1 + x2; let c3 := c2 + x3
    let c4 := c3 + x4; let c5 := c4 + x5; let c6 := c5 + x6; let c7 := c6 + x7
    (0 ≤ c0.toInt ∧ 0 ≤ c1.toInt ∧ 0 ≤ c2.toInt ∧ 0 ≤ c3.toInt ∧ 0 ≤ c4.toInt ∧ 0 ≤ c5.toInt ∧ 0 ≤ c6.toInt) ∧
    (c0.toInt ≤ (c + p).toInt ∧ c1.toInt ≤ (c + p).toInt ∧ c2.toInt ≤ (c + p).toInt ∧ c3.toInt ≤ (c + p).toInt ∧
      c4.toInt ≤ (c + p).toInt ∧ c5.toInt ≤ (c + p).toInt ∧ c6.toInt ≤ (c + p).toInt ∧ c7.toInt ≤ (c + p).toInt) := by
  have hs := Int64.le_iff_toInt_le.mp hs
  have q0 := pos_toInt x0; have q1 := pos_toInt x1; have q2 := pos_toInt x2; have q3 := pos_toInt x3
  have q4 := pos_toInt x4; have q5 := pos_toInt x5; have q6 := pos_toInt x6; have q7 := pos_toInt x7
  generalize pos x0 = y0 at *; generalize pos x1 = y1 at *; generalize pos x2 = y2 at *; generalize pos x3 = y3 at *
  generalize pos x4 = y4 at *; generalize pos x5 = y5 at *; generalize pos x6 = y6 at *; generalize pos x7 = y7 at *
  replace q0 : 0 ≤ y0.toInt ∧ x0.toInt ≤ y0.toInt ∧ y0.toInt < 34359738368 := by omega
  replace q1 : 0 ≤ y1.toInt ∧ x1.toInt ≤ y1.toInt ∧ y1.toInt < 34359738368 := by omega
  replace q2 : 0 ≤ y2.toInt ∧ x2.toInt ≤ y2.toInt ∧ y2.toInt < 34359738368 := by omega
  replace q3 : 0 ≤ y3.toInt ∧ x3.toInt ≤ y3.toInt ∧ y3.toInt < 34359738368 := by omega
  replace q4 : 0 ≤ y4.toInt ∧ x4.toInt ≤ y4.toInt ∧ y4.toInt < 34359738368 := by omega
  replace q5 : 0 ≤ y5.toInt ∧ x5.toInt ≤ y5.toInt ∧ y5.toInt < 34359738368 := by omega
  replace q6 : 0 ≤ y6.toInt ∧ x6.toInt ≤ y6.toInt ∧ y6.toInt < 34359738368 := by omega
  replace q7 : 0 ≤ y7.toInt ∧ x7.toInt ≤ y7.toInt ∧ y7.toInt < 34359738368 := by omega
  have sub {x y : Int64} (h1 : -9223372036854775808 ≤ x.toInt - y.toInt) (h2 : x.toInt - y.toInt < 9223372036854775808) :
      (x - y).toInt = x.toInt - y.toInt := by
    rw [Int64.toInt_sub]; exact Int.bmod_eq_of_le (by omega) (by omega)
  have s1 := @add_exact x0 x1 (by omega) (by omega)
  have s2 := @add_exact (x0 + x1) x2 (by omega) (by omega)
  have s3 := @add_exact (x0 + x1 + x2) x3 (by omega) (by omega)
  have s4 := @add_exact (x0 + x1 + x2 + x3) x4 (by omega) (by omega)
  have s5 := @add_exact (x0 + x1 + x2 + x3 + x4) x5 (by omega) (by omega)
  have s6 := @add_exact (x0 + x1 + x2 + x3 + x4 + x5) x6 (by omega) (by omega)
  have s7 := @add_exact (x0 + x1 + x2 + x3 + x4 + x5 + x6) x7 (by omega) (by omega)
  have p1 := @add_exact y0 y1 (by omega) (by omega)
  have p2 := @add_exact (y0 + y1) y2 (by omega) (by omega)
  have p3 := @add_exact (y0 + y1 + y2) y3 (by omega) (by omega)
  have p4 := @add_exact (y0 + y1 + y2 + y3) y4 (by omega) (by omega)
  have p5 := @add_exact (y0 + y1 + y2 + y3 + y4) y5 (by omega) (by omega)
  have p6 := @add_exact (y0 + y1 + y2 + y3 + y4 + y5) y6 (by omega) (by omega)
  have p7 := @add_exact (y0 + y1 + y2 + y3 + y4 + y5 + y6) y7 (by omega) (by omega)
  rw [sub (by omega) (by omega)] at hs
  have cp := @add_exact c (y0 + y1 + y2 + y3 + y4 + y5 + y6 + y7) (by omega) (by omega)
  intro p c0 c1 c2 c3 c4 c5 c6 c7
  have e0 : c0.toInt = _ := @add_exact c x0 (by omega) (by omega)
  have e1 : c1.toInt = _ := @add_exact c0 x1 (by omega) (by omega)
  have e2 : c2.toInt = _ := @add_exact c1 x2 (by omega) (by omega)
  have e3 : c3.toInt = _ := @add_exact c2 x3 (by omega) (by omega)
  have e4 : c4.toInt = _ := @add_exact c3 x4 (by omega) (by omega)
  have e5 : c5.toInt = _ := @add_exact c4 x5 (by omega) (by omega)
  have e6 : c6.toInt = _ := @add_exact c5 x6 (by omega) (by omega)
  have e7 : c7.toInt = _ := @add_exact c6 x7 (by omega) (by omega)
  have ep : p = y0 + y1 + y2 + y3 + y4 + y5 + y6 + y7 := rfl
  rw [ep, cp]
  clear_value c0 c1 c2 c3 c4 c5 c6 c7
  clear ep p
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega

/-- The best sum ending at `i` is at most `i` times the element bound. -/
theorem bound_step {c x : Int64} {i : Nat} (h : c.toInt ≤ i * 34359738368) (hi : i < 268435456)
    (hx : -34359738368 ≤ x.toInt ∧ x.toInt < 34359738368) : (pos c + x).toInt ≤ ((i + 1 : Nat) : Int) * 34359738368 := by
  have := pos_toInt c
  rw [toInt_add_of_fits (by omega) (by omega)]; omega

theorem block_eq (next next' : Int64 → Int64 → Int64) (x0 x1 x2 x3 x4 x5 x6 x7 cur best : Int64) (i : Nat)
    (b0 : -34359738368 ≤ x0.toInt ∧ x0.toInt < 34359738368) (b1 : -34359738368 ≤ x1.toInt ∧ x1.toInt < 34359738368)
    (b2 : -34359738368 ≤ x2.toInt ∧ x2.toInt < 34359738368) (b3 : -34359738368 ≤ x3.toInt ∧ x3.toInt < 34359738368)
    (b4 : -34359738368 ≤ x4.toInt ∧ x4.toInt < 34359738368) (b5 : -34359738368 ≤ x5.toInt ∧ x5.toInt < 34359738368)
    (b6 : -34359738368 ≤ x6.toInt ∧ x6.toInt < 34359738368) (b7 : -34359738368 ≤ x7.toInt ∧ x7.toInt < 34359738368)
    (hi : i + 8 ≤ 268435456) (hc : cur.toInt ≤ i * 34359738368)
    (hnext : ∀ c b, c.toInt ≤ ((i + 8 : Nat) : Int) * 34359738368 → next c b = next' c b) :
    block next x0 x1 x2 x3 x4 x5 x6 x7 cur best = eight next' x0 x1 x2 x3 x4 x5 x6 x7 cur best := by
  have k0 := bound_step hc (by omega) b0
  have k1 := bound_step k0 (by omega) b1
  have k2 := bound_step k1 (by omega) b2
  have k3 := bound_step k2 (by omega) b3
  have k4 := bound_step k3 (by omega) b4
  have k5 := bound_step k4 (by omega) b5
  have k6 := bound_step k5 (by omega) b6
  have k7 := bound_step k6 (by omega) b7
  unfold block eight
  dsimp only
  by_cases hs : pos x0 + pos x1 + pos x2 + pos x3 + pos x4 + pos x5 + pos x6 + pos x7 -
      (x0 + x1 + x2 + x3 + x4 + x5 + x6 + x7) ≤ pos cur
  · rw [ite_eq_left hs]
    have hp := pos_toInt cur
    have F := block_facts x0 x1 x2 x3 x4 x5 x6 x7 (pos cur) b0 b1 b2 b3 b4 b5 b6 b7 (by omega) hs
    dsimp only at F
    obtain ⟨⟨g0, g1, g2, g3, g4, g5, g6⟩, l0, l1, l2, l3, l4, l5, l6, l7⟩ := F
    rw [pos_of_nonneg g0, pos_of_nonneg g1, pos_of_nonneg g2, pos_of_nonneg g3, pos_of_nonneg g4, pos_of_nonneg g5,
      pos_of_nonneg g6] at k7 ⊢
    split
    · rename_i hle
      have hle := Int64.le_iff_toInt_le.mp hle
      rw [larger_of_le (Int.le_trans l0 hle), larger_of_le (Int.le_trans l1 hle), larger_of_le (Int.le_trans l2 hle),
        larger_of_le (Int.le_trans l3 hle), larger_of_le (Int.le_trans l4 hle), larger_of_le (Int.le_trans l5 hle),
        larger_of_le (Int.le_trans l6 hle), larger_of_le (Int.le_trans l7 hle)]
      have e : pos cur + (x0 + x1 + x2 + x3 + x4 + x5 + x6 + x7) =
          pos cur + x0 + x1 + x2 + x3 + x4 + x5 + x6 + x7 := by simp only [Int64.add_assoc]
      rw [e]
      exact hnext _ _ k7
    · exact hnext _ _ k7
  · rw [ite_eq_right hs]
    exact hnext _ _ k7

theorem blockLoop_eq (f : α → Int64) (a : Array α) (n : USize) (hn : n.toNat = a.size)
    (bound : ∀ x, -34359738368 ≤ (f x).toInt ∧ (f x).toInt < 34359738368) (hsize : a.size ≤ 268435456)
    (m : Nat) (i : USize) (cur best : Int64) (hm : n.toNat - i.toNat ≤ m) (hc : cur.toInt ≤ i.toNat * 34359738368) :
    blockLoop f a n hn i cur best = kadaneNat f a i.toNat cur best := by
  induction m generalizing i cur best with
  | zero =>
    unfold blockLoop
    rw [dite_eq_right (fun h => by have := idx h 8 (Nat.le_refl _); omega), kadaneLoop_eq]
  | succ m ih =>
    unfold blockLoop
    by_cases h : i ≤ n ∧ 8 ≤ n - i
    · rw [dite_eq_left h]
      have hi := (idx h 8 (Nat.le_refl _)).2
      have e8 := (idx h 8 (Nat.le_refl _)).1
      have hb : i.toNat + 8 ≤ a.size := by omega
      rw [kadaneNat_eight f a i.toNat cur best hb]
      have get (k : Nat) (hk : k < 8) :
          a.uget (i + USize.ofNat k) (idx_lt hn h k hk) = a[i.toNat + k]'(by omega) := by
        show a[(i + USize.ofNat k).toNat]'_ = _
        congr 1; exact (idx h k (by omega)).1
      rw [get 0 (by decide), get 1 (by decide), get 2 (by decide), get 3 (by decide), get 4 (by decide),
        get 5 (by decide), get 6 (by decide), get 7 (by decide)]
      refine block_eq _ _ _ _ _ _ _ _ _ _ cur best i.toNat (bound _) (bound _) (bound _) (bound _) (bound _) (bound _)
        (bound _) (bound _) (by omega) hc (fun c b hc' => ?_)
      rw [ih _ _ _ (by omega) (by rw [e8]; exact hc'), e8]
    · rw [dite_eq_right h, kadaneLoop_eq]

/-! ## Eight parts at a time

Used for arrays that fit in the cache. The array is cut into eight parts of the same length. One loop goes through all of
them, each with its own sum, best prefix, lowest start and best sum, so the eight elements of a step form one vector (the
arguments are grouped by kind, the order in which clang looks for vectors). Then the parts are joined one by one, and the
simple loop takes the remaining elements. -/

@[inline] def smaller (b x : Int64) : Int64 := if x < b then x else b

/-- What is known of a part: sum, best sum of a prefix, lowest prefix sum before the last element, best sum. -/
structure Lane where
  s : Int64
  p : Int64
  m : Int64
  b : Int64

def Lane.step (l : Lane) (x : Int64) : Lane :=
  ⟨l.s + x, larger l.p (l.s + x), smaller l.m l.s, larger l.b (l.s + x - smaller l.m l.s)⟩

/-- The part from `base` after `j` elements. -/
def run (f : α → Int64) (a : Array α) (b0 : Int64) (base : Nat) : Nat → Lane
  | 0 => ⟨0, 0, 0, b0⟩
  | j + 1 => if h : base + j < a.size then (run f a b0 base j).step (f a[base + j]) else run f a b0 base j

theorem part_idx {a : Array α} {n i m j : USize} (hn : n.toNat = a.size) (hm : i.toNat + 8 * m.toNat ≤ a.size)
    (h : j < m) (k : Nat) (hk : k < 8) :
    (i + USize.ofNat k * m + j).toNat = i.toNat + k * m.toNat + j.toNat ∧ i.toNat + k * m.toNat + j.toNat < a.size := by
  have hj := USize.lt_iff_toNat_lt.mp h
  have h1 : k * m.toNat ≤ 7 * m.toNat := Nat.mul_le_mul_right _ (by omega)
  have hs := n.toNat_lt_size
  unfold USize.size at hs
  have hk' : (USize.ofNat k).toNat = k := by
    rw [USize.toNat_ofNat']; exact Nat.mod_eq_of_lt (by rcases System.Platform.numBits_eq with e | e <;> rw [e] <;> omega)
  have h2 : (USize.ofNat k * m).toNat = k * m.toNat := by
    rw [USize.toNat_mul, hk']; exact Nat.mod_eq_of_lt (by omega)
  have h3 : (i + USize.ofNat k * m).toNat = i.toNat + k * m.toNat := by
    rw [USize.toNat_add, h2]; exact Nat.mod_eq_of_lt (by omega)
  refine ⟨?_, by omega⟩
  rw [USize.toNat_add, h3]; exact Nat.mod_eq_of_lt (by omega)

theorem part_lt {a : Array α} {n i m j : USize} (hn : n.toNat = a.size) (hm : i.toNat + 8 * m.toNat ≤ a.size)
    (h : j < m) (k : Nat) (hk : k < 8) : (i + USize.ofNat k * m + j).toNat < a.size := by
  have := part_idx hn hm h k hk; omega

@[specialize] def joinEnd (mx : Int64 → Int64 → Int64) (c s m : Int64) : Int64 := mx (c + s) (s - m)
@[specialize] def joinBest (mx : Int64 → Int64 → Int64) (r b c p : Int64) : Int64 := mx (mx r b) (c + p)

/-- Joins one part to what comes before it: `c` is the best sum ending here, `r` the best sum. The two values are functions
of their own because Lean copies what follows a conditional. -/
@[inline] def joinOne (s p m b : Int64) (next : Int64 → Int64 → Int64) (c r : Int64) : Int64 :=
  next (joinEnd larger c s m) (joinBest larger r b c p)

/-- Joins the parts to what comes before them. -/
@[inline] def join (next : Int64 → Int64 → Int64) (c r : Int64)
    (b0 b1 b2 b3 b4 b5 b6 b7 m0 m1 m2 m3 m4 m5 m6 m7 p0 p1 p2 p3 p4 p5 p6 p7 s0 s1 s2 s3 s4 s5 s6 s7 : Int64) : Int64 :=
  joinOne s0 p0 m0 b0 (joinOne s1 p1 m1 b1 (joinOne s2 p2 m2 b2 (joinOne s3 p3 m3 b3 (
    joinOne s4 p4 m4 b4 (joinOne s5 p5 m5 b5 (joinOne s6 p6 m6 b6 (joinOne s7 p7 m7 b7 next))))))) c r

@[specialize] def parts (f : α → Int64) (a : Array α) (n : USize) (hn : n.toNat = a.size) (i m : USize)
    (hm : i.toNat + 8 * m.toNat ≤ a.size) (next : Int64 → Int64 → Int64) (c r : Int64) (j : USize)
    (b0 b1 b2 b3 b4 b5 b6 b7 m0 m1 m2 m3 m4 m5 m6 m7 p0 p1 p2 p3 p4 p5 p6 p7 s0 s1 s2 s3 s4 s5 s6 s7 : Int64) : Int64 :=
  if h : j < m then
    let x0 := f (a.uget (i + USize.ofNat 0 * m + j) (part_lt hn hm h 0 (by decide)))
    let x1 := f (a.uget (i + USize.ofNat 1 * m + j) (part_lt hn hm h 1 (by decide)))
    let x2 := f (a.uget (i + USize.ofNat 2 * m + j) (part_lt hn hm h 2 (by decide)))
    let x3 := f (a.uget (i + USize.ofNat 3 * m + j) (part_lt hn hm h 3 (by decide)))
    let x4 := f (a.uget (i + USize.ofNat 4 * m + j) (part_lt hn hm h 4 (by decide)))
    let x5 := f (a.uget (i + USize.ofNat 5 * m + j) (part_lt hn hm h 5 (by decide)))
    let x6 := f (a.uget (i + USize.ofNat 6 * m + j) (part_lt hn hm h 6 (by decide)))
    let x7 := f (a.uget (i + USize.ofNat 7 * m + j) (part_lt hn hm h 7 (by decide)))
    let m0 := smaller m0 s0
    let m1 := smaller m1 s1
    let m2 := smaller m2 s2
    let m3 := smaller m3 s3
    let m4 := smaller m4 s4
    let m5 := smaller m5 s5
    let m6 := smaller m6 s6
    let m7 := smaller m7 s7
    let s0 := s0 + x0
    let s1 := s1 + x1
    let s2 := s2 + x2
    let s3 := s3 + x3
    let s4 := s4 + x4
    let s5 := s5 + x5
    let s6 := s6 + x6
    let s7 := s7 + x7
    let p0 := larger p0 s0
    let p1 := larger p1 s1
    let p2 := larger p2 s2
    let p3 := larger p3 s3
    let p4 := larger p4 s4
    let p5 := larger p5 s5
    let p6 := larger p6 s6
    let p7 := larger p7 s7
    let b0 := larger b0 (s0 - m0)
    let b1 := larger b1 (s1 - m1)
    let b2 := larger b2 (s2 - m2)
    let b3 := larger b3 (s3 - m3)
    let b4 := larger b4 (s4 - m4)
    let b5 := larger b5 (s5 - m5)
    let b6 := larger b6 (s6 - m6)
    let b7 := larger b7 (s7 - m7)
    parts f a n hn i m hm next c r (j + 1) b0 b1 b2 b3 b4 b5 b6 b7 m0 m1 m2 m3 m4 m5 m6 m7 p0 p1 p2 p3 p4 p5 p6 p7 s0 s1 s2 s3 s4 s5 s6 s7
  else join next c r b0 b1 b2 b3 b4 b5 b6 b7 m0 m1 m2 m3 m4 m5 m6 m7 p0 p1 p2 p3 p4 p5 p6 p7 s0 s1 s2 s3 s4 s5 s6 s7
termination_by m.toNat - j.toNat
decreasing_by
  have h1 := USize.lt_iff_toNat_lt.mp h
  have h2 := m.toNat_lt_size
  have h3 : (j + 1).toNat = j.toNat + 1 := by
    rw [USize.toNat_add, USize.toNat_one]; exact Nat.mod_eq_of_lt (by unfold USize.size at h2; omega)
  omega

/-- Length of the parts when `d` elements are left. -/
@[inline] def width (d : USize) : USize := d / USize.ofNat 8

theorem width_le (d : USize) : 8 * (width d).toNat ≤ d.toNat := by
  have h8 : (USize.ofNat 8).toNat = 8 := by
    rw [USize.toNat_ofNat']; rcases System.Platform.numBits_eq with e | e <;> rw [e] <;> rfl
  unfold width
  rw [USize.toNat_div, h8]; omega

theorem chunk_idx {n i : USize} (h : i ≤ n ∧ USize.ofNat 0 < width (n - i)) :
    i.toNat + 8 * (width (n - i)).toNat ≤ n.toNat ∧ 0 < (width (n - i)).toNat ∧
      (i + USize.ofNat 8 * width (n - i)).toNat = i.toNat + 8 * (width (n - i)).toNat := by
  have h1 := USize.le_iff_toNat_le.mp h.1
  have h2 := width_le (n - i)
  have h3 := USize.lt_iff_toNat_lt.mp h.2
  rw [USize.toNat_sub_of_le _ _ h.1] at h2
  have h8 : (USize.ofNat 8).toNat = 8 := by
    rw [USize.toNat_ofNat']; rcases System.Platform.numBits_eq with e | e <;> rw [e] <;> rfl
  have hs := n.toNat_lt_size
  unfold USize.size at hs
  refine ⟨by omega, by omega, ?_⟩
  have h4 : (USize.ofNat 8 * width (n - i)).toNat = 8 * (width (n - i)).toNat := by
    rw [USize.toNat_mul, h8]; exact Nat.mod_eq_of_lt (by omega)
  rw [USize.toNat_add, h4]; exact Nat.mod_eq_of_lt (by omega)

@[inline] def eightParts (f : α → Int64) (b0 : Int64) (a : Array α) (n : USize) (hn : n.toNat = a.size) (i : USize)
    (c r : Int64) : Int64 :=
  if h : i ≤ n ∧ USize.ofNat 0 < width (n - i) then
    parts f a n hn i (width (n - i)) (hn ▸ (chunk_idx h).1)
      (fun c r => kadaneLoop f a n hn (i + USize.ofNat 8 * width (n - i)) c r) c r 0
      b0 b0 b0 b0 b0 b0 b0 b0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0
  else kadaneLoop f a n hn i c r

/-- The fast form. The first test succeeds on every real array. -/
@[inline] def bestSum (f : α → Int64) (b0 : Int64) (a : Array α) : Int64 :=
  if h : a.usize.toNat = a.size ∧ 0 < a.size then
    if a.usize < USize.ofNat 8192 then
      let x := f (a[0]'h.2)
      eightParts f b0 a a.usize h.1 1 x (larger b0 x)
    else blockLoop f a a.usize h.1 0 0 b0
  else kadaneNat f a 0 0 b0

/-! ### The parts are correct -/


theorem larger_toInt (b x : Int64) : (larger b x).toInt = max b.toInt x.toInt := by
  unfold larger
  split
  · rename_i h; have := Int64.lt_iff_toInt_lt.mp h; omega
  · rename_i h; have := mt Int64.lt_iff_toInt_lt.mpr h; omega

theorem smaller_toInt (b x : Int64) : (smaller b x).toInt = min b.toInt x.toInt := by
  unfold smaller
  split
  · rename_i h; have := Int64.lt_iff_toInt_lt.mp h; omega
  · rename_i h; have := mt Int64.lt_iff_toInt_lt.mpr h; omega

theorem sub_exact {x y : Int64} (h1 : -2 ^ 63 ≤ x.toInt - y.toInt) (h2 : x.toInt - y.toInt < 2 ^ 63) :
    (x - y).toInt = x.toInt - y.toInt := by
  rw [Int64.toInt_sub]; exact Int.bmod_eq_of_le (by omega) (by omega)

structure Lane.Ok (f : α → Int64) (a : Array α) (b0 : Int64) (base j : Nat) (l : Lane) : Prop where
  s : l.s.toInt = pre f a (base + j) - pre f a base
  p : (∃ e, base ≤ e ∧ e ≤ base + j ∧ l.p.toInt = pre f a e - pre f a base) ∧
    ∀ e, base ≤ e → e ≤ base + j → pre f a e - pre f a base ≤ l.p.toInt
  m : (∃ t, base ≤ t ∧ (t < base + j ∨ j = 0 ∧ t = base) ∧ l.m.toInt = pre f a t - pre f a base) ∧
    ∀ t, base ≤ t → t < base + j → l.m.toInt ≤ pre f a t - pre f a base
  b : IsBest f a b0 (fun s e => base ≤ s ∧ s < e ∧ e ≤ base + j) l.b

theorem run_ok (f : α → Int64) (a : Array α) (b0 : Int64) (hf : Fits f a) (base j : Nat) (h : base + j ≤ a.size) :
    (run f a b0 base j).Ok f a b0 base j := by
  induction j with
  | zero =>
    refine ⟨by simp [run], ⟨⟨base, by omega, by omega, by simp [run]⟩, fun e h1 h2 => ?_⟩,
      ⟨⟨base, by omega, by omega, by simp [run]⟩, fun e h1 h2 => by omega⟩,
      ⟨Int.le_refl _, Or.inl rfl, fun s e hd => by omega⟩⟩
    have : e = base := by omega
    subst this; simp [run]
  | succ j ih =>
    have ih := ih (by omega)
    have hlt : base + j < a.size := by omega
    have hrun : run f a b0 base (j + 1) = (run f a b0 base j).step (f a[base + j]) := by
      conv => lhs; unfold run
      rw [dite_eq_left hlt]
    rw [hrun]
    generalize run f a b0 base j = l at ih
    obtain ⟨hs, ⟨⟨e, e1, e2, e3⟩, hp⟩, ⟨⟨t, t1, t2, t3⟩, hm⟩, hb⟩ := ih
    have hx := pre_succ f a (base + j) hlt
    have hfit := hf base (base + j + 1) (by omega) (by omega)
    have hs' : (l.s + f a[base + j]).toInt = pre f a (base + j + 1) - pre f a base := by
      rw [toInt_add_of_fits (by omega) (by omega)]; omega
    have hm' : (∃ t, base ≤ t ∧ t < base + j + 1 ∧ (smaller l.m l.s).toInt = pre f a t - pre f a base) ∧
        ∀ t, base ≤ t → t < base + j + 1 → (smaller l.m l.s).toInt ≤ pre f a t - pre f a base := by
      rw [smaller_toInt]
      refine ⟨?_, fun u h1 h2 => ?_⟩
      · by_cases hc : l.m.toInt ≤ l.s.toInt
        · exact ⟨t, t1, by omega, by omega⟩
        · exact ⟨base + j, by omega, by omega, by omega⟩
      · by_cases hu : u = base + j
        · subst hu; omega
        · have := hm u h1 (by omega); omega
    refine ⟨hs', ⟨?_, fun u h1 h2 => ?_⟩, ?_, ?_⟩
    · show ∃ e, _ ∧ _ ∧ (larger l.p (l.s + f a[base + j])).toInt = _
      rw [larger_toInt]
      by_cases hc : (l.s + f a[base + j]).toInt ≤ l.p.toInt
      · exact ⟨e, e1, by omega, by omega⟩
      · exact ⟨base + j + 1, by omega, by omega, by omega⟩
    · show _ ≤ (larger l.p (l.s + f a[base + j])).toInt
      rw [larger_toInt]
      by_cases hu : u = base + j + 1
      · subst hu; omega
      · have := hp u h1 (by omega); omega
    · obtain ⟨⟨t, t1, t2, t3⟩, hm⟩ := hm'
      exact ⟨⟨t, t1, Or.inl t2, t3⟩, hm⟩
    · obtain ⟨⟨t, t1, t2, t3⟩, hm⟩ := hm'
      have hfit := hf t (base + j + 1) (by omega) (by omega)
      have hd : (l.s + f a[base + j] - smaller l.m l.s).toInt = pre f a (base + j + 1) - pre f a t := by
        rw [sub_exact (by omega) (by omega)]; omega
      refine hb.step (fun s e hd => ⟨hd.1, hd.2.1, by omega⟩) ⟨t, base + j + 1, ⟨t1, t2, by omega⟩, hd⟩
        (fun s e hd' => ?_)
      by_cases he : e = base + j + 1
      · right; have := hm s hd'.1 (by omega); rw [he]; omega
      · left; exact ⟨hd'.1, hd'.2.1, by omega⟩

/-- State between two parts. -/
def Joined (f : α → Int64) (a : Array α) (b0 : Int64) (i : Nat) (c r : Int64) : Prop :=
  ((∃ s, s < i ∧ c.toInt = pre f a i - pre f a s) ∧ ∀ s, s < i → pre f a i - pre f a s ≤ c.toInt) ∧
    IsBest f a b0 (fun s e => s < e ∧ e ≤ i) r

theorem joined_next {f : α → Int64} {a : Array α} {b0 : Int64} (hf : Fits f a) {i m : Nat} (hm : 0 < m)
    (h : i + m ≤ a.size) {l : Lane} (hl : l.Ok f a b0 i m) {c r : Int64} (hj : Joined f a b0 i c r) :
    Joined f a b0 (i + m) (larger (c + l.s) (l.s - l.m)) (larger (larger r l.b) (c + l.p)) := by
  obtain ⟨hs, ⟨⟨u, u1, u2, u3⟩, hmax⟩, ⟨⟨t, t1, t2, t3⟩, hmin⟩, hb⟩ := hl
  obtain ⟨⟨⟨v, v1, v2⟩, hc⟩, hr⟩ := hj
  have f1 := hf t (i + m) (by omega) h
  have f2 := hf v (i + m) (by omega) h
  have f3 := hf v u (by omega) (by omega)
  have e1 : (l.s - l.m).toInt = pre f a (i + m) - pre f a t := by rw [sub_exact (by omega) (by omega)]; omega
  have e2 : (c + l.s).toInt = pre f a (i + m) - pre f a v := by
    rw [toInt_add_of_fits (by omega) (by omega)]; omega
  have e3 : (c + l.p).toInt = pre f a u - pre f a v := by
    rw [toInt_add_of_fits (by omega) (by omega)]; omega
  refine ⟨⟨?_, fun s hs' => ?_⟩, ?_⟩
  · rw [larger_toInt]
    by_cases hx : (l.s - l.m).toInt ≤ (c + l.s).toInt
    · exact ⟨v, by omega, by omega⟩
    · exact ⟨t, by omega, by omega⟩
  · rw [larger_toInt]
    by_cases hx : s < i
    · have := hc s hx; omega
    · have := hmin s (by omega) hs'; omega
  · have k1 : IsBest f a b0 (fun s e => (s < e ∧ e ≤ i) ∨ (i ≤ s ∧ s < e ∧ e ≤ i + m)) (larger r l.b) := by
      rcases hb.2.1 with hb0 | ⟨s, e, hd, he⟩
      · have : larger r l.b = r := larger_of_le (by rw [hb0]; exact hr.1)
        rw [this]
        refine ⟨hr.1, ?_, fun s e hd => ?_⟩
        · rcases hr.2.1 with h | ⟨s, e, hd, he⟩
          · exact Or.inl h
          · exact Or.inr ⟨s, e, Or.inl hd, he⟩
        · rcases hd with hd | hd
          · exact hr.2.2 s e hd
          · have := hb.2.2 s e hd; have := hr.1; rw [hb0] at *; omega
      · refine hr.step (fun s e hd => Or.inl hd) ⟨s, e, Or.inr hd, he⟩ (fun s e hd => ?_)
        rcases hd with hd | hd
        · exact Or.inl hd
        · exact Or.inr (hb.2.2 s e hd)
    refine k1.step (fun s e hd => by omega) ⟨v, u, ⟨by omega, by omega⟩, e3⟩ (fun s e hd => ?_)
    by_cases hx : e ≤ i
    · exact Or.inl (Or.inl ⟨hd.1, hx⟩)
    · by_cases hy : i ≤ s
      · exact Or.inl (Or.inr ⟨hy, hd.1, hd.2⟩)
      · right
        have := hc s (by omega); have := hmax e (by omega) hd.2; omega

theorem joinOne_eq {f : α → Int64} {a : Array α} {b0 : Int64} (hf : Fits f a) {m : Nat} (hm : 0 < m) (i k : Nat)
    (h : i + k * m + m ≤ a.size) {l : Lane} (hl : l.Ok f a b0 (i + k * m) m) {next : Int64 → Int64 → Int64} {v : Int64}
    (hv : ∀ c r, Joined f a b0 (i + (k + 1) * m) c r → next c r = v) (c r : Int64)
    (hj : Joined f a b0 (i + k * m) c r) : joinOne l.s l.p l.m l.b next c r = v := by
  refine hv _ _ ?_
  rw [Nat.succ_mul, ← Nat.add_assoc]
  exact joined_next hf hm h hl hj

theorem run_succ (f : α → Int64) (a : Array α) (b0 : Int64) (base j : Nat) (x : α) (h : base + j < a.size)
    (hx : x = a[base + j]) : run f a b0 base (j + 1) = (run f a b0 base j).step (f x) := by
  conv => lhs; unfold run
  rw [dite_eq_left h, hx]

theorem parts_eq (f : α → Int64) (a : Array α) (b0 : Int64) (n : USize) (hn : n.toNat = a.size) (i m : USize)
    (hm : i.toNat + 8 * m.toNat ≤ a.size) (next : Int64 → Int64 → Int64) (c r : Int64) (d : Nat) (j : USize)
    (hd : m.toNat - j.toNat = d) (hj : j.toNat ≤ m.toNat) :
    parts f a n hn i m hm next c r j
      (run f a b0 (i.toNat + 0 * m.toNat) j.toNat).b (run f a b0 (i.toNat + 1 * m.toNat) j.toNat).b (run f a b0 (i.toNat + 2 * m.toNat) j.toNat).b (run f a b0 (i.toNat + 3 * m.toNat) j.toNat).b
      (run f a b0 (i.toNat + 4 * m.toNat) j.toNat).b (run f a b0 (i.toNat + 5 * m.toNat) j.toNat).b (run f a b0 (i.toNat + 6 * m.toNat) j.toNat).b (run f a b0 (i.toNat + 7 * m.toNat) j.toNat).b
      (run f a b0 (i.toNat + 0 * m.toNat) j.toNat).m (run f a b0 (i.toNat + 1 * m.toNat) j.toNat).m (run f a b0 (i.toNat + 2 * m.toNat) j.toNat).m (run f a b0 (i.toNat + 3 * m.toNat) j.toNat).m
      (run f a b0 (i.toNat + 4 * m.toNat) j.toNat).m (run f a b0 (i.toNat + 5 * m.toNat) j.toNat).m (run f a b0 (i.toNat + 6 * m.toNat) j.toNat).m (run f a b0 (i.toNat + 7 * m.toNat) j.toNat).m
      (run f a b0 (i.toNat + 0 * m.toNat) j.toNat).p (run f a b0 (i.toNat + 1 * m.toNat) j.toNat).p (run f a b0 (i.toNat + 2 * m.toNat) j.toNat).p (run f a b0 (i.toNat + 3 * m.toNat) j.toNat).p
      (run f a b0 (i.toNat + 4 * m.toNat) j.toNat).p (run f a b0 (i.toNat + 5 * m.toNat) j.toNat).p (run f a b0 (i.toNat + 6 * m.toNat) j.toNat).p (run f a b0 (i.toNat + 7 * m.toNat) j.toNat).p
      (run f a b0 (i.toNat + 0 * m.toNat) j.toNat).s (run f a b0 (i.toNat + 1 * m.toNat) j.toNat).s (run f a b0 (i.toNat + 2 * m.toNat) j.toNat).s (run f a b0 (i.toNat + 3 * m.toNat) j.toNat).s
      (run f a b0 (i.toNat + 4 * m.toNat) j.toNat).s (run f a b0 (i.toNat + 5 * m.toNat) j.toNat).s (run f a b0 (i.toNat + 6 * m.toNat) j.toNat).s (run f a b0 (i.toNat + 7 * m.toNat) j.toNat).s =
    join next c r
      (run f a b0 (i.toNat + 0 * m.toNat) m.toNat).b (run f a b0 (i.toNat + 1 * m.toNat) m.toNat).b (run f a b0 (i.toNat + 2 * m.toNat) m.toNat).b (run f a b0 (i.toNat + 3 * m.toNat) m.toNat).b
      (run f a b0 (i.toNat + 4 * m.toNat) m.toNat).b (run f a b0 (i.toNat + 5 * m.toNat) m.toNat).b (run f a b0 (i.toNat + 6 * m.toNat) m.toNat).b (run f a b0 (i.toNat + 7 * m.toNat) m.toNat).b
      (run f a b0 (i.toNat + 0 * m.toNat) m.toNat).m (run f a b0 (i.toNat + 1 * m.toNat) m.toNat).m (run f a b0 (i.toNat + 2 * m.toNat) m.toNat).m (run f a b0 (i.toNat + 3 * m.toNat) m.toNat).m
      (run f a b0 (i.toNat + 4 * m.toNat) m.toNat).m (run f a b0 (i.toNat + 5 * m.toNat) m.toNat).m (run f a b0 (i.toNat + 6 * m.toNat) m.toNat).m (run f a b0 (i.toNat + 7 * m.toNat) m.toNat).m
      (run f a b0 (i.toNat + 0 * m.toNat) m.toNat).p (run f a b0 (i.toNat + 1 * m.toNat) m.toNat).p (run f a b0 (i.toNat + 2 * m.toNat) m.toNat).p (run f a b0 (i.toNat + 3 * m.toNat) m.toNat).p
      (run f a b0 (i.toNat + 4 * m.toNat) m.toNat).p (run f a b0 (i.toNat + 5 * m.toNat) m.toNat).p (run f a b0 (i.toNat + 6 * m.toNat) m.toNat).p (run f a b0 (i.toNat + 7 * m.toNat) m.toNat).p
      (run f a b0 (i.toNat + 0 * m.toNat) m.toNat).s (run f a b0 (i.toNat + 1 * m.toNat) m.toNat).s (run f a b0 (i.toNat + 2 * m.toNat) m.toNat).s (run f a b0 (i.toNat + 3 * m.toNat) m.toNat).s
      (run f a b0 (i.toNat + 4 * m.toNat) m.toNat).s (run f a b0 (i.toNat + 5 * m.toNat) m.toNat).s (run f a b0 (i.toNat + 6 * m.toNat) m.toNat).s (run f a b0 (i.toNat + 7 * m.toNat) m.toNat).s := by
  induction d generalizing j with
  | zero =>
    have e : j.toNat = m.toNat := by omega
    unfold parts
    rw [dite_eq_right (fun h => by have := USize.lt_iff_toNat_lt.mp h; omega), e]
  | succ d ih =>
    have h : j < m := USize.lt_iff_toNat_lt.mpr (by omega)
    have h3 : (j + 1).toNat = j.toNat + 1 := by
      have h2 := m.toNat_lt_size
      rw [USize.toNat_add, USize.toNat_one]; exact Nat.mod_eq_of_lt (by unfold USize.size at h2; omega)
    have ih := ih (j + 1) (by omega) (by omega)
    have get (k : Nat) (hk : k < 8) := run_succ f a b0 (i.toNat + k * m.toNat) j.toNat
      (a.uget (i + USize.ofNat k * m + j) (part_lt hn hm h k hk)) (part_idx hn hm h k hk).2
      (by show a[(i + USize.ofNat k * m + j).toNat]'_ = _
          congr 1; exact (part_idx hn hm h k hk).1)
    rw [h3, get 0 (by decide), get 1 (by decide), get 2 (by decide), get 3 (by decide), get 4 (by decide), get 5 (by decide), get 6 (by decide), get 7 (by decide)] at ih
    rw [← ih]
    conv => lhs; unfold parts
    rw [dite_eq_left h]
    rfl

theorem finish_eq {f : α → Int64} {a : Array α} {b0 : Int64} (hf : Fits f a) {i : Nat} {c r : Int64}
    (hi : i ≤ a.size) (hj : Joined f a b0 i c r) : kadaneNat f a i c r = kadaneNat f a 0 0 b0 :=
  (kadaneNat_isBest f a b0 hf i c r hi (Or.inr hj.1) hj.2).unique
    (kadaneNat_isBest f a b0 hf 0 0 b0 (Nat.zero_le _) (Or.inl ⟨rfl, rfl⟩)
      ⟨Int.le_refl _, Or.inl rfl, fun s e hd => by omega⟩) (fun s e => Iff.rfl)

theorem eightParts_eq (f : α → Int64) (b0 : Int64) (a : Array α) (hf : Fits f a) (n : USize) (hn : n.toNat = a.size)
    (i : USize) (c r : Int64) (hi : i.toNat ≤ a.size) (hj : Joined f a b0 i.toNat c r) :
    eightParts f b0 a n hn i c r = kadaneNat f a 0 0 b0 := by
  unfold eightParts
  by_cases h : i ≤ n ∧ USize.ofNat 0 < width (n - i)
  · rw [dite_eq_left h]
    obtain ⟨h1, h0, h8⟩ := chunk_idx h
    rw [hn] at h1
    have e := parts_eq f a b0 n hn i (width (n - i)) h1
      (fun c r => kadaneLoop f a n hn (i + USize.ofNat 8 * width (n - i)) c r) c r _ 0 rfl (by simp)
    rw [USize.toNat_zero] at e
    refine Eq.trans e ?_
    generalize width (n - i) = m at *
    have le (k : Nat) (hk : k < 8) : i.toNat + k * m.toNat + m.toNat ≤ a.size := by
      have : (k + 1) * m.toNat ≤ 8 * m.toNat := Nat.mul_le_mul_right _ (by omega)
      rw [Nat.succ_mul] at this; omega
    have ok (k : Nat) (hk : k < 8) := run_ok f a b0 hf (i.toNat + k * m.toNat) m.toNat (le k hk)
    unfold join
    refine joinOne_eq hf h0 i.toNat 0 (le 0 (by decide)) (ok 0 (by decide))
      (joinOne_eq hf h0 i.toNat 1 (le 1 (by decide)) (ok 1 (by decide))
      (joinOne_eq hf h0 i.toNat 2 (le 2 (by decide)) (ok 2 (by decide))
      (joinOne_eq hf h0 i.toNat 3 (le 3 (by decide)) (ok 3 (by decide))
      (joinOne_eq hf h0 i.toNat 4 (le 4 (by decide)) (ok 4 (by decide))
      (joinOne_eq hf h0 i.toNat 5 (le 5 (by decide)) (ok 5 (by decide))
      (joinOne_eq hf h0 i.toNat 6 (le 6 (by decide)) (ok 6 (by decide))
      (joinOne_eq hf h0 i.toNat 7 (le 7 (by decide)) (ok 7 (by decide)) (fun c r hj => ?_)))))))) c r
      (by rw [Nat.zero_mul]; exact hj)
    show kadaneLoop f a n hn _ c r = _
    rw [kadaneLoop_eq, h8]
    exact finish_eq hf h1 hj
  · rw [dite_eq_right h, kadaneLoop_eq]
    exact finish_eq hf hi hj

theorem bestSum_eq (f : α → Int64) (b0 : Int64) (a : Array α)
    (bound : ∀ x, -34359738368 ≤ (f x).toInt ∧ (f x).toInt < 34359738368) (hsize : a.size ≤ 268435456)
    (hf : Fits f a) : bestSum f b0 a = kadaneG f b0 a := by
  rw [kadaneG_eq]; unfold bestSum
  split
  · rename_i h
    split
    · have h1 : (1 : USize).toNat = 1 := USize.toNat_one
      have hp : pre f a 1 = pre f a 0 + (f a[0]).toInt := pre_succ f a 0 h.2
      have h0 : pre f a 0 = 0 := rfl
      refine eightParts_eq f b0 a hf a.usize h.1 1 _ _ (by omega) ?_
      rw [h1]
      refine ⟨⟨⟨0, by omega, by omega⟩, fun s hs => ?_⟩, ?_⟩
      · have : s = 0 := by omega
        subst this; omega
      · refine IsBest.step (D := fun _ _ => False) ⟨Int.le_refl _, Or.inl rfl, fun s e hd => hd.elim⟩
          (fun s e hd => hd.elim) ⟨0, 1, by omega, by omega⟩ (fun s e hd => Or.inr ?_)
        have hs : s = 0 := by omega
        have he : e = 1 := by omega
        subst hs; subst he; omega
    · rw [blockLoop_eq f a _ _ bound hsize _ 0 0 b0 (Nat.le_refl _) (by simp), USize.toNat_zero]
  · rfl

/-- A helper with the recursion equation of `bestFromG` is `bestFromG`. -/
theorem helper_eq {f : α → Int64} {g : Array α → Nat → Int64 → Int64 → Int64}
    (unfold₁ : ∀ a j s best, g a j s best =
      if h : j < a.size then g a (j + 1) (s + f a[j]) (if s + f a[j] > best then s + f a[j] else best) else best)
    (a : Array α) (j : Nat) (s best : Int64) : g a j s best = bestFromG f a j s best := by
  fun_induction bestFromG f a j s best with
  | case1 j s best h s' ih =>
    rw [unfold₁, dite_eq_left h]
    simp only [dite_eq_ite] at ih
    exact ih
  | case2 j s best h => rw [unfold₁, dite_eq_right h]

/-- The rule. -/
theorem rule {f : α → Int64} {b0 : Int64} {a : Array α} {g : Array α → Nat → Int64 → Int64 → Int64}
    (unfold₁ : ∀ a j s best, g a j s best =
      if h : j < a.size then g a (j + 1) (s + f a[j]) (if s + f a[j] > best then s + f a[j] else best) else best)
    (bound : ∀ x, -34359738368 ≤ (f x).toInt ∧ (f x).toInt < 34359738368)
    (guard : decide (a.size ≤ 268435456) = true) :
    a.size.fold (fun i _ best => g a i 0 best) b0 = bestSum f b0 a := by
  have e : a.size.fold (fun i _ best => g a i 0 best) b0 = maxSubG f b0 a := by
    unfold maxSubG; simp only [helper_eq unfold₁]
  have hsize := of_decide_eq_true guard
  have hf : Fits f a := fits_of_size f (-34359738368) 34359738367 (fun x => (bound x).1)
    (fun x => by have := (bound x).2; omega) 268435456 (by decide) (by decide) (by decide) (by decide) a hsize
  rw [e, bestSum_eq f b0 a bound hsize hf]
  exact maxSubG_eq_kadaneG f b0 a hf

end LeanNative.Rules.Subarray
