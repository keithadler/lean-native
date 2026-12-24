/-!
# Best sum of a contiguous part: all pairs of end points to one pass

The naive form tries every start and every end. The fast form cuts the array into eight parts, summarises them together
and joins the summaries.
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


theorem larger_of_le {b x : Int64} (h : x.toInt ≤ b.toInt) : larger b x = b := by
  unfold larger; exact ite_eq_right (fun h' => by have := Int64.lt_iff_toInt_lt.mp h'; omega)

/-! ## Eight parts at a time

The array is cut into eight parts of the same length. One loop goes through all of them, each with its own sum, best
prefix, lowest start and best sum, so the eight elements of a step form one vector (the arguments are grouped by kind,
the order in which clang looks for vectors). A round takes eight steps: the eight neighbours it reads from each part are
one contiguous load, which clang finds instead of a gather. Then the parts are joined one by one, and the simple loop
takes the remaining elements. -/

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

/-- Element `j + t` of part `k` is read at `i + k * m + j + (t + 1)`, where `i` is one before the first part. All eight
reads then have a constant offset, also the first; clang does not join a read without one to the others. -/
theorem part_idx {a : Array α} {n i m j : USize} (hn : n.toNat = a.size) (hm : i.toNat + 1 + 8 * m.toNat ≤ a.size)
    (hr : 8 ∣ m.toNat ∧ 8 ∣ j.toNat) (h : j < m) (k : Nat) (hk : k < 8) (t : Nat) (ht : t < 8) :
    (i + USize.ofNat k * m + j + USize.ofNat (t + 1)).toNat = i.toNat + 1 + k * m.toNat + (j.toNat + t) ∧
      i.toNat + 1 + k * m.toNat + (j.toNat + t) < a.size := by
  have hj := USize.lt_iff_toNat_lt.mp h
  have h1 : k * m.toNat ≤ 7 * m.toNat := Nat.mul_le_mul_right _ (by omega)
  have hs := n.toNat_lt_size
  unfold USize.size at hs
  have small (q : Nat) (hq : q < 9) : (USize.ofNat q).toNat = q := by
    rw [USize.toNat_ofNat']; exact Nat.mod_eq_of_lt (by rcases System.Platform.numBits_eq with e | e <;> rw [e] <;> omega)
  have h2 : (USize.ofNat k * m).toNat = k * m.toNat := by
    rw [USize.toNat_mul, small k (by omega)]; exact Nat.mod_eq_of_lt (by omega)
  have h3 : (i + USize.ofNat k * m).toNat = i.toNat + k * m.toNat := by
    rw [USize.toNat_add, h2]; exact Nat.mod_eq_of_lt (by omega)
  have h4 : (i + USize.ofNat k * m + j).toNat = i.toNat + k * m.toNat + j.toNat := by
    rw [USize.toNat_add, h3]; exact Nat.mod_eq_of_lt (by omega)
  refine ⟨?_, by omega⟩
  rw [USize.toNat_add, h4, small (t + 1) (by omega), Nat.mod_eq_of_lt (by omega)]; omega

theorem part_lt {a : Array α} {n i m j : USize} (hn : n.toNat = a.size) (hm : i.toNat + 1 + 8 * m.toNat ≤ a.size)
    (hr : 8 ∣ m.toNat ∧ 8 ∣ j.toNat) (h : j < m) (k : Nat) (hk : k < 8) (t : Nat) (ht : t < 8) :
    (i + USize.ofNat k * m + j + USize.ofNat (t + 1)).toNat < a.size := by
  have := part_idx hn hm hr h k hk t ht; omega

theorem round_idx {m j : USize} (hr : 8 ∣ m.toNat ∧ 8 ∣ j.toNat) (h : j < m) :
    (j + USize.ofNat 8).toNat = j.toNat + 8 ∧ j.toNat + 8 ≤ m.toNat := by
  have h1 := USize.lt_iff_toNat_lt.mp h
  have h2 := m.toNat_lt_size
  unfold USize.size at h2
  have h8 : (USize.ofNat 8).toNat = 8 := by
    rw [USize.toNat_ofNat']; rcases System.Platform.numBits_eq with e | e <;> rw [e] <;> rfl
  have h3 : j.toNat + 8 ≤ m.toNat := by omega
  exact ⟨by rw [USize.toNat_add, h8]; exact Nat.mod_eq_of_lt (by omega), h3⟩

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

/-- One element of every part. -/
@[inline] def step (x0 x1 x2 x3 x4 x5 x6 x7 : Int64)
    (b0 b1 b2 b3 b4 b5 b6 b7 m0 m1 m2 m3 m4 m5 m6 m7 p0 p1 p2 p3 p4 p5 p6 p7 s0 s1 s2 s3 s4 s5 s6 s7 : Int64)
    (next : Int64 → Int64 → Int64 → Int64 → Int64 → Int64 → Int64 → Int64 → Int64 → Int64 → Int64 → Int64 → Int64 → Int64 → Int64 → Int64 → Int64 → Int64 → Int64 → Int64 → Int64 → Int64 → Int64 → Int64 → Int64 → Int64 → Int64 → Int64 → Int64 → Int64 → Int64 → Int64 → Int64) : Int64 :=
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
  next b0 b1 b2 b3 b4 b5 b6 b7 m0 m1 m2 m3 m4 m5 m6 m7 p0 p1 p2 p3 p4 p5 p6 p7 s0 s1 s2 s3 s4 s5 s6 s7

set_option maxRecDepth 2000 in
@[specialize] def parts (f : α → Int64) (a : Array α) (n : USize) (hn : n.toNat = a.size) (i m : USize)
    (hm : i.toNat + 1 + 8 * m.toNat ≤ a.size) (next : Int64 → Int64 → Int64) (c r : Int64) (j : USize)
    (hr : 8 ∣ m.toNat ∧ 8 ∣ j.toNat)
    (b0 b1 b2 b3 b4 b5 b6 b7 m0 m1 m2 m3 m4 m5 m6 m7 p0 p1 p2 p3 p4 p5 p6 p7 s0 s1 s2 s3 s4 s5 s6 s7 : Int64) : Int64 :=
  if h : j < m then
    step (f (a.uget (i + USize.ofNat 0 * m + j + USize.ofNat 1) (part_lt hn hm hr h 0 (by decide) 0 (by decide)))) (f (a.uget (i + USize.ofNat 1 * m + j + USize.ofNat 1) (part_lt hn hm hr h 1 (by decide) 0 (by decide)))) (f (a.uget (i + USize.ofNat 2 * m + j + USize.ofNat 1) (part_lt hn hm hr h 2 (by decide) 0 (by decide)))) (f (a.uget (i + USize.ofNat 3 * m + j + USize.ofNat 1) (part_lt hn hm hr h 3 (by decide) 0 (by decide)))) (f (a.uget (i + USize.ofNat 4 * m + j + USize.ofNat 1) (part_lt hn hm hr h 4 (by decide) 0 (by decide)))) (f (a.uget (i + USize.ofNat 5 * m + j + USize.ofNat 1) (part_lt hn hm hr h 5 (by decide) 0 (by decide)))) (f (a.uget (i + USize.ofNat 6 * m + j + USize.ofNat 1) (part_lt hn hm hr h 6 (by decide) 0 (by decide)))) (f (a.uget (i + USize.ofNat 7 * m + j + USize.ofNat 1) (part_lt hn hm hr h 7 (by decide) 0 (by decide)))) b0 b1 b2 b3 b4 b5 b6 b7 m0 m1 m2 m3 m4 m5 m6 m7 p0 p1 p2 p3 p4 p5 p6 p7 s0 s1 s2 s3 s4 s5 s6 s7 fun b0 b1 b2 b3 b4 b5 b6 b7 m0 m1 m2 m3 m4 m5 m6 m7 p0 p1 p2 p3 p4 p5 p6 p7 s0 s1 s2 s3 s4 s5 s6 s7 =>
    step (f (a.uget (i + USize.ofNat 0 * m + j + USize.ofNat 2) (part_lt hn hm hr h 0 (by decide) 1 (by decide)))) (f (a.uget (i + USize.ofNat 1 * m + j + USize.ofNat 2) (part_lt hn hm hr h 1 (by decide) 1 (by decide)))) (f (a.uget (i + USize.ofNat 2 * m + j + USize.ofNat 2) (part_lt hn hm hr h 2 (by decide) 1 (by decide)))) (f (a.uget (i + USize.ofNat 3 * m + j + USize.ofNat 2) (part_lt hn hm hr h 3 (by decide) 1 (by decide)))) (f (a.uget (i + USize.ofNat 4 * m + j + USize.ofNat 2) (part_lt hn hm hr h 4 (by decide) 1 (by decide)))) (f (a.uget (i + USize.ofNat 5 * m + j + USize.ofNat 2) (part_lt hn hm hr h 5 (by decide) 1 (by decide)))) (f (a.uget (i + USize.ofNat 6 * m + j + USize.ofNat 2) (part_lt hn hm hr h 6 (by decide) 1 (by decide)))) (f (a.uget (i + USize.ofNat 7 * m + j + USize.ofNat 2) (part_lt hn hm hr h 7 (by decide) 1 (by decide)))) b0 b1 b2 b3 b4 b5 b6 b7 m0 m1 m2 m3 m4 m5 m6 m7 p0 p1 p2 p3 p4 p5 p6 p7 s0 s1 s2 s3 s4 s5 s6 s7 fun b0 b1 b2 b3 b4 b5 b6 b7 m0 m1 m2 m3 m4 m5 m6 m7 p0 p1 p2 p3 p4 p5 p6 p7 s0 s1 s2 s3 s4 s5 s6 s7 =>
    step (f (a.uget (i + USize.ofNat 0 * m + j + USize.ofNat 3) (part_lt hn hm hr h 0 (by decide) 2 (by decide)))) (f (a.uget (i + USize.ofNat 1 * m + j + USize.ofNat 3) (part_lt hn hm hr h 1 (by decide) 2 (by decide)))) (f (a.uget (i + USize.ofNat 2 * m + j + USize.ofNat 3) (part_lt hn hm hr h 2 (by decide) 2 (by decide)))) (f (a.uget (i + USize.ofNat 3 * m + j + USize.ofNat 3) (part_lt hn hm hr h 3 (by decide) 2 (by decide)))) (f (a.uget (i + USize.ofNat 4 * m + j + USize.ofNat 3) (part_lt hn hm hr h 4 (by decide) 2 (by decide)))) (f (a.uget (i + USize.ofNat 5 * m + j + USize.ofNat 3) (part_lt hn hm hr h 5 (by decide) 2 (by decide)))) (f (a.uget (i + USize.ofNat 6 * m + j + USize.ofNat 3) (part_lt hn hm hr h 6 (by decide) 2 (by decide)))) (f (a.uget (i + USize.ofNat 7 * m + j + USize.ofNat 3) (part_lt hn hm hr h 7 (by decide) 2 (by decide)))) b0 b1 b2 b3 b4 b5 b6 b7 m0 m1 m2 m3 m4 m5 m6 m7 p0 p1 p2 p3 p4 p5 p6 p7 s0 s1 s2 s3 s4 s5 s6 s7 fun b0 b1 b2 b3 b4 b5 b6 b7 m0 m1 m2 m3 m4 m5 m6 m7 p0 p1 p2 p3 p4 p5 p6 p7 s0 s1 s2 s3 s4 s5 s6 s7 =>
    step (f (a.uget (i + USize.ofNat 0 * m + j + USize.ofNat 4) (part_lt hn hm hr h 0 (by decide) 3 (by decide)))) (f (a.uget (i + USize.ofNat 1 * m + j + USize.ofNat 4) (part_lt hn hm hr h 1 (by decide) 3 (by decide)))) (f (a.uget (i + USize.ofNat 2 * m + j + USize.ofNat 4) (part_lt hn hm hr h 2 (by decide) 3 (by decide)))) (f (a.uget (i + USize.ofNat 3 * m + j + USize.ofNat 4) (part_lt hn hm hr h 3 (by decide) 3 (by decide)))) (f (a.uget (i + USize.ofNat 4 * m + j + USize.ofNat 4) (part_lt hn hm hr h 4 (by decide) 3 (by decide)))) (f (a.uget (i + USize.ofNat 5 * m + j + USize.ofNat 4) (part_lt hn hm hr h 5 (by decide) 3 (by decide)))) (f (a.uget (i + USize.ofNat 6 * m + j + USize.ofNat 4) (part_lt hn hm hr h 6 (by decide) 3 (by decide)))) (f (a.uget (i + USize.ofNat 7 * m + j + USize.ofNat 4) (part_lt hn hm hr h 7 (by decide) 3 (by decide)))) b0 b1 b2 b3 b4 b5 b6 b7 m0 m1 m2 m3 m4 m5 m6 m7 p0 p1 p2 p3 p4 p5 p6 p7 s0 s1 s2 s3 s4 s5 s6 s7 fun b0 b1 b2 b3 b4 b5 b6 b7 m0 m1 m2 m3 m4 m5 m6 m7 p0 p1 p2 p3 p4 p5 p6 p7 s0 s1 s2 s3 s4 s5 s6 s7 =>
    step (f (a.uget (i + USize.ofNat 0 * m + j + USize.ofNat 5) (part_lt hn hm hr h 0 (by decide) 4 (by decide)))) (f (a.uget (i + USize.ofNat 1 * m + j + USize.ofNat 5) (part_lt hn hm hr h 1 (by decide) 4 (by decide)))) (f (a.uget (i + USize.ofNat 2 * m + j + USize.ofNat 5) (part_lt hn hm hr h 2 (by decide) 4 (by decide)))) (f (a.uget (i + USize.ofNat 3 * m + j + USize.ofNat 5) (part_lt hn hm hr h 3 (by decide) 4 (by decide)))) (f (a.uget (i + USize.ofNat 4 * m + j + USize.ofNat 5) (part_lt hn hm hr h 4 (by decide) 4 (by decide)))) (f (a.uget (i + USize.ofNat 5 * m + j + USize.ofNat 5) (part_lt hn hm hr h 5 (by decide) 4 (by decide)))) (f (a.uget (i + USize.ofNat 6 * m + j + USize.ofNat 5) (part_lt hn hm hr h 6 (by decide) 4 (by decide)))) (f (a.uget (i + USize.ofNat 7 * m + j + USize.ofNat 5) (part_lt hn hm hr h 7 (by decide) 4 (by decide)))) b0 b1 b2 b3 b4 b5 b6 b7 m0 m1 m2 m3 m4 m5 m6 m7 p0 p1 p2 p3 p4 p5 p6 p7 s0 s1 s2 s3 s4 s5 s6 s7 fun b0 b1 b2 b3 b4 b5 b6 b7 m0 m1 m2 m3 m4 m5 m6 m7 p0 p1 p2 p3 p4 p5 p6 p7 s0 s1 s2 s3 s4 s5 s6 s7 =>
    step (f (a.uget (i + USize.ofNat 0 * m + j + USize.ofNat 6) (part_lt hn hm hr h 0 (by decide) 5 (by decide)))) (f (a.uget (i + USize.ofNat 1 * m + j + USize.ofNat 6) (part_lt hn hm hr h 1 (by decide) 5 (by decide)))) (f (a.uget (i + USize.ofNat 2 * m + j + USize.ofNat 6) (part_lt hn hm hr h 2 (by decide) 5 (by decide)))) (f (a.uget (i + USize.ofNat 3 * m + j + USize.ofNat 6) (part_lt hn hm hr h 3 (by decide) 5 (by decide)))) (f (a.uget (i + USize.ofNat 4 * m + j + USize.ofNat 6) (part_lt hn hm hr h 4 (by decide) 5 (by decide)))) (f (a.uget (i + USize.ofNat 5 * m + j + USize.ofNat 6) (part_lt hn hm hr h 5 (by decide) 5 (by decide)))) (f (a.uget (i + USize.ofNat 6 * m + j + USize.ofNat 6) (part_lt hn hm hr h 6 (by decide) 5 (by decide)))) (f (a.uget (i + USize.ofNat 7 * m + j + USize.ofNat 6) (part_lt hn hm hr h 7 (by decide) 5 (by decide)))) b0 b1 b2 b3 b4 b5 b6 b7 m0 m1 m2 m3 m4 m5 m6 m7 p0 p1 p2 p3 p4 p5 p6 p7 s0 s1 s2 s3 s4 s5 s6 s7 fun b0 b1 b2 b3 b4 b5 b6 b7 m0 m1 m2 m3 m4 m5 m6 m7 p0 p1 p2 p3 p4 p5 p6 p7 s0 s1 s2 s3 s4 s5 s6 s7 =>
    step (f (a.uget (i + USize.ofNat 0 * m + j + USize.ofNat 7) (part_lt hn hm hr h 0 (by decide) 6 (by decide)))) (f (a.uget (i + USize.ofNat 1 * m + j + USize.ofNat 7) (part_lt hn hm hr h 1 (by decide) 6 (by decide)))) (f (a.uget (i + USize.ofNat 2 * m + j + USize.ofNat 7) (part_lt hn hm hr h 2 (by decide) 6 (by decide)))) (f (a.uget (i + USize.ofNat 3 * m + j + USize.ofNat 7) (part_lt hn hm hr h 3 (by decide) 6 (by decide)))) (f (a.uget (i + USize.ofNat 4 * m + j + USize.ofNat 7) (part_lt hn hm hr h 4 (by decide) 6 (by decide)))) (f (a.uget (i + USize.ofNat 5 * m + j + USize.ofNat 7) (part_lt hn hm hr h 5 (by decide) 6 (by decide)))) (f (a.uget (i + USize.ofNat 6 * m + j + USize.ofNat 7) (part_lt hn hm hr h 6 (by decide) 6 (by decide)))) (f (a.uget (i + USize.ofNat 7 * m + j + USize.ofNat 7) (part_lt hn hm hr h 7 (by decide) 6 (by decide)))) b0 b1 b2 b3 b4 b5 b6 b7 m0 m1 m2 m3 m4 m5 m6 m7 p0 p1 p2 p3 p4 p5 p6 p7 s0 s1 s2 s3 s4 s5 s6 s7 fun b0 b1 b2 b3 b4 b5 b6 b7 m0 m1 m2 m3 m4 m5 m6 m7 p0 p1 p2 p3 p4 p5 p6 p7 s0 s1 s2 s3 s4 s5 s6 s7 =>
    step (f (a.uget (i + USize.ofNat 0 * m + j + USize.ofNat 8) (part_lt hn hm hr h 0 (by decide) 7 (by decide)))) (f (a.uget (i + USize.ofNat 1 * m + j + USize.ofNat 8) (part_lt hn hm hr h 1 (by decide) 7 (by decide)))) (f (a.uget (i + USize.ofNat 2 * m + j + USize.ofNat 8) (part_lt hn hm hr h 2 (by decide) 7 (by decide)))) (f (a.uget (i + USize.ofNat 3 * m + j + USize.ofNat 8) (part_lt hn hm hr h 3 (by decide) 7 (by decide)))) (f (a.uget (i + USize.ofNat 4 * m + j + USize.ofNat 8) (part_lt hn hm hr h 4 (by decide) 7 (by decide)))) (f (a.uget (i + USize.ofNat 5 * m + j + USize.ofNat 8) (part_lt hn hm hr h 5 (by decide) 7 (by decide)))) (f (a.uget (i + USize.ofNat 6 * m + j + USize.ofNat 8) (part_lt hn hm hr h 6 (by decide) 7 (by decide)))) (f (a.uget (i + USize.ofNat 7 * m + j + USize.ofNat 8) (part_lt hn hm hr h 7 (by decide) 7 (by decide)))) b0 b1 b2 b3 b4 b5 b6 b7 m0 m1 m2 m3 m4 m5 m6 m7 p0 p1 p2 p3 p4 p5 p6 p7 s0 s1 s2 s3 s4 s5 s6 s7 fun b0 b1 b2 b3 b4 b5 b6 b7 m0 m1 m2 m3 m4 m5 m6 m7 p0 p1 p2 p3 p4 p5 p6 p7 s0 s1 s2 s3 s4 s5 s6 s7 =>
    parts f a n hn i m hm next c r (j + USize.ofNat 8) ⟨hr.1, by rw [(round_idx hr h).1]; omega⟩ b0 b1 b2 b3 b4 b5 b6 b7 m0 m1 m2 m3 m4 m5 m6 m7 p0 p1 p2 p3 p4 p5 p6 p7 s0 s1 s2 s3 s4 s5 s6 s7
  else join next c r b0 b1 b2 b3 b4 b5 b6 b7 m0 m1 m2 m3 m4 m5 m6 m7 p0 p1 p2 p3 p4 p5 p6 p7 s0 s1 s2 s3 s4 s5 s6 s7
termination_by m.toNat - j.toNat
decreasing_by
  have h1 := round_idx hr h
  omega

/-- Length of the parts when `d` elements are left: a multiple of eight. -/
@[inline] def width (d : USize) : USize := d / USize.ofNat 64 * USize.ofNat 8

theorem width_le (d : USize) : 8 * (width d).toNat ≤ d.toNat ∧ 8 ∣ (width d).toNat := by
  have h8 : (USize.ofNat 8).toNat = 8 := by
    rw [USize.toNat_ofNat']; rcases System.Platform.numBits_eq with e | e <;> rw [e] <;> rfl
  have h64 : (USize.ofNat 64).toNat = 64 := by
    rw [USize.toNat_ofNat']; rcases System.Platform.numBits_eq with e | e <;> rw [e] <;> rfl
  have hs := d.toNat_lt_size
  unfold USize.size at hs
  unfold width
  rw [USize.toNat_mul, USize.toNat_div, h8, h64, Nat.mod_eq_of_lt (by omega)]; omega

theorem chunk_idx {n : USize} (h : 1 ≤ n.toNat) :
    1 + 8 * (width (n - 1)).toNat ≤ n.toNat ∧
      (1 + USize.ofNat 8 * width (n - 1)).toNat = 1 + 8 * (width (n - 1)).toNat := by
  have h2 := (width_le (n - 1)).1
  rw [USize.toNat_sub_of_le _ _ (USize.le_iff_toNat_le.mpr (by rw [USize.toNat_one]; exact h)), USize.toNat_one] at h2
  have h8 : (USize.ofNat 8).toNat = 8 := by
    rw [USize.toNat_ofNat']; rcases System.Platform.numBits_eq with e | e <;> rw [e] <;> rfl
  have hs := n.toNat_lt_size
  unfold USize.size at hs
  refine ⟨by omega, ?_⟩
  have h4 : (USize.ofNat 8 * width (n - 1)).toNat = 8 * (width (n - 1)).toNat := by
    rw [USize.toNat_mul, h8]; exact Nat.mod_eq_of_lt (by omega)
  rw [USize.toNat_add, h4, USize.toNat_one]; exact Nat.mod_eq_of_lt (by omega)

/-- The fast form. The first test succeeds on every real array that is not empty; the first element starts the join. -/
@[inline] def bestSum (f : α → Int64) (b0 : Int64) (a : Array α) : Int64 :=
  if h : a.usize.toNat = a.size ∧ 0 < a.size then
    let x := f (a[0]'h.2)
    if USize.ofNat 0 < width (a.usize - 1) then
    parts f a a.usize h.1 0 (width (a.usize - 1))
      (by rw [USize.toNat_zero, Nat.zero_add, ← h.1]; exact (chunk_idx (h.1 ▸ h.2)).1)
      (fun c r => kadaneLoop f a a.usize h.1 (1 + USize.ofNat 8 * width (a.usize - 1)) c r) x (larger b0 x) 0
      ⟨(width_le _).2, by rw [USize.toNat_zero]; exact Nat.dvd_zero 8⟩
      b0 b0 b0 b0 b0 b0 b0 b0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0
    else kadaneLoop f a a.usize h.1 1 x (larger b0 x)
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

/-- One step of all parts, in terms of what is known of each. -/
theorem step_eq (L : Nat → Nat → Lane) (j : Nat) (x0 x1 x2 x3 x4 x5 x6 x7 : Int64)
    (h0 : L 0 (j + 1) = (L 0 j).step x0) (h1 : L 1 (j + 1) = (L 1 j).step x1) (h2 : L 2 (j + 1) = (L 2 j).step x2) (h3 : L 3 (j + 1) = (L 3 j).step x3) (h4 : L 4 (j + 1) = (L 4 j).step x4) (h5 : L 5 (j + 1) = (L 5 j).step x5) (h6 : L 6 (j + 1) = (L 6 j).step x6) (h7 : L 7 (j + 1) = (L 7 j).step x7)
    (next : Int64 → Int64 → Int64 → Int64 → Int64 → Int64 → Int64 → Int64 → Int64 → Int64 → Int64 → Int64 → Int64 → Int64 → Int64 → Int64 → Int64 → Int64 → Int64 → Int64 → Int64 → Int64 → Int64 → Int64 → Int64 → Int64 → Int64 → Int64 → Int64 → Int64 → Int64 → Int64 → Int64) :
    step x0 x1 x2 x3 x4 x5 x6 x7
      (L 0 j).b (L 1 j).b (L 2 j).b (L 3 j).b (L 4 j).b (L 5 j).b (L 6 j).b (L 7 j).b
      (L 0 j).m (L 1 j).m (L 2 j).m (L 3 j).m (L 4 j).m (L 5 j).m (L 6 j).m (L 7 j).m
      (L 0 j).p (L 1 j).p (L 2 j).p (L 3 j).p (L 4 j).p (L 5 j).p (L 6 j).p (L 7 j).p
      (L 0 j).s (L 1 j).s (L 2 j).s (L 3 j).s (L 4 j).s (L 5 j).s (L 6 j).s (L 7 j).s next =
    next
      (L 0 (j + 1)).b (L 1 (j + 1)).b (L 2 (j + 1)).b (L 3 (j + 1)).b (L 4 (j + 1)).b (L 5 (j + 1)).b (L 6 (j + 1)).b (L 7 (j + 1)).b
      (L 0 (j + 1)).m (L 1 (j + 1)).m (L 2 (j + 1)).m (L 3 (j + 1)).m (L 4 (j + 1)).m (L 5 (j + 1)).m (L 6 (j + 1)).m (L 7 (j + 1)).m
      (L 0 (j + 1)).p (L 1 (j + 1)).p (L 2 (j + 1)).p (L 3 (j + 1)).p (L 4 (j + 1)).p (L 5 (j + 1)).p (L 6 (j + 1)).p (L 7 (j + 1)).p
      (L 0 (j + 1)).s (L 1 (j + 1)).s (L 2 (j + 1)).s (L 3 (j + 1)).s (L 4 (j + 1)).s (L 5 (j + 1)).s (L 6 (j + 1)).s (L 7 (j + 1)).s := by
  rw [h0, h1, h2, h3, h4, h5, h6, h7]; rfl

theorem parts_eq (f : α → Int64) (a : Array α) (b0 : Int64) (n : USize) (hn : n.toNat = a.size) (i m : USize)
    (hm : i.toNat + 1 + 8 * m.toNat ≤ a.size) (next : Int64 → Int64 → Int64) (c r : Int64) (L : Nat → Nat → Lane)
    (hL : ∀ k, L k = run f a b0 (i.toNat + 1 + k * m.toNat)) (d : Nat) (j : USize)
    (hr : 8 ∣ m.toNat ∧ 8 ∣ j.toNat) (hd : m.toNat - j.toNat = d) (hj : j.toNat ≤ m.toNat) :
    parts f a n hn i m hm next c r j hr
      (L 0 j.toNat).b (L 1 j.toNat).b (L 2 j.toNat).b (L 3 j.toNat).b (L 4 j.toNat).b (L 5 j.toNat).b (L 6 j.toNat).b (L 7 j.toNat).b
      (L 0 j.toNat).m (L 1 j.toNat).m (L 2 j.toNat).m (L 3 j.toNat).m (L 4 j.toNat).m (L 5 j.toNat).m (L 6 j.toNat).m (L 7 j.toNat).m
      (L 0 j.toNat).p (L 1 j.toNat).p (L 2 j.toNat).p (L 3 j.toNat).p (L 4 j.toNat).p (L 5 j.toNat).p (L 6 j.toNat).p (L 7 j.toNat).p
      (L 0 j.toNat).s (L 1 j.toNat).s (L 2 j.toNat).s (L 3 j.toNat).s (L 4 j.toNat).s (L 5 j.toNat).s (L 6 j.toNat).s (L 7 j.toNat).s =
    join next c r
      (L 0 m.toNat).b (L 1 m.toNat).b (L 2 m.toNat).b (L 3 m.toNat).b (L 4 m.toNat).b (L 5 m.toNat).b (L 6 m.toNat).b (L 7 m.toNat).b
      (L 0 m.toNat).m (L 1 m.toNat).m (L 2 m.toNat).m (L 3 m.toNat).m (L 4 m.toNat).m (L 5 m.toNat).m (L 6 m.toNat).m (L 7 m.toNat).m
      (L 0 m.toNat).p (L 1 m.toNat).p (L 2 m.toNat).p (L 3 m.toNat).p (L 4 m.toNat).p (L 5 m.toNat).p (L 6 m.toNat).p (L 7 m.toNat).p
      (L 0 m.toNat).s (L 1 m.toNat).s (L 2 m.toNat).s (L 3 m.toNat).s (L 4 m.toNat).s (L 5 m.toNat).s (L 6 m.toNat).s (L 7 m.toNat).s := by
  induction d using Nat.strongRecOn generalizing j with
  | ind d ih =>
    by_cases h : j < m
    · obtain ⟨e8, le8⟩ := round_idx hr h
      have ih := ih (m.toNat - (j + USize.ofNat 8).toNat) (by have := USize.lt_iff_toNat_lt.mp h; omega) (j + USize.ofNat 8)
        ⟨hr.1, by rw [e8]; omega⟩ rfl (by omega)
      have get (k : Nat) (hk : k < 8) (t : Nat) (ht : t < 8) : L k (j.toNat + t + 1) = (L k (j.toNat + t)).step
          (f (a.uget (i + USize.ofNat k * m + j + USize.ofNat (t + 1)) (part_lt hn hm hr h k hk t ht))) := by
        rw [hL]
        exact run_succ f a b0 _ (j.toNat + t) _ (part_idx hn hm hr h k hk t ht).2
          (by show a[(i + USize.ofNat k * m + j + USize.ofNat (t + 1)).toNat]'_ = _
              congr 1; exact (part_idx hn hm hr h k hk t ht).1)
      have same : ∀ J, J = j.toNat + 7 + 1 → ∀ (hr' : 8 ∣ m.toNat ∧ 8 ∣ (j + USize.ofNat 8).toNat),
          (parts f a n hn i m hm next c r (j + USize.ofNat 8) hr'
            (L 0 (j.toNat + 7 + 1)).b (L 1 (j.toNat + 7 + 1)).b (L 2 (j.toNat + 7 + 1)).b (L 3 (j.toNat + 7 + 1)).b (L 4 (j.toNat + 7 + 1)).b (L 5 (j.toNat + 7 + 1)).b (L 6 (j.toNat + 7 + 1)).b (L 7 (j.toNat + 7 + 1)).b
            (L 0 (j.toNat + 7 + 1)).m (L 1 (j.toNat + 7 + 1)).m (L 2 (j.toNat + 7 + 1)).m (L 3 (j.toNat + 7 + 1)).m (L 4 (j.toNat + 7 + 1)).m (L 5 (j.toNat + 7 + 1)).m (L 6 (j.toNat + 7 + 1)).m (L 7 (j.toNat + 7 + 1)).m
            (L 0 (j.toNat + 7 + 1)).p (L 1 (j.toNat + 7 + 1)).p (L 2 (j.toNat + 7 + 1)).p (L 3 (j.toNat + 7 + 1)).p (L 4 (j.toNat + 7 + 1)).p (L 5 (j.toNat + 7 + 1)).p (L 6 (j.toNat + 7 + 1)).p (L 7 (j.toNat + 7 + 1)).p
            (L 0 (j.toNat + 7 + 1)).s (L 1 (j.toNat + 7 + 1)).s (L 2 (j.toNat + 7 + 1)).s (L 3 (j.toNat + 7 + 1)).s (L 4 (j.toNat + 7 + 1)).s (L 5 (j.toNat + 7 + 1)).s (L 6 (j.toNat + 7 + 1)).s (L 7 (j.toNat + 7 + 1)).s) =
          (parts f a n hn i m hm next c r (j + USize.ofNat 8) hr'
            (L 0 J).b (L 1 J).b (L 2 J).b (L 3 J).b (L 4 J).b (L 5 J).b (L 6 J).b (L 7 J).b
            (L 0 J).m (L 1 J).m (L 2 J).m (L 3 J).m (L 4 J).m (L 5 J).m (L 6 J).m (L 7 J).m
            (L 0 J).p (L 1 J).p (L 2 J).p (L 3 J).p (L 4 J).p (L 5 J).p (L 6 J).p (L 7 J).p
            (L 0 J).s (L 1 J).s (L 2 J).s (L 3 J).s (L 4 J).s (L 5 J).s (L 6 J).s (L 7 J).s) := by
        intro J hJ; subst hJ; intro _; rfl
      rw [← ih]
      conv => lhs; unfold parts
      rw [dite_eq_left h]
      refine (step_eq L (j.toNat + 0) _ _ _ _ _ _ _ _ (get 0 (by decide) 0 (by decide)) (get 1 (by decide) 0 (by decide)) (get 2 (by decide) 0 (by decide)) (get 3 (by decide) 0 (by decide)) (get 4 (by decide) 0 (by decide)) (get 5 (by decide) 0 (by decide)) (get 6 (by decide) 0 (by decide)) (get 7 (by decide) 0 (by decide)) _).trans ?_
      refine (step_eq L (j.toNat + 1) _ _ _ _ _ _ _ _ (get 0 (by decide) 1 (by decide)) (get 1 (by decide) 1 (by decide)) (get 2 (by decide) 1 (by decide)) (get 3 (by decide) 1 (by decide)) (get 4 (by decide) 1 (by decide)) (get 5 (by decide) 1 (by decide)) (get 6 (by decide) 1 (by decide)) (get 7 (by decide) 1 (by decide)) _).trans ?_
      refine (step_eq L (j.toNat + 2) _ _ _ _ _ _ _ _ (get 0 (by decide) 2 (by decide)) (get 1 (by decide) 2 (by decide)) (get 2 (by decide) 2 (by decide)) (get 3 (by decide) 2 (by decide)) (get 4 (by decide) 2 (by decide)) (get 5 (by decide) 2 (by decide)) (get 6 (by decide) 2 (by decide)) (get 7 (by decide) 2 (by decide)) _).trans ?_
      refine (step_eq L (j.toNat + 3) _ _ _ _ _ _ _ _ (get 0 (by decide) 3 (by decide)) (get 1 (by decide) 3 (by decide)) (get 2 (by decide) 3 (by decide)) (get 3 (by decide) 3 (by decide)) (get 4 (by decide) 3 (by decide)) (get 5 (by decide) 3 (by decide)) (get 6 (by decide) 3 (by decide)) (get 7 (by decide) 3 (by decide)) _).trans ?_
      refine (step_eq L (j.toNat + 4) _ _ _ _ _ _ _ _ (get 0 (by decide) 4 (by decide)) (get 1 (by decide) 4 (by decide)) (get 2 (by decide) 4 (by decide)) (get 3 (by decide) 4 (by decide)) (get 4 (by decide) 4 (by decide)) (get 5 (by decide) 4 (by decide)) (get 6 (by decide) 4 (by decide)) (get 7 (by decide) 4 (by decide)) _).trans ?_
      refine (step_eq L (j.toNat + 5) _ _ _ _ _ _ _ _ (get 0 (by decide) 5 (by decide)) (get 1 (by decide) 5 (by decide)) (get 2 (by decide) 5 (by decide)) (get 3 (by decide) 5 (by decide)) (get 4 (by decide) 5 (by decide)) (get 5 (by decide) 5 (by decide)) (get 6 (by decide) 5 (by decide)) (get 7 (by decide) 5 (by decide)) _).trans ?_
      refine (step_eq L (j.toNat + 6) _ _ _ _ _ _ _ _ (get 0 (by decide) 6 (by decide)) (get 1 (by decide) 6 (by decide)) (get 2 (by decide) 6 (by decide)) (get 3 (by decide) 6 (by decide)) (get 4 (by decide) 6 (by decide)) (get 5 (by decide) 6 (by decide)) (get 6 (by decide) 6 (by decide)) (get 7 (by decide) 6 (by decide)) _).trans ?_
      refine (step_eq L (j.toNat + 7) _ _ _ _ _ _ _ _ (get 0 (by decide) 7 (by decide)) (get 1 (by decide) 7 (by decide)) (get 2 (by decide) 7 (by decide)) (get 3 (by decide) 7 (by decide)) (get 4 (by decide) 7 (by decide)) (get 5 (by decide) 7 (by decide)) (get 6 (by decide) 7 (by decide)) (get 7 (by decide) 7 (by decide)) _).trans ?_
      exact same _ e8 _
    · unfold parts
      have e : j.toNat = m.toNat := by have := mt USize.lt_iff_toNat_lt.mpr h; omega
      rw [dite_eq_right h, e]

theorem finish_eq {f : α → Int64} {a : Array α} {b0 : Int64} (hf : Fits f a) {i : Nat} {c r : Int64}
    (hi : i ≤ a.size) (hj : Joined f a b0 i c r) : kadaneNat f a i c r = kadaneNat f a 0 0 b0 :=
  (kadaneNat_isBest f a b0 hf i c r hi (Or.inr hj.1) hj.2).unique
    (kadaneNat_isBest f a b0 hf 0 0 b0 (Nat.zero_le _) (Or.inl ⟨rfl, rfl⟩)
      ⟨Int.le_refl _, Or.inl rfl, fun s e hd => by omega⟩) (fun s e => Iff.rfl)

theorem bestSum_eq (f : α → Int64) (b0 : Int64) (a : Array α) (hf : Fits f a) : bestSum f b0 a = kadaneG f b0 a := by
  rw [kadaneG_eq]; unfold bestSum
  split
  · rename_i h
    have first : Joined f a b0 1 (f a[0]) (larger b0 (f a[0])) := by
      have hp : pre f a 1 = pre f a 0 + (f a[0]).toInt := pre_succ f a 0 h.2
      have h0 : pre f a 0 = 0 := rfl
      refine ⟨⟨⟨0, by omega, by omega⟩, fun s hs => ?_⟩, ?_⟩
      · have : s = 0 := by omega
        subst this; omega
      · refine IsBest.step (D := fun _ _ => False) ⟨Int.le_refl _, Or.inl rfl, fun s e hd => hd.elim⟩
          (fun s e hd => hd.elim) ⟨0, 1, by omega, by omega⟩ (fun s e hd => Or.inr ?_)
        have hs : s = 0 := by omega
        have he : e = 1 := by omega
        subst hs; subst he; omega
    split
    case isFalse => rw [kadaneLoop_eq, USize.toNat_one]; exact finish_eq hf h.2 first
    rename_i h0
    have h0 : 0 < (width (a.usize - 1)).toNat := Nat.lt_of_le_of_lt (Nat.zero_le _) (USize.lt_iff_toNat_lt.mp h0)
    obtain ⟨h1, h8⟩ := chunk_idx (h.1 ▸ h.2 : 1 ≤ a.usize.toNat)
    rw [h.1] at h1
    have e := parts_eq f a b0 a.usize h.1 0 (width (a.usize - 1)) (by rw [USize.toNat_zero, Nat.zero_add]; exact h1)
      (fun c r => kadaneLoop f a a.usize h.1 (1 + USize.ofNat 8 * width (a.usize - 1)) c r) (f a[0]) (larger b0 (f a[0]))
      (fun k => run f a b0 (0 + 1 + k * (width (a.usize - 1)).toNat)) (fun k => by rw [USize.toNat_zero]) _ 0
      ⟨(width_le _).2, by rw [USize.toNat_zero]; exact Nat.dvd_zero 8⟩ rfl (by simp)
    refine Eq.trans ?_ (e.trans ?_)
    · have start (k : Nat) : run f a b0 (0 + 1 + k * (width (a.usize - 1)).toNat) (0 : USize).toNat = ⟨0, 0, 0, b0⟩ := by
        rw [USize.toNat_zero]; rfl
      simp only [start]
    clear e
    generalize width (a.usize - 1) = m at *
    have le (k : Nat) (hk : k < 8) : 0 + 1 + k * m.toNat + m.toNat ≤ a.size := by
      have : (k + 1) * m.toNat ≤ 8 * m.toNat := Nat.mul_le_mul_right _ (by omega)
      rw [Nat.succ_mul] at this; omega
    have ok (k : Nat) (hk : k < 8) := run_ok f a b0 hf (0 + 1 + k * m.toNat) m.toNat (le k hk)
    unfold join
    refine joinOne_eq hf h0 (0 + 1) 0 (le 0 (by decide)) (ok 0 (by decide))
      (joinOne_eq hf h0 (0 + 1) 1 (le 1 (by decide)) (ok 1 (by decide))
      (joinOne_eq hf h0 (0 + 1) 2 (le 2 (by decide)) (ok 2 (by decide))
      (joinOne_eq hf h0 (0 + 1) 3 (le 3 (by decide)) (ok 3 (by decide))
      (joinOne_eq hf h0 (0 + 1) 4 (le 4 (by decide)) (ok 4 (by decide))
      (joinOne_eq hf h0 (0 + 1) 5 (le 5 (by decide)) (ok 5 (by decide))
      (joinOne_eq hf h0 (0 + 1) 6 (le 6 (by decide)) (ok 6 (by decide))
      (joinOne_eq hf h0 (0 + 1) 7 (le 7 (by decide)) (ok 7 (by decide)) (fun c r hj => ?_)))))))) _ _
      (by rw [Nat.zero_mul]; exact first)
    show kadaneLoop f a _ h.1 _ c r = _
    rw [kadaneLoop_eq, h8]
    exact finish_eq hf h1 hj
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
  rw [e, bestSum_eq f b0 a hf]
  exact maxSubG_eq_kadaneG f b0 a hf

end LeanNative.Rules.Subarray
