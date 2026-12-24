/-! # Largest contiguous sum: the source program and the one-pass scan -/

namespace MaxSub

/-! ## The benchmark program, verbatim -/

/-- Best of `best` and every sum of `a` from the current start up to `j` or later; `s` is the running sum. -/
def bestFrom (a : Array Int32) (j : Nat) (s best : Int64) : Int64 :=
  if h : j < a.size then
    let s := s + a[j].toInt64
    bestFrom a (j + 1) s (if s > best then s else best)
  else best

def maxSubarray (a : Array Int32) : Int64 :=
  a.size.fold (fun i _ best => bestFrom a i 0 best) 0

/-! ## The scan, with the same wrap-around arithmetic -/

/-- Element `i`, or 0 outside. -/
def val (a : Array Int32) (i : Nat) : Int32 := a[i]?.getD 0

theorem val_eq {a : Array Int32} {i : Nat} (h : i < a.size) : val a i = a[i] := by
  rw [val, Array.getElem?_eq_getElem h]; rfl

/-- After `k` elements: the best sum that ends at `k`, and the best sum so far. -/
def scan (a : Array Int32) : Nat → Int64 × Int64
  | 0 => (0, 0)
  | k + 1 =>
    let s := (scan a k).1 + (val a k).toInt64
    let s := if 0 < s then s else 0
    (s, if (scan a k).2 < s then s else (scan a k).2)

def onePass (a : Array Int32) : Int64 := (scan a a.size).2

/-! ## Exact sums -/

/-- Sum of the first `k` elements, as an integer. -/
def pre (a : Array Int32) : Nat → Int
  | 0 => 0
  | k + 1 => pre a k + (val a k).toInt

theorem pre_bound (a : Array Int32) (i : Nat) : ∀ d : Nat,
    -2147483648 * (d : Int) ≤ pre a (i + d) - pre a i ∧
      pre a (i + d) - pre a i ≤ 2147483647 * (d : Int)
  | 0 => by simp
  | d + 1 => by
    have h := pre_bound a i d
    have h1 := (val a (i + d)).le_toInt
    have h2 := (val a (i + d)).toInt_lt
    rw [← Nat.add_assoc, pre]
    omega

/-- With at most `2 ^ 32` elements no sum leaves the range of `Int64`. -/
theorem pre_fits (a : Array Int32) (hn : a.size ≤ 2 ^ 32) {i j : Nat} (h : i ≤ j)
    (hj : j ≤ a.size) : -2 ^ 63 ≤ pre a j - pre a i ∧ pre a j - pre a i < 2 ^ 63 := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  have := pre_bound a i d
  omega

theorem toInt_add_fits {x y : Int64} (h1 : -2 ^ 63 ≤ x.toInt + y.toInt)
    (h2 : x.toInt + y.toInt < 2 ^ 63) : (x + y).toInt = x.toInt + y.toInt := by
  rw [Int64.toInt_add]; exact Int.bmod_eq_of_le (by omega) (by omega)

/-- `v` is the largest sum of a contiguous part within the first `n` elements. -/
def IsBest (a : Array Int32) (n : Nat) (v : Int) : Prop :=
  (∀ i j, i ≤ j → j ≤ n → pre a j - pre a i ≤ v) ∧ ∃ i j, i ≤ j ∧ j ≤ n ∧ v = pre a j - pre a i

theorem IsBest.unique {a : Array Int32} {n : Nat} {v w : Int} (hv : IsBest a n v)
    (hw : IsBest a n w) : v = w := by
  obtain ⟨h1, i, j, h2, h3, h4⟩ := hv
  obtain ⟨g1, i', j', g2, g3, g4⟩ := hw
  have := h1 i' j' g2 g3
  have := g1 i j h2 h3
  omega

/-! ## The naive program finds the best sum -/

theorem bestFrom_spec {a : Array Int32} (hn : a.size ≤ 2 ^ 32) {i : Nat} : ∀ (d j : Nat) (s b : Int64),
    a.size - j = d → i ≤ j → j ≤ a.size → s.toInt = pre a j - pre a i →
    b.toInt ≤ (bestFrom a j s b).toInt ∧
      (∀ k, j < k → k ≤ a.size → pre a k - pre a i ≤ (bestFrom a j s b).toInt) ∧
      ((bestFrom a j s b).toInt = b.toInt ∨
        ∃ k, j < k ∧ k ≤ a.size ∧ (bestFrom a j s b).toInt = pre a k - pre a i)
  | 0, j, s, b, hd, hi, hj, hs => by
    rw [bestFrom, dite_eq_right (by omega)]
    exact ⟨Int.le_refl _, fun k _ _ => by omega, .inl rfl⟩
  | d + 1, j, s, b, hd, hi, hj, hs => by
    have hlt : j < a.size := by omega
    have hf := pre_fits a hn (i := i) (j := j + 1) (by omega) hlt
    have hv : a[j].toInt64.toInt = (val a j).toInt := by rw [Int32.toInt_toInt64, val_eq hlt]
    have hp : pre a (j + 1) = pre a j + (val a j).toInt := rfl
    have hs' : (s + a[j].toInt64).toInt = pre a (j + 1) - pre a i := by
      rw [toInt_add_fits (by omega) (by omega)]; omega
    rw [bestFrom, dite_eq_left hlt]
    dsimp only
    generalize s + a[j].toInt64 = s' at hs' ⊢
    have hb : (if s' > b then s' else b).toInt = if b.toInt < s'.toInt then s'.toInt else b.toInt := by
      by_cases c : s' > b
      · rw [ite_eq_left c, ite_eq_left (Int64.lt_iff_toInt_lt.1 c)]
      · rw [ite_eq_right c, ite_eq_right fun h => c (Int64.lt_iff_toInt_lt.2 h)]
    obtain ⟨h1, h2, h3⟩ := bestFrom_spec hn (i := i) d (j + 1) s' (if s' > b then s' else b)
      (by omega) (by omega) hlt hs'
    rw [hb] at h1 h3
    generalize (bestFrom a (j + 1) s' (if s' > b then s' else b)).toInt = r at h1 h2 h3 ⊢
    refine ⟨by split at h1 <;> omega, fun k hk hk' => ?_, ?_⟩
    · by_cases e : k = j + 1
      · subst e; split at h1 <;> omega
      · exact h2 k (by omega) hk'
    · rcases h3 with h3 | ⟨k, k1, k2, k3⟩
      · split at h3
        · exact .inr ⟨j + 1, by omega, hlt, by omega⟩
        · exact .inl h3
      · exact .inr ⟨k, by omega, k2, k3⟩

theorem fold_ind {α : Type} {f : Nat → α → α} {z : α} (P : Nat → α → Prop) (h0 : P 0 z) :
    ∀ n, (∀ i b, i < n → P i b → P (i + 1) (f i b)) → P n (n.fold (fun i _ b => f i b) z)
  | 0, _ => h0
  | n + 1, h => by
    rw [Nat.fold_succ]
    exact h n _ (Nat.lt_succ_self n) (fold_ind P h0 n fun i b hi => h i b (by omega))

theorem naive_best {a : Array Int32} (hn : a.size ≤ 2 ^ 32) :
    IsBest a a.size (maxSubarray a).toInt := by
  have key := fold_ind (f := fun i b => bestFrom a i 0 b) (z := (0 : Int64))
    (fun m b => 0 ≤ b.toInt ∧ (∀ i j, i < m → i ≤ j → j ≤ a.size → pre a j - pre a i ≤ b.toInt) ∧
      ∃ i j, i ≤ j ∧ j ≤ a.size ∧ b.toInt = pre a j - pre a i)
    ⟨by decide, fun i j h => by omega, 0, 0, by omega, by omega, by simp⟩ a.size
    fun i b hi ⟨h0, h1, h2⟩ => by
      obtain ⟨g1, g2, g3⟩ := bestFrom_spec hn (i := i) _ i 0 b rfl (Nat.le_refl i) (by omega)
        (by simp)
      refine ⟨by omega, fun i' j hi' hj hj' => ?_, ?_⟩
      · by_cases e : i' = i
        · subst e
          by_cases e' : j = i'
          · subst e'; omega
          · exact g2 j (by omega) hj'
        · have := h1 i' j (by omega) hj hj'; omega
      · rcases g3 with g3 | ⟨k, k1, k2, k3⟩
        · rw [g3]; exact h2
        · exact ⟨i, k, by omega, k2, k3⟩
  obtain ⟨h0, h1, h2⟩ := key
  refine ⟨fun i j hij hj => ?_, h2⟩
  by_cases e : i = a.size
  · obtain rfl : i = j := by omega
    rw [Int.sub_self]; exact h0
  · exact h1 i j (by omega) hij hj

/-! ## So does the scan -/

theorem scan_best {a : Array Int32} (hn : a.size ≤ 2 ^ 32) : ∀ k, k ≤ a.size →
    ((∀ i, i ≤ k → pre a k - pre a i ≤ (scan a k).1.toInt) ∧
      ∃ i, i ≤ k ∧ (scan a k).1.toInt = pre a k - pre a i) ∧ IsBest a k (scan a k).2.toInt
  | 0, _ => by
    refine ⟨⟨fun i hi => ?_, 0, by omega, by simp [scan]⟩, fun i j hi hj => ?_, 0, 0, by omega,
      by omega, by simp [scan]⟩
    · obtain rfl : i = 0 := by omega
      simp [scan]
    · obtain rfl : j = 0 := by omega
      obtain rfl : i = 0 := by omega
      simp [scan]
  | k + 1, hk => by
    obtain ⟨⟨h1, i, hi, h2⟩, h3, i', j', h4, h5, h6⟩ := scan_best hn k (by omega)
    have hf := pre_fits a hn (i := i) (j := k + 1) (by omega) hk
    have hp : pre a (k + 1) = pre a k + (val a k).toInt := rfl
    have hs : ((scan a k).1 + (val a k).toInt64).toInt = (scan a k).1.toInt + (val a k).toInt := by
      rw [toInt_add_fits] <;> rw [Int32.toInt_toInt64] <;> omega
    rw [scan]
    dsimp only
    generalize (scan a k).1 = s at *
    generalize (scan a k).2 = b at *
    generalize s + (val a k).toInt64 = t at *
    have z : (0 : Int64).toInt = 0 := rfl
    have e1 : (if 0 < t then t else 0).toInt = if 0 < t.toInt then t.toInt else 0 := by
      have z' : 0 < t ↔ 0 < t.toInt := by rw [Int64.lt_iff_toInt_lt, z]
      by_cases c : 0 < t
      · rw [ite_eq_left c, ite_eq_left (z'.1 c)]
      · rw [ite_eq_right c, ite_eq_right fun h => c (z'.2 h), z]
    generalize (if 0 < t then t else 0) = u at *
    have e2 : (if b < u then u else b).toInt = if b.toInt < u.toInt then u.toInt else b.toInt := by
      by_cases c : b < u
      · rw [ite_eq_left c, ite_eq_left (Int64.lt_iff_toInt_lt.1 c)]
      · rw [ite_eq_right c, ite_eq_right fun h => c (Int64.lt_iff_toInt_lt.2 h)]
    rw [e2]
    have u1 : ∀ i, i ≤ k + 1 → pre a (k + 1) - pre a i ≤ u.toInt := fun i hi => by
      by_cases e : i = k + 1
      · subst e; split at e1 <;> omega
      · have := h1 i (by omega); split at e1 <;> omega
    have u2 : ∃ i, i ≤ k + 1 ∧ u.toInt = pre a (k + 1) - pre a i := by
      by_cases c : 0 < t.toInt
      · rw [ite_eq_left c] at e1; exact ⟨i, by omega, by omega⟩
      · rw [ite_eq_right c] at e1; exact ⟨k + 1, by omega, by omega⟩
    refine ⟨⟨u1, u2⟩, fun i j hij hj => ?_, ?_⟩
    · by_cases e : j = k + 1
      · subst e; have := u1 i hij; split <;> omega
      · have := h3 i j hij (by omega); split <;> omega
    · split
      · obtain ⟨i, hi, h⟩ := u2; exact ⟨i, k + 1, hi, Nat.le_refl _, h⟩
      · exact ⟨i', j', h4, by omega, h6⟩

/-- **The source equation**, for at most `2 ^ 32` elements. -/
theorem onePass_eq (a : Array Int32) (hn : a.size ≤ 2 ^ 32) : onePass a = maxSubarray a :=
  Int64.toInt_inj.1 ((scan_best hn a.size (Nat.le_refl _)).2.unique (naive_best hn))

/-! ## The bound is sharp

With `2 ^ 32 + 1` elements equal to `-2 ^ 31`, the sum of all of them wraps around to
`2 ^ 63 - 2 ^ 31`, and the naive program keeps it. The scan never gets above 0. -/

theorem bestFrom_mono (a : Array Int32) : ∀ (d j : Nat) (s b : Int64), a.size - j = d →
    b.toInt ≤ (bestFrom a j s b).toInt
  | 0, j, s, b, hd => by rw [bestFrom, dite_eq_right (by omega)]; exact Int.le_refl _
  | d + 1, j, s, b, hd => by
    rw [bestFrom, dite_eq_left (by omega)]
    dsimp only
    generalize s + a[j].toInt64 = s'
    refine Int.le_trans ?_ (bestFrom_mono a d (j + 1) s' _ (by omega))
    by_cases c : s' > b
    · rw [ite_eq_left c]; exact Int.le_of_lt (Int64.lt_iff_toInt_lt.1 c)
    · rw [ite_eq_right c]; exact Int.le_refl _

theorem bestFrom_last {a : Array Int32} {c : Int64} (hc : ∀ i (h : i < a.size), a[i].toInt64 = c) :
    ∀ (d j : Nat) (s b : Int64), a.size - j = d + 1 →
      (s + Int64.ofNat (d + 1) * c).toInt ≤ (bestFrom a j s b).toInt
  | 0, j, s, b, hd => by
    rw [bestFrom, dite_eq_left (by omega)]
    dsimp only
    rw [hc]
    refine Int.le_trans ?_ (bestFrom_mono a 0 (j + 1) _ _ (by omega))
    rw [show s + Int64.ofNat (0 + 1) * c = s + c by
      show s + 1 * c = _; rw [Int64.one_mul]]
    generalize s + c = s'
    by_cases c : s' > b
    · rw [ite_eq_left c]; exact Int.le_refl _
    · rw [ite_eq_right c]
      exact Int.not_lt.1 fun h => c (Int64.lt_iff_toInt_lt.2 h)
  | d + 1, j, s, b, hd => by
    rw [bestFrom, dite_eq_left (by omega)]
    dsimp only
    rw [hc]
    refine Int.le_trans (Int.le_of_eq (congrArg Int64.toInt ?_))
      (bestFrom_last hc d (j + 1) (s + c) _ (by omega))
    rw [Int64.ofNat_add (d + 1) 1, Int64.add_mul, show Int64.ofNat 1 * c = c from Int64.one_mul c,
      Int64.add_comm (_ * c) c, Int64.add_assoc]

theorem scan_low {a : Array Int32} (hc : ∀ i, i < a.size → val a i = -2147483648) :
    ∀ k, k ≤ a.size → scan a k = (0, 0)
  | 0, _ => rfl
  | k + 1, hk => by
    rw [scan, scan_low hc k (by omega), hc k (by omega)]; decide

theorem low_naive {a : Array Int32} (hs : a.size = 2 ^ 32 + 1)
    (hc : ∀ i (h : i < a.size), a[i] = -2147483648) : 2 ^ 63 - 2 ^ 31 ≤ (maxSubarray a).toInt := by
  have key := fold_ind (f := fun i b => bestFrom a i 0 b) (z := (0 : Int64))
    (fun m b => 0 < m → 2 ^ 63 - 2 ^ 31 ≤ b.toInt) (fun h => absurd h (by omega)) a.size
    fun i b hi h _ => by
      by_cases e : i = 0
      · subst e
        refine Int.le_trans ?_ (bestFrom_last (a := a) (c := (-2147483648 : Int32).toInt64)
          (fun i h => by rw [hc i h]) (2 ^ 32) 0 0 b (by omega))
        decide
      · exact Int.le_trans (h (by omega)) (bestFrom_mono a _ i 0 b rfl)
  exact key (by omega)

/-- One element more, and the equation fails. -/
theorem onePass_sharp : ∃ a : Array Int32, a.size = 2 ^ 32 + 1 ∧ onePass a ≠ maxSubarray a := by
  obtain ⟨n, hn⟩ : ∃ n, n = 2 ^ 32 + 1 := ⟨_, rfl⟩
  have hs : (Array.replicate n (-2147483648 : Int32)).size = 2 ^ 32 + 1 := by
    rw [Array.size_replicate, hn]
  have hc : ∀ i (h : i < (Array.replicate n (-2147483648 : Int32)).size),
      (Array.replicate n (-2147483648 : Int32))[i] = -2147483648 := fun i h => by
    rw [Array.getElem_replicate]
  generalize Array.replicate n (-2147483648 : Int32) = a at hs hc
  refine ⟨a, hs, fun h => ?_⟩
  have h1 := low_naive hs hc
  rw [← h, onePass, scan_low (fun i hi => (val_eq hi).trans (hc i hi)) _ (Nat.le_refl _)] at h1
  exact absurd h1 (by decide)

end MaxSub
