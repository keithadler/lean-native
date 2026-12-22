/-!
# Folding over the divisors of `n` in `√n` steps

`Nat.fold n f a` visits every `i < n`. When `f i` does nothing unless `i + 1` divides `n`, and the
steps commute, visiting the pairs `(d, n / d)` with `d * d ≤ n` gives the same result.
-/

namespace LeanNative.Rewrite

variable {α : Type}

/-- Fold restricted to the indices selected by `p`. -/
private def foldOn (p : Nat → Bool) (f : Nat → α → α) (n : Nat) (a : α) : α :=
  n.fold (fun i _ a => if p i then f i a else a) a

private theorem foldOn_succ (p : Nat → Bool) (f : Nat → α → α) (n : Nat) (a : α) :
    foldOn p f (n + 1) a = if p n then f n (foldOn p f n a) else foldOn p f n a := by
  simp [foldOn, Nat.fold_succ]

private theorem foldOn_congr {p q : Nat → Bool} {f : Nat → α → α} (n : Nat) (a : α)
    (h : ∀ i, i < n → ∀ b, (if p i then f i b else b) = (if q i then f i b else b)) :
    foldOn p f n a = foldOn q f n a := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [foldOn_succ, foldOn_succ, ih fun i hi => h i (Nat.lt_succ_of_lt hi)]
    exact h n (Nat.lt_succ_self n) _

private theorem foldOn_insert {p : Nat → Bool} {f : Nat → α → α}
    (comm : ∀ i j a, f i (f j a) = f j (f i a)) {j : Nat} (hp : p j = false) (n : Nat) (a : α) (hj : j < n) :
    foldOn (fun i => p i || i == j) f n a = f j (foldOn p f n a) := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [foldOn_succ, foldOn_succ]
    by_cases h : j = n
    · subst h
      have : foldOn (fun i => p i || i == j) f j a = foldOn p f j a :=
        foldOn_congr j a fun i hi b => by simp [Nat.ne_of_lt hi]
      simp [this, hp]
    · rw [ih (by omega)]
      have : (n == j) = false := by simp; omega
      simp only [this, Bool.or_false]
      split
      · exact comm ..
      · rfl

/-- The pair that a square `n = d * d` collapses to one visit. -/
@[inline] def divisorRoot (f : Nat → α → α) (n d : UInt64) (a : α) : α :=
  if d.toNat = n.toNat / d.toNat ∧ n.toNat % d.toNat = 0 then f (d.toNat - 1) a else a

/-- Visit `d` and `n / d` for every divisor `d` of `n` from `d` up to `√n`. -/
@[specialize] def divisorPairs (f : Nat → α → α) (n d : UInt64) (a : α) : α :=
  let q := n / d
  if h : 0 < d ∧ d < q then
    divisorPairs f n (d + 1) (if q * d == n then f (q.toNat - 1) (f (d.toNat - 1) a) else a)
  else divisorRoot f n d a
termination_by n.toNat - d.toNat
decreasing_by
  have h1 := UInt64.lt_iff_toNat_lt.mp h.2
  have h0 := UInt64.lt_iff_toNat_lt.mp h.1
  rw [UInt64.toNat_div] at h1
  have := Nat.div_le_self n.toNat d.toNat
  have hn := n.toNat_lt
  have : (d + 1).toNat = d.toNat + 1 := by
    rw [UInt64.toNat_add]; exact Nat.mod_eq_of_lt (by simp; omega)
  omega

/-- Divisors already visited when the loop reaches `d`. -/
private def seen (n d i : Nat) : Bool := decide (i + 1 < d) || decide (n / (i + 1) < d)

private theorem pairs_eq {f : Nat → α → α} (n : UInt64)
    (skip : ∀ i a, i < n.toNat → n.toNat % (i + 1) ≠ 0 → f i a = a)
    (comm : ∀ i j a, f i (f j a) = f j (f i a)) (a : α) (d : UInt64) (acc : α) (hd : 0 < d.toNat)
    (hacc : acc = foldOn (seen n.toNat d.toNat) f n.toNat a) :
    divisorPairs f n d acc = foldOn (fun _ => true) f n.toNat a := by
  induction d, acc using divisorPairs.induct (f := f) (n := n) with
  | case1 d acc q h ih =>
    rw [divisorPairs, dite_eq_left h]
    have h1 := UInt64.lt_iff_toNat_lt.mp h.2
    rw [UInt64.toNat_div] at h1
    have hle := Nat.div_le_self n.toNat d.toNat
    have hn := n.toNat_lt
    have hs : (d + 1).toNat = d.toNat + 1 := by
      rw [UInt64.toNat_add]; exact Nat.mod_eq_of_lt (by simp; omega)
    apply ih (by omega)
    rw [hs, hacc]
    have hq : (n / d).toNat = n.toNat / d.toNat := UInt64.toNat_div ..
    generalize hN : n.toNat = N at *
    generalize hD : d.toNat = D at *
    have hmod : (n / d * d == n) = decide (N % D = 0) := by
      have hb : N / D * D ≤ N := Nat.div_mul_le_self N D
      have hm := Nat.div_add_mod N D
      rw [Nat.mul_comm] at hm
      rw [Bool.eq_iff_iff, beq_iff_eq, ← UInt64.toNat_inj, UInt64.toNat_mul, UInt64.toNat_div, hN, hD,
        Nat.mod_eq_of_lt (by omega), decide_eq_true_eq]
      omega
    simp only [q, hmod]
    by_cases hdiv : N % D = 0
    · simp only [hdiv, decide_true, dite_true, hq]
      have hE : D * (N / D) = N := by have := Nat.div_add_mod N D; omega
      generalize hEq : N / D = E at *
      have e1 : N / E = D := by rw [← hE]; exact Nat.mul_div_cancel _ (by omega)
      rw [← foldOn_insert comm (p := seen N D) (j := D - 1) (by simp [seen]; rw [Nat.sub_add_cancel hd, hEq]; omega) N a (by omega),
        ← foldOn_insert comm (p := fun i => seen N D i || i == D - 1) (j := E - 1)
          (by simp [seen]; rw [Nat.sub_add_cancel (by omega : 1 ≤ E), e1]; omega) N a (by omega)]
      apply foldOn_congr
      intro i hi b
      by_cases hi0 : N % (i + 1) = 0
      · have hj : (i + 1) * (N / (i + 1)) = N := by have := Nat.div_add_mod N (i + 1); omega
        have : seen N (D + 1) i = (seen N D i || i == D - 1 || i == E - 1) := by
          rw [Bool.eq_iff_iff]; simp only [seen, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq]
          constructor
          · rintro (h | h)
            · omega
            · by_cases h' : N / (i + 1) = D
              · right
                have : i + 1 = E := by
                  rw [h'] at hj
                  have : D * (i + 1) = D * E := by rw [Nat.mul_comm, hj, hE]
                  exact Nat.eq_of_mul_eq_mul_left hd this
                omega
              · omega
          · rintro ((h | h) | h)
            · omega
            · omega
            · right; rw [show i + 1 = E by omega, e1]; omega
        rw [this]
      · simp [skip i b hi hi0]
    · simp only [hdiv, decide_false, Bool.false_eq_true, dite_false]
      apply foldOn_congr
      intro i hi b
      by_cases hi0 : N % (i + 1) = 0
      · have hj : (i + 1) * (N / (i + 1)) = N := by have := Nat.div_add_mod N (i + 1); omega
        have : seen N (D + 1) i = seen N D i := by
          rw [Bool.eq_iff_iff]; simp only [seen, Bool.or_eq_true, decide_eq_true_eq]
          have a1 : i + 1 ≠ D := by rintro rfl; exact hdiv hi0
          have a2 : N / (i + 1) ≠ D := by
            intro h; apply hdiv; rw [← hj, h]; exact Nat.mul_mod_left ..
          omega
        rw [this]
      · simp [skip i b hi hi0]
  | case2 d acc q h =>
    rw [divisorPairs, dite_eq_right h, hacc, divisorRoot]
    have h0 : 0 < d := UInt64.lt_iff_toNat_lt.mpr hd
    have h1 : ¬ d.toNat < n.toNat / d.toNat := fun h' => h ⟨h0, UInt64.lt_iff_toNat_lt.mpr (by rwa [UInt64.toNat_div])⟩
    generalize hN : n.toNat = N at *
    generalize hD : d.toNat = D at *
    have key : ∀ i, i < N → N % (i + 1) = 0 → seen N D i = false → D = N / D ∧ N % D = 0 ∧ i = D - 1 := by
      intro i hi hi0 hs
      simp only [seen, Bool.or_eq_false_iff, decide_eq_false_iff_not, Nat.not_lt] at hs
      have hj : (i + 1) * (N / (i + 1)) = N := by have := Nat.div_add_mod N (i + 1); omega
      have hup : N < D * (D + 1) := by
        have := Nat.div_add_mod N D; have := Nat.mod_lt N hd
        have : D * (N / D) ≤ D * D := Nat.mul_le_mul_left _ (by omega)
        rw [Nat.mul_add]; omega
      have e1 : i + 1 = D := by
        apply Nat.le_antisymm _ hs.1
        apply Nat.le_of_not_lt; intro hlt
        have := Nat.mul_le_mul (show D + 1 ≤ i + 1 from hlt) hs.2
        rw [hj, Nat.mul_comm] at this; omega
      have e2 : N / (i + 1) = D := by
        apply Nat.le_antisymm _ hs.2
        apply Nat.le_of_not_lt; intro hlt
        have := Nat.mul_le_mul hs.1 (show D + 1 ≤ N / (i + 1) from hlt)
        rw [hj] at this; omega
      rw [e1] at e2 hi0
      exact ⟨e2.symm, hi0, by omega⟩
    have hgoal : (if D = N / D ∧ N % D = 0 then f (D - 1) (foldOn (seen N D) f N a) else foldOn (seen N D) f N a)
        = foldOn (fun _ => true) f N a := by
      split
      · next hsq =>
        have hle := Nat.div_le_self N D
        have hN0 : D - 1 < N := by omega
        rw [← foldOn_insert comm (p := seen N D) (j := D - 1) (by simp [seen]; rw [Nat.sub_add_cancel hd]; omega) N a hN0]
        apply foldOn_congr
        intro i hi b
        by_cases hi0 : N % (i + 1) = 0
        · cases hs : seen N D i
          · simp [(key i hi hi0 hs).2.2]
          · simp
        · simp [skip i b hi hi0]
      · next hsq =>
        apply foldOn_congr
        intro i hi b
        by_cases hi0 : N % (i + 1) = 0
        · cases hs : seen N D i
          · exact absurd ⟨(key i hi hi0 hs).1, (key i hi hi0 hs).2.1⟩ hsq
          · simp
        · simp [skip i b hi hi0]
    exact hgoal

theorem fold_divisors (n : UInt64) (f : Nat → α → α) (a : α)
    (skip : ∀ i a, i < n.toNat → n.toNat % (i + 1) ≠ 0 → f i a = a)
    (comm : ∀ i j a, f i (f j a) = f j (f i a)) :
    n.toNat.fold (fun i _ a => f i a) a = divisorPairs f n 1 a := by
  rw [pairs_eq n skip comm a 1 a (by decide)]
  · simp [foldOn]
  · have : foldOn (seen n.toNat (UInt64.toNat 1)) f n.toNat a = foldOn (fun _ => false) f n.toNat a := by
      apply foldOn_congr
      intro i hi b
      by_cases h : n.toNat % (i + 1) = 0
      · have : 0 < n.toNat / (i + 1) := Nat.div_pos (by omega) (by omega)
        have : seen n.toNat (UInt64.toNat 1) i = false := by simp [seen]; omega
        rw [this]
      · simp [skip i b hi h]
    rw [this]
    have : ∀ k, foldOn (fun _ => false) f k a = a := by
      intro k; induction k with
      | zero => rfl
      | succ k ih => simp [foldOn_succ, ih]
    exact (this _).symm

/-! ## Finding the divisors first

The search for divisors does not involve `f`, so it can run in SIMD on all threads. -/

/-- The divisors `d` of `n` with `d ≤ n / d`, ascending from `d`. -/
def divisorsFrom (n d : UInt64) : List Nat :=
  let q := n / d
  if h : 0 < d ∧ d < q then
    if q * d == n then d.toNat :: divisorsFrom n (d + 1) else divisorsFrom n (d + 1)
  else if d.toNat = n.toNat / d.toNat ∧ n.toNat % d.toNat = 0 then [d.toNat] else []
termination_by n.toNat - d.toNat
decreasing_by all_goals
  have h1 := UInt64.lt_iff_toNat_lt.mp h.2
  have h0 := UInt64.lt_iff_toNat_lt.mp h.1
  rw [UInt64.toNat_div] at h1
  have := Nat.div_le_self n.toNat d.toNat
  have hn := n.toNat_lt
  have : (d + 1).toNat = d.toNat + 1 := by
    rw [UInt64.toNat_add]; exact Nat.mod_eq_of_lt (by simp; omega)
  omega

/-- Reference meaning of the generated code. -/
def smallDivisors (n : UInt64) : Array Nat := (divisorsFrom n 1).toArray

/-- Apply `f` for `d` and for `n / d`. -/
@[inline] def visitPair (f : Nat → α → α) (n : UInt64) (a : α) (d : Nat) : α :=
  let e := n.toNat / d
  if d = e then f (d - 1) a else f (e - 1) (f (d - 1) a)

private theorem pairs_eq_list (f : Nat → α → α) (n d : UInt64) (a : α) :
    divisorPairs f n d a = (divisorsFrom n d).foldl (visitPair f n) a := by
  induction d, a using divisorPairs.induct (f := f) (n := n) with
  | case1 d a q h ih =>
    have hlt := UInt64.lt_iff_toNat_lt.mp h.2
    rw [UInt64.toNat_div] at hlt
    rw [divisorPairs, dite_eq_left h, divisorsFrom, dite_eq_left h]
    by_cases hq : (n / d * d == n) = true
    · simp only [q, hq, dite_true, ite_true] at ih ⊢
      rw [ih, List.foldl_cons, visitPair, UInt64.toNat_div]
      simp only [Nat.ne_of_lt hlt, ite_false]
    · simp only [q, hq] at ih ⊢
      exact ih
  | case2 d a q h =>
    rw [divisorPairs, dite_eq_right h, divisorsFrom, dite_eq_right h, divisorRoot]
    split
    · next hs => simp only [List.foldl_cons, List.foldl_nil, visitPair]; rw [ite_eq_left hs.1]
    · rfl

theorem fold_small_divisors (n : UInt64) (f : Nat → α → α) (a : α)
    (skip : ∀ i a, i < n.toNat → n.toNat % (i + 1) ≠ 0 → f i a = a)
    (comm : ∀ i j a, f i (f j a) = f j (f i a)) :
    n.toNat.fold (fun i _ a => f i a) a = (smallDivisors n).foldl (visitPair f n) a := by
  rw [fold_divisors n f a skip comm, pairs_eq_list, smallDivisors, List.foldl_toArray]

end LeanNative.Rewrite
