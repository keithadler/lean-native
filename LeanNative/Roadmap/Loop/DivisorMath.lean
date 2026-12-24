/-! # Divisor sums: the source program and the arithmetic of the fast method -/

namespace DivisorSum

/-! ## The benchmark program, verbatim -/

def divisorSum (n : UInt64) : UInt64 :=
  n.toNat.fold (fun i _ acc =>
    let d := i.toUInt64 + 1
    if n % d == 0 then acc + d else acc) 0

/-! ## Finite sums -/

/-- `f 0 + ... + f (n - 1)` -/
def sum : Nat → (Nat → Nat) → Nat
  | 0, _ => 0
  | n + 1, f => sum n f + f n

theorem sum_congr {f g : Nat → Nat} : ∀ {n : Nat}, (∀ i, i < n → f i = g i) → sum n f = sum n g
  | 0, _ => rfl
  | n + 1, h => by
    rw [sum, sum, sum_congr fun i hi => h i (by omega), h n (by omega)]

theorem sum_add (f g : Nat → Nat) : ∀ n, sum n (fun i => f i + g i) = sum n f + sum n g
  | 0 => rfl
  | n + 1 => by simp only [sum, sum_add f g n]; omega

theorem sum_mul (c : Nat) (f : Nat → Nat) : ∀ n, sum n (fun i => c * f i) = c * sum n f
  | 0 => rfl
  | n + 1 => by simp only [sum, sum_mul c f n, Nat.mul_add]

theorem sum_zero {f : Nat → Nat} : ∀ {n : Nat}, (∀ i, i < n → f i = 0) → sum n f = 0
  | 0, _ => rfl
  | n + 1, h => by rw [sum, sum_zero fun i hi => h i (by omega), h n (by omega)]

theorem sum_append (f : Nat → Nat) (n : Nat) : ∀ k, sum (n + k) f = sum n f + sum k fun i => f (n + i)
  | 0 => rfl
  | k + 1 => by rw [← Nat.add_assoc, sum, sum_append f n k, sum]; omega

theorem sum_pairs (f : Nat → Nat) : ∀ n, sum (2 * n) f = sum n fun j => f (2 * j) + f (2 * j + 1)
  | 0 => rfl
  | n + 1 => by rw [show 2 * (n + 1) = 2 * n + 1 + 1 by omega, sum, sum, sum_pairs f n, sum]; omega

/-- One non-zero term. -/
theorem sum_one (k v : Nat) : ∀ n, sum n (fun i => if i + 1 = k then v else 0) =
    if 0 < k ∧ k ≤ n then v else 0
  | 0 => by rw [sum, ite_eq_right (by omega)]
  | n + 1 => by
    rw [sum, sum_one k v n]
    by_cases h : n + 1 = k
    · rw [ite_eq_left h, ite_eq_right (by omega), ite_eq_left (by omega)]; omega
    · rw [ite_eq_right h]
      by_cases h' : 0 < k ∧ k ≤ n
      · rw [ite_eq_left h', ite_eq_left (by omega)]; rfl
      · rw [ite_eq_right h', ite_eq_right (by omega)]

/-! ## The sum of the divisors -/

/-- The term of `d = i + 1`. -/
def term (n i : Nat) : Nat := if i + 1 ∣ n then i + 1 else 0

/-- Sum of the divisors of `n`. -/
def sigma (n : Nat) : Nat := sum n (term n)

/-- The program computes `sigma n` modulo `2 ^ 64`. -/
theorem divisorSum_eq (n : UInt64) : divisorSum n = UInt64.ofNat (sigma n.toNat) := by
  have hn : n.toNat < 2 ^ 64 := n.toNat_lt
  have key : ∀ k (hk : k ≤ n.toNat), k.fold (fun i _ acc =>
      let d := i.toUInt64 + 1
      if n % d == 0 then acc + d else acc) (0 : UInt64) = UInt64.ofNat (sum k (term n.toNat)) := by
    intro k hk
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [Nat.fold_succ, ih (by omega), sum, UInt64.ofNat_add]
      have hd : (k.toUInt64 + 1).toNat = k + 1 := by
        rw [UInt64.toNat_add]
        show (k % 2 ^ 64 + 1) % 2 ^ 64 = k + 1
        omega
      have he : k.toUInt64 + 1 = UInt64.ofNat (k + 1) := by
        apply UInt64.toNat_inj.mp
        rw [hd]; show _ = (k + 1) % 2 ^ 64; omega
      have hc : (n % (k.toUInt64 + 1) == 0) = decide (k + 1 ∣ n.toNat) := by
        rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_eq, ← UInt64.toNat_inj, UInt64.toNat_mod, hd]
        exact (Nat.dvd_iff_mod_eq_zero ..).symm
      show (if (n % (k.toUInt64 + 1) == 0) = true then _ else _) = _
      rw [hc, term]
      by_cases h : k + 1 ∣ n.toNat
      · rw [ite_eq_left (decide_eq_true h), ite_eq_left h, he]
      · rw [ite_eq_right (by simpa using h), ite_eq_right h]; exact (UInt64.add_zero _).symm
  exact key _ (Nat.le_refl _)

/-! ## Powers of two -/

/-- The term of an odd divisor. -/
def oterm (n i : Nat) : Nat := if i + 1 ∣ n ∧ i % 2 = 0 then i + 1 else 0

theorem oterm_big {n i : Nat} (h0 : 0 < n) (h : n ≤ i) : oterm n i = 0 :=
  ite_eq_right fun h' => by have := Nat.le_of_dvd h0 h'.1; omega

theorem odd_dvd_two {d n : Nat} (hd : d % 2 = 1) : d ∣ 2 * n ↔ d ∣ n :=
  ⟨fun h => (Nat.Coprime.dvd_of_dvd_mul_left (by
      rw [Nat.Coprime, Nat.gcd_comm, Nat.gcd_rec, hd]; rfl) h), fun h => Nat.dvd_mul_left_of_dvd h 2⟩

/-- The odd divisors of `2 * n` are those of `n`. -/
theorem odd_two {n : Nat} (h0 : 0 < n) :
    sum (2 * n) (oterm (2 * n)) = sum n (oterm n) := by
  have e : sum (2 * n) (oterm (2 * n)) = sum (n + n) (oterm n) := by
    rw [← Nat.two_mul]
    refine sum_congr fun i _ => ?_
    unfold oterm
    by_cases h : i % 2 = 0
    · simp only [odd_dvd_two (show (i + 1) % 2 = 1 by omega)]
    · rw [ite_eq_right (by omega), ite_eq_right (by omega)]
  rw [e, sum_append, sum_zero (f := fun i => oterm n (n + i)) fun i _ => oterm_big h0 (by omega),
    Nat.add_zero]

theorem sigma_two {n : Nat} (h0 : 0 < n) : sigma (2 * n) = 2 * sigma n + sum n (oterm n) := by
  rw [← odd_two h0, sum_pairs, sigma, sum_pairs, sigma, ← sum_mul, ← sum_add]
  refine sum_congr fun j _ => ?_
  have e1 : term (2 * n) (2 * j) = oterm (2 * n) (2 * j) := by
    unfold term oterm; simp only [show 2 * j % 2 = 0 by omega, and_true]
  have e2 : oterm (2 * n) (2 * j + 1) = 0 := ite_eq_right (by omega)
  have e3 : term (2 * n) (2 * j + 1) = 2 * term n j := by
    unfold term
    rw [show 2 * j + 1 + 1 = 2 * (j + 1) by omega]
    simp only [Nat.mul_dvd_mul_iff_left (show 0 < 2 by omega)]
    split <;> rfl
  rw [e1, e2, e3]; omega

/-- `σ (2 ^ j * m) = (2 ^ (j + 1) - 1) * σ m` for odd `m`. -/
theorem sigma_pow {m : Nat} (hm : m % 2 = 1) (j : Nat) :
    sigma (2 ^ j * m) + sigma m = 2 * 2 ^ j * sigma m ∧
      sum (2 ^ j * m) (oterm (2 ^ j * m)) = sigma m := by
  induction j with
  | zero =>
    rw [Nat.pow_zero, Nat.one_mul]
    refine ⟨by omega, sum_congr fun i _ => ?_⟩
    unfold oterm term
    by_cases h : i + 1 ∣ m
    · have : i % 2 = 0 := by
        obtain ⟨c, rfl⟩ := h
        rw [Nat.mul_mod] at hm
        rcases Nat.mod_two_eq_zero_or_one (i + 1) with h | h
        · rw [h, Nat.zero_mul] at hm; simp at hm
        · omega
      rw [ite_eq_left ⟨h, this⟩, ite_eq_left h]
    · rw [ite_eq_right fun h' => h h'.1, ite_eq_right h]
  | succ j ih =>
    have h0 : 0 < 2 ^ j * m := Nat.mul_pos (Nat.two_pow_pos j) (by omega)
    rw [Nat.pow_succ, Nat.mul_comm (2 ^ j) 2, Nat.mul_assoc 2, odd_two h0, sigma_two h0, ih.2]
    refine ⟨?_, rfl⟩
    have := ih.1
    rw [Nat.mul_assoc 2, Nat.mul_assoc 2] at *
    omega

/-! ## Pairs of divisors -/

/-- Divisors `d` of `m` with `d ≤ r` or `m / d ≤ r`. -/
def pterm (m r i : Nat) : Nat :=
  if i + 1 ∣ m ∧ (i + 1 ≤ r ∨ m / (i + 1) ≤ r) then i + 1 else 0

def part (m r : Nat) : Nat := sum m (pterm m r)

/-- What `d` adds: itself and its partner. -/
def both (m d : Nat) : Nat := if d ∣ m then d + (if m / d = d then 0 else m / d) else 0

theorem part_zero {m : Nat} (h0 : 0 < m) : part m 0 = 0 := by
  refine sum_zero fun i _ => ite_eq_right fun ⟨h, h'⟩ => ?_
  have := Nat.div_pos (Nat.le_of_dvd h0 h) (by omega)
  omega

theorem part_skip {m r : Nat} (h : ¬ r + 1 ∣ m) : part m (r + 1) = part m r := by
  refine sum_congr fun i _ => ?_
  unfold pterm
  by_cases hi : i + 1 ∣ m
  · have h1 : i + 1 ≠ r + 1 := fun e => h (e ▸ hi)
    have h2 : m / (i + 1) ≠ r + 1 := fun e => h (e ▸ Nat.div_dvd_of_dvd hi)
    have : (i + 1 ≤ r + 1 ∨ m / (i + 1) ≤ r + 1) ↔ (i + 1 ≤ r ∨ m / (i + 1) ≤ r) := by omega
    simp only [hi, this]
  · rw [ite_eq_right fun h' => hi h'.1, ite_eq_right fun h' => hi h'.1]

/-- The case analysis of `part_step`: `a` is a divisor, `q` its partner. -/
theorem pick {r c a q : Nat} (hc : r + 1 ≤ c) (e : q = r + 1 ↔ a = c) (big : a ≤ r → c < q)
    (mid : a = r + 1 → q = c) :
    (if a ≤ r + 1 ∨ q ≤ r + 1 then a else 0) = (if a ≤ r ∨ q ≤ r then a else 0) +
      (if a = r + 1 then r + 1 else 0) + (if a = c then (if c = r + 1 then 0 else c) else 0) := by
  repeat' split
  all_goals omega

theorem part_step {m r : Nat} (h0 : 0 < m) (hr : (r + 1) * (r + 1) ≤ m) :
    part m (r + 1) = part m r + both m (r + 1) := by
  by_cases hd : r + 1 ∣ m
  · obtain ⟨c, rfl⟩ := hd
    have hc : r + 1 ≤ c := Nat.le_of_mul_le_mul_left hr (by omega)
    have hq : (r + 1) * c / (r + 1) = c := Nat.mul_div_cancel_left c (by omega)
    have hb : both ((r + 1) * c) (r + 1) = (r + 1) + (if c = r + 1 then 0 else c) := by
      unfold both; rw [ite_eq_left (Nat.dvd_mul_right ..), hq]
    have hle : c ≤ (r + 1) * c := Nat.le_mul_of_pos_left c (by omega)
    have o1 := sum_one (r + 1) (r + 1) ((r + 1) * c)
    rw [ite_eq_left (show 0 < r + 1 ∧ r + 1 ≤ (r + 1) * c by omega)] at o1
    have o2 := sum_one c (if c = r + 1 then 0 else c) ((r + 1) * c)
    rw [ite_eq_left (show 0 < c ∧ c ≤ (r + 1) * c by omega)] at o2
    refine (fun (key : part ((r + 1) * c) (r + 1) = part ((r + 1) * c) r +
        sum ((r + 1) * c) (fun i => if i + 1 = r + 1 then r + 1 else 0) +
        sum ((r + 1) * c) (fun i => if i + 1 = c then (if c = r + 1 then 0 else c) else 0)) => ?_) ?_
    · rw [key, o1, o2, hb, Nat.add_assoc]
    unfold part
    rw [← sum_add, ← sum_add]
    refine sum_congr fun i _ => ?_
    unfold pterm
    by_cases hi : i + 1 ∣ (r + 1) * c
    · have e : (r + 1) * c / (i + 1) = r + 1 ↔ i + 1 = c := by
        rw [Nat.div_eq_iff_eq_mul_left (by omega) hi]
        exact ⟨fun h => (Nat.eq_of_mul_eq_mul_left (by omega) h).symm, fun h => by rw [h]⟩
      have p0 := Nat.div_pos (Nat.le_of_dvd h0 hi) (by omega)
      have big : i + 1 ≤ r → c < (r + 1) * c / (i + 1) := by
        intro h
        have h1 : (i + 1) * ((r + 1) * c / (i + 1)) = (r + 1) * c := Nat.mul_div_cancel' hi
        refine Nat.lt_of_not_le fun h2 => ?_
        have h3 := Nat.le_trans (Nat.mul_le_mul_left (i + 1) h2) (Nat.mul_le_mul_right c h)
        rw [h1, Nat.succ_mul] at h3
        omega
      have mid : i + 1 = r + 1 → (r + 1) * c / (i + 1) = c := fun h => by rw [h]; exact hq
      simp only [hi, true_and]
      exact pick hc e big mid
    · have n1 : i + 1 ≠ r + 1 := fun h => hi (h ▸ Nat.dvd_mul_right ..)
      have n2 : i + 1 ≠ c := fun h => hi (h ▸ Nat.dvd_mul_left ..)
      rw [ite_eq_right fun h' => hi h'.1, ite_eq_right fun h' => hi h'.1, ite_eq_right n1, ite_eq_right n2]
  · rw [part_skip hd, both, ite_eq_right hd]; rfl

/-- All pairs are found once `r` reaches the square root. -/
theorem part_all {m r : Nat} (h : m < (r + 1) * (r + 1)) : part m r = sigma m := by
  refine sum_congr fun i _ => ?_
  unfold pterm term
  by_cases hi : i + 1 ∣ m
  · rw [ite_eq_left hi]
    refine ite_eq_left ⟨hi, Decidable.byContradiction fun h' => ?_⟩
    have h1 : r + 1 ≤ i + 1 := by omega
    have h2 : r + 1 ≤ m / (i + 1) := by omega
    have := Nat.mul_le_mul h1 h2
    rw [Nat.mul_div_cancel' hi] at this
    omega
  · rw [ite_eq_right fun h' => hi h'.1, ite_eq_right hi]

/-- Two candidates at a time: an even number does not divide an odd `m`. -/
theorem part_two {m k : Nat} (hm : m % 2 = 1) (h : (2 * k + 1) * (2 * k + 1) ≤ m) :
    part m (2 * (k + 1)) = part m (2 * k) + both m (2 * k + 1) := by
  rw [show 2 * (k + 1) = 2 * k + 1 + 1 by omega, part_skip fun ⟨c, hc⟩ => by
    rw [show 2 * k + 1 + 1 = 2 * (k + 1) by omega, Nat.mul_assoc] at hc; omega]
  exact part_step (by omega) h

end DivisorSum
