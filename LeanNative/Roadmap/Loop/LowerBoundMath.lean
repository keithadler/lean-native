import LeanNative.Roadmap.Loop.WalshV3

/-! # First key that is at least `q`: the source program and the branch-free halving -/

namespace LowerBound

/-! ## The benchmark program, verbatim -/

/-- Keys carry a proof that they are sorted. -/
structure Input where
  keys : Array UInt32
  queries : Array UInt32
  sorted : ∀ i, (h : i + 1 < keys.size) → keys[i] ≤ keys[i + 1]

abbrev Output := Array UInt32

/-- First index at or after `i` whose key is at least `q`. -/
def firstGE (keys : Array UInt32) (q : UInt32) (i : Nat) : Nat :=
  if h : i < keys.size then
    if keys[i] ≥ q then i else firstGE keys q (i + 1)
  else keys.size

def lowerBounds (x : Input) : Array UInt32 := x.queries.map fun q => (firstGE x.keys q 0).toUInt32

/-! ## What the answer is -/

/-- `r` splits the first `N` positions: the values below `q` are exactly those before `r`. -/
structure Split (K : Nat → Nat) (N q r : Nat) : Prop where
  le : r ≤ N
  iff : ∀ i, i < N → (K i < q ↔ i < r)

theorem firstGE_go (keys : Array UInt32) (q : UInt32) (i : Nat) (hi : i ≤ keys.size) :
    i ≤ firstGE keys q i ∧ firstGE keys q i ≤ keys.size ∧
      (∀ j, (h : j < keys.size) → i ≤ j → j < firstGE keys q i → keys[j] < q) ∧
      ((h : firstGE keys q i < keys.size) → q ≤ keys[firstGE keys q i]) := by
  fun_induction firstGE keys q i with
  | case1 i h hq => exact ⟨Nat.le_refl _, hi, fun j _ h1 h2 => by omega, fun _ => hq⟩
  | case2 i h hq ih =>
    obtain ⟨h1, h2, h3, h4⟩ := ih h
    refine ⟨by omega, h2, fun j hj h5 h6 => ?_, h4⟩
    by_cases e : j = i
    · subst e; exact UInt32.not_le.1 hq
    · exact h3 j hj (by omega) h6
  | case3 i h => exact ⟨hi, Nat.le_refl _, fun j hj h1 _ => by omega, fun h => by omega⟩

theorem sorted_le {keys : Array UInt32}
    (hs : ∀ i, (h : i + 1 < keys.size) → keys[i] ≤ keys[i + 1]) {i j : Nat} (hij : i ≤ j)
    (hj : j < keys.size) : keys[i] ≤ keys[j] := by
  induction j with
  | zero => obtain rfl : i = 0 := by omega
            exact UInt32.le_refl _
  | succ j ih =>
    by_cases e : i = j + 1
    · subst e; exact UInt32.le_refl _
    · exact UInt32.le_trans (ih (by omega) (by omega)) (hs j hj)

theorem firstGE_split {keys : Array UInt32}
    (hs : ∀ i, (h : i + 1 < keys.size) → keys[i] ≤ keys[i + 1]) (q : UInt32) {K : Nat → Nat} {Q : Nat}
    (hK : ∀ i, (h : i < keys.size) → (K i < Q ↔ keys[i] < q)) :
    Split K keys.size Q (firstGE keys q 0) := by
  obtain ⟨_, h2, h3, h4⟩ := firstGE_go keys q 0 (Nat.zero_le _)
  refine ⟨h2, fun i hi => (hK i hi).trans ⟨fun h => ?_, h3 i hi (Nat.zero_le _)⟩⟩
  refine Nat.lt_of_not_le fun hr => ?_
  exact UInt32.not_lt.2 (UInt32.le_trans (h4 (by omega)) (sorted_le hs hr hi)) h

/-! ## Halving -/

/-- Length of the searched range after `k` rounds. -/
def len (N : Nat) : Nat → Nat
  | 0 => N
  | k + 1 => len N k - len N k / 2

/-- How many of the first `k` rounds start with more than one key. -/
def cnt (N : Nat) : Nat → Nat
  | 0 => 0
  | k + 1 => cnt N k + if 1 < len N k then 1 else 0

/-- Start of the searched range after `k` rounds. -/
def base (K : Nat → Nat) (N q : Nat) : Nat → Nat
  | 0 => 0
  | k + 1 => base K N q k + if K (base K N q k + len N k / 2 - 1) < q then len N k / 2 else 0

theorem len_le (N k : Nat) : len N k ≤ N := by
  induction k with
  | zero => exact Nat.le_refl _
  | succ k ih => rw [len]; omega

theorem len_pos {N : Nat} (h : 0 < N) (k : Nat) : 0 < len N k := by
  induction k with
  | zero => exact h
  | succ k ih => rw [len]; omega

theorem len_pow {N m : Nat} (h : N ≤ 2 ^ m) (k : Nat) (hk : k ≤ m) : len N k ≤ 2 ^ (m - k) := by
  induction k with
  | zero => exact h
  | succ k ih =>
    have := ih (by omega)
    rw [show m - k = m - (k + 1) + 1 by omega, Nat.pow_succ] at this
    rw [len]; omega

theorem cnt_le (N k : Nat) : cnt N k ≤ k := by
  induction k with
  | zero => exact Nat.le_refl _
  | succ k ih => rw [cnt]; split <;> omega

/-- The count is the first round at which the length is at most 1. -/
theorem cnt_spec (N k : Nat) : (1 < len N k → cnt N k = k) ∧ len N (cnt N k) = len N k ∧
    ∀ j, j < cnt N k → 1 < len N j := by
  induction k with
  | zero => exact ⟨fun _ => rfl, rfl, fun j h => absurd h (Nat.not_lt_zero _)⟩
  | succ k ih =>
    obtain ⟨h1, h2, h3⟩ := ih
    by_cases h : 1 < len N k
    · have e : cnt N (k + 1) = k + 1 := by rw [cnt, ite_eq_left h, h1 h]
      rw [e]
      refine ⟨fun _ => rfl, rfl, fun j hj => ?_⟩
      by_cases ej : j = k
      · exact ej ▸ h
      · exact h3 j (by rw [h1 h]; omega)
    · have e : cnt N (k + 1) = cnt N k := by rw [cnt, ite_eq_right h, Nat.add_zero]
      have l : len N (k + 1) = len N k := by rw [len]; omega
      rw [e, l]
      exact ⟨fun h' => absurd h' h, h2, h3⟩

theorem len_cnt {N : Nat} (h : 0 < N) (hN : N ≤ 2 ^ 64) : len N (cnt N 64) = 1 := by
  have h1 := len_pow hN 64 (Nat.le_refl _)
  have h2 := len_pos h 64
  rw [(cnt_spec N 64).2.1]
  simp only [Nat.sub_self, Nat.pow_zero] at h1
  omega

/-- The answer stays in the range. -/
theorem base_spec {K : Nat → Nat} {N q r : Nat} (S : Split K N q r) :
    ∀ k, k ≤ cnt N 64 → base K N q k ≤ r ∧ r ≤ base K N q k + len N k ∧
      base K N q k + len N k ≤ N
  | 0, _ => ⟨Nat.zero_le _, by rw [base, len, Nat.zero_add]; exact S.le,
      by rw [base, len, Nat.zero_add]; exact Nat.le_refl _⟩
  | k + 1, hk => by
    obtain ⟨h1, h2, h3⟩ := base_spec S k (by omega)
    have hl := (cnt_spec N 64).2.2 k (by omega)
    have hi := S.iff (base K N q k + len N k / 2 - 1) (by omega)
    rw [base, len]
    by_cases h : K (base K N q k + len N k / 2 - 1) < q
    · rw [ite_eq_left h]; have := hi.1 h; omega
    · rw [ite_eq_right h]; have := fun h' => h (hi.2 h'); omega

/-- **The search is right**: after the last round, one more comparison gives the answer. -/
theorem base_final {K : Nat → Nat} {N q r : Nat} (S : Split K N q r) (h : 0 < N) (hN : N ≤ 2 ^ 64) :
    base K N q (cnt N 64) < N ∧
      base K N q (cnt N 64) + (if K (base K N q (cnt N 64)) < q then 1 else 0) = r := by
  obtain ⟨h1, h2, h3⟩ := base_spec S _ (Nat.le_refl _)
  rw [len_cnt h hN] at h2 h3
  have hi := S.iff (base K N q (cnt N 64)) (by omega)
  refine ⟨by omega, ?_⟩
  by_cases h' : K (base K N q (cnt N 64)) < q
  · rw [ite_eq_left h']; have := hi.1 h'; omega
  · rw [ite_eq_right h']; have := fun x => h' (hi.2 x); omega

/-! ## The map over the queries -/

theorem lowerBounds_size (x : Input) : (lowerBounds x).size = x.queries.size := Array.size_map

theorem lowerBounds_val (x : Input) {i : Nat} (h : i < x.queries.size) :
    Walsh.val (lowerBounds x) i = (firstGE x.keys (Walsh.val x.queries i) 0).toUInt32 := by
  simp [Walsh.val, lowerBounds, h]

end LowerBound
