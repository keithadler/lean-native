/-!
The theorems of the algorithm rules, as Lean source: elaborated after the reference definitions, in the environment of
the user's program. For each rewrite `f ↦ impl` the rule stage assembles a proof of `@f = @impl` from them, and the
kernel checks it. They use only `Init`.
-/
namespace LeanNative.Driver.AlgoRules

def preludeProofs : String := r#"
namespace LNE1
/-! ### first index -/
theorem usize_size {α : Type} {a : Array α} (h : a.size < 2 ^ 32) : a.usize.toNat = a.size := by
  have : 2 ^ 32 ≤ 2 ^ System.Platform.numBits := Nat.pow_le_pow_right (by omega) System.Platform.le_numBits
  simp only [Array.usize, USize.toNat_ofNat']
  exact Nat.mod_eq_of_lt (by omega)
theorem usize_add {x y : USize} (h : x.toNat + y.toNat < 2 ^ 32) : (x + y).toNat = x.toNat + y.toNat := by
  have : 2 ^ 32 ≤ 2 ^ System.Platform.numBits := Nat.pow_le_pow_right (by omega) System.Platform.le_numBits
  rw [USize.toNat_add]; exact Nat.mod_eq_of_lt (by omega)
theorem bisectGo_spec (keys : Array UInt32) (t : UInt32 → Bool) (small : keys.size < 2 ^ 32)
    (mono : ∀ i j, (hi : i < keys.size) → (hj : j < keys.size) → i < j → t keys[i] = true → t keys[j] = true) :
    ∀ k lo len, len.toNat = k → lo.toNat + len.toNat ≤ keys.size →
      (∀ i, (h : i < keys.size) → i < lo.toNat → t keys[i] = false) →
      (∀ i, (h : i < keys.size) → lo.toNat + len.toNat ≤ i → t keys[i] = true) →
      (bisectGo keys t lo len).toNat ≤ keys.size ∧
      (∀ i, (h : i < keys.size) → i < (bisectGo keys t lo len).toNat → t keys[i] = false) ∧
      (∀ i, (h : i < keys.size) → (bisectGo keys t lo len).toNat ≤ i → t keys[i] = true) := by
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro lo len hk hs h1 h2
    unfold bisectGo
    split
    · next h0 =>
      subst h0
      rw [USize.toNat_zero] at hs h2
      exact ⟨by omega, h1, h2⟩
    · next h0 =>
      have h3 : len.toNat ≠ 0 := fun e => h0 (USize.toNat_inj.mp (by simpa using e))
      have e1 := usize_half len
      have e2 := usize_rest h0
      have e3 : (lo + (len >>> 1)).toNat = lo.toNat + len.toNat / 2 := by rw [usize_add (by omega), e1]
      have hm : lo.toNat + len.toNat / 2 < keys.size := by omega
      have hl : lo + (len >>> 1) < keys.usize := USize.lt_iff_toNat_lt.mpr (by rw [usize_size small]; omega)
      have hg : keys.uget (lo + (len >>> 1)) (usize_lt hl) = keys[lo.toNat + len.toNat / 2] := by
        show keys[(lo + (len >>> 1)).toNat]'_ = _
        simp only [e3]
      have e4 : (lo + (len >>> 1) + 1).toNat = lo.toNat + len.toNat / 2 + 1 := by rw [usize_succ hl, e3]
      simp only [hl, dite_true, hg]
      split
      · next ht =>
        apply ih (len >>> 1).toNat (by omega) lo _ rfl (by omega) h1
        intro i hi hle
        by_cases e : lo.toNat + len.toNat / 2 = i
        · subst e; exact ht
        · exact mono _ i hm hi (by omega) ht
      · next ht =>
        apply ih _ (by omega) _ _ rfl (by omega) _ (fun i hi hle => h2 i hi (by omega))
        intro i hi hle
        by_cases e : lo.toNat + len.toNat / 2 = i
        · subst e; simpa using ht
        · cases hti : t keys[i] with
          | false => rfl
          | true => exact absurd (mono i _ hi hm (by omega) hti) ht

theorem firstIndex_eq (keys : Array UInt32) (t : UInt32 → Bool) (small : keys.size < 2 ^ 32)
    (mono : ∀ i j, (hi : i < keys.size) → (hj : j < keys.size) → i < j → t keys[i] = true → t keys[j] = true)
    (F : Nat → Nat)
    (hyes : ∀ i, (h : i < keys.size) → t keys[i] = true → F i = i)
    (hno : ∀ i, (h : i < keys.size) → t keys[i] = false → F i = F (i + 1))
    (hend : ∀ i, ¬ i < keys.size → F i = keys.size) : (F 0).toUInt32 = (bisect keys t).toUInt32 := by
  obtain ⟨a, b, c⟩ := bisectGo_spec keys t small mono _ 0 keys.usize rfl (by rw [usize_size small]; simp)
    (fun i _ h => absurd h (by simp)) (fun i h h' => by rw [usize_size small] at h'; simp at h'; omega)
  unfold bisect
  revert a b c
  generalize bisectGo keys t 0 keys.usize = r'
  rw [show r'.toUInt32 = r'.toNat.toUInt32 by apply UInt32.toNat_inj.mp; simp]
  generalize r'.toNat = r
  intro a b c
  congr 1
  have up : ∀ i, i ≤ r → F 0 = F i := by
    intro i
    induction i with
    | zero => intro _; rfl
    | succ i ih => intro h; rw [ih (by omega)]; exact hno i (by omega) (b i (by omega) (by omega))
  rw [up r (Nat.le_refl r)]
  by_cases h : r < keys.size
  · exact hyes r h (c r h (Nat.le_refl r))
  · rw [hend r h]; omega

theorem Sorted.pair {keys : Array UInt32} (s : Sorted keys) : SortedPair keys := by
  intro i j hi hj h
  induction j with
  | zero => omega
  | succ j ih =>
    by_cases e : i = j
    · subst e; exact s i hj
    · exact UInt32.le_trans (ih (by omega) (by omega)) (s j hj)
theorem SortedLt.pair {keys : Array UInt32} (s : SortedLt keys) : SortedPair keys :=
  Sorted.pair fun i h => UInt32.le_of_lt (s i h)
theorem SortedPair.pair {keys : Array UInt32} (s : SortedPair keys) : SortedPair keys := s
theorem geQ_mono {keys : Array UInt32} (s : SortedPair keys) (q : UInt32) (i j : Nat) (hi : i < keys.size)
    (hj : j < keys.size) (h : i < j) (ht : geQ q keys[i] = true) : geQ q keys[j] = true := by
  simp only [geQ, decide_eq_true_eq] at *; exact UInt32.le_trans ht (s i j hi hj h)
theorem gtQ_mono {keys : Array UInt32} (s : SortedPair keys) (q : UInt32) (i j : Nat) (hi : i < keys.size)
    (hj : j < keys.size) (h : i < j) (ht : gtQ q keys[i] = true) : gtQ q keys[j] = true := by
  simp only [gtQ, decide_eq_true_eq] at *; exact UInt32.lt_of_lt_of_le ht (s i j hi hj h)
/-! ### counts -/
theorem table_aux (a : ByteArray) (key : UInt8 → UInt8) (w : UInt8 → UInt32) (z : UInt32) (b : UInt8)
    (n : Nat) (hn : n ≤ a.size) :
    let t := n.fold (fun i h (t : Array UInt32) => t.modify (key (a[i]'(by omega))).toNat (· + w (a[i]'(by omega)))) (Array.replicate 256 z)
    t.size = 256 ∧ t.getD b.toNat z =
      n.fold (fun i h c => if key (a[i]'(by omega)) = b then c + w (a[i]'(by omega)) else c) z := by
  have hb : b.toNat < 256 := b.toNat_lt
  induction n with
  | zero => simp [Array.getD, hb]
  | succ n ih =>
    obtain ⟨h1, h2⟩ := ih (by omega)
    simp only [Nat.fold_succ]
    refine ⟨by simpa using h1, ?_⟩
    rw [← h2]
    simp only [Array.getD, Array.size_modify, h1, hb, dite_true, Array.getInternal_eq_getElem, Array.getElem_modify]
    by_cases e : key (a[n]'(by omega)) = b
    · simp [e]
    · have : (key (a[n]'(by omega))).toNat ≠ b.toNat := fun h => e (UInt8.toNat_inj.mp h)
      simp [e, this]

theorem usize_sizeB {a : ByteArray} (h : a.size < 2 ^ 32) : a.usize.toNat = a.size := by
  have : 2 ^ 32 ≤ 2 ^ System.Platform.numBits := Nat.pow_le_pow_right (by omega) System.Platform.le_numBits
  simp only [ByteArray.usize, USize.toNat_ofNat']
  exact Nat.mod_eq_of_lt (by omega)
theorem table_step (t : Array UInt32) (k : UInt8) (w : UInt32) :
    (if hk : k.toUSize.toNat < t.size then t.uset k.toUSize (t.uget k.toUSize hk + w) hk else t) = t.modify k.toNat (· + w) := by
  apply Array.ext
  · split <;> simp
  · intro j h1 h2
    rw [Array.getElem_modify]
    split
    · next hk =>
      simp only [Array.uset, Array.uget, UInt8.toNat_toUSize, Array.getElem_set]
      split
      · next e => subst e; rfl
      · rfl
    · next hk =>
      rw [UInt8.toNat_toUSize] at hk
      have : j < t.size := by simpa using h2
      rw [if_neg (by omega)]
theorem tableGo_eq (key : UInt8 → UInt8) (w : UInt8 → UInt32) (z : UInt32) (a : ByteArray) (small : a.size < 2 ^ 32) :
    ∀ k (i : USize), a.size - i.toNat = k → (hi : i.toNat ≤ a.size) →
      tableGo key w a i (i.toNat.fold (fun j h (t : Array UInt32) => t.modify (key (a[j]'(by omega))).toNat (· + w (a[j]'(by omega)))) (Array.replicate 256 z))
        = a.size.fold (fun j h (t : Array UInt32) => t.modify (key a[j]).toNat (· + w a[j])) (Array.replicate 256 z) := by
  have sz := usize_sizeB small
  intro k
  induction k with
  | zero =>
    intro i hk hi
    unfold tableGo
    rw [dif_neg (fun h => by have := USize.lt_iff_toNat_lt.mp h; omega)]
    have e : i.toNat = a.size := by omega
    have : ∀ n (h : n = a.size) (hn : n ≤ a.size), n.fold (fun j h (t : Array UInt32) => t.modify (key (a[j]'(by omega))).toNat (· + w (a[j]'(by omega)))) (Array.replicate 256 z)
        = a.size.fold (fun j h (t : Array UInt32) => t.modify (key a[j]).toNat (· + w a[j])) (Array.replicate 256 z) := by
      rintro n rfl hn; rfl
    exact this _ e hi
  | succ k ih =>
    intro i hk hi
    have hl : i < a.usize := USize.lt_iff_toNat_lt.mpr (by omega)
    have e := usize_succ hl
    unfold tableGo
    rw [dif_pos hl]
    rw [← ih (i + 1) (by omega) (by omega)]
    dsimp only
    rw [table_step]
    have : ∀ n (h : n = i.toNat + 1) (hn : n ≤ a.size),
        n.fold (fun j h (t : Array UInt32) => t.modify (key (a[j]'(by omega))).toNat (· + w (a[j]'(by omega)))) (Array.replicate 256 z)
        = (i.toNat.fold (fun j h (t : Array UInt32) => t.modify (key (a[j]'(by omega))).toNat (· + w (a[j]'(by omega)))) (Array.replicate 256 z)).modify
            (key (a[i.toNat]'(by omega))).toNat (· + w (a[i.toNat]'(by omega))) := by
      rintro n rfl hn
      rw [Nat.fold_succ]
    exact congrArg (tableGo key w a (i + 1)) (this _ e (by omega)).symm

theorem counts_eq (key : UInt8 → UInt8) (w : UInt8 → UInt32) (z : UInt32) (conv : Nat → UInt8) (k : Nat) (a : ByteArray)
    (small : a.size < 2 ^ 32)
    (F : Nat → UInt32)
    (h : ∀ b, F b = a.size.fold (fun i h c => if key a[i] = conv b then c + w a[i] else c) z) :
    (Array.range k).map F = tableMap key w z conv k a := by
  unfold tableMap
  congr 1
  funext b
  rw [h b]
  have := tableGo_eq key w z a small _ 0 rfl (by simp)
  have g : ∀ n (h : n = 0) (hn : n ≤ a.size), n.fold (fun j h (t : Array UInt32) => t.modify (key (a[j]'(by omega))).toNat (· + w (a[j]'(by omega)))) (Array.replicate 256 z) = Array.replicate 256 z := by
    rintro n rfl hn; rfl
  rw [g _ USize.toNat_zero (by simp)] at this
  rw [this]
  exact (table_aux a key w z (conv b) a.size (Nat.le_refl _)).2.symm
/-! ### divisors -/
/-- Trial division over `lo, …, lo + k - 1`. -/
noncomputable def trial (op : UInt64 → UInt64 → UInt64) (G : Nat → UInt64) (n : Nat) : Nat → Nat → UInt64 → UInt64
  | 0, _, acc => acc
  | k + 1, lo, acc => trial op G n k (lo + 1) (if n % lo = 0 then op acc (G lo) else acc)

theorem trial_append (op G n) (j k : Nat) : ∀ lo acc,
    trial op G n (j + k) lo acc = trial op G n k (lo + j) (trial op G n j lo acc) := by
  induction j with
  | zero => intro lo acc; simp [trial]
  | succ j ih =>
    intro lo acc
    rw [show j + 1 + k = (j + k) + 1 by omega]
    simp only [trial]
    rw [ih, show lo + 1 + j = lo + (j + 1) by omega]

theorem trial_none (op G n) (k : Nat) : ∀ lo acc, (∀ x, lo ≤ x → x < lo + k → n % x ≠ 0) → trial op G n k lo acc = acc := by
  induction k with
  | zero => intros; rfl
  | succ k ih =>
    intro lo acc h
    simp only [trial, h lo (Nat.le_refl _) (by omega), ite_false]
    exact ih _ _ fun x h1 h2 => h x (by omega) (by omega)

theorem trial_pull (op : UInt64 → UInt64 → UInt64) (rc : ∀ a x y, op (op a x) y = op (op a y) x) (G n) (k : Nat) :
    ∀ lo acc x, trial op G n k lo (op acc x) = op (trial op G n k lo acc) x := by
  induction k with
  | zero => intros; rfl
  | succ k ih =>
    intro lo acc x
    simp only [trial]
    split
    · rw [rc, ih]
    · rw [ih]

theorem no_divisor {n d x : Nat} (hd : 1 ≤ d) (h1 : n / (d + 1) < x) (h2 : x ≤ n / d) (h3 : x < n / d ∨ n % d ≠ 0) :
    n % x ≠ 0 := by
  intro h
  have hq : x * (n / x) = n := by have := Nat.div_add_mod n x; omega
  have hx : 0 < x := Nat.lt_of_le_of_lt (Nat.zero_le _) h1
  generalize n / x = q at hq
  have a : n < x * (d + 1) := (Nat.div_lt_iff_lt_mul (by omega)).mp h1
  have b : x * d ≤ n := (Nat.le_div_iff_mul_le (by omega)).mp h2
  have c : q < d + 1 := Nat.lt_of_mul_lt_mul_left (hq ▸ a)
  have e : d ≤ q := Nat.le_of_mul_le_mul_left (hq ▸ b) hx
  have : q = d := by omega
  subst this
  rcases h3 with h3 | h3
  · have := (Nat.le_div_iff_mul_le (k := q) (by omega)).mp (show x + 1 ≤ n / q by omega)
    rw [Nat.add_mul] at this; omega
  · exact h3 (by rw [← hq]; simp)

theorem divPairsGo_eq (op : UInt64 → UInt64 → UInt64) (rc : ∀ a x y, op (op a x) y = op (op a y) x)
    (g : UInt64 → UInt64) (n : Nat) : ∀ fuel d acc, 1 ≤ d → n + 1 ≤ fuel + d →
      divPairsGo op g n fuel d acc = trial op (fun d => g d.toUInt64) n (n / d + 1 - d) d acc := by
  intro fuel
  have small : ∀ d acc, 1 ≤ d → ¬ d * d ≤ n → trial op (fun d => g d.toUInt64) n (n / d + 1 - d) d acc = acc := by
    intro d acc h1 h2
    have : n / d < d := (Nat.div_lt_iff_lt_mul (by omega)).mpr (by omega)
    rw [show n / d + 1 - d = 0 by omega]; rfl
  induction fuel with
  | zero =>
    intro d acc hd hf
    have : ¬ d * d ≤ n := fun h => by have := Nat.le_mul_of_pos_left d (show 0 < d by omega); omega
    rw [small d acc hd this]; rfl
  | succ fuel ih =>
    intro d acc hd hf
    unfold divPairsGo
    split
    · next hle =>
      rw [ih (d + 1) _ (by omega) (by omega)]
      have he : d ≤ n / d := (Nat.le_div_iff_mul_le (by omega)).mpr hle
      have hnd : n % d = 0 → n % (n / d) = 0 := by
        intro h
        have := Nat.div_add_mod n d
        rw [h, Nat.add_zero] at this
        exact Nat.mod_eq_zero_of_dvd ⟨d, by rw [Nat.mul_comm]; exact this.symm⟩
      by_cases e : n / d = d
      · have : n / (d + 1) ≤ n / d := Nat.div_le_div_left (by omega) (by omega)
        rw [show n / (d + 1) + 1 - (d + 1) = 0 by omega, show n / d + 1 - d = 1 by omega]
        simp only [trial, e, ite_true]
      · have hlt : n / (d + 1) < n / d := by
          rw [Nat.div_lt_iff_lt_mul (by omega), Nat.mul_add]
          have := Nat.div_add_mod n d
          have := Nat.mod_lt n (show d > 0 by omega)
          have : n / d * d = d * (n / d) := Nat.mul_comm _ _
          omega
        rw [show n / d + 1 - d = (1 + (n / (d + 1) + 1 - (d + 1))) + ((n / d - 1 - (d + (n / (d + 1) - d))) + 1) by omega]
        rw [trial_append op _ n (1 + (n / (d + 1) + 1 - (d + 1))), trial_append op _ n (n / d - 1 - (d + (n / (d + 1) - d))) 1,
          trial_append op _ n 1]
        rw [trial_none op _ n (n / d - 1 - (d + (n / (d + 1) - d)))
          _ _ (fun x h1 h2 => no_divisor hd (by omega) (by omega) (by omega))]
        rw [show d + (1 + (n / (d + 1) + 1 - (d + 1))) + (n / d - 1 - (d + (n / (d + 1) - d))) = n / d by omega]
        by_cases hm : n % d = 0
        · simp only [trial, hm, hnd hm, ite_true, ite_eq_right e]
          rw [trial_pull op rc]
        · have : n % (n / d) ≠ 0 := no_divisor hd hlt (Nat.le_refl _) (Or.inr hm)
          simp only [trial, hm, this, ite_false]
    · next h => exact (small d acc hd h).symm

theorem divisors_eq (op : UInt64 → UInt64 → UInt64) (rc : ∀ a x y, op (op a x) y = op (op a y) x)
    (g : UInt64 → UInt64) (init n : UInt64) :
    n.toNat.fold (fun i _ acc => if n % (i.toUInt64 + 1) = 0 then op acc (g (i.toUInt64 + 1)) else acc) init
      = divPairs op g init n := by
  unfold divPairs
  rw [divPairsGo_eq op rc g n.toNat _ 1 init (Nat.le_refl _) (by omega)]
  rw [show n.toNat / 1 + 1 - 1 = n.toNat by simp]
  have key : ∀ k (hk : k ≤ n.toNat), k.fold (fun i _ acc => if n % (i.toUInt64 + 1) = 0 then op acc (g (i.toUInt64 + 1)) else acc) init
      = trial op (fun d => g d.toUInt64) n.toNat k 1 init := by
    intro k
    induction k with
    | zero => intro _; rfl
    | succ k ih =>
      intro hk
      have hn := n.toNat_lt
      have h1 : k.toUInt64 + 1 = (k + 1).toUInt64 := by
        apply UInt64.toNat_inj.mp; simp [UInt64.toNat_add]
      have h2 : (n % (k + 1).toUInt64 = 0) ↔ n.toNat % (1 + k) = 0 := by
        rw [← UInt64.toNat_inj, UInt64.toNat_mod]
        have : (k + 1).toUInt64.toNat = 1 + k := by
          simp [Nat.mod_eq_of_lt (show k + 1 < 2 ^ 64 by omega), Nat.add_comm]
        rw [this]; rfl
      rw [Nat.fold_succ, ih (by omega), trial_append, h1]
      simp only [trial, h2, Nat.add_comm 1 k]
  exact key _ (Nat.le_refl _)
theorem rc_of (op : UInt64 → UInt64 → UInt64) (a : ∀ x y z, op (op x y) z = op x (op y z)) (c : ∀ x y, op x y = op y x)
    (x y z : UInt64) : op (op x y) z = op (op x z) y := by rw [a, a, c y z]
/-! ### segments -/
theorem add_ok (x y : Int64) (h1 : -2 ^ 63 ≤ x.toInt + y.toInt) (h2 : x.toInt + y.toInt < 2 ^ 63) :
    (x + y).toInt = x.toInt + y.toInt := by
  rw [Int64.toInt_add]; exact Int.bmod_eq_of_le (by omega) (by omega)
/-- Sum of the first `m` elements, over the integers. -/
noncomputable def pre {α : Type} (e : α → Int64) (a : Array α) : Nat → Int
  | 0 => 0
  | m + 1 => pre e a m + (if h : m < a.size then (e a[m]).toInt else 0)
theorem pre_bound {α : Type} (e : α → Int64) (a : Array α) (B : Nat) (hB : ∀ x, (e x).toInt.natAbs ≤ B)
    (N : Nat) (i k : Nat) (h : k ≤ N) : (pre e a (i + k) - pre e a i).natAbs ≤ B * N := by
  have : (pre e a (i + k) - pre e a i).natAbs ≤ B * k := by
    clear h
    induction k with
    | zero => simp
    | succ k ih =>
      rw [← Nat.add_assoc, Nat.mul_succ]
      simp only [pre]
      split
      · next h => have := hB a[i + k]; omega
      · omega
  exact Nat.le_trans this (Nat.mul_le_mul_left B h)
theorem pickMax (u v : Int64) : (if u > v then u else v) = u ∧ v.toInt ≤ u.toInt ∨ (if u > v then u else v) = v ∧ u.toInt ≤ v.toInt := by
  split
  · next h => left; refine ⟨rfl, ?_⟩; have := Int64.lt_iff_toInt_lt.mp h; omega
  · next h => right; refine ⟨rfl, ?_⟩; have := mt Int64.lt_iff_toInt_lt.mpr h; omega
/-- `X` is the best of `b0` and of `c` plus the sum of each segment `i..j` in `Q`. -/
def BestMax (P : Nat → Int) (c b0 : Int) (Q : Nat → Nat → Prop) (X : Int64) : Prop :=
  (X.toInt = b0 ∨ ∃ i j, Q i j ∧ X.toInt = c + P (j + 1) - P i) ∧ b0 ≤ X.toInt ∧ ∀ i j, Q i j → c + P (j + 1) - P i ≤ X.toInt
theorem BestMax.unique {P c b0 Q X Y} (h : BestMax P c b0 Q X) (h' : BestMax P c b0 Q Y) : X = Y := by
  obtain ⟨a, b, d⟩ := h
  obtain ⟨a', b', d'⟩ := h'
  apply Int64.toInt_inj.mp
  have h1 : X.toInt ≤ Y.toInt := by
    rcases a with a | ⟨i, j, q, a⟩
    · omega
    · have := d' i j q; omega
  have h2 : Y.toInt ≤ X.toInt := by
    rcases a' with a | ⟨i, j, q, a⟩
    · omega
    · have := d i j q; omega
  omega
theorem BestMax.congr {P c b0 Q Q' X} (h : BestMax P c b0 Q X) (e : ∀ i j, Q i j ↔ Q' i j) : BestMax P c b0 Q' X := by
  have : Q = Q' := by funext i j; exact propext (e i j)
  exact this ▸ h
theorem BestMax.add {P c b0 Q X} (h : BestMax P c b0 Q X) (i j : Nat) (s : Int64) (hs : s.toInt = c + P (j + 1) - P i) :
    BestMax P c b0 (fun i' j' => Q i' j' ∨ (i' = i ∧ j' = j)) (if s > X then s else X) := by
  obtain ⟨a, b, d⟩ := h
  rcases pickMax s X with ⟨e, l⟩ | ⟨e, l⟩ <;> rw [e]
  · refine ⟨Or.inr ⟨i, j, Or.inr ⟨rfl, rfl⟩, hs⟩, by omega, ?_⟩
    rintro i' j' (q | ⟨rfl, rfl⟩)
    · have := d i' j' q; omega
    · omega
  · refine ⟨?_, b, ?_⟩
    · rcases a with a | ⟨i', j', q, a⟩
      · exact Or.inl a
      · exact Or.inr ⟨i', j', Or.inl q, a⟩
    · rintro i' j' (q | ⟨rfl, rfl⟩)
      · exact d i' j' q
      · omega

theorem segmentsMax_eq {α : Type} (e : α → Int64) (c b0 : Int64) (B N : Nat) (hB : ∀ x, (e x).toInt.natAbs ≤ B)
    (hc : c.toInt.natAbs ≤ 2 ^ 61) (hN : B * N ≤ 2 ^ 61) (hs : N < 2 ^ 32) (a : Array α) (ha : a.size ≤ N)
    (G : Nat → Int64 → Int64 → Int64)
    (hstep : ∀ j s b, (h : j < a.size) → G j s b = G (j + 1) (s + e a[j]) (if s + e a[j] > b then s + e a[j] else b))
    (hend : ∀ j s b, ¬ j < a.size → G j s b = b) :
    a.size.fold (fun i _ b => G i c b) b0 = segMax e c b0 a := by
  have bd : ∀ i k, k ≤ N → (pre e a (i + k) - pre e a i).natAbs ≤ 2 ^ 61 :=
    fun i k h => Nat.le_trans (pre_bound e a B hB N i k h) hN
  have inner : ∀ m i j s b Q, a.size - j = m → i ≤ j → s.toInt = c.toInt + pre e a j - pre e a i →
      BestMax (pre e a) c.toInt b0.toInt Q b →
      BestMax (pre e a) c.toInt b0.toInt (fun i' j' => Q i' j' ∨ (i' = i ∧ j ≤ j' ∧ j' < a.size)) (G j s b) := by
    intro m
    induction m with
    | zero =>
      intro i j s b Q hm _ _ hb
      rw [hend j s b (by omega)]
      exact hb.congr fun i' j' => ⟨Or.inl, fun h => h.elim id fun h => by omega⟩
    | succ m ih =>
      intro i j s b Q hm hij hs hb
      have hj : j < a.size := by omega
      rw [hstep j s b hj]
      have p1 : pre e a (j + 1) = pre e a j + (e a[j]).toInt := by simp [pre, hj]
      have b1 := bd i (j + 1 - i) (by omega)
      rw [show i + (j + 1 - i) = j + 1 by omega] at b1
      have hs' : (s + e a[j]).toInt = c.toInt + pre e a (j + 1) - pre e a i := by
        rw [add_ok _ _ (by omega) (by omega)]; omega
      refine (ih i (j + 1) _ _ _ (by omega) (by omega) hs' (hb.add i j _ hs')).congr fun i' j' => ?_
      constructor
      · rintro ((q | q) | q)
        · exact Or.inl q
        · exact Or.inr (by omega)
        · exact Or.inr (by omega)
      · rintro (q | q)
        · exact Or.inl (Or.inl q)
        · by_cases h : j' = j
          · exact Or.inl (Or.inr ⟨q.1, h⟩)
          · exact Or.inr (by omega)
  have start : BestMax (pre e a) c.toInt b0.toInt (fun _ _ => False) b0 := ⟨Or.inl rfl, by omega, fun _ _ h => h.elim⟩
  have left : ∀ k, (hk : k ≤ a.size) → BestMax (pre e a) c.toInt b0.toInt (fun i j => i < k ∧ i ≤ j ∧ j < a.size)
      (k.fold (fun i _ b => G i c b) b0) := by
    intro k
    induction k with
    | zero => intro _; exact start.congr fun i j => ⟨False.elim, fun h => by omega⟩
    | succ k ih =>
      intro hk
      rw [Nat.fold_succ]
      refine (inner _ k k c _ _ rfl (Nat.le_refl _) (by omega) (ih (by omega))).congr fun i j => ?_
      omega
  have right : BestMax (pre e a) c.toInt b0.toInt (fun i j => i ≤ j ∧ j < a.size) (segMax e c b0 a) := by
    unfold segMax
    have sz : a.usize.toNat = a.size := by
      have : 2 ^ 32 ≤ 2 ^ System.Platform.numBits := Nat.pow_le_pow_right (by omega) System.Platform.le_numBits
      simp only [Array.usize, USize.toNat_ofNat']
      exact Nat.mod_eq_of_lt (by omega)
    let I := fun (m : Nat) (s b : Int64) =>
      ((∃ i, i ≤ m ∧ (if c > s then c else s).toInt = c.toInt + pre e a m - pre e a i) ∧
       (∀ i, i ≤ m → c.toInt + pre e a m - pre e a i ≤ (if c > s then c else s).toInt)) ∧
      BestMax (pre e a) c.toInt b0.toInt (fun i j => i ≤ j ∧ j < m) b
    have first : I 0 c b0 := by
      refine ⟨⟨⟨0, Nat.le_refl _, ?_⟩, ?_⟩, start.congr fun i j => ⟨False.elim, fun h => by omega⟩⟩
      · simp [pre]
      · intro i hi; obtain rfl : i = 0 := by omega
        simp [pre]
    have step : ∀ m s b, (hm : m < a.size) → I m s b → I (m + 1) ((if c > s then c else s) + e a[m])
        (if (if c > s then c else s) + e a[m] > b then (if c > s then c else s) + e a[m] else b) := by
      rintro m s b hm ⟨⟨⟨i, hi, h1⟩, h2⟩, hb⟩
      dsimp only [I]
      generalize (if c > s then c else s) = s' at h1 h2
      have p1 : pre e a (m + 1) = pre e a m + (e a[m]).toInt := by simp [pre, hm]
      have b1 := bd i (m + 1 - i) (by omega)
      rw [show i + (m + 1 - i) = m + 1 by omega] at b1
      have hs : (s' + e a[m]).toInt = c.toInt + pre e a (m + 1) - pre e a i := by
        rw [add_ok _ _ (by omega) (by omega)]; omega
      have up : ∀ i', i' ≤ m → c.toInt + pre e a (m + 1) - pre e a i' ≤ (s' + e a[m]).toInt := by
        intro i' hi'; have := h2 i' hi'; omega
      constructor
      · rcases pickMax c (s' + e a[m]) with ⟨q, l⟩ | ⟨q, l⟩ <;> rw [q]
        · refine ⟨⟨m + 1, Nat.le_refl _, by omega⟩, fun i' hi' => ?_⟩
          by_cases h : i' = m + 1
          · subst h; omega
          · have := up i' (by omega); omega
        · refine ⟨⟨i, by omega, hs⟩, fun i' hi' => ?_⟩
          by_cases h : i' = m + 1
          · subst h; omega
          · exact up i' (by omega)
      · obtain ⟨g1, g2, g3⟩ := hb.add i m _ hs
        refine ⟨?_, g2, ?_⟩
        · rcases g1 with g | ⟨i', j', q, g⟩
          · exact Or.inl g
          · exact Or.inr ⟨i', j', by omega, g⟩
        · intro i' j' q
          by_cases h : j' = m
          · subst h
            have := up i' q.1
            have := g3 i j' (Or.inr ⟨rfl, rfl⟩)
            omega
          · exact g3 i' j' (Or.inl (by omega))
    have loop : ∀ k i s b, a.size - i.toNat = k → i.toNat ≤ a.size → I i.toNat s b → 
        BestMax (pre e a) c.toInt b0.toInt (fun i j => i ≤ j ∧ j < a.size) (segMaxGo e c a i s b) := by
      intro k
      induction k with
      | zero =>
        intro i s b hk hi h
        unfold segMaxGo
        rw [dite_eq_right (fun h => by have := USize.lt_iff_toNat_lt.mp h; omega)]
        rw [show i.toNat = a.size by omega] at h
        exact h.2
      | succ k ih =>
        intro i s b hk hi h
        have hl : i < a.usize := USize.lt_iff_toNat_lt.mpr (by omega)
        unfold segMaxGo
        rw [dite_eq_left hl]
        have := usize_succ hl
        refine ih (i + 1) _ _ (by omega) (by omega) ?_
        rw [this]
        exact step i.toNat s b (by omega) h
    exact (loop _ 0 c b0 rfl (by simp) (by simpa using first))
  exact (left a.size (Nat.le_refl _)).unique (right.congr fun i j => by omega)
theorem pickMin (u v : Int64) : (if u < v then u else v) = u ∧ v.toInt ≥ u.toInt ∨ (if u < v then u else v) = v ∧ u.toInt ≥ v.toInt := by
  split
  · next h => left; refine ⟨rfl, ?_⟩; have := Int64.lt_iff_toInt_lt.mp h; omega
  · next h => right; refine ⟨rfl, ?_⟩; have := mt Int64.lt_iff_toInt_lt.mpr h; omega
/-- `X` is the best of `b0` and of `c` plus the sum of each segment `i..j` in `Q`. -/
def BestMin (P : Nat → Int) (c b0 : Int) (Q : Nat → Nat → Prop) (X : Int64) : Prop :=
  (X.toInt = b0 ∨ ∃ i j, Q i j ∧ X.toInt = c + P (j + 1) - P i) ∧ b0 ≥ X.toInt ∧ ∀ i j, Q i j → c + P (j + 1) - P i ≥ X.toInt
theorem BestMin.unique {P c b0 Q X Y} (h : BestMin P c b0 Q X) (h' : BestMin P c b0 Q Y) : X = Y := by
  obtain ⟨a, b, d⟩ := h
  obtain ⟨a', b', d'⟩ := h'
  apply Int64.toInt_inj.mp
  have h1 : X.toInt ≥ Y.toInt := by
    rcases a with a | ⟨i, j, q, a⟩
    · omega
    · have := d' i j q; omega
  have h2 : Y.toInt ≥ X.toInt := by
    rcases a' with a | ⟨i, j, q, a⟩
    · omega
    · have := d i j q; omega
  omega
theorem BestMin.congr {P c b0 Q Q' X} (h : BestMin P c b0 Q X) (e : ∀ i j, Q i j ↔ Q' i j) : BestMin P c b0 Q' X := by
  have : Q = Q' := by funext i j; exact propext (e i j)
  exact this ▸ h
theorem BestMin.add {P c b0 Q X} (h : BestMin P c b0 Q X) (i j : Nat) (s : Int64) (hs : s.toInt = c + P (j + 1) - P i) :
    BestMin P c b0 (fun i' j' => Q i' j' ∨ (i' = i ∧ j' = j)) (if s < X then s else X) := by
  obtain ⟨a, b, d⟩ := h
  rcases pickMin s X with ⟨e, l⟩ | ⟨e, l⟩ <;> rw [e]
  · refine ⟨Or.inr ⟨i, j, Or.inr ⟨rfl, rfl⟩, hs⟩, by omega, ?_⟩
    rintro i' j' (q | ⟨rfl, rfl⟩)
    · have := d i' j' q; omega
    · omega
  · refine ⟨?_, b, ?_⟩
    · rcases a with a | ⟨i', j', q, a⟩
      · exact Or.inl a
      · exact Or.inr ⟨i', j', Or.inl q, a⟩
    · rintro i' j' (q | ⟨rfl, rfl⟩)
      · exact d i' j' q
      · omega

theorem segmentsMin_eq {α : Type} (e : α → Int64) (c b0 : Int64) (B N : Nat) (hB : ∀ x, (e x).toInt.natAbs ≤ B)
    (hc : c.toInt.natAbs ≤ 2 ^ 61) (hN : B * N ≤ 2 ^ 61) (hs : N < 2 ^ 32) (a : Array α) (ha : a.size ≤ N)
    (G : Nat → Int64 → Int64 → Int64)
    (hstep : ∀ j s b, (h : j < a.size) → G j s b = G (j + 1) (s + e a[j]) (if s + e a[j] < b then s + e a[j] else b))
    (hend : ∀ j s b, ¬ j < a.size → G j s b = b) :
    a.size.fold (fun i _ b => G i c b) b0 = segMin e c b0 a := by
  have bd : ∀ i k, k ≤ N → (pre e a (i + k) - pre e a i).natAbs ≤ 2 ^ 61 :=
    fun i k h => Nat.le_trans (pre_bound e a B hB N i k h) hN
  have inner : ∀ m i j s b Q, a.size - j = m → i ≤ j → s.toInt = c.toInt + pre e a j - pre e a i →
      BestMin (pre e a) c.toInt b0.toInt Q b →
      BestMin (pre e a) c.toInt b0.toInt (fun i' j' => Q i' j' ∨ (i' = i ∧ j ≤ j' ∧ j' < a.size)) (G j s b) := by
    intro m
    induction m with
    | zero =>
      intro i j s b Q hm _ _ hb
      rw [hend j s b (by omega)]
      exact hb.congr fun i' j' => ⟨Or.inl, fun h => h.elim id fun h => by omega⟩
    | succ m ih =>
      intro i j s b Q hm hij hs hb
      have hj : j < a.size := by omega
      rw [hstep j s b hj]
      have p1 : pre e a (j + 1) = pre e a j + (e a[j]).toInt := by simp [pre, hj]
      have b1 := bd i (j + 1 - i) (by omega)
      rw [show i + (j + 1 - i) = j + 1 by omega] at b1
      have hs' : (s + e a[j]).toInt = c.toInt + pre e a (j + 1) - pre e a i := by
        rw [add_ok _ _ (by omega) (by omega)]; omega
      refine (ih i (j + 1) _ _ _ (by omega) (by omega) hs' (hb.add i j _ hs')).congr fun i' j' => ?_
      constructor
      · rintro ((q | q) | q)
        · exact Or.inl q
        · exact Or.inr (by omega)
        · exact Or.inr (by omega)
      · rintro (q | q)
        · exact Or.inl (Or.inl q)
        · by_cases h : j' = j
          · exact Or.inl (Or.inr ⟨q.1, h⟩)
          · exact Or.inr (by omega)
  have start : BestMin (pre e a) c.toInt b0.toInt (fun _ _ => False) b0 := ⟨Or.inl rfl, by omega, fun _ _ h => h.elim⟩
  have left : ∀ k, (hk : k ≤ a.size) → BestMin (pre e a) c.toInt b0.toInt (fun i j => i < k ∧ i ≤ j ∧ j < a.size)
      (k.fold (fun i _ b => G i c b) b0) := by
    intro k
    induction k with
    | zero => intro _; exact start.congr fun i j => ⟨False.elim, fun h => by omega⟩
    | succ k ih =>
      intro hk
      rw [Nat.fold_succ]
      refine (inner _ k k c _ _ rfl (Nat.le_refl _) (by omega) (ih (by omega))).congr fun i j => ?_
      omega
  have right : BestMin (pre e a) c.toInt b0.toInt (fun i j => i ≤ j ∧ j < a.size) (segMin e c b0 a) := by
    unfold segMin
    have sz : a.usize.toNat = a.size := by
      have : 2 ^ 32 ≤ 2 ^ System.Platform.numBits := Nat.pow_le_pow_right (by omega) System.Platform.le_numBits
      simp only [Array.usize, USize.toNat_ofNat']
      exact Nat.mod_eq_of_lt (by omega)
    let I := fun (m : Nat) (s b : Int64) =>
      ((∃ i, i ≤ m ∧ (if c < s then c else s).toInt = c.toInt + pre e a m - pre e a i) ∧
       (∀ i, i ≤ m → c.toInt + pre e a m - pre e a i ≥ (if c < s then c else s).toInt)) ∧
      BestMin (pre e a) c.toInt b0.toInt (fun i j => i ≤ j ∧ j < m) b
    have first : I 0 c b0 := by
      refine ⟨⟨⟨0, Nat.le_refl _, ?_⟩, ?_⟩, start.congr fun i j => ⟨False.elim, fun h => by omega⟩⟩
      · simp [pre]
      · intro i hi; obtain rfl : i = 0 := by omega
        simp [pre]
    have step : ∀ m s b, (hm : m < a.size) → I m s b → I (m + 1) ((if c < s then c else s) + e a[m])
        (if (if c < s then c else s) + e a[m] < b then (if c < s then c else s) + e a[m] else b) := by
      rintro m s b hm ⟨⟨⟨i, hi, h1⟩, h2⟩, hb⟩
      dsimp only [I]
      generalize (if c < s then c else s) = s' at h1 h2
      have p1 : pre e a (m + 1) = pre e a m + (e a[m]).toInt := by simp [pre, hm]
      have b1 := bd i (m + 1 - i) (by omega)
      rw [show i + (m + 1 - i) = m + 1 by omega] at b1
      have hs : (s' + e a[m]).toInt = c.toInt + pre e a (m + 1) - pre e a i := by
        rw [add_ok _ _ (by omega) (by omega)]; omega
      have up : ∀ i', i' ≤ m → c.toInt + pre e a (m + 1) - pre e a i' ≥ (s' + e a[m]).toInt := by
        intro i' hi'; have := h2 i' hi'; omega
      constructor
      · rcases pickMin c (s' + e a[m]) with ⟨q, l⟩ | ⟨q, l⟩ <;> rw [q]
        · refine ⟨⟨m + 1, Nat.le_refl _, by omega⟩, fun i' hi' => ?_⟩
          by_cases h : i' = m + 1
          · subst h; omega
          · have := up i' (by omega); omega
        · refine ⟨⟨i, by omega, hs⟩, fun i' hi' => ?_⟩
          by_cases h : i' = m + 1
          · subst h; omega
          · exact up i' (by omega)
      · obtain ⟨g1, g2, g3⟩ := hb.add i m _ hs
        refine ⟨?_, g2, ?_⟩
        · rcases g1 with g | ⟨i', j', q, g⟩
          · exact Or.inl g
          · exact Or.inr ⟨i', j', by omega, g⟩
        · intro i' j' q
          by_cases h : j' = m
          · subst h
            have := up i' q.1
            have := g3 i j' (Or.inr ⟨rfl, rfl⟩)
            omega
          · exact g3 i' j' (Or.inl (by omega))
    have loop : ∀ k i s b, a.size - i.toNat = k → i.toNat ≤ a.size → I i.toNat s b → 
        BestMin (pre e a) c.toInt b0.toInt (fun i j => i ≤ j ∧ j < a.size) (segMinGo e c a i s b) := by
      intro k
      induction k with
      | zero =>
        intro i s b hk hi h
        unfold segMinGo
        rw [dite_eq_right (fun h => by have := USize.lt_iff_toNat_lt.mp h; omega)]
        rw [show i.toNat = a.size by omega] at h
        exact h.2
      | succ k ih =>
        intro i s b hk hi h
        have hl : i < a.usize := USize.lt_iff_toNat_lt.mpr (by omega)
        unfold segMinGo
        rw [dite_eq_left hl]
        have := usize_succ hl
        refine ih (i + 1) _ _ (by omega) (by omega) ?_
        rw [this]
        exact step i.toNat s b (by omega) h
    exact (loop _ 0 c b0 rfl (by simp) (by simpa using first))
  exact (left a.size (Nat.le_refl _)).unique (right.congr fun i j => by omega)
/-! ### gluing the matched text to the general statements -/
theorem guard_eq {α : Sort u} {p : Prop} [Decidable p] {a b : α} (h : p → a = b) : a = if p then b else a := by
  split
  · next hp => exact h hp
  · rfl
theorem ite_glue {α : Sort u} {p q : Prop} [dp : Decidable p] [dq : Decidable q] {a b c d : α} (h : p ↔ q) (h1 : a = b) (h2 : c = d) :
    @ite α p dp a c = @ite α q dq b d := by
  subst h1 h2
  by_cases hp : p
  · rw [ite_eq_left hp, ite_eq_left (h.mp hp)]
  · rw [ite_eq_right hp, ite_eq_right (fun hq => hp (h.mpr hq))]
theorem fold_glue {α : Type u} (n : Nat) (f g : (i : Nat) → i < n → α → α) (z : α) (h : ∀ i hi c, f i hi c = g i hi c) :
    n.fold f z = n.fold g z := by
  rw [show f = g from funext fun i => funext fun hi => funext fun c => h i hi c]

/-- `x` lies in `[l, h]`. -/
def In (l h : Int) (x : Int64) : Prop := l ≤ x.toInt ∧ x.toInt ≤ h
theorem in_x (x : Int32) : In (-2147483648) 2147483647 x.toInt64 := by
  have h1 := x.toInt_lt; have h2 := x.le_toInt
  unfold In; rw [Int32.toInt_toInt64]; omega
theorem in_add {a b c d l h : Int} {x y : Int64} (hx : In a b x) (hy : In c d y)
    (h0 : -2 ^ 63 ≤ l) (h1 : h < 2 ^ 63) (h2 : l ≤ a + c) (h3 : b + d ≤ h) : In l h (x + y) := by
  unfold In at *; rw [add_ok _ _ (by omega) (by omega)]; omega
theorem in_sub {a b c d l h : Int} {x y : Int64} (hx : In a b x) (hy : In c d y)
    (h0 : -2 ^ 63 ≤ l) (h1 : h < 2 ^ 63) (h2 : l ≤ a - d) (h3 : b - c ≤ h) : In l h (x - y) := by
  unfold In at *; rw [Int64.toInt_sub, Int.bmod_eq_of_le (by omega) (by omega)]; omega
theorem in_neg {a b c d l h : Int} {x y : Int64} (hx : In a b x) (hy : In c d y) (h4 : a = 0 ∧ b = 0)
    (h0 : -2 ^ 63 ≤ l) (h1 : h < 2 ^ 63) (h2 : l ≤ a - d) (h3 : b - c ≤ h) : In l h (-y) := by
  unfold In at *; rw [Int64.toInt_neg, Int.bmod_eq_of_le (by omega) (by omega)]; omega
theorem mul_le_corner {a b y : Int} {x h : Int} (h1 : a ≤ x) (h2 : x ≤ b) (h3 : a * y ≤ h) (h4 : b * y ≤ h) : x * y ≤ h := by
  by_cases s : 0 ≤ y
  · exact Int.le_trans (Int.mul_le_mul_of_nonneg_right h2 s) h4
  · exact Int.le_trans (Int.mul_le_mul_of_nonpos_right h1 (by omega)) h3
theorem mul_ge_corner {a b y : Int} {x l : Int} (h1 : a ≤ x) (h2 : x ≤ b) (h3 : l ≤ a * y) (h4 : l ≤ b * y) : l ≤ x * y := by
  by_cases s : 0 ≤ y
  · exact Int.le_trans h3 (Int.mul_le_mul_of_nonneg_right h1 s)
  · exact Int.le_trans h4 (Int.mul_le_mul_of_nonpos_right h2 (by omega))
theorem in_mul {a b c d l h : Int} {x y : Int64} (hx : In a b x) (hy : In c d y)
    (h0 : -2 ^ 63 ≤ l) (h1 : h < 2 ^ 63)
    (h2 : l ≤ a * c ∧ l ≤ a * d ∧ l ≤ b * c ∧ l ≤ b * d) (h3 : a * c ≤ h ∧ a * d ≤ h ∧ b * c ≤ h ∧ b * d ≤ h) : In l h (x * y) := by
  unfold In at *
  have u : x.toInt * y.toInt ≤ h := mul_le_corner hx.1 hx.2
    (by rw [Int.mul_comm]; exact mul_le_corner hy.1 hy.2 (by rw [Int.mul_comm]; exact h3.1) (by rw [Int.mul_comm]; exact h3.2.1))
    (by rw [Int.mul_comm]; exact mul_le_corner hy.1 hy.2 (by rw [Int.mul_comm]; exact h3.2.2.1) (by rw [Int.mul_comm]; exact h3.2.2.2))
  have v : l ≤ x.toInt * y.toInt := mul_ge_corner hx.1 hx.2
    (by rw [Int.mul_comm]; exact mul_ge_corner hy.1 hy.2 (by rw [Int.mul_comm]; exact h2.1) (by rw [Int.mul_comm]; exact h2.2.1))
    (by rw [Int.mul_comm]; exact mul_ge_corner hy.1 hy.2 (by rw [Int.mul_comm]; exact h2.2.2.1) (by rw [Int.mul_comm]; exact h2.2.2.2))
  rw [Int64.toInt_mul, Int.bmod_eq_of_le (by omega) (by omega)]; exact ⟨v, u⟩
theorem in_max {a b c d l h : Int} {x y m : Int64} (e : m = if x > y then x else y) (hx : In a b x) (hy : In c d y)
    (h2 : l ≤ a ∨ l ≤ c) (h3 : b ≤ h ∧ d ≤ h) : In l h m := by
  rcases pickMax x y with ⟨q, r⟩ | ⟨q, r⟩ <;> (rw [e, q]; unfold In at *; omega)
theorem in_min {a b c d l h : Int} {x y m : Int64} (e : m = if x < y then x else y) (hx : In a b x) (hy : In c d y)
    (h2 : l ≤ a ∧ l ≤ c) (h3 : b ≤ h ∨ d ≤ h) : In l h m := by
  rcases pickMin x y with ⟨q, r⟩ | ⟨q, r⟩ <;> (rw [e, q]; unfold In at *; omega)
theorem in_abs {l h : Int} {B : Nat} {x : Int64} (i : In l h x) (h1 : -(B : Int) ≤ l) (h2 : h ≤ (B : Int)) : x.toInt.natAbs ≤ B := by
  unfold In at i; omega

/- the ways to write a maximum -/
theorem max_a (x y : Int64) : (if y > x then y else x) = if x > y then x else y := by
  apply Int64.toInt_inj.mp; rcases pickMax x y with ⟨q, r⟩ | ⟨q, r⟩ <;> rcases pickMax y x with ⟨q', r'⟩ | ⟨q', r'⟩ <;> rw [q, q'] <;> omega
theorem max_b (x y : Int64) : (if x ≥ y then x else y) = if x > y then x else y := by
  apply Int64.toInt_inj.mp
  rcases pickMax x y with ⟨q, r⟩ | ⟨q, r⟩ <;> rw [q] <;> split
  · rfl
  · next h => have := mt Int64.le_iff_toInt_le.mpr h; omega
  · next h => have := Int64.le_iff_toInt_le.mp h; omega
  · rfl
theorem max_c (x y : Int64) : (if y ≥ x then y else x) = if x > y then x else y := (max_b y x).trans (max_a x y)
theorem max_d (x y : Int64) : max x y = if x > y then x else y := max_c x y
theorem max_e (x y : Int64) : max y x = if x > y then x else y := max_b x y
theorem min_a (x y : Int64) : (if y < x then y else x) = if x < y then x else y := by
  apply Int64.toInt_inj.mp; rcases pickMin x y with ⟨q, r⟩ | ⟨q, r⟩ <;> rcases pickMin y x with ⟨q', r'⟩ | ⟨q', r'⟩ <;> rw [q, q'] <;> omega
theorem min_b (x y : Int64) : (if x ≤ y then x else y) = if x < y then x else y := by
  apply Int64.toInt_inj.mp
  rcases pickMin x y with ⟨q, r⟩ | ⟨q, r⟩ <;> rw [q] <;> split
  · rfl
  · next h => have := mt Int64.le_iff_toInt_le.mpr h; omega
  · next h => have := Int64.le_iff_toInt_le.mp h; omega
  · rfl
theorem min_c (x y : Int64) : (if y ≤ x then y else x) = if x < y then x else y := (min_b y x).trans (min_a x y)
theorem min_d (x y : Int64) : min x y = if x < y then x else y := min_b x y
theorem min_e (x y : Int64) : min y x = if x < y then x else y := min_c x y
/-! ### segments, general form: `mul` distributes over `op` -/
theorem usize_sizeA {α : Type} {a : Array α} (h : a.size < 2 ^ 32) : a.usize.toNat = a.size := by
  have : 2 ^ 32 ≤ 2 ^ System.Platform.numBits := Nat.pow_le_pow_right (by omega) System.Platform.le_numBits
  simp only [Array.usize, USize.toNat_ofNat']
  exact Nat.mod_eq_of_lt (by omega)
structure Semi {S : Type} (op mul : S → S → S) : Prop where
  assoc : ∀ a b c, op (op a b) c = op a (op b c)
  comm : ∀ a b, op a b = op b a
  dist : ∀ a b x, mul (op a b) x = op (mul a x) (mul b x)
noncomputable def restFold {S : Type} (F : Nat → S → S) : Nat → Nat → S → S
  | 0, _, b => b
  | k + 1, i, b => restFold F k (i + 1) (F i b)
theorem restFold_eq {S : Type} (F : Nat → S → S) (n : Nat) (b : S) : n.fold (fun i _ b => F i b) b = restFold F n 0 b := by
  have : ∀ k m, m + k = n → restFold F k m (m.fold (fun i _ b => F i b) b) = restFold F n 0 b := by
    intro k m h
    induction m generalizing k with
    | zero => simp only [Nat.zero_add] at h; subst h; rfl
    | succ m ih => rw [← ih (k + 1) (by omega), Nat.fold_succ]; rfl
  exact this 0 n rfl
theorem segAny_eq {α S : Type} (op mul : S → S → S) (sr : Semi op mul) (e : α → S) (c b0 : S) (a : Array α)
    (small : a.size < 2 ^ 32) (G : Nat → S → S → S)
    (hstep : ∀ j s b, (h : j < a.size) → G j s b = G (j + 1) (mul s (e a[j])) (op b (mul s (e a[j]))))
    (hend : ∀ j s b, ¬ j < a.size → G j s b = b) :
    a.size.fold (fun i _ b => G i c b) b0 = segAny op mul e c b0 a := by
  have sz := usize_sizeA small
  have out : ∀ m j s b z, a.size - j = m → G j s (op b z) = op (G j s b) z := by
    intro m
    induction m with
    | zero => intro j s b z h; rw [hend _ _ _ (by omega), hend _ _ _ (by omega)]
    | succ m ih =>
      intro j s b z h
      rw [hstep j s _ (by omega), hstep j s b (by omega), ← ih _ _ _ _ (by omega), sr.assoc, sr.assoc, sr.comm z]
  have two : ∀ m j s u b, a.size - j = m → G j c (G j u b) = G j c (G j u b) ∧ G j (op s u) b = G j u (G j s b) := by
    intro m
    induction m with
    | zero => intro j s u b h; exact ⟨rfl, by rw [hend _ _ _ (by omega), hend _ _ _ (by omega), hend _ _ _ (by omega)]⟩
    | succ m ih =>
      intro j s u b h
      refine ⟨rfl, ?_⟩
      rw [hstep j (op s u) b (by omega), sr.dist, (ih _ _ _ _ (by omega)).2, hstep j s b (by omega), hstep j u _ (by omega),
        ← sr.assoc, out m _ _ _ _ (by omega)]
  have go : ∀ m (i : USize) s b, a.size - i.toNat = m → i.toNat ≤ a.size →
      restFold (fun i b => G i c b) m i.toNat (G i.toNat s b) = segAnyGo op mul e c a i (op s c) b := by
    intro m
    induction m with
    | zero =>
      intro i s b h hi
      unfold segAnyGo
      rw [dif_neg (fun h => by have := USize.lt_iff_toNat_lt.mp h; omega), hend _ _ _ (by omega)]; rfl
    | succ m ih =>
      intro i s b h hi
      have hl : i < a.usize := USize.lt_iff_toNat_lt.mpr (by omega)
      have hs := usize_succ hl
      unfold segAnyGo
      rw [dif_pos hl]
      dsimp only [restFold]
      rw [← (two _ i.toNat s c b rfl).2, hstep _ _ _ (by omega), ← hs, ih _ _ _ (by omega) (by omega)]
      rfl
  rw [restFold_eq (fun i b => G i c b)]
  unfold segAny
  by_cases h0 : a.size = 0
  · rw [h0]; unfold segAnyGo
    rw [dif_neg (fun h => by have := USize.lt_iff_toNat_lt.mp h; omega)]; rfl
  · have hl : (0 : USize) < a.usize := USize.lt_iff_toNat_lt.mpr (by rw [sz]; simp; omega)
    have hs : ((0 : USize) + 1).toNat = 1 := by rw [usize_succ hl]; simp
    obtain ⟨n, hn⟩ : ∃ n, a.size = n + 1 := ⟨a.size - 1, by omega⟩
    unfold segAnyGo
    rw [dif_pos hl, hn]
    dsimp only [restFold]
    rw [hstep 0 c b0 (by omega)]
    have := go n (0 + 1) (mul c (e (a[0]'(by omega)))) (op b0 (mul c (e (a[0]'(by omega))))) (by omega) (by omega)
    rw [hs] at this
    exact this

structure Lin (T : Type) [LE T] [LT T] : Prop where
  total : ∀ a b : T, a ≤ b ∨ b ≤ a
  anti : ∀ a b : T, a ≤ b → b ≤ a → a = b
  trans : ∀ a b c : T, a ≤ b → b ≤ c → a ≤ c
  lt : ∀ a b : T, a < b ↔ ¬ b ≤ a
section
variable {T : Type} [LE T] [LT T] [DecidableLE T]
theorem semi_max_min (l : Lin T) : Semi (S := T) mx mn := by
  obtain ⟨h1, h2, h3, _⟩ := l
  constructor <;> intros <;> simp only [mx, mn] <;> grind
theorem semi_min_max (l : Lin T) : Semi (S := T) mn mx := by
  obtain ⟨h1, h2, h3, _⟩ := l
  constructor <;> intros <;> simp only [mx, mn] <;> grind
theorem mx_forms [DecidableLT T] (l : Lin T) (x y : T) : mx y x = (if x > y then x else y) ∧ mx y x = (if y < x then x else y) ∧
    mx y x = (if x ≥ y then x else y) ∧ mx y x = (if y > x then y else x) ∧ mx y x = (if y ≥ x then y else x) := by
  obtain ⟨h1, h2, h3, h4⟩ := l
  simp only [mx, GT.gt, GE.ge, h4]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> grind
theorem mn_forms [DecidableLT T] (l : Lin T) (x y : T) : mn y x = (if x < y then x else y) ∧ mn y x = (if y > x then x else y) ∧
    mn y x = (if x ≤ y then x else y) ∧ mn y x = (if y < x then y else x) ∧ mn y x = (if y ≤ x then y else x) := by
  obtain ⟨h1, h2, h3, h4⟩ := l
  simp only [mn, GT.gt, GE.ge, h4]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> grind
end
theorem lin_UInt64 : Lin UInt64 := ⟨UInt64.le_total, fun _ _ => UInt64.le_antisymm, fun _ _ _ => UInt64.le_trans, fun _ _ => UInt64.not_le.symm⟩
theorem lin_UInt32 : Lin UInt32 := ⟨UInt32.le_total, fun _ _ => UInt32.le_antisymm, fun _ _ _ => UInt32.le_trans, fun _ _ => UInt32.not_le.symm⟩
theorem lin_Int64 : Lin Int64 := ⟨Int64.le_total, fun _ _ => Int64.le_antisymm, fun _ _ _ => Int64.le_trans, fun _ _ => Int64.not_le.symm⟩
theorem lin_Int32 : Lin Int32 := ⟨Int32.le_total, fun _ _ => Int32.le_antisymm, fun _ _ _ => Int32.le_trans, fun _ _ => Int32.not_le.symm⟩
theorem add_mul_UInt64 : Semi add_UInt64 mul_UInt64 := ⟨UInt64.add_assoc, UInt64.add_comm, fun _ _ _ => UInt64.add_mul⟩
theorem or_and_UInt64 : Semi or_UInt64 and_UInt64 := ⟨UInt64.or_assoc, UInt64.or_comm, fun a b x => by
  apply UInt64.toBitVec_inj.mp; simp only [UInt64.toBitVec_and, UInt64.toBitVec_or, UInt64.toBitVec_xor]
  ext i h; simp only [BitVec.getElem_and, BitVec.getElem_or, BitVec.getElem_xor]
  cases a.toBitVec[i] <;> cases b.toBitVec[i] <;> cases x.toBitVec[i] <;> rfl⟩
theorem and_or_UInt64 : Semi and_UInt64 or_UInt64 := ⟨UInt64.and_assoc, UInt64.and_comm, fun a b x => by
  apply UInt64.toBitVec_inj.mp; simp only [UInt64.toBitVec_and, UInt64.toBitVec_or, UInt64.toBitVec_xor]
  ext i h; simp only [BitVec.getElem_and, BitVec.getElem_or, BitVec.getElem_xor]
  cases a.toBitVec[i] <;> cases b.toBitVec[i] <;> cases x.toBitVec[i] <;> rfl⟩
theorem xor_and_UInt64 : Semi xor_UInt64 and_UInt64 := ⟨UInt64.xor_assoc, UInt64.xor_comm, fun a b x => by
  apply UInt64.toBitVec_inj.mp; simp only [UInt64.toBitVec_and, UInt64.toBitVec_or, UInt64.toBitVec_xor]
  ext i h; simp only [BitVec.getElem_and, BitVec.getElem_or, BitVec.getElem_xor]
  cases a.toBitVec[i] <;> cases b.toBitVec[i] <;> cases x.toBitVec[i] <;> rfl⟩
theorem max_min_UInt64 : Semi max_UInt64 min_UInt64 := semi_max_min lin_UInt64
theorem min_max_UInt64 : Semi min_UInt64 max_UInt64 := semi_min_max lin_UInt64
theorem add_mul_UInt32 : Semi add_UInt32 mul_UInt32 := ⟨UInt32.add_assoc, UInt32.add_comm, fun _ _ _ => UInt32.add_mul⟩
theorem or_and_UInt32 : Semi or_UInt32 and_UInt32 := ⟨UInt32.or_assoc, UInt32.or_comm, fun a b x => by
  apply UInt32.toBitVec_inj.mp; simp only [UInt32.toBitVec_and, UInt32.toBitVec_or, UInt32.toBitVec_xor]
  ext i h; simp only [BitVec.getElem_and, BitVec.getElem_or, BitVec.getElem_xor]
  cases a.toBitVec[i] <;> cases b.toBitVec[i] <;> cases x.toBitVec[i] <;> rfl⟩
theorem and_or_UInt32 : Semi and_UInt32 or_UInt32 := ⟨UInt32.and_assoc, UInt32.and_comm, fun a b x => by
  apply UInt32.toBitVec_inj.mp; simp only [UInt32.toBitVec_and, UInt32.toBitVec_or, UInt32.toBitVec_xor]
  ext i h; simp only [BitVec.getElem_and, BitVec.getElem_or, BitVec.getElem_xor]
  cases a.toBitVec[i] <;> cases b.toBitVec[i] <;> cases x.toBitVec[i] <;> rfl⟩
theorem xor_and_UInt32 : Semi xor_UInt32 and_UInt32 := ⟨UInt32.xor_assoc, UInt32.xor_comm, fun a b x => by
  apply UInt32.toBitVec_inj.mp; simp only [UInt32.toBitVec_and, UInt32.toBitVec_or, UInt32.toBitVec_xor]
  ext i h; simp only [BitVec.getElem_and, BitVec.getElem_or, BitVec.getElem_xor]
  cases a.toBitVec[i] <;> cases b.toBitVec[i] <;> cases x.toBitVec[i] <;> rfl⟩
theorem max_min_UInt32 : Semi max_UInt32 min_UInt32 := semi_max_min lin_UInt32
theorem min_max_UInt32 : Semi min_UInt32 max_UInt32 := semi_min_max lin_UInt32
theorem add_mul_Int64 : Semi add_Int64 mul_Int64 := ⟨Int64.add_assoc, Int64.add_comm, fun _ _ _ => Int64.add_mul⟩
theorem or_and_Int64 : Semi or_Int64 and_Int64 := ⟨Int64.or_assoc, Int64.or_comm, fun a b x => by
  apply Int64.toBitVec_inj.mp; simp only [Int64.toBitVec_and, Int64.toBitVec_or, Int64.toBitVec_xor]
  ext i h; simp only [BitVec.getElem_and, BitVec.getElem_or, BitVec.getElem_xor]
  cases a.toBitVec[i] <;> cases b.toBitVec[i] <;> cases x.toBitVec[i] <;> rfl⟩
theorem and_or_Int64 : Semi and_Int64 or_Int64 := ⟨Int64.and_assoc, Int64.and_comm, fun a b x => by
  apply Int64.toBitVec_inj.mp; simp only [Int64.toBitVec_and, Int64.toBitVec_or, Int64.toBitVec_xor]
  ext i h; simp only [BitVec.getElem_and, BitVec.getElem_or, BitVec.getElem_xor]
  cases a.toBitVec[i] <;> cases b.toBitVec[i] <;> cases x.toBitVec[i] <;> rfl⟩
theorem xor_and_Int64 : Semi xor_Int64 and_Int64 := ⟨Int64.xor_assoc, Int64.xor_comm, fun a b x => by
  apply Int64.toBitVec_inj.mp; simp only [Int64.toBitVec_and, Int64.toBitVec_or, Int64.toBitVec_xor]
  ext i h; simp only [BitVec.getElem_and, BitVec.getElem_or, BitVec.getElem_xor]
  cases a.toBitVec[i] <;> cases b.toBitVec[i] <;> cases x.toBitVec[i] <;> rfl⟩
theorem max_min_Int64 : Semi max_Int64 min_Int64 := semi_max_min lin_Int64
theorem min_max_Int64 : Semi min_Int64 max_Int64 := semi_min_max lin_Int64
theorem add_mul_Int32 : Semi add_Int32 mul_Int32 := ⟨Int32.add_assoc, Int32.add_comm, fun _ _ _ => Int32.add_mul⟩
theorem or_and_Int32 : Semi or_Int32 and_Int32 := ⟨Int32.or_assoc, Int32.or_comm, fun a b x => by
  apply Int32.toBitVec_inj.mp; simp only [Int32.toBitVec_and, Int32.toBitVec_or, Int32.toBitVec_xor]
  ext i h; simp only [BitVec.getElem_and, BitVec.getElem_or, BitVec.getElem_xor]
  cases a.toBitVec[i] <;> cases b.toBitVec[i] <;> cases x.toBitVec[i] <;> rfl⟩
theorem and_or_Int32 : Semi and_Int32 or_Int32 := ⟨Int32.and_assoc, Int32.and_comm, fun a b x => by
  apply Int32.toBitVec_inj.mp; simp only [Int32.toBitVec_and, Int32.toBitVec_or, Int32.toBitVec_xor]
  ext i h; simp only [BitVec.getElem_and, BitVec.getElem_or, BitVec.getElem_xor]
  cases a.toBitVec[i] <;> cases b.toBitVec[i] <;> cases x.toBitVec[i] <;> rfl⟩
theorem xor_and_Int32 : Semi xor_Int32 and_Int32 := ⟨Int32.xor_assoc, Int32.xor_comm, fun a b x => by
  apply Int32.toBitVec_inj.mp; simp only [Int32.toBitVec_and, Int32.toBitVec_or, Int32.toBitVec_xor]
  ext i h; simp only [BitVec.getElem_and, BitVec.getElem_or, BitVec.getElem_xor]
  cases a.toBitVec[i] <;> cases b.toBitVec[i] <;> cases x.toBitVec[i] <;> rfl⟩
theorem max_min_Int32 : Semi max_Int32 min_Int32 := semi_max_min lin_Int32
theorem min_max_Int32 : Semi min_Int32 max_Int32 := semi_min_max lin_Int32
end LNE1
"#

end LeanNative.Driver.AlgoRules
