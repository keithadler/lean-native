import LeanNative.Rewrite.Subarray
/-!
# One table instead of one scan per bucket

The naive form scans the bytes once per bucket. The fast form scans them once and counts every key in one `ByteArray`:
two lanes of low digits (neighbouring elements use different lanes) and three rows of carry digits.

The shape of the loop is chosen for the code around it. Every write to a `ByteArray` tests whether the array is shared.
A pair of elements reads both counters before it writes both, so that clang can join the two tests; carries are rare
and handled in a function of their own.
The equation holds for every input.
-/
namespace LeanNative.Rules.Buckets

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

theorem idx_lt {a : ByteArray} {n i : USize} (hn : n.toNat = a.size) (h : i ≤ n ∧ 8 ≤ n - i) (k : Nat) (hk : k < 8) :
    (i + USize.ofNat k).toNat < a.size := by
  have := idx h k (by omega); omega

/-! ## Specification -/

/-- How many of the first `i` elements have key `b`, as a `UInt32`. -/
def cnt (k : UInt8 → UInt8) (a : ByteArray) (b : UInt8) : Nat → UInt32
  | 0 => 0
  | i + 1 => if h : i < a.size then (if k a[i] == b then cnt k a b i + 1 else cnt k a b i) else cnt k a b i

theorem fold_eq_cnt (k : UInt8 → UInt8) (a : ByteArray) (b : UInt8) (w c0 : UInt32) (m : Nat) (hm : m ≤ a.size) :
    m.fold (fun i h c => if k (a[i]'(Nat.lt_of_lt_of_le h hm)) == b then c + w else c) c0 = c0 + w * cnt k a b m := by
  induction m with
  | zero => simp [cnt]
  | succ m ih =>
    rw [Nat.fold_succ, ih (by omega)]
    simp only [cnt, dite_eq_left (show m < a.size by omega)]
    split
    · rw [UInt32.mul_add, UInt32.mul_one, UInt32.add_assoc]
    · rfl

/-! ## The counters -/

/-- Five rows of 256 bytes: two lanes of low digits, then the digits of weight 2^8, 2^16 and 2^24. -/
abbrev Table := { t : ByteArray // t.size = 1280 }

@[inline] def digit (t : Table) (l : Nat) (hl : l < 5) (b : Nat) (hb : b < 256) : UInt32 :=
  (t.1[256 * l + b]'(by rw [t.2]; omega)).toUInt32

@[inline] def val (t : Table) (b : Nat) (hb : b < 256) : UInt32 :=
  digit t 0 (by decide) b hb + digit t 1 (by decide) b hb + 256 * digit t 2 (by decide) b hb +
    65536 * digit t 3 (by decide) b hb + 16777216 * digit t 4 (by decide) b hb

def weight : Nat → UInt32
  | 0 | 1 => 1
  | 2 => 256
  | 3 => 65536
  | _ => 16777216

theorem usize_ofNat {k : Nat} (h : k < 4294967296) : (USize.ofNat k).toNat = k := by
  rw [USize.toNat_ofNat', Nat.mod_eq_of_lt]
  rcases System.Platform.numBits_eq with e | e <;> rw [e] <;> omega

theorem lane_toNat (l : Nat) (hl : l < 5) (x : UInt8) : (USize.ofNat (256 * l) + x.toUSize).toNat = 256 * l + x.toNat := by
  have hx := x.toNat_lt
  rw [USize.toNat_add, usize_ofNat (by omega), UInt8.toNat_toUSize, Nat.mod_eq_of_lt]
  rcases System.Platform.numBits_eq with e | e <;> rw [e] <;> omega

theorem size_uset (t : ByteArray) (i : USize) (v : UInt8) (h : i.toNat < t.size) : (t.uset i v h).size = t.size := by
  show (t.data.uset i v h).size = t.data.size
  exact Array.size_uset ..

theorem getElem_uset (t : ByteArray) (i : USize) (v : UInt8) (h : i.toNat < t.size) (j : Nat)
    (hj : j < (t.uset i v h).size) :
    (t.uset i v h)[j]'hj = if i.toNat = j then v else t[j]'(by rw [size_uset] at hj; exact hj) := by
  show (t.data.uset i v h)[j]'_ = if i.toNat = j then v else t.data[j]'_
  simp only [Array.uset, Array.getElem_set]

/-- Add one to the digit of `x` in row `l`; `next` gets the new digit and the new table. -/
@[inline] def tick {γ : Type} (l : Nat) (hl : l < 5) (x : UInt8) (t : Table) (next : UInt8 → Table → γ) : γ :=
  let j := USize.ofNat (256 * l) + x.toUSize
  have hj : j.toNat < t.1.size := by
    show (USize.ofNat (256 * l) + x.toUSize).toNat < t.1.size
    rw [lane_toNat l hl x, t.2]; have := x.toNat_lt; omega
  let v := t.1.uget j hj + 1
  next v ⟨t.1.uset j v hj, by rw [size_uset]; exact t.2⟩

/-- Carry into the higher rows if the digit just written is 0. -/
@[inline] def carry (x : UInt8) (v : UInt8) (t : Table) : Table :=
  if v == 0 then
    tick 2 (by decide) x t fun v t => if v == 0 then
      tick 3 (by decide) x t fun v t => if v == 0 then tick 4 (by decide) x t fun _ t => t else t
    else t
  else t

/-- Count `x` in lane `l`. -/
@[inline] def bump {γ : Type} (l : Nat) (hl : l < 2) (x : UInt8) (t : Table) (next : Table → γ) : γ :=
  tick l (by omega) x t fun v t => next (carry x v t)

theorem wrap (v : UInt8) : (v + 1).toUInt32 + (if v + 1 == 0 then 256 else 0) = v.toUInt32 + 1 := by
  have hv := v.toNat_lt
  have e : (v + 1 == 0) = decide (v.toNat = 255) := by
    rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff, ← UInt8.toNat_inj, UInt8.toNat_add]
    simp only [UInt8.toNat_one, UInt8.toNat_zero]
    omega
  rw [e, ← UInt32.toNat_inj]
  by_cases h : v.toNat = 255
  · simp [h, UInt32.toNat_add]
  · simp [h, UInt32.toNat_add]
    omega

/-- The table after `tick`. -/
def ticked (l : Nat) (hl : l < 5) (x : UInt8) (t : Table) : Table := tick l hl x t fun _ t => t

theorem tick_next {γ : Type} (l : Nat) (hl : l < 5) (x : UInt8) (t : Table) (next : UInt8 → Table → γ) :
    ∃ v : UInt8, tick l hl x t next = next v (ticked l hl x t) ∧ ∀ b hb, val (ticked l hl x t) b hb =
      val t b hb + if x.toNat = b then weight l - weight l * (if v == 0 then 256 else 0) else 0 := by
  have hlane := lane_toNat l hl x
  have hx := x.toNat_lt
  have ht := t.2
  refine ⟨_, rfl, fun b hb => ?_⟩
  have hget : ∀ h h', t.1.uget (USize.ofNat (256 * l) + x.toUSize) h = t.1[256 * l + x.toNat]'h' := by
    intro h h'
    show t.1[(USize.ofNat (256 * l) + x.toUSize).toNat]'h = _
    simp only [hlane]
  unfold ticked tick val digit
  simp only [getElem_uset, hlane, hget _ (show 256 * l + x.toNat < t.1.size by omega)]
  have w := wrap (t.1[256 * l + x.toNat]'(by omega))
  by_cases hxb : x.toNat = b
  · subst hxb
    obtain rfl | rfl | rfl | rfl | rfl : l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3 ∨ l = 4 := by omega
    all_goals
      simp (disch := omega) only [ite_eq_right, Nat.mul_zero, Nat.zero_add, Nat.mul_one, Nat.reduceMul, ite_true,
        weight] at w ⊢
      split at w <;> rename_i hc <;> simp only [hc, ite_true, ite_false, Bool.false_eq_true] <;> grind
  · simp only [hxb, ite_false]
    obtain rfl | rfl | rfl | rfl | rfl : l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3 ∨ l = 4 := by omega
    all_goals simp (disch := omega) only [ite_eq_right, UInt32.add_zero]

theorem carry_val (x v : UInt8) (t : Table) (b : Nat) (hb : b < 256) :
    val (carry x v t) b hb = val t b hb + if x.toNat = b then (if v == 0 then 256 else 0) else 0 := by
  unfold carry
  split
  · obtain ⟨v4, e4, h4⟩ := tick_next 2 (by decide) x t fun v t => if v == 0 then
      tick 3 (by decide) x t fun v t => if v == 0 then tick 4 (by decide) x t fun _ t => t else t
      else t
    rw [e4]
    split
    · obtain ⟨v5, e5, h5⟩ := tick_next 3 (by decide) x (ticked 2 (by decide) x t) fun v t =>
        if v == 0 then tick 4 (by decide) x t fun _ t => t else t
      rw [e5]
      split
      · obtain ⟨v6, e6, h6⟩ := tick_next 4 (by decide) x (ticked 3 (by decide) x (ticked 2 (by decide) x t))
          fun _ t => t
        rw [e6, h6, h5, h4]
        by_cases hxb : x.toNat = b
        · simp only [ite_true, weight, *]; split <;> grind
        · simp only [hxb, ite_false, UInt32.add_zero]
      · rw [h5, h4]
        by_cases hxb : x.toNat = b
        · simp only [ite_true, weight, *]; grind
        · simp only [hxb, ite_false, UInt32.add_zero]
    · rw [h4]
      by_cases hxb : x.toNat = b
      · simp only [ite_true, weight, *]; grind
      · simp only [hxb, ite_false, UInt32.add_zero]
  · split <;> simp

theorem bump_next {γ : Type} (l : Nat) (hl : l < 2) (x : UInt8) (t : Table) (next : Table → γ) :
    ∃ t', bump l hl x t next = next t' ∧ ∀ b hb, val t' b hb = val t b hb + if x.toNat = b then 1 else 0 := by
  have hw : weight l = 1 := by
    obtain rfl | rfl : l = 0 ∨ l = 1 := by omega
    all_goals rfl
  obtain ⟨v, e, h⟩ := tick_next l (by omega) x t fun v t => next (carry x v t)
  refine ⟨_, e, fun b hb => ?_⟩
  rw [carry_val, h, hw]
  split
  · split <;> grind
  · simp only [UInt32.add_zero]

/-- The digit of `x` in row `l`. -/
@[inline] def get (l : Nat) (hl : l < 5) (x : UInt8) (t : Table) : UInt8 :=
  t.1.uget (USize.ofNat (256 * l) + x.toUSize) (by rw [lane_toNat l hl x, t.2]; have := x.toNat_lt; omega)

@[inline] def put (l : Nat) (hl : l < 5) (x v : UInt8) (t : Table) : Table :=
  ⟨t.1.uset (USize.ofNat (256 * l) + x.toUSize) v (by rw [lane_toNat l hl x, t.2]; have := x.toNat_lt; omega),
    by rw [size_uset]; exact t.2⟩

theorem get_put (l m : Nat) (hl : l < 5) (hm : m < 5) (x y v : UInt8) (t : Table) (h : l = m → x = y) :
    get l hl x (put m hm y v t) = if l = m then v else get l hl x t := by
  have hx := x.toNat_lt
  have hy := y.toNat_lt
  unfold get put
  show (t.1.uset _ v _)[(USize.ofNat (256 * l) + x.toUSize).toNat]'_ = _
  rw [getElem_uset]
  simp only [lane_toNat l hl x, lane_toNat m hm y]
  by_cases e : l = m
  · subst e; simp [h rfl]
  · rw [ite_eq_right (by omega), ite_eq_right e]
    show _ = t.1[(USize.ofNat (256 * l) + x.toUSize).toNat]'_
    simp only [lane_toNat l hl x]

theorem put_val (l : Nat) (hl : l < 2) (x : UInt8) (t : Table) (b : Nat) (hb : b < 256) :
    val (put l (by omega) x (get l (by omega) x t + 1) t) b hb =
      val t b hb + if x.toNat = b then 1 - (if get l (by omega) x t + 1 == 0 then 256 else 0) else 0 := by
  have hw : weight l = 1 := by
    obtain rfl | rfl : l = 0 ∨ l = 1 := by omega
    all_goals rfl
  obtain ⟨v, e, h⟩ := tick_next l (by omega) x t fun v _ => v
  have hv : get l (by omega) x t + 1 = v := e
  have := h b hb
  rw [hw, UInt32.one_mul] at this
  rw [hv, ← this, ← hv]
  rfl

/-- The carries of a pair. Rare, so not part of the loop. -/
@[noinline] def carries (x y : UInt8) (t : Table) : Table :=
  let v := get 0 (by decide) x t
  let w := get 1 (by decide) y t
  carry y w (carry x v t)

/-- Count `x` in lane 0 and `y` in lane 1. -/
@[inline] def pair {γ : Type} (x y : UInt8) (t : Table) (next : Table → γ) : γ :=
  let v := get 0 (by decide) x t + 1
  let w := get 1 (by decide) y t + 1
  let t := put 0 (by decide) x v t
  let t := put 1 (by decide) y w t
  next (if v == 0 || w == 0 then carries x y t else t)

theorem pair_next {γ : Type} (x y : UInt8) (t : Table) (next : Table → γ) :
    ∃ t', pair x y t next = next t' ∧
      ∀ b hb, val t' b hb = val t b hb + (if x.toNat = b then 1 else 0) + if y.toNat = b then 1 else 0 := by
  refine ⟨_, rfl, fun b hb => ?_⟩
  have g1 (v : UInt8) : get 1 (by decide) y (put 0 (by decide) x v t) = get 1 (by decide) y t := by
    rw [get_put _ _ _ _ _ _ _ _ (by omega)]; rfl
  have h0 := put_val 0 (by decide) x t b hb
  have h1 := put_val 1 (by decide) y (put 0 (by decide) x (get 0 (by decide) x t + 1) t) b hb
  rw [g1] at h1
  generalize hv : get 0 (by decide) x t + 1 = v at *
  generalize hw : get 1 (by decide) y t + 1 = w at *
  have c : val (carries x y (put 1 (by decide) y w (put 0 (by decide) x v t))) b hb =
      val (put 1 (by decide) y w (put 0 (by decide) x v t)) b hb +
        (if x.toNat = b then (if v == 0 then 256 else 0) else 0) +
        if y.toNat = b then (if w == 0 then 256 else 0) else 0 := by
    have e0 : get 0 (by decide) x (put 1 (by decide) y w (put 0 (by decide) x v t)) = v := by
      rw [get_put _ _ _ _ _ _ _ _ (by omega), get_put _ _ _ _ _ _ _ _ (fun _ => rfl)]; rfl
    have e1 : get 1 (by decide) y (put 1 (by decide) y w (put 0 (by decide) x v t)) = w := by
      rw [get_put _ _ _ _ _ _ _ _ (fun _ => rfl)]; rfl
    unfold carries
    simp only [e0, e1, carry_val]
  split
  · rw [c, h1, h0]
    split <;> split <;> grind
  · rename_i hz
    simp only [Bool.or_eq_true, not_or, Bool.not_eq_true] at hz
    rw [h1, h0, hz.1, hz.2]
    simp

/-- The table holds the counts of the first `i` elements. -/
def Inv (k : UInt8 → UInt8) (a : ByteArray) (i : Nat) (t : Table) : Prop :=
  ∀ b (hb : b < 256), val t b hb = cnt k a (UInt8.ofNat b) i

theorem cnt_succ {k : UInt8 → UInt8} {a : ByteArray} {i : Nat} (h : i < a.size) (b : Nat) (hb : b < 256) :
    cnt k a (UInt8.ofNat b) (i + 1) = cnt k a (UInt8.ofNat b) i + if (k a[i]).toNat = b then 1 else 0 := by
  have e : (k a[i] == UInt8.ofNat b) = decide ((k a[i]).toNat = b) := by
    rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff, ← UInt8.toNat_inj, UInt8.toNat_ofNat',
      Nat.mod_eq_of_lt (by omega)]
  simp only [cnt, dite_eq_left h, e, decide_eq_true_eq]
  split <;> simp

theorem pair_eq {γ : Type} {k : UInt8 → UInt8} {a : ByteArray} {i : Nat} (h : i + 1 < a.size) {t : Table}
    {next : Table → γ} {r : γ} (inv : Inv k a i t) (hnext : ∀ t', Inv k a (i + 2) t' → next t' = r) :
    pair (k (a[i]'(by omega))) (k a[i + 1]) t next = r := by
  obtain ⟨t', e, h'⟩ := pair_next (k (a[i]'(by omega))) (k a[i + 1]) t next
  rw [e]
  refine hnext _ fun b hb => ?_
  rw [h', cnt_succ h b hb, cnt_succ (show i < a.size by omega) b hb, inv b hb]

theorem bump_eq {γ : Type} {k : UInt8 → UInt8} {a : ByteArray} {i : Nat} (h : i < a.size) (l : Nat) (hl : l < 2)
    {t : Table} {next : Table → γ} {r : γ} (inv : Inv k a i t)
    (hnext : ∀ t', Inv k a (i + 1) t' → next t' = r) :
    bump l hl (k a[i]) t next = r := by
  obtain ⟨t', e, h'⟩ := bump_next l hl (k a[i]) t next
  rw [e]
  refine hnext _ fun b hb => ?_
  rw [cnt_succ h b hb, ← inv b hb, h']

theorem succ_toNat {i n : USize} (h : i < n) : (i + 1).toNat = i.toNat + 1 := by
  have := USize.lt_iff_toNat_lt.mp h
  have hs := n.toNat_lt_size
  unfold USize.size at hs
  rw [USize.toNat_add, USize.toNat_one, Nat.mod_eq_of_lt (by omega)]

/-- The elements left over after the blocks. -/
@[specialize] def tallyTail {γ : Type} (k : UInt8 → UInt8) (a : ByteArray) (fin : Table → γ) (n : USize)
    (hn : n.toNat = a.size) (i : USize) (t : Table) : γ :=
  if h : i < n then
    bump 0 (by decide) (k (a.uget i (by have := USize.lt_iff_toNat_lt.mp h; omega))) t
      fun t => tallyTail k a fin n hn (i + 1) t
  else fin t
termination_by n.toNat - i.toNat
decreasing_by
  have := USize.lt_iff_toNat_lt.mp h
  rw [succ_toNat h]; omega

/-- Eight elements per round, neighbours in different lanes. -/
@[specialize] def tallyLoop {γ : Type} (k : UInt8 → UInt8) (a : ByteArray) (fin : Table → γ) (n : USize)
    (hn : n.toNat = a.size) (i : USize) (t : Table) : γ :=
  if h : i ≤ n ∧ 8 ≤ n - i then
    pair (k (a.uget (i + USize.ofNat 0) (idx_lt hn h 0 (by decide))))
      (k (a.uget (i + USize.ofNat 1) (idx_lt hn h 1 (by decide)))) t fun t =>
    pair (k (a.uget (i + USize.ofNat 2) (idx_lt hn h 2 (by decide))))
      (k (a.uget (i + USize.ofNat 3) (idx_lt hn h 3 (by decide)))) t fun t =>
    pair (k (a.uget (i + USize.ofNat 4) (idx_lt hn h 4 (by decide))))
      (k (a.uget (i + USize.ofNat 5) (idx_lt hn h 5 (by decide)))) t fun t =>
    pair (k (a.uget (i + USize.ofNat 6) (idx_lt hn h 6 (by decide))))
      (k (a.uget (i + USize.ofNat 7) (idx_lt hn h 7 (by decide)))) t fun t =>
    tallyLoop k a fin n hn (i + USize.ofNat 8) t
  else tallyTail k a fin n hn i t
termination_by n.toNat - i.toNat
decreasing_by all_goals (have := idx h 8 (Nat.le_refl _); omega)

theorem tallyTail_eq {γ : Type} {k : UInt8 → UInt8} {a : ByteArray} {fin : Table → γ} {n : USize}
    {hn : n.toNat = a.size} {r : γ} (hfin : ∀ t, Inv k a a.size t → fin t = r)
    (i : USize) (t : Table) (hle : i.toNat ≤ a.size) (inv : Inv k a i.toNat t) :
    tallyTail k a fin n hn i t = r := by
  fun_induction tallyTail k a fin n hn i t with
  | case1 i t h ih =>
    have h' := USize.lt_iff_toNat_lt.mp h
    have e := succ_toNat h
    exact bump_eq (i := i.toNat) (by omega) 0 (by decide) inv fun t' inv' =>
      ih t' (by omega) (by rw [e]; exact inv')
  | case2 i t h =>
    have h' : ¬ i.toNat < n.toNat := fun c => h (USize.lt_iff_toNat_lt.mpr c)
    have : i.toNat = a.size := by omega
    exact hfin t (this ▸ inv)

theorem tallyLoop_eq {γ : Type} {k : UInt8 → UInt8} {a : ByteArray} {fin : Table → γ} {n : USize}
    {hn : n.toNat = a.size} {r : γ} (hfin : ∀ t, Inv k a a.size t → fin t = r) (m : Nat)
    (i : USize) (t : Table) (hm : n.toNat - i.toNat ≤ m) (hle : i.toNat ≤ a.size)
    (inv : Inv k a i.toNat t) :
    tallyLoop k a fin n hn i t = r := by
  induction m generalizing i t with
  | zero =>
    unfold tallyLoop
    rw [dite_eq_right (fun h => by have := idx h 8 (Nat.le_refl _); omega)]
    exact tallyTail_eq hfin i t hle inv
  | succ m ih =>
    unfold tallyLoop
    split
    · rename_i h
      have hb := (idx h 8 (Nat.le_refl _)).2
      have e8 := (idx h 8 (Nat.le_refl _)).1
      have get (j : Nat) (hj : j < 8) :
          a.uget (i + USize.ofNat j) (idx_lt hn h j hj) = a[i.toNat + j]'(by omega) := by
        show a[(i + USize.ofNat j).toNat]'_ = _
        congr 1; exact (idx h j (by omega)).1
      rw [get 0 (by decide), get 1 (by decide), get 2 (by decide), get 3 (by decide), get 4 (by decide),
        get 5 (by decide), get 6 (by decide), get 7 (by decide)]
      refine pair_eq (i := i.toNat) (by omega) inv fun t inv => ?_
      refine pair_eq (i := i.toNat + 2) (by omega) inv fun t inv => ?_
      refine pair_eq (i := i.toNat + 4) (by omega) inv fun t inv => ?_
      refine pair_eq (i := i.toNat + 6) (by omega) inv fun t inv => ?_
      exact ih _ t (by omega) (by omega) (by rw [e8]; exact inv)
    · exact tallyTail_eq hfin i t hle inv

@[inline] def zero : Table := ⟨⟨Array.replicate 1280 0⟩, by simp [ByteArray.size]⟩

/-! ## Large inputs: one counter per pair of neighbours

With 65536 one-byte counters, indexed by two neighbouring keys, a pair needs one update instead of two.
Behind them are four rows of 256 digits: single elements, then the carries of weight 2^8, 2^16 and 2^24.
Clearing the table and summing a row and a column per bucket pays off for large inputs only. -/

def sum (f : Nat → UInt32) : Nat → UInt32
  | 0 => 0
  | n + 1 => sum f n + f n

theorem sum_congr {f g : Nat → UInt32} {n : Nat} (h : ∀ j, j < n → f j = g j) : sum f n = sum g n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [sum, sum, ih fun j hj => h j (by omega), h n (by omega)]

theorem sum_split (f : Nat → UInt32) (m n : Nat) : sum f (m + n) = sum f m + sum (fun j => f (m + j)) n := by
  induction n with
  | zero => simp [sum]
  | succ n ih => rw [← Nat.add_assoc, sum, sum, ih, UInt32.add_assoc]

theorem sum_add (f g : Nat → UInt32) (n : Nat) : sum (fun j => f j + g j) n = sum f n + sum g n := by
  induction n with
  | zero => simp [sum]
  | succ n ih => rw [sum, sum, sum, ih]; grind

theorem sum_pick (f : Nat → UInt32) (b n : Nat) :
    sum (fun j => if j = b then f j else 0) n = if b < n then f b else 0 := by
  induction n with
  | zero => simp [sum]
  | succ n ih =>
    rw [sum, ih]
    by_cases h : n = b
    · subst h; simp
    · by_cases h' : b < n
      · simp [h, h', show b < n + 1 by omega]
      · simp [h, h', show ¬ b < n + 1 by omega]

theorem sum_if (p : Prop) [Decidable p] (f : Nat → UInt32) (n : Nat) :
    sum (fun j => if p then f j else 0) n = if p then sum f n else 0 := by
  induction n with
  | zero => simp [sum]
  | succ n ih => rw [sum, sum, ih]; split <;> simp

theorem sum_grid (f : Nat → UInt32) (m : Nat) :
    sum f (256 * m) = sum (fun h => sum (fun l => f (256 * h + l)) 256) m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [Nat.mul_succ, sum_split, ih]
    exact (sum.eq_2 (fun h => sum (fun l => f (256 * h + l)) 256) m).symm

abbrev Wide := { t : ByteArray // t.size = 66560 }

def cell (t : Wide) (j : Nat) : UInt32 := if h : j < t.1.size then t.1[j].toUInt32 else 0

/-- What one unit in counter `j` is worth for bucket `b`. -/
def coef (b j : Nat) : UInt32 :=
  if j < 65536 then (if j % 256 = b then 1 else 0) + if j / 256 = b then 1 else 0
  else if j = 65536 + b then 1
  else if j = 65792 + b then 256
  else if j = 66048 + b then 65536
  else if j = 66304 + b then 16777216
  else 0

def total (t : Wide) (b : Nat) : UInt32 := sum (fun j => coef b j * cell t j) 66560

/-- Add one to counter `j`; `next` gets the new digit and the new table. -/
@[inline] def inc {γ : Type} (j : USize) (hj : j.toNat < 66560) (t : Wide) (next : UInt8 → Wide → γ) : γ :=
  let v := t.1.uget j (by rw [t.2]; exact hj) + 1
  next v ⟨t.1.uset j v (by rw [t.2]; exact hj), by rw [size_uset]; exact t.2⟩

theorem sum_change {f g : Nat → UInt32} {i : Nat} {d : UInt32} (n : Nat) (hi : i < n) (h : g i = f i + d)
    (hne : ∀ j, j ≠ i → g j = f j) : sum g n = sum f n + d := by
  have e : sum g n = sum (fun j => f j + if j = i then (fun _ => d) j else 0) n :=
    sum_congr fun j _ => by
      by_cases hj : j = i
      · subst hj; simp [h]
      · simp [hj, hne j hj]
  rw [e, sum_add, sum_pick]; simp [hi]

theorem inc_next {γ : Type} (j : USize) (hj : j.toNat < 66560) (t : Wide) (next : UInt8 → Wide → γ) :
    ∃ v t', inc j hj t next = next v t' ∧
      ∀ b, total t' b = total t b + coef b j.toNat * (1 - if v == 0 then 256 else 0) := by
  refine ⟨_, _, rfl, fun b => ?_⟩
  have hs := t.2
  refine sum_change _ hj ?_ ?_
  · have w := wrap (t.1[j.toNat]'(by omega))
    have hget : ∀ h, t.1.uget j h = t.1[j.toNat]'h := fun _ => rfl
    simp only [cell, size_uset, hs, hj, dite_true, getElem_uset, ite_true, hget]
    grind
  · intro i hi
    simp only [cell, size_uset, getElem_uset, ite_eq_right (Ne.symm hi)]

theorem row_toNat (m : Nat) (hm : m ≤ 66304) (x : UInt8) : (USize.ofNat m + x.toUSize).toNat = m + x.toNat := by
  have hx := x.toNat_lt
  rw [USize.toNat_add, usize_ofNat (by omega), UInt8.toNat_toUSize, Nat.mod_eq_of_lt]
  rcases System.Platform.numBits_eq with e | e <;> rw [e] <;> omega

/-- Add one to the digit of `x` in the row that starts at `m`. -/
@[inline] def incRow {γ : Type} (m : Nat) (hm : m ≤ 66304) (x : UInt8) (t : Wide) (next : UInt8 → Wide → γ) : γ :=
  inc (USize.ofNat m + x.toUSize) (by rw [row_toNat m hm x]; have := x.toNat_lt; omega) t next

theorem incRow_next {γ : Type} (m : Nat) (hm : m ≤ 66304) (x : UInt8) (t : Wide) (next : UInt8 → Wide → γ) :
    ∃ v t', incRow m hm x t next = next v t' ∧
      ∀ b, total t' b = total t b + coef b (m + x.toNat) * (1 - if v == 0 then 256 else 0) := by
  obtain ⟨v, t', e, h⟩ :=
    inc_next (USize.ofNat m + x.toUSize) (by rw [row_toNat m hm x]; have := x.toNat_lt; omega) t next
  exact ⟨v, t', e, fun b => by rw [h b, row_toNat m hm x]⟩

theorem coef_row (r : Nat) (hr : r < 4) (x : UInt8) (b : Nat) (hb : b < 256) :
    coef b (65536 + 256 * r + x.toNat) = if x.toNat = b then #[1, 256, 65536, 16777216][r] else 0 := by
  have hx := x.toNat_lt
  unfold coef
  rw [ite_eq_right (by omega)]
  obtain rfl | rfl | rfl | rfl : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 := by omega
  all_goals
    by_cases h : x.toNat = b
    · subst h; simp
    · simp only [h, ite_false]
      repeat rw [ite_eq_right (by omega)]

/-- Carry 256 for `x`. -/
@[inline] def up (x : UInt8) (t : Wide) : Wide :=
  incRow 65792 (by decide) x t fun v t => if v == 0 then
    incRow 66048 (by decide) x t fun v t => if v == 0 then incRow 66304 (by decide) x t fun _ t => t else t
  else t

theorem up_total (x : UInt8) (t : Wide) (b : Nat) (hb : b < 256) :
    total (up x t) b = total t b + if x.toNat = b then 256 else 0 := by
  have c1 := coef_row 1 (by decide) x b hb
  have c2 := coef_row 2 (by decide) x b hb
  have c3 := coef_row 3 (by decide) x b hb
  simp only [Nat.reduceMul, Nat.reduceAdd, List.getElem_toArray, List.getElem_cons_succ, List.getElem_cons_zero] at c1 c2 c3
  unfold up
  obtain ⟨v1, t1, e1, h1⟩ := incRow_next 65792 (by decide) x t fun v t => if v == 0 then
    incRow 66048 (by decide) x t fun v t => if v == 0 then incRow 66304 (by decide) x t fun _ t => t else t
    else t
  rw [e1]
  have h1 := h1 b
  split
  · obtain ⟨v2, t2, e2, h2⟩ := incRow_next 66048 (by decide) x t1 fun v t =>
      if v == 0 then incRow 66304 (by decide) x t fun _ t => t else t
    rw [e2]
    have h2 := h2 b
    split
    · obtain ⟨v3, t3, e3, h3⟩ := incRow_next 66304 (by decide) x t2 fun _ t => t
      rw [e3, h3 b, h2, h1, c1, c2, c3]
      by_cases hxb : x.toNat = b
      · simp only [ite_true, *]; split <;> grind
      · simp only [hxb, ite_false]; grind
    · rw [h2, h1, c1, c2]
      by_cases hxb : x.toNat = b
      · simp only [ite_true, *]; grind
      · simp only [hxb, ite_false]; grind
  · rw [h1, c1]
    by_cases hxb : x.toNat = b
    · simp only [ite_true, *]; grind
    · simp only [hxb, ite_false]; grind

/-- The carries of the pair with counter `j`. Rare, so not part of the loop. -/
@[noinline] def carryUp (j : USize) (t : Wide) : Wide := up (j >>> 8).toUInt8 (up j.toUInt8 t)

@[inline] def both (x y : UInt8) : USize := x.toUSize ||| (y.toUSize <<< 8)

theorem both_toNat (x y : UInt8) : (both x y).toNat = 256 * y.toNat + x.toNat := by
  have hx := x.toNat_lt
  have hy := y.toNat_lt
  have h8 : (8 : USize).toNat = 8 := usize_ofNat (k := 8) (by decide)
  have hp : 65536 ≤ 2 ^ System.Platform.numBits := by
    rcases System.Platform.numBits_eq with e | e <;> rw [e] <;> decide
  have hm : 8 % System.Platform.numBits = 8 := by
    rcases System.Platform.numBits_eq with e | e <;> rw [e]
  unfold both
  rw [USize.toNat_or, USize.toNat_shiftLeft, UInt8.toNat_toUSize, UInt8.toNat_toUSize, h8, hm,
    Nat.mod_eq_of_lt (by rw [Nat.shiftLeft_eq]; omega), Nat.or_comm, ← Nat.shiftLeft_add_eq_or_of_lt (by omega),
    Nat.shiftLeft_eq]
  omega

theorem both_low (x y : UInt8) : (both x y).toUInt8 = x := by
  have hx := x.toNat_lt
  rw [← UInt8.toNat_inj, USize.toNat_toUInt8, both_toNat]; omega

theorem both_high (x y : UInt8) : (both x y >>> 8).toUInt8 = y := by
  have hx := x.toNat_lt
  have hy := y.toNat_lt
  have h8 : (8 : USize).toNat = 8 := usize_ofNat (k := 8) (by decide)
  have hm : 8 % System.Platform.numBits = 8 := by
    rcases System.Platform.numBits_eq with e | e <;> rw [e]
  rw [← UInt8.toNat_inj, USize.toNat_toUInt8, USize.toNat_shiftRight, both_toNat, h8, hm, Nat.shiftRight_eq_div_pow]
  omega

/-- Count `x` and `y` with one counter. -/
@[inline] def couple {γ : Type} (x y : UInt8) (t : Wide) (next : Wide → γ) : γ :=
  let j := both x y
  inc j (by show (both x y).toNat < _; rw [both_toNat]; have := x.toNat_lt; have := y.toNat_lt; omega) t
    fun v t => next (if v == 0 then carryUp j t else t)

theorem pay (p q : Prop) [Decidable p] [Decidable q] (z : UInt32) :
    z + ((if p then 1 else 0) + if q then 1 else 0) * (1 - 256) + (if p then 256 else 0) + (if q then 256 else 0) =
      z + (if p then 1 else 0) + if q then 1 else 0 := by
  split <;> split <;> grind

theorem couple_next {γ : Type} (x y : UInt8) (t : Wide) (next : Wide → γ) :
    ∃ t', couple x y t next = next t' ∧ ∀ b, b < 256 →
      total t' b = total t b + (if x.toNat = b then 1 else 0) + if y.toNat = b then 1 else 0 := by
  have hx := x.toNat_lt
  have hy := y.toNat_lt
  obtain ⟨v, t', e, h⟩ := inc_next (both x y) (by rw [both_toNat]; omega) t
    fun v t => next (if v == 0 then carryUp (both x y) t else t)
  refine ⟨_, e, fun b hb => ?_⟩
  have h := h b
  have c : coef b (both x y).toNat = (if x.toNat = b then 1 else 0) + if y.toNat = b then 1 else 0 := by
    rw [both_toNat, coef, ite_eq_left (by omega), show (256 * y.toNat + x.toNat) % 256 = x.toNat by omega,
      show (256 * y.toNat + x.toNat) / 256 = y.toNat by omega]
  rw [c] at h
  split
  · rename_i hv
    unfold carryUp
    rw [up_total _ _ b hb, up_total _ _ b hb, both_low, both_high, h, ite_eq_left hv]
    exact pay ..
  · rename_i hv
    rw [h, ite_eq_right hv, UInt32.sub_zero, UInt32.mul_one, UInt32.add_assoc]

/-- Count `x` alone. -/
@[inline] def single {γ : Type} (x : UInt8) (t : Wide) (next : Wide → γ) : γ :=
  incRow 65536 (by decide) x t fun v t => next (if v == 0 then up x t else t)

theorem single_next {γ : Type} (x : UInt8) (t : Wide) (next : Wide → γ) :
    ∃ t', single x t next = next t' ∧ ∀ b, b < 256 → total t' b = total t b + if x.toNat = b then 1 else 0 := by
  obtain ⟨v, t', e, h⟩ := incRow_next 65536 (by decide) x t fun v t => next (if v == 0 then up x t else t)
  refine ⟨_, e, fun b hb => ?_⟩
  have h := h b
  have c := coef_row 0 (by decide) x b hb
  simp only [Nat.mul_zero, Nat.add_zero, List.getElem_toArray, List.getElem_cons_zero] at c
  rw [c] at h
  split
  · rename_i hv
    rw [up_total _ _ b hb, h, ite_eq_left hv]
    split <;> grind
  · rename_i hv
    rw [h, ite_eq_right hv]
    split <;> grind

theorem lt256 {j : USize} : j < 256 ↔ j.toNat < 256 := by
  rw [USize.lt_iff_toNat_lt, show (256 : USize).toNat = 256 from usize_ofNat (k := 256) (by decide)]

theorem next_toNat {j : USize} (h : j.toNat < 256) : (j + 1).toNat = j.toNat + 1 := by
  rw [USize.toNat_add, USize.toNat_one, Nat.mod_eq_of_lt]
  rcases System.Platform.numBits_eq with e | e <;> rw [e] <;> omega

/-- The row and the column of bucket `b`. -/
def lookLoop (t : Wide) (b : UInt8) (j : USize) (c : UInt32) : UInt32 :=
  if h : j < 256 then
    lookLoop t b (j + 1)
      (c + (t.1.uget (both b j.toUInt8) (by
          rw [both_toNat, t.2]; have := b.toNat_lt; have := j.toUInt8.toNat_lt; omega)).toUInt32 +
        (t.1.uget (both j.toUInt8 b) (by
          rw [both_toNat, t.2]; have := b.toNat_lt; have := j.toUInt8.toNat_lt; omega)).toUInt32)
  else c
termination_by 256 - j.toNat
decreasing_by have := lt256.mp h; rw [next_toNat this]; omega

@[inline] def rowGet (m : Nat) (hm : m ≤ 66304) (t : Wide) (b : UInt8) : UInt32 :=
  (t.1.uget (USize.ofNat m + b.toUSize) (by rw [row_toNat m hm b, t.2]; have := b.toNat_lt; omega)).toUInt32

/-- The count of bucket `b`. -/
@[noinline] def look (t : Wide) (b : UInt8) : UInt32 :=
  lookLoop t b 0 (rowGet 65536 (by decide) t b + 256 * rowGet 65792 (by decide) t b +
    65536 * rowGet 66048 (by decide) t b + 16777216 * rowGet 66304 (by decide) t b)

theorem lookLoop_eq (t : Wide) (b : UInt8) (n : Nat) (j : USize) (h : j.toNat + n = 256) (c : UInt32) :
    lookLoop t b j c + sum (fun j => cell t (256 * j + b.toNat) + cell t (256 * b.toNat + j)) j.toNat =
      c + sum (fun j => cell t (256 * j + b.toNat) + cell t (256 * b.toNat + j)) 256 := by
  induction n generalizing j c with
  | zero =>
    unfold lookLoop
    rw [dite_eq_right (fun l => by have := lt256.mp l; omega), show j.toNat = 256 by omega]
  | succ n ih =>
    have hb := b.toNat_lt
    have ht := t.2
    have hj := next_toNat (j := j) (by omega)
    have e8 : j.toUInt8.toNat = j.toNat := by rw [USize.toNat_toUInt8]; omega
    have get (x y : UInt8) (h) : (t.1.uget (both x y) h).toUInt32 = cell t (256 * y.toNat + x.toNat) := by
      have hx := x.toNat_lt
      have hy := y.toNat_lt
      rw [cell, dite_eq_left (by omega)]
      show (t.1[(both x y).toNat]'_).toUInt32 = _
      simp only [both_toNat]
    unfold lookLoop
    rw [dite_eq_left (lt256.mpr (by omega))]
    have := ih (j + 1) (by omega) (c + cell t (256 * j.toNat + b.toNat) + cell t (256 * b.toNat + j.toNat))
    have hs : ∀ f, sum f (j + 1).toNat = sum f j.toNat + f j.toNat := fun f => by rw [hj, sum]
    rw [hs] at this
    simp only [get, e8]
    grind

theorem look_eq (t : Wide) (b : UInt8) : look t b = total t b.toNat := by
  have hb := b.toNat_lt
  have ht := t.2
  have row (m : Nat) (hm : m ≤ 66304) : rowGet m hm t b = cell t (m + b.toNat) := by
    rw [cell, dite_eq_left (by omega)]
    show (t.1[(USize.ofNat m + b.toUSize).toNat]'_).toUInt32 = _
    simp only [row_toNat m hm b]
  have l := lookLoop_eq t b 256 0 (by simp) (rowGet 65536 (by decide) t b + 256 * rowGet 65792 (by decide) t b +
    65536 * rowGet 66048 (by decide) t b + 16777216 * rowGet 66304 (by decide) t b)
  have z : ∀ f, sum f (USize.toNat 0) = 0 := fun f => by rw [USize.toNat_zero]; rfl
  rw [z, UInt32.add_zero] at l
  unfold look
  rw [l]
  simp only [row]
  unfold total
  have pairs : sum (fun j => coef b.toNat j * cell t j) 65536 =
      sum (fun j => cell t (256 * j + b.toNat) + cell t (256 * b.toNat + j)) 256 := by
    rw [show 65536 = 256 * 256 from rfl, sum_grid, sum_add,
      show sum (fun j => cell t (256 * b.toNat + j)) 256 =
        sum (fun h => if h = b.toNat then (fun h => sum (fun j => cell t (256 * h + j)) 256) h else 0) 256 by
          rw [sum_pick, ite_eq_left hb], ← sum_add]
    refine sum_congr fun h hh => ?_
    have inner : sum (fun l => coef b.toNat (256 * h + l) * cell t (256 * h + l)) 256 =
        sum (fun l => (if l = b.toNat then (fun l => cell t (256 * h + l)) l else 0) +
          if h = b.toNat then cell t (256 * h + l) else 0) 256 := by
      refine sum_congr fun l hl => ?_
      rw [coef, ite_eq_left (by omega), show (256 * h + l) % 256 = l by omega, show (256 * h + l) / 256 = h by omega]
      split <;> split <;> grind
    rw [inner, sum_add, sum_pick, ite_eq_left hb]
    rw [sum_if (h = b.toNat) (fun l => cell t (256 * h + l))]
  have rows (r : Nat) (hr : r < 4) : sum (fun j => coef b.toNat (65536 + 256 * r + j) * cell t (65536 + 256 * r + j)) 256 =
      #[1, 256, 65536, 16777216][r] * cell t (65536 + 256 * r + b.toNat) := by
    rw [show sum (fun j => coef b.toNat (65536 + 256 * r + j) * cell t (65536 + 256 * r + j)) 256 =
      sum (fun j => if j = b.toNat then
        (fun j => #[1, 256, 65536, 16777216][r] * cell t (65536 + 256 * r + j)) j else 0) 256 from
        sum_congr fun j hj => ?_, sum_pick, ite_eq_left hb]
    have := coef_row r hr (UInt8.ofNat j) b.toNat hb
    rw [UInt8.toNat_ofNat', Nat.mod_eq_of_lt (by omega)] at this
    rw [this]
    split <;> simp
  have r0 := rows 0 (by decide)
  have r1 := rows 1 (by decide)
  have r2 := rows 2 (by decide)
  have r3 := rows 3 (by decide)
  simp only [Nat.reduceMul, Nat.reduceAdd, List.getElem_toArray, List.getElem_cons_succ,
    List.getElem_cons_zero] at r0 r1 r2 r3
  rw [show 66560 = 65536 + 256 + 256 + 256 + 256 from rfl, sum_split, sum_split, sum_split, sum_split, pairs]
  simp only [Nat.reduceAdd]
  rw [r0, r1, r2, r3]
  grind

/-- The table holds the counts of the first `i` elements. -/
def WInv (k : UInt8 → UInt8) (a : ByteArray) (i : Nat) (t : Wide) : Prop :=
  ∀ b, b < 256 → total t b = cnt k a (UInt8.ofNat b) i

theorem couple_eq {γ : Type} {k : UInt8 → UInt8} {a : ByteArray} {i : Nat} (h : i + 1 < a.size) {t : Wide}
    {next : Wide → γ} {r : γ} (inv : WInv k a i t) (hnext : ∀ t', WInv k a (i + 2) t' → next t' = r) :
    couple (k (a[i]'(by omega))) (k a[i + 1]) t next = r := by
  obtain ⟨t', e, h'⟩ := couple_next (k (a[i]'(by omega))) (k a[i + 1]) t next
  rw [e]
  refine hnext _ fun b hb => ?_
  rw [h' b hb, cnt_succ h b hb, cnt_succ (show i < a.size by omega) b hb, inv b hb]

theorem single_eq {γ : Type} {k : UInt8 → UInt8} {a : ByteArray} {i : Nat} (h : i < a.size)
    {t : Wide} {next : Wide → γ} {r : γ} (inv : WInv k a i t)
    (hnext : ∀ t', WInv k a (i + 1) t' → next t' = r) :
    single (k a[i]) t next = r := by
  obtain ⟨t', e, h'⟩ := single_next (k a[i]) t next
  rw [e]
  refine hnext _ fun b hb => ?_
  rw [cnt_succ h b hb, ← inv b hb, h' b hb]

theorem idx16 {n i : USize} (h : i ≤ n ∧ 16 ≤ n - i) (k : Nat) (hk : k ≤ 16) :
    (i + USize.ofNat k).toNat = i.toNat + k ∧ i.toNat + 16 ≤ n.toNat := by
  have h1 := USize.le_iff_toNat_le.mp h.1
  have h2 := USize.le_iff_toNat_le.mp h.2
  rw [USize.toNat_sub_of_le _ _ h.1, show (16 : USize).toNat = 16 from usize_ofNat (k := 16) (by decide)] at h2
  have hn := n.toNat_lt_size
  unfold USize.size at hn
  refine ⟨?_, by omega⟩
  rw [USize.toNat_add, usize_ofNat (by omega)]
  exact Nat.mod_eq_of_lt (by omega)

theorem idx16_lt {a : ByteArray} {n i : USize} (hn : n.toNat = a.size) (h : i ≤ n ∧ 16 ≤ n - i) (k : Nat)
    (hk : k < 16) : (i + USize.ofNat k).toNat < a.size := by
  have := idx16 h k (by omega); omega

@[specialize] def wideTail {γ : Type} (k : UInt8 → UInt8) (a : ByteArray) (fin : Wide → γ) (n : USize)
    (hn : n.toNat = a.size) (i : USize) (t : Wide) : γ :=
  if h : i < n then
    single (k (a.uget i (by have := USize.lt_iff_toNat_lt.mp h; omega))) t
      fun t => wideTail k a fin n hn (i + 1) t
  else fin t
termination_by n.toNat - i.toNat
decreasing_by
  have := USize.lt_iff_toNat_lt.mp h
  rw [succ_toNat h]; omega

/-- Eight pairs per round. -/
@[specialize] def wideLoop {γ : Type} (k : UInt8 → UInt8) (a : ByteArray) (fin : Wide → γ) (n : USize)
    (hn : n.toNat = a.size) (i : USize) (t : Wide) : γ :=
  if h : i ≤ n ∧ 16 ≤ n - i then
    couple (k (a.uget (i + USize.ofNat 0) (idx16_lt hn h 0 (by decide))))
      (k (a.uget (i + USize.ofNat 1) (idx16_lt hn h 1 (by decide)))) t fun t =>
    couple (k (a.uget (i + USize.ofNat 2) (idx16_lt hn h 2 (by decide))))
      (k (a.uget (i + USize.ofNat 3) (idx16_lt hn h 3 (by decide)))) t fun t =>
    couple (k (a.uget (i + USize.ofNat 4) (idx16_lt hn h 4 (by decide))))
      (k (a.uget (i + USize.ofNat 5) (idx16_lt hn h 5 (by decide)))) t fun t =>
    couple (k (a.uget (i + USize.ofNat 6) (idx16_lt hn h 6 (by decide))))
      (k (a.uget (i + USize.ofNat 7) (idx16_lt hn h 7 (by decide)))) t fun t =>
    couple (k (a.uget (i + USize.ofNat 8) (idx16_lt hn h 8 (by decide))))
      (k (a.uget (i + USize.ofNat 9) (idx16_lt hn h 9 (by decide)))) t fun t =>
    couple (k (a.uget (i + USize.ofNat 10) (idx16_lt hn h 10 (by decide))))
      (k (a.uget (i + USize.ofNat 11) (idx16_lt hn h 11 (by decide)))) t fun t =>
    couple (k (a.uget (i + USize.ofNat 12) (idx16_lt hn h 12 (by decide))))
      (k (a.uget (i + USize.ofNat 13) (idx16_lt hn h 13 (by decide)))) t fun t =>
    couple (k (a.uget (i + USize.ofNat 14) (idx16_lt hn h 14 (by decide))))
      (k (a.uget (i + USize.ofNat 15) (idx16_lt hn h 15 (by decide)))) t fun t =>
    wideLoop k a fin n hn (i + USize.ofNat 16) t
  else wideTail k a fin n hn i t
termination_by n.toNat - i.toNat
decreasing_by all_goals (have := idx16 h 16 (Nat.le_refl _); omega)

theorem wideTail_eq {γ : Type} {k : UInt8 → UInt8} {a : ByteArray} {fin : Wide → γ} {n : USize}
    {hn : n.toNat = a.size} {r : γ} (hfin : ∀ t, WInv k a a.size t → fin t = r)
    (i : USize) (t : Wide) (hle : i.toNat ≤ a.size) (inv : WInv k a i.toNat t) :
    wideTail k a fin n hn i t = r := by
  fun_induction wideTail k a fin n hn i t with
  | case1 i t h ih =>
    have h' := USize.lt_iff_toNat_lt.mp h
    have e := succ_toNat h
    exact single_eq (i := i.toNat) (by omega) inv fun t' inv' => ih t' (by omega) (by rw [e]; exact inv')
  | case2 i t h =>
    have h' : ¬ i.toNat < n.toNat := fun c => h (USize.lt_iff_toNat_lt.mpr c)
    have : i.toNat = a.size := by omega
    exact hfin t (this ▸ inv)

theorem wideLoop_eq {γ : Type} {k : UInt8 → UInt8} {a : ByteArray} {fin : Wide → γ} {n : USize}
    {hn : n.toNat = a.size} {r : γ} (hfin : ∀ t, WInv k a a.size t → fin t = r) (m : Nat)
    (i : USize) (t : Wide) (hm : n.toNat - i.toNat ≤ m) (hle : i.toNat ≤ a.size)
    (inv : WInv k a i.toNat t) :
    wideLoop k a fin n hn i t = r := by
  induction m generalizing i t with
  | zero =>
    unfold wideLoop
    rw [dite_eq_right (fun h => by have := idx16 h 16 (Nat.le_refl _); omega)]
    exact wideTail_eq hfin i t hle inv
  | succ m ih =>
    unfold wideLoop
    split
    · rename_i h
      have hb := (idx16 h 16 (Nat.le_refl _)).2
      have e16 := (idx16 h 16 (Nat.le_refl _)).1
      have get (j : Nat) (hj : j < 16) :
          a.uget (i + USize.ofNat j) (idx16_lt hn h j hj) = a[i.toNat + j]'(by omega) := by
        show a[(i + USize.ofNat j).toNat]'_ = _
        congr 1; exact (idx16 h j (by omega)).1
      rw [get 0 (by decide), get 1 (by decide), get 2 (by decide), get 3 (by decide),
        get 4 (by decide), get 5 (by decide), get 6 (by decide), get 7 (by decide),
        get 8 (by decide), get 9 (by decide), get 10 (by decide), get 11 (by decide),
        get 12 (by decide), get 13 (by decide), get 14 (by decide), get 15 (by decide)]
      refine couple_eq (i := i.toNat) (by omega) inv fun t inv => ?_
      refine couple_eq (i := i.toNat + 2) (by omega) inv fun t inv => ?_
      refine couple_eq (i := i.toNat + 4) (by omega) inv fun t inv => ?_
      refine couple_eq (i := i.toNat + 6) (by omega) inv fun t inv => ?_
      refine couple_eq (i := i.toNat + 8) (by omega) inv fun t inv => ?_
      refine couple_eq (i := i.toNat + 10) (by omega) inv fun t inv => ?_
      refine couple_eq (i := i.toNat + 12) (by omega) inv fun t inv => ?_
      refine couple_eq (i := i.toNat + 14) (by omega) inv fun t inv => ?_
      exact ih _ t (by omega) (by omega) (by rw [e16]; exact inv)
    · exact wideTail_eq hfin i t hle inv

@[inline] def wideZero : Wide := ⟨⟨Array.replicate 66560 0⟩, by simp [ByteArray.size]⟩

theorem wideZero_total (b : Nat) : total wideZero b = 0 := by
  have (n : Nat) : sum (fun j => coef b j * cell wideZero j) n = 0 := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [sum, ih]
      have : cell wideZero n = 0 := by
        unfold cell; split
        · simp [wideZero, ByteArray.getElem_eq_getElem_data]
        · rfl
      rw [this]; simp
  exact this _

/-- One pass over the data, then one table look-up per bucket. The size test succeeds on every real array. -/
@[inline] def tally {β : Type} (k : UInt8 → UInt8) (q : β → UInt8) (w : UInt32) (init : β → UInt32) (a : ByteArray)
    (xs : Array β) : Array UInt32 :=
  if h : a.usize.toNat = a.size then
    if 262144 ≤ a.usize ∧ xs.size ≤ 256 then
      wideLoop k a (fun t => xs.map fun b => init b + w * look t (q b)) a.usize h 0 wideZero
    else
      tallyLoop k a (fun t => xs.map fun b => init b + w * val t (q b).toNat (q b).toNat_lt) a.usize h 0
        zero
  else xs.map fun b => a.size.fold (fun i h c => if k (a[i]'h) == q b then c + w else c) (init b)

/-- Counting bytes per bucket. -/
theorem rule {β : Type} {k : UInt8 → UInt8} {q : β → UInt8} {w : UInt32} {init : β → UInt32} {a : ByteArray}
    {xs : Array β} {g : β → UInt32}
    (unfold₁ : ∀ b, g b = a.size.fold (fun i h c => if k (a[i]'h) == q b then c + w else c) (init b)) :
    xs.map g = tally k q w init a xs := by
  have hg : g = fun b => init b + w * cnt k a (q b) a.size := by
    funext b; rw [unfold₁, fold_eq_cnt k a (q b) w (init b) a.size (Nat.le_refl _)]
  unfold tally
  split
  · rw [hg]; symm
    split
    · refine wideLoop_eq ?_ _ 0 _ (Nat.le_refl _) (by simp) ?_
      · intro t inv
        congr 1; funext b
        rw [look_eq, inv _ (q b).toNat_lt, UInt8.ofNat_toNat]
      · intro b hb
        simp [wideZero_total, cnt]
    · refine tallyLoop_eq ?_ _ 0 _ (Nat.le_refl _) (by simp) ?_
      · intro t inv
        congr 1; funext b
        rw [inv, UInt8.ofNat_toNat]
      · intro b hb
        simp [val, zero, digit, cnt, ByteArray.getElem_eq_getElem_data]
  · congr 1; funext b; exact unfold₁ b

end LeanNative.Rules.Buckets
