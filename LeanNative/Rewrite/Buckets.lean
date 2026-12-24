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

open LeanNative.Rules.Subarray (idx idx_lt)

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

/-- One pass over the data, then one table look-up per bucket. The size test succeeds on every real array. -/
@[inline] def tally {β : Type} (k : UInt8 → UInt8) (q : β → UInt8) (w : UInt32) (init : β → UInt32) (a : ByteArray)
    (xs : Array β) : Array UInt32 :=
  if h : a.usize.toNat = a.size then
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
    refine tallyLoop_eq ?_ _ 0 _ (Nat.le_refl _) (by simp) ?_
    · intro t inv
      congr 1; funext b
      rw [inv, UInt8.ofNat_toNat]
    · intro b hb
      simp [val, zero, digit, cnt, ByteArray.getElem_eq_getElem_data]
  · congr 1; funext b; exact unfold₁ b

end LeanNative.Rules.Buckets
