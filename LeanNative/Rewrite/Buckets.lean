import LeanNative.Rewrite.Subarray
/-!
# One table instead of one scan per bucket

The naive form scans the data once per bucket. The fast forms scan it once and update the bucket of each element.
* `rule`: counting bytes. The low eight bits of the counters are in one `ByteArray` with four lanes of 256 counters
  (consecutive elements use different lanes); a counter that wraps adds 256 to a table of `UInt32`.
* `ruleGeneral`: any element type and any operator, one ordinary array of accumulators.
The equations hold for every input: each bucket sees the same updates in the same order.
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

abbrev Low := { t : ByteArray // t.size = 1024 }
abbrev High := { t : Array UInt32 // t.size = 256 }

@[inline] def val (lo : Low) (hi : High) (b : Nat) (hb : b < 256) : UInt32 :=
  hi.1[b]'(by rw [hi.2]; exact hb) + (lo.1[b]'(by rw [lo.2]; omega)).toUInt32 +
    (lo.1[256 + b]'(by rw [lo.2]; omega)).toUInt32 + (lo.1[512 + b]'(by rw [lo.2]; omega)).toUInt32 +
    (lo.1[768 + b]'(by rw [lo.2]; omega)).toUInt32

theorem usize_ofNat {k : Nat} (h : k < 4294967296) : (USize.ofNat k).toNat = k := by
  rw [USize.toNat_ofNat', Nat.mod_eq_of_lt]
  rcases System.Platform.numBits_eq with e | e <;> rw [e] <;> omega

theorem lane_toNat (l : Nat) (hl : l < 4) (x : UInt8) : (USize.ofNat (256 * l) + x.toUSize).toNat = 256 * l + x.toNat := by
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

/-- Count `x` in lane `l`. -/
@[inline] def bump {γ : Type} (l : Nat) (hl : l < 4) (x : UInt8) (lo : Low) (hi : High) (next : Low → High → γ) : γ :=
  let j := USize.ofNat (256 * l) + x.toUSize
  have hj : j.toNat < lo.1.size := by
    show (USize.ofNat (256 * l) + x.toUSize).toNat < lo.1.size
    rw [lane_toNat l hl x, lo.2]; have := x.toNat_lt; omega
  have hx : x.toUSize.toNat < hi.1.size := by rw [UInt8.toNat_toUSize, hi.2]; exact x.toNat_lt
  let v := lo.1.uget j hj + 1
  next ⟨lo.1.uset j v hj, by rw [size_uset]; exact lo.2⟩
    (if v == 0 then ⟨hi.1.uset x.toUSize (hi.1.uget x.toUSize hx + 256) hx, by rw [Array.size_uset]; exact hi.2⟩ else hi)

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

/-- `b`-th counter for every key. -/
def Inv (k : UInt8 → UInt8) (a : ByteArray) (i : Nat) (lo : Low) (hi : High) : Prop :=
  ∀ b (hb : b < 256), val lo hi b hb = cnt k a (UInt8.ofNat b) i

theorem bump_val (l : Nat) (hl : l < 4) (x : UInt8) (lo : Low) (hi : High) (b : Nat) (hb : b < 256) :
    bump l hl x lo hi (fun lo hi => val lo hi b hb) = val lo hi b hb + if x.toNat = b then 1 else 0 := by
  have hlane := lane_toNat l hl x
  have hx := x.toNat_lt
  have hx' : x.toUSize.toNat = x.toNat := UInt8.toNat_toUSize x
  have hs := hi.2
  have hiGet : ∀ (c : Bool) (n : UInt32) (h1 : x.toUSize.toNat < hi.1.size)
      (h2 : (hi.1.uset x.toUSize n h1).size = 256) (h3 : b < (if c then (⟨_, h2⟩ : High) else hi).1.size),
      (if c then (⟨_, h2⟩ : High) else hi).1[b]'h3 =
        if c = true ∧ x.toNat = b then n else hi.1[b]'(by omega) := by
    intro c n h1 h2 h3
    cases c
    · simp
    · simp [Array.uset, Array.getElem_set, hx']
  have hget : ∀ h h', lo.1.uget (USize.ofNat (256 * l) + x.toUSize) h = lo.1[256 * l + x.toNat]'h' := by
    intro h h'
    show lo.1[(USize.ofNat (256 * l) + x.toUSize).toNat]'h = _
    simp only [hlane]
  have hget' : hi.1.uget x.toUSize (by omega) = hi.1[x.toNat]'(by omega) := by
    show hi.1[x.toUSize.toNat]'_ = _
    simp only [hx']
  have hl' := lo.2
  unfold bump val
  simp only [getElem_uset, hlane, hiGet, hget _ (show 256 * l + x.toNat < lo.1.size by omega), hget']
  have w := wrap (lo.1[256 * l + x.toNat]'(by omega))
  by_cases hxb : x.toNat = b
  · subst hxb
    obtain rfl | rfl | rfl | rfl : l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3 := by omega
    all_goals
      simp (disch := omega) only [ite_eq_right, Nat.mul_zero, Nat.zero_add, Nat.mul_one, Nat.reduceMul, ite_true,
        and_true] at w ⊢
      split at w <;> rename_i hc <;> simp only [hc, ite_true, ite_false, Bool.false_eq_true] <;> grind
  · simp only [hxb, and_false, ite_false]
    obtain rfl | rfl | rfl | rfl : l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3 := by omega
    all_goals simp (disch := omega) only [ite_eq_right, UInt32.add_zero]

theorem bump_eq {γ : Type} {k : UInt8 → UInt8} {a : ByteArray} {i : Nat} (h : i < a.size) (l : Nat) (hl : l < 4)
    {lo : Low} {hi : High} {next : Low → High → γ} {r : γ} (inv : Inv k a i lo hi)
    (hnext : ∀ lo' hi', Inv k a (i + 1) lo' hi' → next lo' hi' = r) :
    bump l hl (k a[i]) lo hi next = r := by
  unfold bump
  refine hnext _ _ fun b hb => ?_
  have key : cnt k a (UInt8.ofNat b) (i + 1) =
      cnt k a (UInt8.ofNat b) i + if (k a[i]).toNat = b then 1 else 0 := by
    have e : (k a[i] == UInt8.ofNat b) = decide ((k a[i]).toNat = b) := by
      rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff, ← UInt8.toNat_inj, UInt8.toNat_ofNat',
        Nat.mod_eq_of_lt (by omega)]
    simp only [cnt, dite_eq_left h, e, decide_eq_true_eq]
    split <;> simp
  rw [key, ← inv b hb]
  exact bump_val l hl (k a[i]) lo hi b hb

theorem succ_toNat {i n : USize} (h : i < n) : (i + 1).toNat = i.toNat + 1 := by
  have := USize.lt_iff_toNat_lt.mp h
  have hs := n.toNat_lt_size
  unfold USize.size at hs
  rw [USize.toNat_add, USize.toNat_one, Nat.mod_eq_of_lt (by omega)]

/-- The elements left over after the blocks. -/
@[specialize] def tallyTail {γ : Type} (k : UInt8 → UInt8) (a : ByteArray) (fin : Low → High → γ) (n : USize)
    (hn : n.toNat = a.size) (i : USize) (lo : Low) (hi : High) : γ :=
  if h : i < n then
    bump 0 (by decide) (k (a.uget i (by have := USize.lt_iff_toNat_lt.mp h; omega))) lo hi
      fun lo hi => tallyTail k a fin n hn (i + 1) lo hi
  else fin lo hi
termination_by n.toNat - i.toNat
decreasing_by
  have := USize.lt_iff_toNat_lt.mp h
  rw [succ_toNat h]; omega

/-- Eight elements per round, neighbours in different lanes. -/
@[specialize] def tallyLoop {γ : Type} (k : UInt8 → UInt8) (a : ByteArray) (fin : Low → High → γ) (n : USize)
    (hn : n.toNat = a.size) (i : USize) (lo : Low) (hi : High) : γ :=
  if h : i ≤ n ∧ 8 ≤ n - i then
    bump 0 (by decide) (k (a.uget (i + USize.ofNat 0) (idx_lt hn h 0 (by decide)))) lo hi fun lo hi =>
    bump 1 (by decide) (k (a.uget (i + USize.ofNat 1) (idx_lt hn h 1 (by decide)))) lo hi fun lo hi =>
    bump 2 (by decide) (k (a.uget (i + USize.ofNat 2) (idx_lt hn h 2 (by decide)))) lo hi fun lo hi =>
    bump 3 (by decide) (k (a.uget (i + USize.ofNat 3) (idx_lt hn h 3 (by decide)))) lo hi fun lo hi =>
    bump 0 (by decide) (k (a.uget (i + USize.ofNat 4) (idx_lt hn h 4 (by decide)))) lo hi fun lo hi =>
    bump 1 (by decide) (k (a.uget (i + USize.ofNat 5) (idx_lt hn h 5 (by decide)))) lo hi fun lo hi =>
    bump 2 (by decide) (k (a.uget (i + USize.ofNat 6) (idx_lt hn h 6 (by decide)))) lo hi fun lo hi =>
    bump 3 (by decide) (k (a.uget (i + USize.ofNat 7) (idx_lt hn h 7 (by decide)))) lo hi fun lo hi =>
    tallyLoop k a fin n hn (i + USize.ofNat 8) lo hi
  else tallyTail k a fin n hn i lo hi
termination_by n.toNat - i.toNat
decreasing_by all_goals (have := idx h 8 (Nat.le_refl _); omega)

theorem tallyTail_eq {γ : Type} {k : UInt8 → UInt8} {a : ByteArray} {fin : Low → High → γ} {n : USize}
    {hn : n.toNat = a.size} {r : γ} (hfin : ∀ lo hi, Inv k a a.size lo hi → fin lo hi = r)
    (i : USize) (lo : Low) (hi : High) (hle : i.toNat ≤ a.size) (inv : Inv k a i.toNat lo hi) :
    tallyTail k a fin n hn i lo hi = r := by
  fun_induction tallyTail k a fin n hn i lo hi with
  | case1 i lo hi h ih =>
    have h' := USize.lt_iff_toNat_lt.mp h
    have e := succ_toNat h
    exact bump_eq (i := i.toNat) (by omega) 0 (by decide) inv fun lo' hi' inv' =>
      ih lo' hi' (by omega) (by rw [e]; exact inv')
  | case2 i lo hi h =>
    have h' : ¬ i.toNat < n.toNat := fun c => h (USize.lt_iff_toNat_lt.mpr c)
    have : i.toNat = a.size := by omega
    exact hfin lo hi (this ▸ inv)

theorem tallyLoop_eq {γ : Type} {k : UInt8 → UInt8} {a : ByteArray} {fin : Low → High → γ} {n : USize}
    {hn : n.toNat = a.size} {r : γ} (hfin : ∀ lo hi, Inv k a a.size lo hi → fin lo hi = r) (m : Nat)
    (i : USize) (lo : Low) (hi : High) (hm : n.toNat - i.toNat ≤ m) (hle : i.toNat ≤ a.size)
    (inv : Inv k a i.toNat lo hi) :
    tallyLoop k a fin n hn i lo hi = r := by
  induction m generalizing i lo hi with
  | zero =>
    unfold tallyLoop
    rw [dite_eq_right (fun h => by have := idx h 8 (Nat.le_refl _); omega)]
    exact tallyTail_eq hfin i lo hi hle inv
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
      refine bump_eq (i := i.toNat) (by omega) 0 _ inv fun lo hi inv => ?_
      refine bump_eq (i := i.toNat + 1) (by omega) 1 _ inv fun lo hi inv => ?_
      refine bump_eq (i := i.toNat + 2) (by omega) 2 _ inv fun lo hi inv => ?_
      refine bump_eq (i := i.toNat + 3) (by omega) 3 _ inv fun lo hi inv => ?_
      refine bump_eq (i := i.toNat + 4) (by omega) 0 _ inv fun lo hi inv => ?_
      refine bump_eq (i := i.toNat + 5) (by omega) 1 _ inv fun lo hi inv => ?_
      refine bump_eq (i := i.toNat + 6) (by omega) 2 _ inv fun lo hi inv => ?_
      refine bump_eq (i := i.toNat + 7) (by omega) 3 _ inv fun lo hi inv => ?_
      exact ih _ lo hi (by omega) (by omega) (by rw [e8]; exact inv)
    · exact tallyTail_eq hfin i lo hi hle inv

@[inline] def lowZero : Low := ⟨⟨Array.replicate 1024 0⟩, by simp [ByteArray.size]⟩
@[inline] def highZero : High := ⟨Array.replicate 256 0, by simp⟩

/-- One pass over the data, then one table look-up per bucket. The size test succeeds on every real array. -/
@[inline] def tally {β : Type} (k : UInt8 → UInt8) (q : β → UInt8) (w : UInt32) (init : β → UInt32) (a : ByteArray)
    (xs : Array β) : Array UInt32 :=
  if h : a.usize.toNat = a.size then
    tallyLoop k a (fun lo hi => xs.map fun b => init b + w * val lo hi (q b).toNat (q b).toNat_lt) a.usize h 0
      lowZero highZero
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
    refine tallyLoop_eq ?_ _ 0 _ _ (Nat.le_refl _) (by simp) ?_
    · intro lo hi inv
      congr 1; funext b
      rw [inv, UInt8.ofNat_toNat]
    · intro b hb
      simp [val, lowZero, highZero, cnt, ByteArray.getElem_eq_getElem_data]
  · congr 1; funext b; exact unfold₁ b

end LeanNative.Rules.Buckets
