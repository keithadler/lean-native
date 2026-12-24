import LeanNative.Roadmap.Loop.MaxSubMath

/-! # Largest contiguous sum by segments: exact integers, then 32-bit lanes that check themselves -/

namespace MaxSub

/-- Element `i` as an integer, 0 outside. -/
def el (a : Array Int32) (i : Nat) : Int := (val a i).toInt

/-! ## The summary of a segment -/

/-- Sum, best prefix, best suffix and best part of the first `m` elements of `f` (0 for empty). -/
@[ext] structure Sm where
  su : Int
  pr : Int
  sf : Int
  be : Int

def sm (f : Nat → Int) : Nat → Sm
  | 0 => ⟨0, 0, 0, 0⟩
  | m + 1 =>
    let r := sm f m
    let su := r.su + f m
    let sf := max 0 (r.sf + f m)
    ⟨su, max r.pr su, sf, max r.be sf⟩

/-- The scan on integers. -/
def kad (f : Nat → Int) : Nat → Int × Int
  | 0 => (0, 0)
  | k + 1 =>
    let s := max 0 ((kad f k).1 + f k)
    (s, max (kad f k).2 s)

theorem kad_ge (f : Nat → Int) : ∀ k, 0 ≤ (kad f k).1 ∧ (kad f k).1 ≤ (kad f k).2
  | 0 => by simp [kad]
  | k + 1 => by have := kad_ge f k; simp only [kad]; omega

/-- **Join.** The scan over a segment is one step with its summary. -/
theorem kad_join (f : Nat → Int) (p : Nat) : ∀ m,
    (kad f (p + m)).1 = max (sm (fun i => f (p + i)) m).sf ((kad f p).1 + (sm (fun i => f (p + i)) m).su) ∧
    (kad f (p + m)).2 = max (kad f p).2
      (max (sm (fun i => f (p + i)) m).be ((kad f p).1 + (sm (fun i => f (p + i)) m).pr))
  | 0 => by have := kad_ge f p; simp only [sm, Nat.add_zero]; omega
  | m + 1 => by
    obtain ⟨h1, h2⟩ := kad_join f p m
    rw [show p + (m + 1) = p + m + 1 from rfl]
    simp only [kad, sm, h1, h2]
    omega

/-- Elements of size at most `B` keep every entry of the summary small. -/
theorem sm_bound {f : Nat → Int} {B : Int} (h0 : 0 ≤ B) : ∀ m, (∀ i, i < m → -B ≤ f i ∧ f i ≤ B) →
    -(m * B) ≤ (sm f m).su ∧ (sm f m).su ≤ m * B ∧ 0 ≤ (sm f m).pr ∧ (sm f m).pr ≤ m * B ∧
      0 ≤ (sm f m).sf ∧ (sm f m).sf ≤ m * B ∧ 0 ≤ (sm f m).be ∧ (sm f m).be ≤ m * B
  | 0, _ => by simp [sm]
  | m + 1, h => by
    have ih := sm_bound h0 m fun i hi => h i (by omega)
    have h1 := h m (by omega)
    have e : ((m + 1 : Nat) : Int) * B = m * B + B := by
      rw [Int.natCast_succ, Int.add_mul, Int.one_mul]
    simp only [sm, e]
    omega

/-! ## The scan in `Int64` is exact for at most `2 ^ 32` elements -/

theorem ite_max {x y : Int64} : (if x < y then y else x).toInt = max x.toInt y.toInt := by
  by_cases c : x < y
  · rw [ite_eq_left c]; have := Int64.lt_iff_toInt_lt.1 c; omega
  · rw [ite_eq_right c]; have : ¬x.toInt < y.toInt := fun h => c (Int64.lt_iff_toInt_lt.2 h); omega

theorem el_range (a : Array Int32) (i : Nat) : -2147483648 ≤ el a i ∧ el a i ≤ 2147483647 := by
  have h1 := (val a i).le_toInt
  have h2 := (val a i).toInt_lt
  unfold el; omega

theorem kad_le (a : Array Int32) : ∀ k,
    (kad (el a) k).1 ≤ 2147483647 * (k : Int) ∧ (kad (el a) k).2 ≤ 2147483647 * (k : Int)
  | 0 => by simp [kad]
  | k + 1 => by have := kad_le a k; have := el_range a k; simp only [kad]; omega

theorem scan_kad (a : Array Int32) : ∀ k, k ≤ 2 ^ 32 →
    (scan a k).1.toInt = (kad (el a) k).1 ∧ (scan a k).2.toInt = (kad (el a) k).2
  | 0, _ => ⟨rfl, rfl⟩
  | k + 1, hk => by
    obtain ⟨h1, h2⟩ := scan_kad a k (by omega)
    have b1 := kad_le a k
    have b2 := kad_ge (el a) k
    have b3 := el_range a k
    have e : (val a k).toInt64.toInt = el a k := Int32.toInt_toInt64 _
    have z : (0 : Int64).toInt = 0 := rfl
    have hs : ((scan a k).1 + (val a k).toInt64).toInt = (kad (el a) k).1 + el a k := by
      rw [toInt_add_fits] <;> omega
    simp only [scan, kad, ite_max, hs, h2, z, and_self]

/-! ## One lane

`LaneOk f m r M`: if the bits `M` show that all elements were small, the four words `r` are the
summary of the first `m` elements. -/

structure Ln where
  su : BitVec 32
  pr : BitVec 32
  sf : BitVec 32
  be : BitVec 32

def LaneOk (f : Nat → Int) (m : Nat) (r : Ln) (M : BitVec 32) : Prop :=
  M.toNat < 2 ^ 18 → (∀ i, i < m → -2 ^ 17 ≤ f i ∧ f i ≤ 2 ^ 17) ∧ r.su.toInt = (sm f m).su ∧
    r.pr.toInt = (sm f m).pr ∧ r.sf.toInt = (sm f m).sf ∧ r.be.toInt = (sm f m).be

/-- The larger of `x` and 0, without a comparison. -/
def relu32 (x : BitVec 32) : BitVec 32 := x &&& (x.sshiftRight 31 ^^^ BitVec.ofNat 32 (2 ^ 32 - 1))

theorem relu32_eq (x : BitVec 32) : relu32 x = if x.msb then 0#32 else x := by
  have o : BitVec.ofNat 32 (2 ^ 32 - 1) = BitVec.allOnes 32 := rfl
  have e : x.sshiftRight 31 = if x.msb then BitVec.allOnes 32 else 0#32 := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    have h3 : (if 31 + i < 32 then x.getLsbD (31 + i) else x.msb) = x.msb := by
      by_cases h : 31 + i < 32
      · obtain rfl : i = 0 := by omega
        rfl
      · exact ite_eq_right h
    have h1 : decide (32 ≤ i) = false := decide_eq_false (by omega)
    rw [BitVec.getLsbD_sshiftRight, h1, h3]
    cases x.msb
    · simp
    · simp only [ite_true, BitVec.getLsbD_allOnes, hi]; rfl
  unfold relu32
  rw [e, o]
  cases x.msb
  · show x &&& (0#32 ^^^ BitVec.allOnes 32) = x
    rw [BitVec.zero_xor, BitVec.and_allOnes]
  · show x &&& (BitVec.allOnes 32 ^^^ BitVec.allOnes 32) = 0#32
    rw [BitVec.xor_self, BitVec.and_zero]

theorem relu32_toInt (x : BitVec 32) : (relu32 x).toInt = max 0 x.toInt := by
  have h := BitVec.msb_eq_toInt (x := x)
  rw [relu32_eq, h]
  by_cases c : x.toInt < 0
  · rw [decide_eq_true c]; show (0 : Int) = _; omega
  · rw [decide_eq_false c]; show x.toInt = _; omega

/-- The larger of `a` and `b`, if `a - b` does not wrap around. -/
def smax32 (a b : BitVec 32) : BitVec 32 := b + relu32 (a - b)

theorem smax32_toInt {a b : BitVec 32} (h1 : -2 ^ 31 ≤ a.toInt - b.toInt) (h2 : a.toInt - b.toInt < 2 ^ 31) :
    (smax32 a b).toInt = max a.toInt b.toInt := by
  have e : (a - b).toInt = a.toInt - b.toInt := by
    rw [BitVec.toInt_sub]; exact Int.bmod_eq_of_le (by omega) (by omega)
  have ha := a.toInt_lt
  have ha' := a.le_toInt
  have hb := b.toInt_lt
  have hb' := b.le_toInt
  unfold smax32
  rw [BitVec.toInt_add, relu32_toInt, e, Int.bmod_eq_of_le (by omega) (by omega)]
  omega

def Ln.step (r : Ln) (v : BitVec 32) : Ln :=
  ⟨r.su + v, smax32 r.pr (r.su + v), relu32 (r.sf + v), smax32 r.be (relu32 (r.sf + v))⟩

theorem laneOk_zero (f : Nat → Int) (M : BitVec 32) : LaneOk f 0 ⟨0#32, 0#32, 0#32, 0#32⟩ M := fun _ =>
  ⟨fun i h => by omega, rfl, rfl, rfl, rfl⟩

theorem or_small {x y : BitVec 32} (h : (x ||| y).toNat < 2 ^ 18) :
    x.toNat < 2 ^ 18 ∧ y.toNat < 2 ^ 18 := by
  rw [BitVec.toNat_or] at h
  have h1 := Nat.left_le_or (n := x.toNat) (m := y.toNat)
  have h2 := Nat.right_le_or (n := x.toNat) (m := y.toNat)
  omega

theorem small_of_bits {v : BitVec 32} (h : (v + BitVec.ofNat 32 (2 ^ 17)).toNat < 2 ^ 18) :
    -2 ^ 17 ≤ v.toInt ∧ v.toInt ≤ 2 ^ 17 := by
  rw [BitVec.toNat_add, BitVec.toNat_ofNat] at h
  rw [BitVec.toInt_eq_toNat_cond]
  have := v.isLt
  split <;> omega

theorem add32 {x y : BitVec 32} (h1 : -2 ^ 31 ≤ x.toInt + y.toInt) (h2 : x.toInt + y.toInt < 2 ^ 31) :
    (x + y).toInt = x.toInt + y.toInt := by
  rw [BitVec.toInt_add]; exact Int.bmod_eq_of_le (by omega) (by omega)

theorem LaneOk.step {f : Nat → Int} {m : Nat} {r : Ln} {M v : BitVec 32} (h : LaneOk f m r M)
    (hm : m < 8128) (hv : v.toInt = f m) :
    LaneOk f (m + 1) (r.step v) (M ||| (v + BitVec.ofNat 32 (2 ^ 17))) := by
  intro hM
  obtain ⟨m1, m2⟩ := or_small hM
  obtain ⟨h0, h1, h2, h3, h4⟩ := h m1
  have b := small_of_bits m2
  have hb := sm_bound (B := 2 ^ 17) (by omega) m h0
  have z : (0#32).toInt = 0 := rfl
  have e1 : (r.su + v).toInt = (sm f m).su + f m := by rw [add32] <;> omega
  have e3 : (r.sf + v).toInt = (sm f m).sf + f m := by rw [add32] <;> omega
  refine ⟨fun i hi => ?_, e1, ?_, ?_, ?_⟩
  · by_cases e : i = m
    · subst e; omega
    · exact h0 i (by omega)
  · show (smax32 r.pr (r.su + v)).toInt = _
    rw [smax32_toInt (by omega) (by omega), e1, h2]; rfl
  · show (relu32 (r.sf + v)).toInt = _
    rw [relu32_toInt, e3]; rfl
  · show (smax32 r.be (relu32 (r.sf + v))).toInt = _
    rw [smax32_toInt (by rw [relu32_toInt]; omega) (by rw [relu32_toInt]; omega), relu32_toInt, e3, h4]; rfl

/-! ## Joining a lane to the scan -/

/-- The scan state after a segment, from the state before it and the words of its lane. -/
def Ln.join (r : Ln) (s z : Int64) : Int64 × Int64 :=
  let w (x : BitVec 32) : Int64 := (Int32.ofBitVec x).toInt64
  let u := s + w r.pr
  let q := if w r.be < u then u else w r.be
  let t := s + w r.su
  (if w r.sf < t then t else w r.sf, if z < q then q else z)

theorem join_eq {a : Array Int32} {p m : Nat} {r : Ln} {M : BitVec 32}
    (h : LaneOk (fun i => el a (p + i)) m r M) (hM : M.toNat < 2 ^ 18) (hm : m ≤ 8128)
    (hp : p + m ≤ 2 ^ 32) : r.join (scan a p).1 (scan a p).2 = scan a (p + m) := by
  obtain ⟨h0, h1, h2, h3, h4⟩ := h hM
  have hb := sm_bound (B := 2 ^ 17) (by omega) m h0
  obtain ⟨s1, s2⟩ := scan_kad a p (by omega)
  obtain ⟨t1, t2⟩ := scan_kad a (p + m) hp
  obtain ⟨j1, j2⟩ := kad_join (el a) p m
  have b1 := kad_le a p
  have b2 := kad_ge (el a) p
  have w : ∀ x : BitVec 32, (Int32.ofBitVec x).toInt64.toInt = x.toInt := fun x =>
    Int32.toInt_toInt64 _
  have e1 : ((scan a p).1 + (Int32.ofBitVec r.su).toInt64).toInt = (scan a p).1.toInt + r.su.toInt := by
    rw [toInt_add_fits] <;> rw [w] <;> omega
  have e2 : ((scan a p).1 + (Int32.ofBitVec r.pr).toInt64).toInt = (scan a p).1.toInt + r.pr.toInt := by
    rw [toInt_add_fits] <;> rw [w] <;> omega
  apply Prod.ext
  · apply Int64.toInt_inj.1
    simp only [Ln.join, ite_max, e1, w]
    omega
  · apply Int64.toInt_inj.1
    simp only [Ln.join, ite_max, e2, w]
    omega

end MaxSub
