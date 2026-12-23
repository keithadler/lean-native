import Std
namespace Walsh
abbrev Input := Array UInt32
abbrev Output := Array UInt32

/-- Parity of the set bits of `x`. -/
def parity (x : UInt64) : Bool :=
  let x := x ^^^ (x >>> 32)
  let x := x ^^^ (x >>> 16)
  let x := x ^^^ (x >>> 8)
  let x := x ^^^ (x >>> 4)
  let x := x ^^^ (x >>> 2)
  let x := x ^^^ (x >>> 1)
  x &&& 1 == 1

def walshHadamard (a : Array UInt32) : Array UInt32 :=
  a.size.fold (fun i _ out =>
    out.push (a.size.fold (fun j _ acc =>
      if parity (i.toUInt64 &&& j.toUInt64) then acc - a[j] else acc + a[j]) 0))
    (Array.emptyWithCapacity a.size)

def run (a : Input) : Output := walshHadamard a

def sign (i j : Nat) := parity (i.toUInt64 &&& j.toUInt64)
def val (a : Input) (i : Nat) := a[i]?.getD 0
def signed (b : Bool) (x : UInt32) := if b then -x else x
def sum (n : Nat) (f : Nat → UInt32) := n.fold (fun i _ x => x + f i) 0
def row (n i : Nat) (f : Nat → UInt32) := sum n fun j => signed (sign i j) (f j)
-- O(n log n): two disjoint recursive inputs, then a counted array build.
-- Above bit 63 the naive indices truncate, so both outputs are sums.
def butterfly : Nat → (Nat → UInt32) → Input
  | 0, f => #[f 0]
  | k+1, f =>
    let n := 2^k
    let l := butterfly k f
    let r := butterfly k (fun j => f (n+j))
    Array.ofFn fun i : Fin (n+n) =>
      if i.val < n then val l i.val + val r i.val
      else val l (i.val-n) + signed (decide (k < 64)) (val r (i.val-n))
def g (a : Input) := butterfly a.size.log2 (val a)
#eval (List.range 9).map fun k =>
  [fun i : Nat => i.toUInt32, fun _ => 0xffffffff, fun i => i.toUInt32 * 0x80000000].all fun f =>
    let a := Array.ofFn fun i : Fin (2^k) => f i.val
    run a == g a && (List.range (2^k)).all fun i => val (butterfly k f) i == row (2^k) i f
#eval (run #[1,2,3], g #[1,2,3])
#eval [0,1,31,32,63,64,65,127].map fun k => (k, sign (2^k) (2^k), decide (k < 64))

def mix (s x : UInt64) := x ^^^ (x >>> s)
theorem mix_xor (s x y : UInt64) : mix s (x ^^^ y) = mix s x ^^^ mix s y := by
  unfold mix
  rw [UInt64.shiftRight_xor, UInt64.xor_assoc, ← UInt64.xor_assoc y,
    UInt64.xor_comm y (x >>> s), UInt64.xor_assoc, UInt64.xor_assoc]
def low (x : UInt64) := x &&& 1 == 1
theorem low_bit (x : UInt64) : low x = x.toNat.testBit 0 := by
  apply Bool.eq_iff_iff.mpr
  rw [low, beq_iff_eq, ← UInt64.toNat_inj, UInt64.toNat_and, Nat.testBit_zero, decide_eq_true_eq]
  change (x.toNat &&& 1 = 1) ↔ _
  rw [Nat.and_one_is_mod]
theorem parity_xor (x y : UInt64) : parity (x ^^^ y) = (parity x ^^ parity y) := by
  let t := fun z => mix 1 (mix 2 (mix 4 (mix 8 (mix 16 (mix 32 z)))))
  change low (t (x ^^^ y)) = (low (t x) ^^ low (t y))
  simp only [t, mix_xor, low_bit, UInt64.toNat_xor, Nat.testBit_xor]

set_option maxHeartbeats 2000000 in
theorem hot64 : ∀ i : Fin 64, parity (2^i.val : Nat).toUInt64 = true := by decide +kernel

theorem hot (k : Nat) : parity (2^k : Nat).toUInt64 = decide (k < 64) := by
  by_cases h : k < 64
  · exact (hot64 ⟨k,h⟩).trans (decide_eq_true h).symm
  have z : (2^k : Nat).toUInt64 = 0 := by
    apply UInt64.toNat_inj.mp
    exact Nat.mod_eq_zero_of_dvd (Nat.pow_dvd_pow 2 (by omega : 64 ≤ k))
  rw [z, decide_eq_false h]; rfl

def idx (k : Nat) (b : Bool) (x : Nat) := if b then 2^k+x else x
theorem idxBit (k i x : Nat) (b : Bool) (hx : x < 2^k) :
    (idx k b x).testBit i = (x.testBit i ^^ (b && decide (k=i))) := by
  cases b with
  | false => simp [idx]
  | true =>
    rcases Nat.lt_trichotomy i k with h|h|h
    · simp [idx, Nat.testBit_two_pow_add_gt h, Nat.ne_of_gt h]
    · subst i; simp [idx, Nat.testBit_two_pow_add_eq]
    · have lt := Nat.pow_le_pow_right (n := 2) (by decide) (show k+1 ≤ i by omega)
      rw [Nat.two_pow_succ] at lt
      simp [idx, Nat.testBit_lt_two_pow (by omega : 2^k+x < 2^i),
        Nat.testBit_lt_two_pow (by omega : x < 2^i), Nat.ne_of_lt h]

theorem quadrant (k i j : Nat) (a b : Bool) (hi : i < 2^k) (hj : j < 2^k) :
    sign (idx k a i) (idx k b j) = (sign i j ^^ (a && b && decide (k < 64))) := by
  have e : (idx k a i).toUInt64 &&& (idx k b j).toUInt64 =
      (i.toUInt64 &&& j.toUInt64) ^^^ (if a && b then (2^k : Nat).toUInt64 else 0) := by
    apply UInt64.toNat_inj.mp
    apply Nat.eq_of_testBit_eq
    intro t
    cases a <;> cases b <;>
      simp only [Bool.and_true, Bool.false_and, Bool.false_eq_true, ite_false, ite_true,
        UInt64.toNat_and, UInt64.toNat_xor, Nat.toUInt64, UInt64.toNat_ofNat',
        Nat.testBit_and, Nat.testBit_xor, Nat.testBit_mod_two_pow, idxBit _ _ _ _ hi,
        idxBit _ _ _ _ hj, Nat.testBit_two_pow] <;>
      by_cases h : k = t
    all_goals first | subst t; simp [Nat.testBit_lt_two_pow hi, Nat.testBit_lt_two_pow hj] | simp [h]
  unfold sign
  rw [e, parity_xor]
  cases a <;> cases b <;> simp [hot, show parity 0 = false by rfl]

theorem sum_next (n : Nat) (f : Nat → UInt32) : sum (n+1) f = sum n f + f n := by
  simp only [sum, Nat.fold_succ]
theorem sum_split (n : Nat) (f : Nat → UInt32) :
    sum (n+n) f = sum n f + sum n (fun j => f (n+j)) := by
  suffices ∀ m, sum (n+m) f = sum n f + sum m (fun j => f (n+j)) from this n
  intro m
  induction m with
  | zero => simp [sum]
  | succ m ih => rw [← Nat.add_assoc, sum_next, ih, sum_next, UInt32.add_assoc]
theorem sum_congr {n : Nat} {f g : Nat → UInt32} (h : ∀ i, i < n → f i = g i) : sum n f = sum n g := by
  induction n with
  | zero => rfl
  | succ n ih => rw [sum_next, sum_next, ih (fun i hi => h i (by omega)), h n (by omega)]
theorem signed_sum (n : Nat) (b : Bool) (f : Nat → UInt32) :
    signed b (sum n f) = sum n (fun i => signed b (f i)) := by
  induction n with
  | zero => cases b <;> simp [signed, sum]
  | succ n ih =>
    rw [sum_next, sum_next, ← ih]
    cases b <;> simp [signed, UInt32.neg_add, UInt32.sub_eq_add_neg]

theorem splitRow (k i : Nat) (b : Bool) (hi : i < 2^k) (f : Nat → UInt32) :
    row (2^(k+1)) (idx k b i) f = row (2^k) i f +
      signed (b && decide (k < 64)) (row (2^k) i (fun j => f (2^k+j))) := by
  unfold row
  rw [Nat.two_pow_succ, sum_split, signed_sum]
  congr 1
  · apply sum_congr; intro j hj
    have h := quadrant k i j b false hi hj
    simp only [show idx k false j = j by rfl, Bool.and_false, Bool.false_and, Bool.xor_false] at h
    rw [h]
  · apply sum_congr; intro j hj
    have h := quadrant k i j b true hi hj
    rw [show idx k true j = 2^k+j by rfl, Bool.and_true] at h
    rw [h]
    cases sign i j <;> cases (b && decide (k < 64)) <;> simp [signed]

theorem size (k : Nat) (f : Nat → UInt32) : (butterfly k f).size = 2^k := by
  cases k <;> simp [butterfly, Nat.two_pow_succ]
theorem fast (k : Nat) (f : Nat → UInt32) (i : Nat) (hi : i < 2^k) :
    val (butterfly k f) i = row (2^k) i f := by
  induction k generalizing f i with
  | zero =>
    have : i = 0 := by simp at hi; omega
    subst i
    change f 0 = 0 + f 0
    rw [UInt32.zero_add]
  | succ k ih =>
    unfold val
    rw [Array.getElem?_eq_getElem (by rw [size]; exact hi), Option.getD_some]
    simp only [butterfly, Array.getElem_ofFn]
    rw [Nat.two_pow_succ] at hi
    split
    · rename_i h
      rw [ih _ i h, ih _ i h]
      exact (splitRow k i false h f).symm
    · rename_i h
      have lt : i-2^k < 2^k := by omega
      rw [ih _ _ lt, ih _ _ lt]
      have e := splitRow k (i-2^k) true lt f
      rw [show idx k true (i-2^k) = i by simp [idx]; omega, Bool.true_and] at e
      exact e.symm

def build (n : Nat) (f : Nat → UInt32) : Input :=
  n.fold (fun i _ a => a.push (f i)) #[]
theorem build_size (n : Nat) (f : Nat → UInt32) : (build n f).size = n := by
  induction n with
  | zero => rfl
  | succ n ih => unfold build at *; rw [Nat.fold_succ, Array.size_push, ih]
theorem build_val (n : Nat) (f : Nat → UInt32) (i : Nat) (hi : i < n) : val (build n f) i = f i := by
  induction n with
  | zero => omega
  | succ n ih =>
    have e : build (n+1) f = (build n f).push (f n) := by simp only [build, Nat.fold_succ]
    rw [e]
    by_cases h : i < n
    · have lt : i < (build n f).size := by rwa [build_size]
      specialize ih h
      simp [val, Array.getElem?_eq_getElem lt, Array.getElem_push_lt lt, show i < (build n f).size + 1 by omega] at ih ⊢
      exact ih
    · have : i = (build n f).size := by rw [build_size]; omega
      rw [this]; simp [val]; rw [build_size]

theorem naive (a : Input) : run a = build a.size (fun i => row a.size i (val a)) := by
  unfold run walshHadamard build
  rw [Array.emptyWithCapacity_eq]
  apply congrArg (fun f => a.size.fold f (#[] : Input))
  funext i _ out
  apply congrArg out.push
  unfold row sum
  apply congrArg (fun f => a.size.fold f (0 : UInt32))
  funext j hj x
  simp only [signed, sign, val, Array.getElem?_eq_getElem hj, Option.getD_some]
  split <;> simp [UInt32.sub_eq_add_neg]

theorem general (k : Nat) (f : Nat → UInt32) :
    build (2^k) (fun i => row (2^k) i f) = butterfly k f := by
  apply Array.ext (by rw [build_size, size])
  intro i h h'
  have lt : i < 2^k := by rwa [size] at h'
  have e := (build_val _ (fun j => row (2^k) j f) i lt).trans (fast k f i lt).symm
  simpa only [val, Array.getElem?_eq_getElem h, Array.getElem?_eq_getElem h', Option.getD_some] using e

theorem correct (a : Input) : run a = if 2^a.size.log2 = a.size then g a else run a := by
  split
  · rename_i h
    rw [naive, g, ← general, h]
  · rfl
theorem ramp (k : Nat) : build (2^k) (fun i => row (2^k) i Nat.toUInt32) = butterfly k Nat.toUInt32 := general _ _
theorem full (k : Nat) : build (2^k) (fun i => row (2^k) i (fun _ => 0xffffffff)) =
    butterfly k (fun _ => 0xffffffff) := general _ _
#print axioms general
#print axioms correct
#print axioms ramp
#print axioms full
end Walsh

namespace Walsh
abbrev Buf (n : Nat) := Vector UInt32 n
variable {n : Nat}

@[inline] def store (a : Buf n) (i : USize) (x : UInt32) (h : i.toNat < n) : Buf n :=
  ⟨a.toArray.uset i x (by rwa [a.size_toArray]), by simp [Array.uset]⟩

@[inline] def pairAt (sub : Bool) (l r : USize) (hl : l.toNat < n) (hr : r.toNat < n)
    (a : Buf n) : Buf n :=
  let x := a.uget l hl
  let y := a.uget r hr
  store (store a l (x+y) hl) r (x + signed sub y) hr

private theorem index_ok (x i : Nat) (h : x+i < USize.size) :
    (x.toUSize + i.toUSize).toNat = x+i := by
  rw [USize.toNat_add]
  change (x % USize.size + i % USize.size) % USize.size = _
  rw [Nat.mod_eq_of_lt (by omega : x < USize.size), Nat.mod_eq_of_lt (by omega : i < USize.size), Nat.mod_eq_of_lt h]

def stripe (hn : n ≤ USize.size) (sub : Bool) (o d t : Nat) (ht : t ≤ d)
    (h : o+d+d ≤ n) (a : Buf n) : Buf n :=
  t.fold (fun i hi => pairAt sub (o.toUSize + i.toUSize) ((o+d).toUSize + i.toUSize)
    (by rw [index_ok _ _ (by omega)]; omega) (by rw [index_ok _ _ (by omega)]; omega)) a

def level (hn : n ≤ USize.size) (sub : Bool) (d b : Nat) (h : b*(d+d) ≤ n) (a : Buf n) :=
  b.fold (fun j hj => stripe hn sub (j*(d+d)) d d (Nat.le_refl _) (by
    have H := Nat.le_trans (Nat.mul_le_mul_right (d+d) hj) h
    rwa [Nat.succ_mul, ← Nat.add_assoc] at H)) a

def stages (hn : n ≤ USize.size) : (k b : Nat) → b*2^k ≤ n → Buf n → Buf n
  | 0, _, _, a => a
  | k+1, b, h, a =>
    level hn (decide (k < 64)) (2^k) b (by rwa [← Nat.two_pow_succ])
      (stages hn k (b+b) (by rwa [Nat.add_mul, ← Nat.mul_add, ← Nat.two_pow_succ]) a)

def g2 (a : Input) :=
  if h : a.size ≤ USize.size ∧ 2^a.size.log2 = a.size then
    (stages h.1 a.size.log2 1 (by simp [h.2]) ⟨a,rfl⟩).toArray
  else g a

#eval (List.range 9).map fun k => [Nat.toUInt32,fun _ => 0xffffffff,fun i => i.toUInt32 * 0x80000000].all fun f =>
  let a := build (2^k) f
  g2 a == g a && g2 a == run a
#eval (run #[1,2,3], g2 #[1,2,3])
end Walsh

namespace Walsh
variable {n : Nat} (hn : n ≤ USize.size) (s : Bool)
def atV (a : Buf n) := val a.toArray
theorem readV (a : Buf n) (i : USize) (h : i.toNat < n) : a.uget i h = atV a i.toNat := by
  unfold atV val
  rw [Array.getElem?_eq_getElem (by rwa [a.size_toArray]), Option.getD_some]; rfl
theorem writeV (a : Buf n) (i : USize) (v : UInt32) (h : i.toNat < n) (j : Nat) :
    atV (store a i v h) j = if i.toNat = j then v else atV a j := by
  by_cases e : i.toNat = j <;> simp [atV,val,store,Array.uset,e]

include hn in
theorem stripe_read (o d t : Nat) (ht : t ≤ d) (h : o+d+d ≤ n) (a : Buf n) (j : Nat) :
    atV (stripe hn s o d t ht h a) j =
    if o ≤ j ∧ j < o+t then atV a j + atV a (j+d)
    else if o+d ≤ j ∧ j < o+d+t then atV a (j-d) + signed s (atV a j)
    else atV a j := by
  induction t generalizing j with
  | zero => simp [stripe]; repeat' first | rfl | omega | split
  | succ t ih =>
    specialize ih (by omega)
    unfold stripe at *
    rw [Nat.fold_succ]
    simp only [pairAt, writeV, readV, index_ok o t (by omega), index_ok (o+d) t (by omega)]
    rw [ih (o+t), ih (o+d+t), ih j]
    simp only [ite_eq_right (by omega : ¬ (o ≤ o+t ∧ o+t < o+t)), ite_eq_right (by omega : ¬ (o+d ≤ o+t ∧ o+t < o+d+t)),
      ite_eq_right (by omega : ¬ (o ≤ o+d+t ∧ o+d+t < o+t)), ite_eq_right (by omega : ¬ (o+d ≤ o+d+t ∧ o+d+t < o+d+t))]
    split
    · rename_i e; subst j
      simp [show ¬ o+d+t < o+(t+1) by omega, show o+d+t-d = o+t by omega]
    · split
      · rename_i e; subst j
        rw [ite_eq_left (by omega), show o+t+d = o+d+t by omega]
      · repeat' first | rfl | omega | split

theorem level_after (d b : Nat) (h : b*(d+d) ≤ n) (a : Buf n) (j : Nat) (hj : b*(d+d) ≤ j) :
    atV (level hn s d b h a) j = atV a j := by
  induction b with
  | zero => rfl
  | succ b ih =>
    unfold level at *
    rw [Nat.fold_succ, stripe_read]
    rw [Nat.succ_mul] at hj h
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ih (by omega) (by omega)]

theorem level_read (d b : Nat) (h : b*(d+d) ≤ n) (a : Buf n) (q i : Nat) (hq : q < b) (hi : i < d+d) :
    atV (level hn s d b h a) (q*(d+d)+i) =
    if i < d then atV a (q*(d+d)+i) + atV a (q*(d+d)+d+i)
    else atV a (q*(d+d)+(i-d)) + signed s (atV a (q*(d+d)+i)) := by
  induction b with
  | zero => omega
  | succ b ih =>
    have hb : b*(d+d) ≤ n := by rw [Nat.succ_mul] at h; omega
    have e : level hn s d (b+1) h a = stripe hn s (b*(d+d)) d d (by omega)
        (by rw [Nat.succ_mul] at h; omega) (level hn s d b hb a) := by simp only [level,Nat.fold_succ]
    rw [e, stripe_read]
    by_cases eq : q = b
    · subst q
      split
      · rw [ite_eq_left (by omega), level_after _ _ _ _ _ _ _ (by omega), level_after _ _ _ _ _ _ _ (by omega),
          show b*(d+d)+i+d = b*(d+d)+d+i by omega]
      · rw [ite_eq_left (by omega), ite_eq_right (by omega), level_after _ _ _ _ _ _ _ (by omega),
          level_after _ _ _ _ _ _ _ (by omega), show b*(d+d)+i-d = b*(d+d)+(i-d) by omega]
    · have lt := Nat.mul_le_mul_right (d+d) (show q+1 ≤ b by omega)
      rw [Nat.succ_mul] at lt
      rw [ite_eq_right (by omega), ite_eq_right (by omega), ih hb (by omega)]
theorem stages_read (k b : Nat) (h : b*2^k ≤ n) (a : Buf n) (q i : Nat) (hq : q < b) (hi : i < 2^k)
    (f : Nat → UInt32) (hf : ∀ j, j < 2^k → atV a (q*2^k+j) = f j) :
    atV (stages hn k b h a) (q*2^k+i) = val (butterfly k f) i := by
  induction k generalizing b q i f with
  | zero =>
    have : i = 0 := by simp at hi; omega
    subst i; exact hf 0 hi
  | succ k ih =>
    have H : (b+b)*2^k ≤ n := by rwa [Nat.add_mul, ← Nat.mul_add, ← Nat.two_pow_succ]
    have first (j : Nat) (hj : j < 2^k) :
        atV (stages hn k (b+b) H a) (q*(2^k+2^k)+j) = val (butterfly k f) j := by
      rw [Nat.mul_add, ← Nat.add_mul]
      apply ih _ H (q+q) j (by omega) hj
      intro t ht; rw [Nat.add_mul, ← Nat.mul_add, ← Nat.two_pow_succ]
      apply hf; rw [Nat.two_pow_succ]; omega
    have second (j : Nat) (hj : j < 2^k) :
        atV (stages hn k (b+b) H a) (q*(2^k+2^k)+2^k+j) = val (butterfly k (fun t => f (2^k+t))) j := by
      rw [Nat.mul_add, ← Nat.add_mul, ← Nat.succ_mul]
      apply ih _ H (q+q+1) j (by omega) hj
      intro t ht; rw [Nat.succ_mul, Nat.add_mul, ← Nat.mul_add, ← Nat.two_pow_succ, Nat.add_assoc]
      apply hf; rw [Nat.two_pow_succ]; omega
    rw [Nat.two_pow_succ] at hi
    rw [stages, Nat.two_pow_succ]
    rw [level_read _ _ _ _ _ _ q i hq hi]
    conv => rhs; unfold val; rw [Array.getElem?_eq_getElem (by rw [size,Nat.two_pow_succ]; exact hi), Option.getD_some]; simp only [butterfly, Array.getElem_ofFn]
    split
    · rename_i e; rw [first i e, second i e]
    · rename_i e
      rw [first _ (by omega), ← second (i-2^k) (by omega), show q*(2^k+2^k)+2^k+(i-2^k) = q*(2^k+2^k)+i by omega]

theorem g2_eq_g (a : Input) : g2 a = g a := by
  unfold g2
  split
  · rename_i h
    apply Array.ext (by rw [Vector.size_toArray,g,size,h.2])
    intro i hi hj
    have lt := hj
    rw [g,size] at lt
    have e := stages_read h.1 a.size.log2 1 (by simp [h.2]) ⟨a,rfl⟩ 0 i (by decide) lt (val a)
      (by intro j _; simp [atV])
    simp only [Nat.zero_mul, Nat.zero_add,atV] at e
    unfold g at hj ⊢
    simpa only [val,Array.getElem?_eq_getElem hi,Array.getElem?_eq_getElem hj,Option.getD_some] using e
  · rfl
theorem correct2 (a : Input) : run a = if 2^a.size.log2 = a.size then g2 a else run a := by
  rw [g2_eq_g]; exact correct a
#print axioms stages_read
#print axioms g2_eq_g
#print axioms correct2
end Walsh
