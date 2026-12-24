/-!
# Loops over word arrays (`LeanNative.Dataflow.LoopLib`)

Machine-word loops equal to `Array.filter`/`Array.map` chains and to reduction nests, each with its
theorem. `ArrayLoops` elaborates this file next to the program, instantiates it with the matched
element functions, bounds and strides, and Lean compiles the result. Imports nothing beyond `Init`.
-/

namespace LeanNative.LoopLib

theorem toNat_add {x y : USize} (h : x.toNat + y.toNat < 2 ^ 32) : (x + y).toNat = x.toNat + y.toNat := by
  rw [USize.toNat_add]; apply Nat.mod_eq_of_lt; have := USize.le_size; simp only [USize.size] at this; omega

theorem toNat_mul {x y : USize} (h : x.toNat * y.toNat < 2 ^ 32) : (x * y).toNat = x.toNat * y.toNat := by
  rw [USize.toNat_mul]; apply Nat.mod_eq_of_lt; have := USize.le_size; simp only [USize.size] at this; omega

theorem toNat_ofNat {n : Nat} (h : n < 2 ^ 32) : n.toUSize.toNat = n := by
  apply USize.toNat_ofNat_of_lt'; have := USize.le_size; omega

theorem succ_toNat {k n : USize} (h : k < n) : (k + 1).toNat = k.toNat + 1 := by
  have h1 := USize.lt_iff_toNat_lt.mp h
  have h2 := USize.toNat_lt_size n
  have h3 := USize.le_size
  have h4 : (1 : USize).toNat = 1 := by simp
  rw [USize.toNat_add, h4]; exact Nat.mod_eq_of_lt (show k.toNat + 1 < USize.size by omega)

theorem lt_size {α} {a : Array α} {i : USize} (h : i < a.usize) : i.toNat < a.size := by
  have := USize.lt_iff_toNat_lt.mp h
  exact Nat.lt_of_lt_of_le this (by simp [Array.usize, Nat.mod_le])

/-! ## Filter and map -/

/-- Every element is written at the cursor `k`; the cursor moves when the element is kept. -/
@[specialize] def chainGo (p : UInt32 → Bool) (f : UInt32 → UInt32) (a : Array UInt32) (i k : USize)
    (out : Array UInt32) : Array UInt32 :=
  if h : i < a.usize then
    let x := a.uget i (lt_size h)
    let y := f x
    let k' := if p x then k + 1 else k
    if hk : k < out.usize then chainGo p f a (i + 1) k' (out.uset k y (lt_size hk)) else out
  else out.extract 0 k.toNat
termination_by a.usize.toNat - i.toNat
decreasing_by have := succ_toNat h; have := USize.lt_iff_toNat_lt.mp h; omega

/-- The same for arrays too long for the machine-word loop. -/
@[inline] def pushAll (p : UInt32 → Bool) (f : UInt32 → UInt32) (a : Array UInt32) : Array UInt32 :=
  a.foldl (fun out x => if p x then out.push (f x) else out) #[]

@[inline] def chain (p : UInt32 → Bool) (f : UInt32 → UInt32) (a : Array UInt32) : Array UInt32 :=
  if a.size < 2 ^ 32 then chainGo p f a 0 0 (Array.replicate a.size 0) else pushAll p f a

theorem chainGo_eq (p f) (a : Array UInt32) (hs : a.size < 2 ^ 32) (i k : USize) (out : Array UInt32)
    (ho : out.size = a.size) (hk : k.toNat ≤ i.toNat) (hi : i.toNat ≤ a.size) :
    (chainGo p f a i k out).toList = out.toList.take k.toNat ++ ((a.toList.drop i.toNat).filter p).map f := by
  have hu : a.usize.toNat = a.size := toNat_ofNat hs
  have hu' : out.usize.toNat = a.size := by rw [← ho]; exact toNat_ofNat (by omega)
  unfold chainGo
  split
  · rename_i h
    have h1 := USize.lt_iff_toNat_lt.mp h
    have hk' : k < out.usize := USize.lt_iff_toNat_lt.mpr (by omega)
    have si := succ_toNat h
    have sk := succ_toNat hk'
    simp only [hk', dite_true]
    have hd : a.toList.drop i.toNat = a[i.toNat]'(by omega) :: a.toList.drop (i.toNat + 1) := by
      rw [List.drop_eq_getElem_cons (by simp; omega)]; simp
    have ht : ∀ v, (out.toList.set k.toNat v).take (k.toNat + 1) = out.toList.take k.toNat ++ [v] := by
      intro v
      rw [List.take_succ_eq_append_getElem (by simp; omega)]
      simp [List.take_set_of_le]
    by_cases hp : p (a[i.toNat]'(by omega))
    · have := chainGo_eq p f a hs (i + 1) (k + 1) (out.uset k (f (a.uget i (lt_size h))) (lt_size hk')) (by simp [ho]) (by omega) (by omega)
      simp only [Array.uget, hp, ite_true] at this ⊢
      rw [this, hd, List.filter_cons_of_pos hp, si, sk]
      simp [Array.uset, ht]
    · have := chainGo_eq p f a hs (i + 1) k (out.uset k (f (a.uget i (lt_size h))) (lt_size hk')) (by simp [ho]) (by omega) (by omega)
      simp only [Array.uget, hp] at this ⊢
      simp only [Bool.false_eq_true, ite_false]
      rw [this, hd, List.filter_cons_of_neg hp, si]
      simp [Array.uset, List.take_set_of_le]
  · rename_i h
    have h1 : a.size ≤ i.toNat := by
      have := mt USize.lt_iff_toNat_lt.mpr h; omega
    simp [List.drop_eq_nil_of_le (as := a.toList) (by simpa using h1)]
termination_by a.usize.toNat - i.toNat
decreasing_by all_goals omega

theorem pushAll_eq (p f a) : pushAll p f a = (a.filter p).map f := by
  have h : ∀ (l : List UInt32) (out : Array UInt32),
      l.foldl (fun out x => if p x then out.push (f x) else out) out = out ++ (l.filter p).map f := by
    intro l; induction l with
    | nil => simp
    | cons x l ih =>
      intro out; rw [List.foldl_cons, ih]
      by_cases hp : p x = true
      · rw [ite_eq_left hp, List.filter_cons_of_pos hp]; simp
      · rw [ite_eq_right hp, List.filter_cons_of_neg hp]
  unfold pushAll; rw [← Array.foldl_toList, h]
  apply Array.ext'; simp

theorem chain_eq (p f a) : (a.filter p).map f = chain p f a := by
  unfold chain; split
  · rename_i h
    apply Array.toList_inj.mp
    rw [chainGo_eq p f a h 0 0 _ (by simp) (by simp) (by simp)]
    simp
  · rw [pushAll_eq]

/-! ### Map alone, in place when the array is not shared -/

@[specialize] def mapGo (f : UInt32 → UInt32) (i : USize) (a : Array UInt32) : Array UInt32 :=
  if h : i < a.usize then
    let y := f (a.uget i (lt_size h))
    mapGo f (i + 1) (a.uset i y (lt_size h))
  else a
termination_by a.usize.toNat - i.toNat
decreasing_by
  have := succ_toNat h; have := USize.lt_iff_toNat_lt.mp h
  simp only [Array.usize, Array.size_uset] at *; omega

@[inline] def mapAll (f : UInt32 → UInt32) (a : Array UInt32) : Array UInt32 :=
  if a.size < 2 ^ 32 then mapGo f 0 a else pushAll (fun _ => true) f a

theorem mapGo_eq (f) (i : USize) (a : Array UInt32) (hs : a.size < 2 ^ 32) (hi : i.toNat ≤ a.size) :
    (mapGo f i a).toList = a.toList.take i.toNat ++ (a.toList.drop i.toNat).map f := by
  have hu : a.usize.toNat = a.size := toNat_ofNat hs
  unfold mapGo
  split
  · rename_i h
    have h1 := USize.lt_iff_toNat_lt.mp h
    have si := succ_toNat h
    have := mapGo_eq f (i + 1) (a.uset i (f (a.uget i (lt_size h))) (lt_size h)) (by simpa using hs)
      (by rw [Array.size_uset, si]; omega)
    simp only at this ⊢
    rw [this, si]
    have hd : a.toList.drop i.toNat = a[i.toNat]'(by omega) :: a.toList.drop (i.toNat + 1) := by
      rw [List.drop_eq_getElem_cons (by simp; omega)]; simp
    rw [hd]
    simp only [Array.uset, Array.uget, Array.toList_set, List.map_cons]
    rw [List.take_succ_eq_append_getElem (by simp; omega), List.drop_set_of_lt (by omega)]
    simp [List.take_set_of_le]
  · rename_i h
    have h1 : a.size ≤ i.toNat := by
      have := mt USize.lt_iff_toNat_lt.mpr h; omega
    rw [List.drop_eq_nil_of_le (by simpa using h1), List.take_of_length_le (by simpa using h1)]; simp
termination_by a.size - i.toNat
decreasing_by simp only [Array.size_uset]; omega

theorem map_eq (f a) : a.map f = mapAll f a := by
  unfold mapAll; split
  · rename_i h
    apply Array.toList_inj.mp
    rw [mapGo_eq f 0 a h (by simp)]; simp
  · rw [pushAll_eq]; apply Array.ext'; simp [List.filter_eq_self.mpr]

/-! ### Normal form of a chain -/

theorem nf_source (a : Array UInt32) : a = (a.filter fun _ => true).map fun x => x := by
  apply Array.ext'
  simp [List.filter_eq_self.mpr]

theorem nf_map {e a : Array UInt32} {p f} (g : UInt32 → UInt32) (h : e = (a.filter p).map f) :
    e.map g = (a.filter p).map fun x => g (f x) := by
  subst h; simp [Function.comp_def]

theorem nf_filter {e a : Array UInt32} {p f} (q : UInt32 → Bool) (h : e = (a.filter p).map f) :
    e.filter q = (a.filter fun x => p x && q (f x)).map f := by
  subst h
  apply Array.ext'
  simp [List.filter_map, List.filter_filter, Function.comp_def, Bool.and_comm]

/-! ## Reduction nests -/

/-- `m` words given by their index. -/
@[specialize] def tabGo (g : USize → UInt32) (m t : USize) (out : Array UInt32) : Array UInt32 :=
  if h : t < m then tabGo g m (t + 1) (out.push (g t)) else out
termination_by m.toNat - t.toNat
decreasing_by have := succ_toNat h; have := USize.lt_iff_toNat_lt.mp h; omega

theorem tabGo_eq (g m t out) (ho : out.size = t.toNat) (ht : t.toNat ≤ m.toNat)
    (hv : ∀ q, q < t.toNat → out[q]? = some (g q.toUSize)) :
    (tabGo g m t out).size = m.toNat ∧ ∀ q, q < m.toNat → (tabGo g m t out)[q]? = some (g q.toUSize) := by
  unfold tabGo; split
  · rename_i h
    have h1 := USize.lt_iff_toNat_lt.mp h
    have h2 := succ_toNat h
    apply tabGo_eq g m (t + 1) (out.push (g t)) (by simp [ho, h2]) (by omega)
    intro q hq
    rw [Array.getElem?_push]; split
    · rename_i hq'; rw [hq', ho]; simp
    · exact hv q (by omega)
  · rename_i h
    have h1 : t.toNat = m.toNat := by have := mt USize.lt_iff_toNat_lt.mpr h; omega
    exact ⟨by omega, fun q hq => hv q (by omega)⟩
termination_by m.toNat - t.toNat
decreasing_by omega

/-- 16 neighbouring reductions in step: column `x` of the panel `p` belongs to accumulator `x`. -/
@[specialize] def tile (S : UInt32 → UInt32 → UInt32 → UInt32) (a p : Array UInt32) (i0 ak n : USize)
    (hA : ∀ k, k < n → (i0 + k * ak).toNat < a.size)
    (hP : ∀ k, k < n → ∀ x : USize, x.toNat < 16 → (k * 16 + x).toNat < p.size)
    (ret : UInt32 → UInt32 → UInt32 → UInt32 → UInt32 → UInt32 → UInt32 → UInt32 → UInt32 → UInt32 → UInt32 → UInt32 → UInt32 → UInt32 → UInt32 → UInt32 → Array UInt32) (k : USize) (c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13 c14 c15 : UInt32) : Array UInt32 :=
  if h : k < n then
    let v := a.uget (i0 + k * ak) (hA k h)
    let y0 := p.uget (k * 16 + 0) (hP k h 0 (by simp))
    let y1 := p.uget (k * 16 + 1) (hP k h 1 (by simp))
    let y2 := p.uget (k * 16 + 2) (hP k h 2 (by simp))
    let y3 := p.uget (k * 16 + 3) (hP k h 3 (by simp))
    let y4 := p.uget (k * 16 + 4) (hP k h 4 (by simp))
    let y5 := p.uget (k * 16 + 5) (hP k h 5 (by simp))
    let y6 := p.uget (k * 16 + 6) (hP k h 6 (by simp))
    let y7 := p.uget (k * 16 + 7) (hP k h 7 (by simp))
    let y8 := p.uget (k * 16 + 8) (hP k h 8 (by simp))
    let y9 := p.uget (k * 16 + 9) (hP k h 9 (by simp))
    let y10 := p.uget (k * 16 + 10) (hP k h 10 (by simp))
    let y11 := p.uget (k * 16 + 11) (hP k h 11 (by simp))
    let y12 := p.uget (k * 16 + 12) (hP k h 12 (by simp))
    let y13 := p.uget (k * 16 + 13) (hP k h 13 (by simp))
    let y14 := p.uget (k * 16 + 14) (hP k h 14 (by simp))
    let y15 := p.uget (k * 16 + 15) (hP k h 15 (by simp))
    tile S a p i0 ak n hA hP ret (k + 1) (S c0 v y0) (S c1 v y1) (S c2 v y2) (S c3 v y3) (S c4 v y4) (S c5 v y5) (S c6 v y6) (S c7 v y7) (S c8 v y8) (S c9 v y9) (S c10 v y10) (S c11 v y11) (S c12 v y12) (S c13 v y13) (S c14 v y14) (S c15 v y15)
  else ret c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13 c14 c15
termination_by n.toNat - k.toNat
decreasing_by have := succ_toNat h; have := USize.lt_iff_toNat_lt.mp h; omega

/-- What accumulator `x` holds after `m` steps. -/
def lane (S : UInt32 → UInt32 → UInt32 → UInt32) (a p : Array UInt32) (i0 ak : USize) (init : UInt32) (x m : Nat) : UInt32 :=
  Nat.fold m (fun k _ acc => S acc (a[(i0 + k.toUSize * ak).toNat]?.getD 0) (p[k * 16 + x]?.getD 0)) init

theorem lane_zero (S a p i0 ak init x) : lane S a p i0 ak init x (0 : USize).toNat = init := by
  rw [show (0 : USize).toNat = 0 by simp]; rfl

theorem lane_succ (S a p i0 ak) (n k x : USize) (init : UInt32) (h : k < n) (hn : n.toNat * 16 < 2 ^ 32) (hx : x.toNat < 16)
    (h1 : (i0 + k * ak).toNat < a.size) (h2 : (k * 16 + x).toNat < p.size) :
    S (lane S a p i0 ak init x.toNat k.toNat) (a.uget (i0 + k * ak) h1) (p.uget (k * 16 + x) h2) =
      lane S a p i0 ak init x.toNat (k + 1).toNat := by
  have hk := USize.lt_iff_toNat_lt.mp h
  have e1 : (k * 16).toNat = k.toNat * 16 := by rw [toNat_mul] <;> simp <;> omega
  have e2 : (k * 16 + x).toNat = k.toNat * 16 + x.toNat := by rw [toNat_add] <;> omega
  rw [succ_toNat h]
  simp only [lane, Nat.fold_succ]
  have e3 : k.toNat.toUSize = k := by simp
  rw [← e2, e3, Array.getElem?_eq_getElem h1, Array.getElem?_eq_getElem h2]
  rfl

theorem tile_eq (S a p i0 ak n hA hP ret) (I : Nat → UInt32) (hn : n.toNat * 16 < 2 ^ 32) (k : USize) (c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13 c14 c15 : UInt32)
    (hk : k.toNat ≤ n.toNat) (h0 : c0 = lane S a p i0 ak (I 0) 0 k.toNat) (h1 : c1 = lane S a p i0 ak (I 1) 1 k.toNat) (h2 : c2 = lane S a p i0 ak (I 2) 2 k.toNat) (h3 : c3 = lane S a p i0 ak (I 3) 3 k.toNat) (h4 : c4 = lane S a p i0 ak (I 4) 4 k.toNat) (h5 : c5 = lane S a p i0 ak (I 5) 5 k.toNat) (h6 : c6 = lane S a p i0 ak (I 6) 6 k.toNat) (h7 : c7 = lane S a p i0 ak (I 7) 7 k.toNat) (h8 : c8 = lane S a p i0 ak (I 8) 8 k.toNat) (h9 : c9 = lane S a p i0 ak (I 9) 9 k.toNat) (h10 : c10 = lane S a p i0 ak (I 10) 10 k.toNat) (h11 : c11 = lane S a p i0 ak (I 11) 11 k.toNat) (h12 : c12 = lane S a p i0 ak (I 12) 12 k.toNat) (h13 : c13 = lane S a p i0 ak (I 13) 13 k.toNat) (h14 : c14 = lane S a p i0 ak (I 14) 14 k.toNat) (h15 : c15 = lane S a p i0 ak (I 15) 15 k.toNat) :
    tile S a p i0 ak n hA hP ret k c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13 c14 c15 = ret (lane S a p i0 ak (I 0) 0 n.toNat) (lane S a p i0 ak (I 1) 1 n.toNat) (lane S a p i0 ak (I 2) 2 n.toNat) (lane S a p i0 ak (I 3) 3 n.toNat) (lane S a p i0 ak (I 4) 4 n.toNat) (lane S a p i0 ak (I 5) 5 n.toNat) (lane S a p i0 ak (I 6) 6 n.toNat) (lane S a p i0 ak (I 7) 7 n.toNat) (lane S a p i0 ak (I 8) 8 n.toNat) (lane S a p i0 ak (I 9) 9 n.toNat) (lane S a p i0 ak (I 10) 10 n.toNat) (lane S a p i0 ak (I 11) 11 n.toNat) (lane S a p i0 ak (I 12) 12 n.toNat) (lane S a p i0 ak (I 13) 13 n.toNat) (lane S a p i0 ak (I 14) 14 n.toNat) (lane S a p i0 ak (I 15) 15 n.toNat) := by
  unfold tile; split
  · rename_i h
    have g1 := USize.lt_iff_toNat_lt.mp h
    have g2 := succ_toNat h
    have st := fun (x : USize) (hx : x.toNat < 16) => lane_succ S a p i0 ak n k x (I x.toNat) h hn hx (hA k h) (hP k h x hx)
    subst h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15
    exact tile_eq S a p i0 ak n hA hP ret I hn (k + 1) _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (by omega)
      (by simpa using st 0 (by simp))
      (by simpa using st 1 (by simp))
      (by simpa using st 2 (by simp))
      (by simpa using st 3 (by simp))
      (by simpa using st 4 (by simp))
      (by simpa using st 5 (by simp))
      (by simpa using st 6 (by simp))
      (by simpa using st 7 (by simp))
      (by simpa using st 8 (by simp))
      (by simpa using st 9 (by simp))
      (by simpa using st 10 (by simp))
      (by simpa using st 11 (by simp))
      (by simpa using st 12 (by simp))
      (by simpa using st 13 (by simp))
      (by simpa using st 14 (by simp))
      (by simpa using st 15 (by simp))
  · rename_i h
    have g1 : k.toNat = n.toNat := by have := mt USize.lt_iff_toNat_lt.mpr h; omega
    subst h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15
    rw [g1]
termination_by n.toNat - k.toNat
decreasing_by omega


/-- Store `v` at row `i`, column `j + x`, unless that is past the last column. -/
@[inline] def put (C i j x : USize) (v : UInt32) (out : Array UInt32) : Array UInt32 :=
  if j + x < C then
    if h : i * C + (j + x) < out.usize then out.uset (i * C + (j + x)) v (lt_size h) else out
  else out

/-- The word at row `i`, column `j + x`, 0 past the last column. -/
@[inline] def pick (C i j x : USize) (out : Array UInt32) : UInt32 :=
  if j + x < C then
    if h : i * C + (j + x) < out.usize then out.uget (i * C + (j + x)) (lt_size h) else 0
  else 0

/-- `out` is the `R` by `C` table of `F`. -/
def Is (R C : Nat) (F : Nat → Nat → UInt32) (out : Array UInt32) : Prop :=
  out.size = R * C ∧ ∀ i j, i < R → j < C → out[i * C + j]? = some (F i j)

theorem Is.congr {R C F G out} (h : Is R C F out) (e : ∀ i j, i < R → j < C → F i j = G i j) : Is R C G out :=
  ⟨h.1, fun i j hi hj => by rw [← e i j hi hj]; exact h.2 i j hi hj⟩

theorem index_lt {R C i j : Nat} (hi : i < R) (hj : j < C) : i * C + j < R * C :=
  Nat.lt_of_lt_of_le (Nat.add_lt_add_left hj _) (by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ hi)

theorem index_inj {C i j i' j' : Nat} (hj : j < C) (hj' : j' < C) (h : i * C + j = i' * C + j') : i = i' ∧ j = j' := by
  have hC : 0 < C := by omega
  have h1 := congrArg (· / C) h
  have h2 := congrArg (· % C) h
  simp only [Nat.mul_comm _ C, Nat.mul_add_div hC, Nat.mul_add_mod, Nat.div_eq_of_lt hj, Nat.div_eq_of_lt hj',
    Nat.mod_eq_of_lt hj, Nat.mod_eq_of_lt hj'] at h1 h2
  omega

theorem index_toNat {R F out} {C i j x : USize} (h : Is R C.toNat F out) (hR : R * C.toNat < 2 ^ 32)
    (hi : i.toNat < R) (hj : j.toNat + x.toNat < 2 ^ 32) (hc : j + x < C) :
    j.toNat + x.toNat < C.toNat ∧ (i * C + (j + x)).toNat = i.toNat * C.toNat + (j.toNat + x.toNat) ∧ i * C + (j + x) < out.usize := by
  have e1 : (j + x).toNat = j.toNat + x.toNat := toNat_add hj
  have hc := USize.lt_iff_toNat_lt.mp hc
  rw [e1] at hc
  have h1 := index_lt hi hc
  have e2 : (i * C).toNat = i.toNat * C.toNat := toNat_mul (by omega)
  have e3 : (i * C + (j + x)).toNat = i.toNat * C.toNat + (j.toNat + x.toNat) := by rw [toNat_add] <;> omega
  have hu : out.usize.toNat = R * C.toNat := by rw [← h.1]; exact toNat_ofNat (by rw [h.1]; exact hR)
  exact ⟨hc, e3, USize.lt_iff_toNat_lt.mpr (by omega)⟩

theorem pick_eq {R F out} {C i j x : USize} (h : Is R C.toNat F out) (hR : R * C.toNat < 2 ^ 32)
    (hi : i.toNat < R) (hj : j.toNat + x.toNat < 2 ^ 32) (hc : j.toNat + x.toNat < C.toNat) :
    pick C i j x out = F i.toNat (j.toNat + x.toNat) := by
  have hc' : j + x < C := USize.lt_iff_toNat_lt.mpr (by rw [toNat_add hj]; exact hc)
  have ⟨_, h2, h3⟩ := index_toNat h hR hi hj hc'
  have h4 := h.2 i.toNat _ hi hc
  rw [← h2, Array.getElem?_eq_getElem (lt_size h3)] at h4
  simp only [pick, hc', h3, ite_true, dite_true, Array.uget]
  exact Option.some.inj h4

theorem put_is {R F G out} {C i j x : USize} {v : UInt32} (h : Is R C.toNat F out) (hR : R * C.toNat < 2 ^ 32)
    (hi : i.toNat < R) (hj : j.toNat + x.toNat < 2 ^ 32) (hv : j.toNat + x.toNat < C.toNat → v = G i.toNat (j.toNat + x.toNat))
    (hG : ∀ i' j', ¬ (i' = i.toNat ∧ j' = j.toNat + x.toNat) → F i' j' = G i' j') :
    Is R C.toNat G (put C i j x v out) := by
  unfold put; split
  · rename_i hc
    have ⟨hc, e3, hq⟩ := index_toNat h hR hi hj hc
    simp only [hq, dite_true]
    refine ⟨by simp [h.1], fun i' j' hi' hj' => ?_⟩
    simp only [Array.uset, e3]
    rw [Array.getElem?_set]
    split
    · rename_i he
      obtain ⟨rfl, rfl⟩ := index_inj hc hj' he
      rw [hv hc]
    · rename_i hne
      rw [← hG i' j' (by rintro ⟨rfl, rfl⟩; exact hne rfl)]
      exact h.2 i' j' hi' hj'
  · rename_i hc
    have hc := mt USize.lt_iff_toNat_lt.mpr hc
    rw [toNat_add hj] at hc
    exact h.congr fun i' j' _ hj' => hG i' j' (by omega)

/-- The rows of one panel; the accumulators start from what `out` holds. -/
@[specialize] def rows (S : UInt32 → UInt32 → UInt32 → UInt32) (a p : Array UInt32) (ai a0 ak n R C j : USize)
    (hA : ∀ i, i < R → ∀ k, k < n → (i * ai + a0 + k * ak).toNat < a.size)
    (hP : ∀ k, k < n → ∀ x : USize, x.toNat < 16 → (k * 16 + x).toNat < p.size) (i : USize) (out : Array UInt32) : Array UInt32 :=
  if h : i < R then
    let d0 := pick C i j 0 out
    let d1 := pick C i j 1 out
    let d2 := pick C i j 2 out
    let d3 := pick C i j 3 out
    let d4 := pick C i j 4 out
    let d5 := pick C i j 5 out
    let d6 := pick C i j 6 out
    let d7 := pick C i j 7 out
    let d8 := pick C i j 8 out
    let d9 := pick C i j 9 out
    let d10 := pick C i j 10 out
    let d11 := pick C i j 11 out
    let d12 := pick C i j 12 out
    let d13 := pick C i j 13 out
    let d14 := pick C i j 14 out
    let d15 := pick C i j 15 out
    rows S a p ai a0 ak n R C j hA hP (i + 1)
      (tile S a p (i * ai + a0) ak n (hA i h) hP (fun c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13 c14 c15 =>
        let out := put C i j 0 c0 out
        let out := put C i j 1 c1 out
        let out := put C i j 2 c2 out
        let out := put C i j 3 c3 out
        let out := put C i j 4 c4 out
        let out := put C i j 5 c5 out
        let out := put C i j 6 c6 out
        let out := put C i j 7 c7 out
        let out := put C i j 8 c8 out
        let out := put C i j 9 c9 out
        let out := put C i j 10 c10 out
        let out := put C i j 11 c11 out
        let out := put C i j 12 c12 out
        let out := put C i j 13 c13 out
        let out := put C i j 14 c14 out
        let out := put C i j 15 c15 out
        out) 0 d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15)
  else out
termination_by R.toNat - i.toNat
decreasing_by have := succ_toNat h; have := USize.lt_iff_toNat_lt.mp h; omega

theorem rows_is {S a p ai a0 ak n R C j hA hP} {E : Nat → Nat → UInt32} (hn : n.toNat * 16 < 2 ^ 32)
    (hR : R.toNat * C.toNat < 2 ^ 32) (hj : j.toNat + 16 < 2 ^ 32) (i : USize) (out) (F : Nat → Nat → UInt32)
    (hE : ∀ (r : USize) x, r < R → i.toNat ≤ r.toNat → x < 16 → j.toNat + x < C.toNat →
      lane S a p (r * ai + a0) ak (F r.toNat (j.toNat + x)) x n.toNat = E r.toNat (j.toNat + x))
    (h : Is R.toNat C.toNat F out) :
    Is R.toNat C.toNat (fun i' j' => if i.toNat ≤ i' ∧ j.toNat ≤ j' ∧ j' < j.toNat + 16 then E i' j' else F i' j')
      (rows S a p ai a0 ak n R C j hA hP i out) := by
  unfold rows; split
  · rename_i hlt
    have h1 := USize.lt_iff_toNat_lt.mp hlt
    have h2 := succ_toNat hlt
    simp only []
    rw [tile_eq S a p (i * ai + a0) ak n _ _ _ (fun x => pick C i j x.toUSize out) hn 0 (pick C i j 0 out) (pick C i j 1 out) (pick C i j 2 out) (pick C i j 3 out) (pick C i j 4 out) (pick C i j 5 out) (pick C i j 6 out) (pick C i j 7 out) (pick C i j 8 out) (pick C i j 9 out) (pick C i j 10 out) (pick C i j 11 out) (pick C i j 12 out) (pick C i j 13 out) (pick C i j 14 out) (pick C i j 15 out) (by simp) (lane_zero ..).symm (lane_zero ..).symm (lane_zero ..).symm (lane_zero ..).symm (lane_zero ..).symm (lane_zero ..).symm (lane_zero ..).symm (lane_zero ..).symm (lane_zero ..).symm (lane_zero ..).symm (lane_zero ..).symm (lane_zero ..).symm (lane_zero ..).symm (lane_zero ..).symm (lane_zero ..).symm (lane_zero ..).symm]
    have st := fun (x : USize) (m : Nat) (hm : x.toNat = m) (hm' : m.toUSize = x) (hx : m < 16) {o}
        (h' : Is R.toNat C.toNat (fun i' j' => if i' = i.toNat ∧ j.toNat ≤ j' ∧ j' < j.toNat + m then E i' j' else F i' j') o) =>
      show Is R.toNat C.toNat (fun i' j' => if i' = i.toNat ∧ j.toNat ≤ j' ∧ j' < j.toNat + (m + 1) then E i' j' else F i' j')
          (put C i j x (lane S a p (i * ai + a0) ak (pick C i j m.toUSize out) m n.toNat) o) from by
        apply put_is h' hR h1 (by omega)
        · intro hc
          rw [hm', pick_eq h hR h1 (by omega) hc, hm, hE i m hlt (Nat.le_refl _) hx (by omega)]
          rw [ite_eq_left (by omega)]
        · intro i' j' hne
          by_cases hq : i' = i.toNat ∧ j.toNat ≤ j' ∧ j' < j.toNat + m
          · rw [ite_eq_left hq, ite_eq_left (by omega)]
          · rw [ite_eq_right hq, ite_eq_right (by omega)]
    have h' : Is R.toNat C.toNat (fun i' j' => if i' = i.toNat ∧ j.toNat ≤ j' ∧ j' < j.toNat + 0 then E i' j' else F i' j') out :=
      h.congr fun i' j' _ _ => by rw [ite_eq_right (by omega)]
    have h' := st 0 0 (by simp) (by rfl) (by decide) h'
    have h' := st 1 1 (by simp) (by rfl) (by decide) h'
    have h' := st 2 2 (by simp) (by rfl) (by decide) h'
    have h' := st 3 3 (by simp) (by rfl) (by decide) h'
    have h' := st 4 4 (by simp) (by rfl) (by decide) h'
    have h' := st 5 5 (by simp) (by rfl) (by decide) h'
    have h' := st 6 6 (by simp) (by rfl) (by decide) h'
    have h' := st 7 7 (by simp) (by rfl) (by decide) h'
    have h' := st 8 8 (by simp) (by rfl) (by decide) h'
    have h' := st 9 9 (by simp) (by rfl) (by decide) h'
    have h' := st 10 10 (by simp) (by rfl) (by decide) h'
    have h' := st 11 11 (by simp) (by rfl) (by decide) h'
    have h' := st 12 12 (by simp) (by rfl) (by decide) h'
    have h' := st 13 13 (by simp) (by rfl) (by decide) h'
    have h' := st 14 14 (by simp) (by rfl) (by decide) h'
    have h' := st 15 15 (by simp) (by rfl) (by decide) h'
    have hE' : ∀ (r : USize) x, r < R → (i + 1).toNat ≤ r.toNat → x < 16 → j.toNat + x < C.toNat →
        lane S a p (r * ai + a0) ak ((fun i' j' => if i' = i.toNat ∧ j.toNat ≤ j' ∧ j' < j.toNat + 16 then E i' j' else F i' j')
          r.toNat (j.toNat + x)) x n.toNat = E r.toNat (j.toNat + x) := by
      intro r x hr hir hx hc
      simp only []
      rw [ite_eq_right (by omega)]
      exact hE r x hr (by omega) hx hc
    refine (rows_is hn hR hj (i + 1) _ _ hE' h').congr ?_
    · intro i' j' _ _
      by_cases hq : i.toNat ≤ i' ∧ j.toNat ≤ j' ∧ j' < j.toNat + 16
      · rw [ite_eq_left hq]
        by_cases hq' : i' = i.toNat
        · rw [ite_eq_right (by omega), ite_eq_left (by omega)]
        · rw [ite_eq_left (by omega)]
      · rw [ite_eq_right hq, ite_eq_right (by omega), ite_eq_right (by omega)]
  · rename_i hlt
    have h1 := mt USize.lt_iff_toNat_lt.mpr hlt
    exact h.congr fun i' j' _ _ => by rw [ite_eq_right (by omega)]
termination_by R.toNat - i.toNat
decreasing_by omega

/-- Element `(k, c)` of the second array, 0 past the last column. -/
@[inline] def cell (b : Array UInt32) (bk bj C k c : USize) : UInt32 :=
  if c < C then if h : k * bk + c * bj < b.usize then b.uget (k * bk + c * bj) (lt_size h) else 0 else 0

/-- Rows `k0` to `k0 + n`, columns `j` to `j + 16` of the second array, row after row. -/
def panel (b : Array UInt32) (bk bj k0 n C j : USize) : Array UInt32 :=
  tabGo (fun t => cell b bk bj C (k0 + (t >>> 4)) (j + (t &&& 15))) (n * 16) 0 (Array.emptyWithCapacity (n * 16).toNat)

theorem panel_eq (b bk bj) (k0 n C j : USize) (hn : n.toNat * 16 < 2 ^ 32) :
    (panel b bk bj k0 n C j).size = n.toNat * 16 ∧ ∀ k x, k < n.toNat → x < 16 →
      (panel b bk bj k0 n C j)[k * 16 + x]? = some (cell b bk bj C (k0 + k.toUSize) (j + x.toUSize)) := by
  have e1 : (n * 16).toNat = n.toNat * 16 := by rw [toNat_mul] <;> simp <;> omega
  have ⟨h1, h2⟩ := tabGo_eq (fun t => cell b bk bj C (k0 + (t >>> 4)) (j + (t &&& 15))) (n * 16) 0
    (Array.emptyWithCapacity (n * 16).toNat) (by simp) (by simp) (by simp)
  refine ⟨h1.trans e1, fun k x hk hx => (h2 _ (by omega)).trans ?_⟩
  have e2 : (k * 16 + x).toUSize.toNat = k * 16 + x := toNat_ofNat (by omega)
  have e3 : (k * 16 + x).toUSize >>> 4 = k.toUSize := by
    apply USize.toNat_inj.mp
    rw [USize.toNat_shiftRight, e2, toNat_ofNat (by omega)]
    have : (4 : USize).toNat % System.Platform.numBits = 4 := by
      rcases System.Platform.numBits_eq with h | h <;> simp [h]
    rw [this, Nat.shiftRight_eq_div_pow]; omega
  have e4 : (k * 16 + x).toUSize &&& 15 = x.toUSize := by
    apply USize.toNat_inj.mp
    rw [USize.toNat_and, e2, toNat_ofNat (by omega)]
    have : (15 : USize).toNat = 2 ^ 4 - 1 := by simp
    rw [this, Nat.and_two_pow_sub_one_eq_mod]; omega
  simp only [e3, e4]

theorem panel_lt (b bk bj) (k0 n C j : USize) (hn : n.toNat * 16 < 2 ^ 32) (k : USize) (hk : k < n) (x : USize) (hx : x.toNat < 16) :
    (k * 16 + x).toNat < (panel b bk bj k0 n C j).size := by
  have hk := USize.lt_iff_toNat_lt.mp hk
  have e1 : (k * 16).toNat = k.toNat * 16 := by rw [toNat_mul] <;> simp <;> omega
  rw [(panel_eq b bk bj k0 n C j hn).1, toNat_add] <;> omega

/-- Steps `k0` to `k0 + n` of every entry. -/
@[specialize] def panels (S : UInt32 → UInt32 → UInt32 → UInt32) (a b : Array UInt32) (ai a0 ak bk bj k0 n R C : USize)
    (hn : n.toNat * 16 < 2 ^ 32) (hC : C.toNat < 2 ^ 31)
    (hA : ∀ i, i < R → ∀ k, k < n → (i * ai + a0 + k * ak).toNat < a.size) (j : USize) (out : Array UInt32) : Array UInt32 :=
  if h : j < C then
    panels S a b ai a0 ak bk bj k0 n R C hn hC hA (j + 16)
      (rows S a (panel b bk bj k0 n C j) ai a0 ak n R C j hA (panel_lt b bk bj k0 n C j hn) 0 out)
  else out
termination_by C.toNat - j.toNat
decreasing_by
  have := USize.lt_iff_toNat_lt.mp h
  have : (j + 16).toNat = j.toNat + 16 := by rw [toNat_add] <;> simp <;> omega
  omega

theorem fold_congr {β} (n : Nat) (f g : Nat → β → β) (init : β) (h : ∀ k, k < n → ∀ x, f k x = g k x) :
    Nat.fold n (fun k _ => f k) init = Nat.fold n (fun k _ => g k) init := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Nat.fold_succ, Nat.fold_succ, ih (fun k hk => h k (by omega)), h n (by omega)]

theorem fold_add {β} (n m : Nat) (f : Nat → β → β) (init : β) :
    Nat.fold (n + m) (fun k _ => f k) init = Nat.fold m (fun k _ => f (n + k)) (Nat.fold n (fun k _ => f k) init) := by
  induction m with
  | zero => rfl
  | succ m ih => rw [Nat.fold_succ, ← ih]; exact Nat.fold_succ ..

/-- One entry of the result after `n` steps, as the source computes it. -/
def entry (S : UInt32 → UInt32 → UInt32 → UInt32) (init : UInt32) (ixA ixB : Nat → Nat → Nat) (a b : Array UInt32) (n i j : Nat) : UInt32 :=
  n.fold (fun k _ acc => S acc a[ixA i k]! b[ixB k j]!) init

theorem panels_is (S a b) (ai a0 ak bk bj k0 n R C : USize) (hn hC hA) (ixA ixB : Nat → Nat → Nat) (E : Nat → Nat → UInt32)
    (hR : R.toNat * C.toNat < 2 ^ 32)
    (iA : ∀ (i : USize) k, i < R → k < n.toNat → (i * ai + a0 + k.toUSize * ak).toNat = ixA i.toNat (k0.toNat + k))
    (iB : ∀ k j, k < n.toNat → j < C.toNat →
      ((k0 + k.toUSize) * bk + j.toUSize * bj).toNat = ixB (k0.toNat + k) j ∧ ixB (k0.toNat + k) j < b.size)
    (hb : b.size < 2 ^ 32) (j : USize) (out) (F : Nat → Nat → UInt32)
    (hE : ∀ i c, i < R.toNat → c < C.toNat → j.toNat ≤ c →
      n.toNat.fold (fun k _ acc => S acc a[ixA i (k0.toNat + k)]! b[ixB (k0.toNat + k) c]!) (F i c) = E i c)
    (h : Is R.toNat C.toNat F out) :
    Is R.toNat C.toNat (fun i' j' => if j.toNat ≤ j' then E i' j' else F i' j')
      (panels S a b ai a0 ak bk bj k0 n R C hn hC hA j out) := by
  unfold panels; split
  · rename_i hlt
    have h1 := USize.lt_iff_toNat_lt.mp hlt
    have h2 : (j + 16).toNat = j.toNat + 16 := by rw [toNat_add] <;> simp <;> omega
    have z : (0 : USize).toNat = 0 := by simp
    have hr := rows_is (S := S) (a := a) (p := panel b bk bj k0 n C j) (ai := ai) (a0 := a0) (ak := ak) (n := n) (R := R) (C := C) (j := j)
      (hA := hA) (hP := panel_lt b bk bj k0 n C j hn) (E := E) hn hR (by omega) 0 out F (by
        intro i x hi _ hx hc
        have hi' := USize.lt_iff_toNat_lt.mp hi
        rw [← hE i.toNat (j.toNat + x) hi' hc (by omega)]
        unfold lane
        apply fold_congr
        intro k hk acc
        have ha := iA i k hi hk
        have hak := hA i hi k.toUSize (USize.lt_iff_toNat_lt.mpr (by rw [toNat_ofNat (by omega)]; exact hk))
        rw [ha] at hak ⊢
        have hbk := iB k (j.toNat + x) hk hc
        have ej : (j.toNat + x).toUSize = j + x.toUSize := by
          apply USize.toNat_inj.mp
          rw [toNat_ofNat (by omega), toNat_add] <;> rw [toNat_ofNat (by omega)]; omega
        rw [ej] at hbk
        rw [(panel_eq b bk bj k0 n C j hn).2 k x hk hx]
        have hc' : j + x.toUSize < C := USize.lt_iff_toNat_lt.mpr (by rw [← ej, toNat_ofNat (by omega)]; exact hc)
        have hu : b.usize.toNat = b.size := toNat_ofNat hb
        have hq : (k0 + k.toUSize) * bk + (j + x.toUSize) * bj < b.usize := USize.lt_iff_toNat_lt.mpr (by rw [hbk.1, hu]; exact hbk.2)
        simp only [cell, hc', hq, ite_true, dite_true, Array.uget, hbk.1, Option.getD_some]
        rw [getElem!_pos a _ hak, getElem!_pos b _ hbk.2, Array.getElem?_eq_getElem hak]
        rfl) h
    refine (panels_is S a b ai a0 ak bk bj k0 n R C hn hC hA ixA ixB E hR iA iB hb (j + 16) _ _ ?_ hr).congr ?_
    · intro i c hi hc hjc
      rw [ite_eq_right (by omega)]
      exact hE i c hi hc (by omega)
    · intro i' j' _ _
      by_cases hq : j.toNat ≤ j'
      · rw [ite_eq_left hq]
        by_cases hq' : j' < j.toNat + 16
        · rw [ite_eq_right (by omega), ite_eq_left (by omega)]
        · rw [ite_eq_left (by omega)]
      · rw [ite_eq_right hq, ite_eq_right (by omega), ite_eq_right (by omega)]
  · rename_i hlt
    have h1 := mt USize.lt_iff_toNat_lt.mpr hlt
    exact h.congr fun i' j' _ _ => by rw [ite_eq_right (by omega)]
termination_by C.toNat - j.toNat
decreasing_by omega

/-- At most 256 steps from `k0` on. -/
@[inline] def span (k0 n : USize) : USize := if n - k0 < 256 then n - k0 else 256

theorem span_toNat {k0 n : USize} (h : k0 < n) :
    (span k0 n).toNat = if n.toNat - k0.toNat < 256 then n.toNat - k0.toNat else 256 := by
  have h1 := USize.lt_iff_toNat_lt.mp h
  have e : (n - k0).toNat = n.toNat - k0.toNat := USize.toNat_sub_of_le _ _ (USize.le_iff_toNat_le.mpr (by omega))
  have e' : (256 : USize).toNat = 256 := by simp
  unfold span
  by_cases hq : n.toNat - k0.toNat < 256
  · rw [ite_eq_left hq, ite_eq_left (USize.lt_iff_toNat_lt.mpr (by omega)), e]
  · rw [ite_eq_right hq, ite_eq_right (fun hc => hq (by have := USize.lt_iff_toNat_lt.mp hc; omega)), e']

theorem shift_index {ai ak i k0 k : USize} : i * ai + k0 * ak + k * ak = i * ai + (k0 + k) * ak := by
  rw [USize.add_assoc, USize.add_mul]

theorem span_lt {k0 n k : USize} (h : k0 < n) (hn : n.toNat < 2 ^ 31) (hk : k < span k0 n) : k0 + k < n := by
  have h1 := USize.lt_iff_toNat_lt.mp h
  have h2 := USize.lt_iff_toNat_lt.mp hk
  rw [span_toNat h] at h2
  apply USize.lt_iff_toNat_lt.mpr
  split at h2 <;> (rw [toNat_add] <;> omega)

/-- The steps in blocks of 256. -/
@[specialize] def blocks (S : UInt32 → UInt32 → UInt32 → UInt32) (a b : Array UInt32) (ai ak bk bj n R C : USize)
    (hn : n.toNat < 2 ^ 31) (hC : C.toNat < 2 ^ 31)
    (hA : ∀ i, i < R → ∀ k, k < n → (i * ai + k * ak).toNat < a.size) (k0 : USize) (out : Array UInt32) : Array UInt32 :=
  if h : k0 < n then
    blocks S a b ai ak bk bj n R C hn hC hA (k0 + 256)
      (panels S a b ai (k0 * ak) ak bk bj k0 (span k0 n) R C (by rw [span_toNat h]; split <;> omega) hC
        (fun i hi k hk => by rw [shift_index]; exact hA i hi _ (span_lt h hn hk)) 0 out)
  else out
termination_by n.toNat - k0.toNat
decreasing_by
  have := USize.lt_iff_toNat_lt.mp h
  have : (k0 + 256).toNat = k0.toNat + 256 := by rw [toNat_add] <;> simp <;> omega
  omega

theorem blocks_is (S a b init) (ai ak bk bj n R C : USize) (hn hC hA) (ixA ixB : Nat → Nat → Nat)
    (hR : R.toNat * C.toNat < 2 ^ 32)
    (iA : ∀ i k, i < R.toNat → k < n.toNat → (i.toUSize * ai + k.toUSize * ak).toNat = ixA i k)
    (iB : ∀ k j, k < n.toNat → j < C.toNat → (k.toUSize * bk + j.toUSize * bj).toNat = ixB k j ∧ ixB k j < b.size)
    (hb : b.size < 2 ^ 32) (k0 : USize) (out) (t : Nat) (ht : t = if k0.toNat < n.toNat then k0.toNat else n.toNat)
    (h : Is R.toNat C.toNat (entry S init ixA ixB a b t) out) :
    Is R.toNat C.toNat (entry S init ixA ixB a b n.toNat) (blocks S a b ai ak bk bj n R C hn hC hA k0 out) := by
  unfold blocks; split
  · rename_i hlt
    have h1 := USize.lt_iff_toNat_lt.mp hlt
    have h2 : (k0 + 256).toNat = k0.toNat + 256 := by rw [toNat_add] <;> simp <;> omega
    have h3 := span_toNat hlt
    have h4 : (span k0 n).toNat ≤ n.toNat - k0.toNat := by rw [h3]; split <;> omega
    rw [ite_eq_left h1] at ht; subst ht
    have ek : ∀ k, k < (span k0 n).toNat → (k0.toNat + k).toUSize = k0 + k.toUSize := by
      intro k hk
      apply USize.toNat_inj.mp
      rw [toNat_ofNat (by omega), toNat_add] <;> rw [toNat_ofNat (by omega)]; omega
    apply blocks_is S a b init ai ak bk bj n R C hn hC hA ixA ixB hR iA iB hb (k0 + 256) _ (k0.toNat + (span k0 n).toNat)
      (by rw [h2, h3]; split <;> split <;> omega)
    refine (panels_is S a b ai (k0 * ak) ak bk bj k0 (span k0 n) R C _ hC _ ixA ixB
      (entry S init ixA ixB a b (k0.toNat + (span k0 n).toNat)) hR ?_ ?_ hb 0 out _ ?_ h).congr ?_
    · intro i k hi hk
      have := iA i.toNat (k0.toNat + k) (USize.lt_iff_toNat_lt.mp hi) (by omega)
      rw [ek k hk, show i.toNat.toUSize = i by simp] at this
      rw [shift_index]; exact this
    · intro k j hk hj
      have := iB (k0.toNat + k) j (by omega) hj
      rw [ek k hk] at this; exact this
    · intro i c _ _ _
      exact (fold_add k0.toNat (span k0 n).toNat (fun k acc => S acc a[ixA i k]! b[ixB k c]!) init).symm
    · intro i' j' _ _
      rw [ite_eq_left (by simp)]
  · rename_i hlt
    have h1 := mt USize.lt_iff_toNat_lt.mpr hlt
    rw [ite_eq_right h1] at ht; subst ht; exact h
termination_by n.toNat - k0.toNat
decreasing_by omega

/-- The source nest. -/
@[inline] def source (S : UInt32 → UInt32 → UInt32 → UInt32) (init : UInt32) (R C n : Nat) (ixA ixB : Nat → Nat → Nat) (a b : Array UInt32) : Array UInt32 :=
  R.fold (fun i _ out => C.fold (fun j _ out => out.push (n.fold (fun k _ acc => S acc a[ixA i k]! b[ixB k j]!) init)) out) #[]

theorem fold_push (C : Nat) (f : Nat → UInt32) (out : Array UInt32) :
    (C.fold (fun j _ out => out.push (f j)) out).size = out.size + C ∧
    (∀ q, q < out.size → (C.fold (fun j _ out => out.push (f j)) out)[q]? = out[q]?) ∧
    ∀ j, j < C → (C.fold (fun j _ out => out.push (f j)) out)[out.size + j]? = some (f j) := by
  induction C with
  | zero => simp
  | succ C ih =>
    simp only [Nat.fold_succ, Array.getElem?_push, Array.size_push, ih.1]
    refine ⟨by omega, fun q hq => ?_, fun j hj => ?_⟩
    · rw [ite_eq_right (by omega)]; exact ih.2.1 q hq
    · split
      · rename_i h; rw [show j = C by omega]
      · exact ih.2.2 j (by omega)

theorem source_is (S init) (R C n ixA ixB a b) :
    Is R C (entry S init ixA ixB a b n) (source S init R C n ixA ixB a b) := by
  unfold source
  induction R with
  | zero => exact ⟨by simp, fun _ _ h => by omega⟩
  | succ R ih =>
    rw [Nat.fold_succ]
    have h := fold_push C (fun j => n.fold (fun k _ acc => S acc a[ixA R k]! b[ixB k j]!) init)
      (R.fold (fun i _ out => C.fold (fun j _ out => out.push (n.fold (fun k _ acc => S acc a[ixA i k]! b[ixB k j]!) init)) out) #[])
    refine ⟨by rw [h.1, ih.1, Nat.succ_mul], fun i j hi hj => ?_⟩
    by_cases hiR : i = R
    · subst hiR
      have := h.2.2 j hj
      rw [ih.1] at this; exact this
    · rw [h.2.1 _ (by rw [ih.1]; exact index_lt (by omega) hj)]
      exact ih.2 i j (by omega) hj

theorem is_unique {R C E x y} (hx : Is R C E x) (hy : Is R C E y) : x = y := by
  apply Array.ext_getElem?
  intro q
  by_cases h : q < R * C
  · have hC : 0 < C := by
      rcases Nat.eq_zero_or_pos C with rfl | h'
      · simp at h
      · exact h'
    have e : q / C * C + q % C = q := by rw [Nat.mul_comm]; exact Nat.div_add_mod q C
    have h1 : q / C < R := (Nat.div_lt_iff_lt_mul hC).mpr h
    rw [← e, hx.2 _ _ h1 (Nat.mod_lt _ hC), hy.2 _ _ h1 (Nat.mod_lt _ hC)]
  · rw [Array.getElem?_eq_none (by rw [hx.1]; omega), Array.getElem?_eq_none (by rw [hy.1]; omega)]

theorem linear_le {i k R n x y m : Nat} (hi : i < R) (hk : k < n) (h : (R - 1) * x + (n - 1) * y < m) : i * x + k * y < m :=
  Nat.lt_of_le_of_lt (Nat.add_le_add (Nat.mul_le_mul_right _ (by omega)) (Nat.mul_le_mul_right _ (by omega))) h

theorem linear_toNat {i k x y : Nat} (hi : i < 2 ^ 32) (hk : k < 2 ^ 32) (hx : x < 2 ^ 32) (hy : y < 2 ^ 32) (h : i * x + k * y < 2 ^ 32) :
    (i.toUSize * x.toUSize + k.toUSize * y.toUSize).toNat = i * x + k * y := by
  have e1 : (i.toUSize * x.toUSize).toNat = i * x := by rw [toNat_mul] <;> rw [toNat_ofNat hi, toNat_ofNat hx]; omega
  have e2 : (k.toUSize * y.toUSize).toNat = k * y := by rw [toNat_mul] <;> rw [toNat_ofNat hk, toNat_ofNat hy]; omega
  rw [toNat_add] <;> rw [e1, e2]; exact h

/-- Every index fits a machine word and is in range. -/
abbrev Fits (R C n ai ak bk bj sa sb : Nat) : Prop :=
  R < 2 ^ 31 ∧ C < 2 ^ 31 ∧ n < 2 ^ 31 ∧ ai < 2 ^ 32 ∧ ak < 2 ^ 32 ∧ bk < 2 ^ 32 ∧ bj < 2 ^ 32 ∧ R * C < 2 ^ 32 ∧ sa < 2 ^ 32 ∧
    sb < 2 ^ 32 ∧ (R - 1) * ai + (n - 1) * ak < sa ∧ (n - 1) * bk + (C - 1) * bj < sb

theorem fits_index {R C n ai ak bk bj sa sb : Nat} (h : Fits R C n ai ak bk bj sa sb) (i : USize) (hi : i < R.toUSize) (k : USize)
    (hk : k < n.toUSize) : (i * ai.toUSize + k * ak.toUSize).toNat < sa := by
  have hi := USize.lt_iff_toNat_lt.mp hi
  have hk := USize.lt_iff_toNat_lt.mp hk
  rw [toNat_ofNat (by omega)] at hi hk
  have := linear_le hi hk h.2.2.2.2.2.2.2.2.2.2.1
  have e := linear_toNat (i := i.toNat) (k := k.toNat) (x := ai) (y := ak) (by omega) (by omega) (by omega) (by omega) (by omega)
  simp only [show i.toNat.toUSize = i by simp, show k.toNat.toUSize = k by simp] at e
  omega

/-- The nest in blocks of 256 steps and panels of 16 columns. When an index might not fit, the program's own code `orig` runs, so that
    out-of-range reads happen, and are reported, exactly as written. -/
@[inline] def nest (S : UInt32 → UInt32 → UInt32 → UInt32) (init : UInt32) (R C n ai ak bk bj : Nat) (ixA ixB : Nat → Nat → Nat)
    (a b : Array UInt32) (orig : Unit → Array UInt32) : Array UInt32 :=
  if h : Fits R C n ai ak bk bj a.size b.size then
    blocks S a b ai.toUSize ak.toUSize bk.toUSize bj.toUSize n.toUSize R.toUSize C.toUSize
      (by rw [toNat_ofNat] <;> omega) (by rw [toNat_ofNat] <;> omega) (fits_index h) 0 (Array.replicate (R * C) init)
  else orig ()

theorem nest_eq (S init) (R C n ai ak bk bj : Nat) (ixA ixB) (a b) (hA : ∀ i k, ixA i k = i * ai + k * ak)
    (hB : ∀ k j, ixB k j = k * bk + j * bj) (orig : Unit → Array UInt32) (ho : orig () = source S init R C n ixA ixB a b) :
    orig () = nest S init R C n ai ak bk bj ixA ixB a b orig := by
  unfold nest; split
  · rename_i h
    rw [ho]
    have eR : R.toUSize.toNat = R := toNat_ofNat (by omega)
    have eC : C.toUSize.toNat = C := toNat_ofNat (by omega)
    have en : n.toUSize.toNat = n := toNat_ofNat (by omega)
    have := blocks_is S a b init ai.toUSize ak.toUSize bk.toUSize bj.toUSize n.toUSize R.toUSize C.toUSize
      (by omega) (by omega) (fits_index h) ixA ixB (by rw [eR, eC]; omega) (by
        intro i k hi hk
        have := linear_le (i := i) (k := k) (by omega) (by omega) h.2.2.2.2.2.2.2.2.2.2.1
        rw [hA]
        exact linear_toNat (by omega) (by omega) (by omega) (by omega) (by omega)) (by
        intro k j hk hj
        have := linear_le (i := k) (k := j) (by omega) (by omega) h.2.2.2.2.2.2.2.2.2.2.2
        rw [hB]
        exact ⟨linear_toNat (by omega) (by omega) (by omega) (by omega) (by omega), this⟩)
      (by omega) 0 (Array.replicate (R * C) init) 0 (by rw [show (0 : USize).toNat = 0 by simp]; split <;> omega) ⟨by simp [eR, eC], fun i j hi hj => by
        have := index_lt hi hj
        rw [eR, eC] at this
        rw [eC, Array.getElem?_replicate, ite_eq_left this]; rfl⟩
    have s : Is R.toUSize.toNat C.toUSize.toNat (entry S init ixA ixB a b n.toUSize.toNat)
        (source S init R C n ixA ixB a b) := by rw [eR, eC, en]; exact source_is ..
    exact is_unique s this
  · rfl

end LeanNative.LoopLib
