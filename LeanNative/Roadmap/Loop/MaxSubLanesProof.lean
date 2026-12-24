import LeanNative.Roadmap.Loop.MaxSubProof
import LeanNative.Roadmap.Loop.MaxSubLanes
import LeanNative.Roadmap.Loop.MaxSubLanesMath

/-! # `maxlanesK` computes the naive maximum -/

namespace LeanNative.Loop.MaxSub

open LeanNative.Backend.TargetIR LeanNative.Backend.LLVMAst LeanNative.Loop.Demo
open _root_.MaxSub (val val_eq onePass maxSubarray onePass_eq onePass_sharp el Ln LaneOk smax32 relu32)

/-! ## Lanes -/

abbrev V16 (x : Nat) : Var := (.vec 16 .i32, x)

def at16 (v : Vector (BitVec 32) 16) (l : Nat) : BitVec 32 := v.toArray.getD l 0

/-- Lane `l` of the vector variable `x`. -/
def lv (s : St) (x l : Nat) : BitVec 32 := at16 (s.vars.get (V16 x)) l

/-- Lane `l` of an expression. -/
def le (env : Env) (e : L16) (l : Nat) : BitVec 32 := at16 (e.eval env) l

theorem at16_get (v : Vector (BitVec 32) 16) {l : Nat} (h : l < 16) : at16 v l = v[l] := by
  simp [at16, h]

theorem at16_zip (f : BitVec 32 → BitVec 32 → BitVec 32) (a b : Vector (BitVec 32) 16) {l : Nat}
    (h : l < 16) : at16 (Vector.zipWith f a b) l = f (at16 a l) (at16 b l) := by
  rw [at16_get _ h, at16_get _ h, at16_get _ h, Vector.getElem_zipWith]

theorem at16_ofFn (f : Fin 16 → BitVec 32) {l : Nat} (h : l < 16) :
    at16 (Vector.ofFn f) l = f ⟨l, h⟩ := by rw [at16_get _ h, Vector.getElem_ofFn]

theorem at16_rep (v : BitVec 32) {l : Nat} (h : l < 16) : at16 (Vector.replicate 16 v) l = v := by
  rw [at16_get _ h, Vector.getElem_replicate]

theorem at16_append (a b : Vector (BitVec 32) 16) {k : Nat} (h : k < 32) :
    (a ++ b).toArray.getD k 0 = if k < 16 then at16 a k else at16 b (k - 16) := by
  have e : (a ++ b).toArray.getD k 0 = (a ++ b)[k]'h := by simp [h]
  rw [e]
  split
  · rename_i c; rw [at16_get _ c]; exact Vector.getElem_append_left c
  · rename_i c; rw [at16_get _ (by omega)]; exact Vector.getElem_append_right (by omega) (by omega)

variable {env : Env} {l : Nat}

theorem le_bin (op : VBin) (a b : L16) (h : l < 16) :
    le env (.bin op a b) l = op.eval (le env a l) (le env b l) :=
  at16_zip op.eval (a.eval env) (b.eval env) h

theorem le_lit (n : Nat) (h : l < 16) : le env (lit16 n) l = BitVec.ofNat 32 n := at16_rep _ h

theorem maskAt_lt (m : List Nat) (l : Nat) : maskAt m 16 l < 32 := Nat.mod_lt _ (by omega)

theorem le_shuffle (m : List Nat) (a b : L16) (h : l < 16) : le env (.shuffle m a b) l =
    if maskAt m 16 l < 16 then le env a (maskAt m 16 l) else le env b (maskAt m 16 l - 16) :=
  (at16_ofFn (fun i => (a.eval env ++ b.eval env).toArray.getD (maskAt m 16 i) 0) h).trans
    (at16_append (a.eval env) (b.eval env) (maskAt_lt m l))

variable {inp : Nat → ByteArray}

theorem vs_exec (x : Nat) (e : L16) (s : St) :
    (vs x e).exec inp s = s.setVar (V16 x) (e.eval s.vars) := rfl

theorem lv_same (s : St) (x : Nat) (e : L16) (l : Nat) : lv ((vs x e).exec inp s) x l = le s.vars e l :=
  congrArg (at16 · l) (setVar_same s (V16 x) _)

theorem lv_ne (s : St) {x y : Nat} (e : L16) (l : Nat) (h : y ≠ x) :
    lv ((vs x e).exec inp s) y l = lv s y l :=
  congrArg (at16 · l) (setVar_ne s _ (by simp [h]))

theorem lv_frame (c : Stmt) {x : Nat} (h : V16 x ∉ c.assigned) (s : St) (l : Nat) :
    lv (c.exec inp s) x l = lv s x l := congrArg (at16 · l) (exec_vars inp c h s)

/-! ## Lists of statements -/

theorem block_cons (c : Stmt) (l : List Stmt) (s : St) :
    (block (c :: l)).exec inp s = (block l).exec inp (c.exec inp s) := by cases l <;> rfl

theorem block_append (l r : List Stmt) (s : St) :
    (block (l ++ r)).exec inp s = (block r).exec inp ((block l).exec inp s) := by
  induction l generalizing s with
  | nil => rfl
  | cons c l ih => rw [List.cons_append, block_cons, ih, block_cons]

theorem block_range (f : Nat → Stmt) (P : Nat → St → Prop) {s : St} (h0 : P 0 s) : ∀ n,
    (∀ k t, k < n → P k t → P (k + 1) ((f k).exec inp t)) →
      P n ((block ((List.range n).map f)).exec inp s)
  | 0, _ => h0
  | n + 1, h => by
    rw [List.range_succ, List.map_append, block_append]
    exact h n _ (by omega) (block_range f P h0 n fun k t hk => h k t (by omega))

/-! ## Loads -/

theorem readLE_split (b : ByteArray) (o : Nat) :
    readLE b o 8 = readLE b o 4 + 2 ^ 32 * readLE b (o + 4) 4 := by
  simp only [readLE, Nat.add_assoc, Nat.reduceAdd]; omega

theorem low_half (b : ByteArray) (k : Nat) :
    BitVec.ofNat 32 (readLE b (k * 8) 4) = (rd .i64 b k).setWidth 32 := by
  apply BitVec.eq_of_toNat_eq
  have h := rd_toNat (w := .i64) (by decide) b k
  have h1 := readLE_split b (k * 8)
  have h2 := readLE_lt b (k * 8) 4
  rw [BitVec.toNat_setWidth, h, BitVec.toNat_ofNat]
  show _ = readLE b (k * 8) 8 % 2 ^ 32
  omega

theorem high_half (b : ByteArray) (k : Nat) :
    BitVec.ofNat 32 (readLE b (k * 8 + 4) 4) = ((rd .i64 b k : BitVec 64) >>> 32).setWidth 32 := by
  apply BitVec.eq_of_toNat_eq
  have h := rd_toNat (w := .i64) (by decide) b k
  have h1 := readLE_split b (k * 8)
  have h2 := readLE_lt b (k * 8) 4
  rw [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, h,
    BitVec.toNat_ofNat]
  show _ = readLE b (k * 8) 8 / 2 ^ 32 % 2 ^ 32
  omega

/-- The two halves of a slot give the element. -/
theorem halves_box (v : BitVec 32) : (((box32 v).setWidth 32 >>> 1) |||
    (((box32 v >>> 32).setWidth 32 : BitVec 32) <<< 31)) = v := by
  apply BitVec.eq_of_toNat_eq
  have := v.isLt
  have hb : (box32 v).toNat = 2 * v.toNat + 1 := by
    rw [box32, BitVec.toNat_ofNat]; omega
  rw [BitVec.toNat_or, BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight, BitVec.toNat_setWidth,
    BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow,
    Nat.shiftRight_eq_div_pow, hb, Nat.or_comm, Nat.shiftLeft_eq]
  have e : (2 * v.toNat + 1) / 2 ^ 32 % 2 ^ 32 * 2 ^ 31 % 2 ^ 32 = 2 ^ 31 * (v.toNat / 2 ^ 31) := by omega
  rw [e, ← Nat.two_pow_add_eq_or_of_lt (by omega)]
  omega

/-- A load of eight slots. -/
theorem vload_exec {s : St} {x k : Nat} {off : Exp .i64} (ho : EvN s.vars off (k * 8))
    (hs : k * 8 + 64 ≤ (inp 0).size) :
    ((Stmt.vload 16 .i32 x (.inp 0) off).exec inp s).ok = s.ok ∧ ∀ t, t < 8 →
      lv ((Stmt.vload 16 .i32 x (.inp 0) off).exec inp s) x (2 * t) =
        (rd .i64 (inp 0) (k + t)).setWidth 32 ∧
      lv ((Stmt.vload 16 .i32 x (.inp 0) off).exec inp s) x (2 * t + 1) =
        ((rd .i64 (inp 0) (k + t) : BitVec 64) >>> 32).setWidth 32 := by
  have e : (Stmt.vload 16 .i32 x (.inp 0) off).exec inp s = s.setVar (V16 x)
      (Vector.ofFn fun i : Fin 16 => BitVec.ofNat 32 (readLE (inp 0) (k * 8 + i * 4) 4)) := by
    unfold EvN at ho
    simp only [Stmt.exec, ho]
    rw [need_true _ (by
      rw [Bool.and_eq_true]; exact ⟨decide_eq_true hs, by decide⟩)]
    rfl
  rw [e]
  refine ⟨rfl, fun t ht => ?_⟩
  have g : ∀ l, l < 16 → lv (s.setVar (V16 x)
      (Vector.ofFn fun i : Fin 16 => BitVec.ofNat 32 (readLE (inp 0) (k * 8 + i * 4) 4))) x l =
      BitVec.ofNat 32 (readLE (inp 0) (k * 8 + l * 4) 4) := fun l hl =>
    (congrArg (at16 · l) (setVar_same s (V16 x) _)).trans
      (at16_ofFn (fun i => BitVec.ofNat 32 (readLE (inp 0) (k * 8 + i * 4) 4)) hl)
  constructor
  · rw [g _ (by omega), ← low_half, show k * 8 + 2 * t * 4 = (k + t) * 8 by omega]
  · rw [g _ (by omega), ← high_half, show k * 8 + (2 * t + 1) * 4 = (k + t) * 8 + 4 by omega]

/-! ## Shuffles -/

/-- Where lane `q.2` of variable `q.1` comes from, one shuffle back. -/
def back (c : Shuf) (q : Nat × Nat) : Nat × Nat :=
  if q.1 = c.1 then
    let k := maskAt c.2.1 16 q.2
    if k < 16 then (c.2.2.1, k) else (c.2.2.2, k - 16)
  else q

/-- And before all of them. -/
def trace (l : List Shuf) (q : Nat × Nat) : Nat × Nat := l.foldr back q

theorem trace_lt (l : List Shuf) (q : Nat × Nat) (h : q.2 < 16) : (trace l q).2 < 16 := by
  induction l with
  | nil => exact h
  | cons c l ih =>
    have := maskAt_lt c.2.1 (trace l q).2
    show (back c (trace l q)).2 < 16
    unfold back; split
    · dsimp only; split
      · assumption
      · show _ - 16 < 16; omega
    · exact ih

theorem shuffles_exec (L : List Shuf) (s : St) : ((block (L.map shuf)).exec inp s).ok = s.ok ∧
    ∀ x l, l < 16 → lv ((block (L.map shuf)).exec inp s) x l =
      lv s (trace L (x, l)).1 (trace L (x, l)).2 := by
  induction L generalizing s with
  | nil => exact ⟨rfl, fun _ _ _ => rfl⟩
  | cons c L ih =>
    rw [List.map_cons, block_cons]
    obtain ⟨h1, h2⟩ := ih ((shuf c).exec inp s)
    refine ⟨h1.trans rfl, fun x l hl => (h2 x l hl).trans ?_⟩
    have hq := trace_lt L (x, l) hl
    show _ = lv s (back c (trace L (x, l))).1 (back c (trace L (x, l))).2
    generalize trace L (x, l) = q at hq ⊢
    unfold back
    split
    · rename_i e
      rw [e]
      refine (lv_same s c.1 _ q.2).trans ((le_shuffle _ _ _ hq).trans ?_)
      dsimp only; split <;> rfl
    · rename_i e
      exact lv_ne s _ _ e

/-- The transposition. -/
theorem crossing_trace : ∀ t, t < 8 → ∀ l, l < 16 →
    trace crossing (60 + t, l) = (30 + l / 2, 2 * t + l % 2) := by decide +kernel

theorem crossing_keeps : ∀ x, x < 5 → ∀ l, l < 16 → trace crossing (x, l) = (x, l) := by
  decide +kernel

/-! ## Frames -/

theorem le_var (s : St) (x l : Nat) : le s.vars (w32 x) l = lv s x l := rfl

/-- No 64-bit variable is assigned. -/
def only32 (c : Stmt) : Bool := c.assigned.all fun v => decide (v.1 ≠ .i64)

theorem frame64 {c : Stmt} (h : only32 c = true) (s : St) (x : Nat) :
    (c.exec inp s).vars.get (.i64, x) = s.vars.get (.i64, x) :=
  exec_vars inp c (fun m => of_decide_eq_true (List.all_eq_true.1 h _ m) rfl) s

/-! ## Sixteen segments, eight elements each -/

/-- The word of element `i`. -/
def wd (a : Array Int32) (i : Nat) : BitVec 32 := (val a i).toBitVec

theorem wd_toInt (a : Array Int32) (i : Nat) : (wd a i).toInt = el a i := rfl

/-- 64-bit variable `i` holds the number `n`. -/
def Num (s : St) (i n : Nat) : Prop := (s.vars.get (.i64, i)).toNat = n

theorem Num.ev {s : St} {i n : Nat} (h : Num s i n) : EvN s.vars (v64 i) n := .var h

theorem Num.congr {s t : St} {i n : Nat} (h : Num s i n)
    (e : t.vars.get (.i64, i) = s.vars.get (.i64, i)) : Num t i n := (congrArg _ e).trans h

theorem masks : ∀ k, k < 8 → maskAt (halves 0) 16 (2 * k) = 2 * k ∧
    maskAt (halves 0) 16 (2 * k + 1) = 16 + 2 * k ∧ maskAt (halves 1) 16 (2 * k) = 2 * k + 1 ∧
    maskAt (halves 1) 16 (2 * k + 1) = 16 + (2 * k + 1) := by decide

theorem unbox_lanes (s : St) {l i j : Nat} (hl : l < 16)
    (h0 : maskAt (halves 0) 16 l = i) (h1 : maskAt (halves 1) 16 l = j) :
    le s.vars (.bin .or_ (.bin .lshr (.shuffle (halves 0) (w32 10) (w32 11)) (lit16 1))
      (.bin .shl (.shuffle (halves 1) (w32 10) (w32 11)) (lit16 31))) l =
    ((if i < 16 then lv s 10 i else lv s 11 (i - 16)) >>> 1 |||
      (if j < 16 then lv s 10 j else lv s 11 (j - 16)) <<< 31) := by
  rw [le_bin _ _ _ hl, le_bin _ _ _ hl, le_bin _ _ _ hl, le_shuffle _ _ _ hl, le_shuffle _ _ _ hl,
    le_lit _ hl, le_lit _ hl, h0, h1]
  rfl

theorem pair_exec {s : St} {a : Array Int32} {p i m j : Nat} (hin : inp 0 = slots32 a)
    (h11 : Num s 31 p) (h7 : Num s 27 i) (h6 : Num s 26 m) (hj : j < 8)
    (hb : p + i + 8 + 15 * m ≤ a.size) (hN : a.size ≤ 2 ^ 32) :
    ((pair j).exec inp s).ok = s.ok ∧ ∀ k, k < 8 →
      lv ((pair j).exec inp s) (30 + j) (2 * k) = wd a (p + i + j * m + k) ∧
      lv ((pair j).exec inp s) (30 + j) (2 * k + 1) = wd a (p + i + (j + 8) * m + k) := by
  have off : ∀ (t : St) j, j < 16 → Num t 31 p → Num t 27 i → Num t 26 m →
      EvN t.vars (segOff j) ((p + i + j * m) * 8) ∧ p + i + j * m + 8 ≤ a.size := by
    intro t j hj h11 h7 h6
    have hm : j * m ≤ 15 * m := Nat.mul_le_mul_right m (by omega)
    exact ⟨((h11.ev.add h7.ev (by omega)).add ((EvN.lit j (by omega)).mul h6.ev (by omega))
      (by omega)).shl (k := 3) (by omega) (by omega), by omega⟩
  have hz : (inp 0).size = a.size * 8 := by rw [hin, size_slots32]
  have box : ∀ i, i < a.size → rd .i64 (inp 0) i = box32 (wd a i) := fun i h => by
    rw [hin]; exact rd_slots32 a h
  let l1 := Stmt.vload 16 .i32 10 (.inp 0) (segOff j)
  let l2 := Stmt.vload 16 .i32 11 (.inp 0) (segOff (j + 8))
  let s1 := l1.exec inp s
  let s2 := l2.exec inp s1
  obtain ⟨o1, b1⟩ := off s j (by omega) h11 h7 h6
  have f1 := fun x => frame64 (inp := inp) (c := l1) (by rfl) s x
  obtain ⟨o2, b2⟩ := off s1 (j + 8) (by omega) (h11.congr (f1 _)) (h7.congr (f1 _)) (h6.congr (f1 _))
  obtain ⟨k1, r1⟩ := vload_exec (inp := inp) (x := 10) o1 (by omega)
  obtain ⟨k2, r2⟩ := vload_exec (inp := inp) (x := 11) o2 (by omega)
  have k10 : ∀ l, lv s2 10 l = lv s1 10 l := fun l =>
    lv_frame l2 (by simp [l2, Stmt.assigned]) s1 l
  have e : (pair j).exec inp s = (vs (30 + j) _).exec inp s2 := rfl
  rw [e]
  refine ⟨k2.trans k1, fun k hk => ?_⟩
  obtain ⟨m0, m1, m2, m3⟩ := masks k hk
  obtain ⟨p1, p2⟩ := r1 k hk
  obtain ⟨q1, q2⟩ := r2 k hk
  constructor
  · rw [lv_same, unbox_lanes s2 (by omega) m0 m2, ite_eq_left (by omega), ite_eq_left (by omega),
      k10, k10, p1, p2, box _ (by omega)]
    exact halves_box _
  · rw [lv_same, unbox_lanes s2 (by omega) m1 m3, ite_eq_right (by omega), ite_eq_right (by omega),
      Nat.add_sub_cancel_left, Nat.add_sub_cancel_left, q1, q2, box _ (by omega)]
    exact halves_box _

/-- The segment of lane `l`. -/
def segOf (l : Nat) : Nat := l / 2 + 8 * (l % 2)

theorem pairs_exec {s : St} {a : Array Int32} {p i m : Nat} (hin : inp 0 = slots32 a)
    (h11 : Num s 31 p) (h7 : Num s 27 i) (h6 : Num s 26 m)
    (hb : p + i + 8 + 15 * m ≤ a.size) (hN : a.size ≤ 2 ^ 32) :
    let t := (block ((List.range 8).map pair)).exec inp s
    t.ok = s.ok ∧ (∀ j, j < 8 → ∀ k, k < 8 → lv t (30 + j) (2 * k) = wd a (p + i + j * m + k) ∧
      lv t (30 + j) (2 * k + 1) = wd a (p + i + (j + 8) * m + k)) := by
  have key := block_range (inp := inp) pair (fun J t => t.ok = s.ok ∧
      (∀ x, t.vars.get (.i64, x) = s.vars.get (.i64, x)) ∧
      ∀ j, j < J → ∀ k, k < 8 → lv t (30 + j) (2 * k) = wd a (p + i + j * m + k) ∧
        lv t (30 + j) (2 * k + 1) = wd a (p + i + (j + 8) * m + k)) (s := s)
    ⟨rfl, fun _ => rfl, fun j h => by omega⟩ 8 fun J t hJ ⟨P1, P2, P3⟩ => by
      obtain ⟨r1, r2⟩ := pair_exec (inp := inp) hin (h11.congr (P2 _)) (h7.congr (P2 _))
        (h6.congr (P2 _)) hJ hb hN
      refine ⟨r1.trans P1, fun x => (frame64 (by rfl) t x).trans (P2 x), fun j hj k hk => ?_⟩
      by_cases e : j = J
      · subst e; exact r2 k hk
      · have hf : V16 (30 + j) ∉ (pair J).assigned := by
          simp only [pair, block, vs, Stmt.assigned, List.mem_append, List.mem_singleton,
            Prod.mk.injEq, true_and]
          omega
        rw [lv_frame _ hf, lv_frame _ hf]
        exact P3 j (by omega) k hk
  exact ⟨key.1, key.2.2⟩

/-! ## The steps of the lanes -/

def lnOf (s : St) (l : Nat) : Ln := ⟨lv s 0 l, lv s 1 l, lv s 2 l, lv s 3 l⟩

theorem le_relu (x : L16) (h : l < 16) : le env (relu x) l = relu32 (le env x l) := by
  rw [relu, le_bin _ _ _ h, le_bin _ _ _ h, le_bin _ _ _ h, le_lit _ h, le_lit _ h]; rfl

theorem le_vmax (a b : L16) (h : l < 16) : le env (vmax a b) l = smax32 (le env a l) (le env b l) := by
  rw [vmax, le_bin _ _ _ h, le_relu _ h, le_bin _ _ _ h]; rfl

theorem ln_ext {a b c d a' b' c' d' : BitVec 32} (h0 : a = a') (h1 : b = b') (h2 : c = c') (h3 : d = d') :
    Ln.mk a b c d = Ln.mk a' b' c' d' := by
  subst h0 h1 h2 h3; rfl

theorem laneStep_exec (s : St) {x l : Nat} (hx : 5 ≤ x) (hl : l < 16) :
    lnOf ((laneStep x).exec inp s) l = (lnOf s l).step (lv s x l) ∧
      lv ((laneStep x).exec inp s) 4 l = lv s 4 l ||| (lv s x l + BitVec.ofNat 32 (2 ^ 17)) := by
  let s1 := (vs 4 (.bin .or_ (w32 4) (.bin .add (w32 x) (lit16 (2 ^ 17))))).exec inp s
  let s2 := (vs 0 (.bin .add (w32 0) (w32 x))).exec inp s1
  let s3 := (vs 1 (vmax (w32 1) (w32 0))).exec inp s2
  let s4 := (vs 2 (relu (.bin .add (w32 2) (w32 x)))).exec inp s3
  have e : (laneStep x).exec inp s = (vs 3 (vmax (w32 3) (w32 2))).exec inp s4 := rfl
  rw [e]
  have a4 : lv s1 4 l = lv s 4 l ||| (lv s x l + BitVec.ofNat 32 (2 ^ 17)) := by
    rw [lv_same, le_bin _ _ _ hl, le_bin _ _ _ hl, le_lit _ hl]; rfl
  have a0 : lv s2 0 l = lv s 0 l + lv s x l := by
    rw [lv_same, le_bin _ _ _ hl, le_var, le_var, lv_ne _ _ _ (by omega), lv_ne _ _ _ (by omega)]; rfl
  have a1 : lv s3 1 l = smax32 (lv s 1 l) (lv s 0 l + lv s x l) := by
    rw [lv_same, le_vmax _ _ hl, le_var, le_var, a0, lv_ne _ _ _ (by omega),
      lv_ne _ _ _ (by omega)]
  have a2 : lv s4 2 l = relu32 (lv s 2 l + lv s x l) := by
    rw [lv_same, le_relu _ hl, le_bin _ _ _ hl, le_var, le_var,
      lv_ne _ _ _ (by omega), lv_ne _ _ _ (by omega), lv_ne _ _ _ (by omega), lv_ne _ _ _ (by omega),
      lv_ne _ _ _ (by omega), lv_ne _ _ _ (by omega)]; rfl
  refine ⟨?_, ?_⟩
  · refine ln_ext (a' := lv s 0 l + lv s x l) (b' := smax32 (lv s 1 l) (lv s 0 l + lv s x l))
      (c' := relu32 (lv s 2 l + lv s x l)) (d' := smax32 (lv s 3 l) (relu32 (lv s 2 l + lv s x l)))
      ?_ ?_ ?_ ?_
    · rw [lv_ne _ _ _ (by omega), lv_ne _ _ _ (by omega), lv_ne _ _ _ (by omega), a0]
    · rw [lv_ne _ _ _ (by omega), lv_ne _ _ _ (by omega), a1]
    · rw [lv_ne _ _ _ (by omega), a2]
    · rw [lv_same, le_vmax _ _ hl, le_var, le_var, a2, lv_ne _ _ _ (by omega),
        lv_ne _ _ _ (by omega), lv_ne _ _ _ (by omega), lv_ne _ _ _ (by omega)]
  · rw [lv_ne _ _ _ (by omega), lv_ne _ _ _ (by omega), lv_ne _ _ _ (by omega),
      lv_ne _ _ _ (by omega), a4]

/-- After `i` elements of each segment. -/
def Lanes (a : Array Int32) (p m i : Nat) (s : St) : Prop :=
  ∀ l, l < 16 → LaneOk (fun k => el a (p + segOf l * m + k)) i (lnOf s l) (lv s 4 l)

theorem roundOf_exec {s : St} {a : Array Int32} {p i m n : Nat} (hin : inp 0 = slots32 a) (hn : n ≤ 8)
    (h11 : Num s 31 p) (h7 : Num s 27 i) (h6 : Num s 26 m) (hi : i + 8 ≤ 8128)
    (hb : p + i + 8 + 15 * m ≤ a.size) (hN : a.size ≤ 2 ^ 32) (H : Lanes a p m (i + (8 - n)) s) :
    ((roundOf n).exec inp s).ok = s.ok ∧ Lanes a p m (i + 8) ((roundOf n).exec inp s) := by
  let s1 := (block ((List.range 8).map pair)).exec inp s
  let s2 := transpose.exec inp s1
  have e : (roundOf n).exec inp s =
    (block ((List.range n).map fun t => laneStep (60 + (8 - n + t)))).exec inp s2 := rfl
  obtain ⟨k1, r1⟩ := pairs_exec (inp := inp) hin h11 h7 h6 hb hN
  obtain ⟨k2, r2⟩ := shuffles_exec (inp := inp) crossing s1
  have keep : ∀ x, x < 5 → ∀ l, l < 16 → lv s2 x l = lv s x l := fun x hx l hl => by
    refine (r2 x l hl).trans ?_
    rw [crossing_keeps x hx l hl]
    have hf : ∀ x, x < 5 → V16 x ∉ (block ((List.range 8).map pair)).assigned := by decide +kernel
    exact lv_frame _ (hf x hx) s l
  have el60 : ∀ k, k < 8 → ∀ l, l < 16 → lv s2 (60 + k) l = wd a (p + segOf l * m + (i + k)) := by
    intro k hk l hl
    refine (r2 _ l hl).trans ?_
    rw [crossing_trace k hk l hl]
    obtain ⟨q1, q2⟩ := r1 (l / 2) (by omega) k hk
    rcases Nat.mod_two_eq_zero_or_one l with c | c
    · dsimp only; rw [c, Nat.add_zero, q1]; exact congrArg (wd a) (by rw [segOf, c, Nat.mul_zero, Nat.add_zero]; omega)
    · dsimp only; rw [c, q2]; exact congrArg (wd a) (by rw [segOf, c, Nat.mul_one]; omega)
  rw [e]
  have key := block_range (inp := inp) (fun t => laneStep (60 + (8 - n + t))) (fun K t => t.ok = s2.ok ∧
      (∀ k, k < 8 → ∀ l, lv t (60 + k) l = lv s2 (60 + k) l) ∧ Lanes a p m (i + (8 - n) + K) t) (s := s2)
    ⟨rfl, fun _ _ _ => rfl, fun l hl => by
      have : lnOf s2 l = lnOf s l := by
        unfold lnOf; rw [keep 0 (by omega) l hl, keep 1 (by omega) l hl, keep 2 (by omega) l hl,
          keep 3 (by omega) l hl]
      rw [this, keep 4 (by omega) l hl]; exact H l hl⟩ n fun K t hK ⟨P1, P2, P3⟩ => by
      refine ⟨P1, fun k hk l => ?_, fun l hl => ?_⟩
      · have hf : V16 (60 + k) ∉ (laneStep (60 + (8 - n + K))).assigned := by
          simp only [laneStep, block, vs, Stmt.assigned, List.mem_append, List.mem_singleton,
            Prod.mk.injEq, true_and]
          omega
        rw [lv_frame _ hf, P2 k hk]
      · obtain ⟨u1, u2⟩ := laneStep_exec (inp := inp) t (x := 60 + (8 - n + K)) (by omega) hl
        rw [u1, u2]
        refine (P3 l hl).step (by omega) ?_
        rw [P2 _ (by omega), el60 _ (by omega) l hl, ← Nat.add_assoc i]; rfl
  exact ⟨key.1.trans (k2.trans k1), by have h := key.2.2; rwa [Nat.add_assoc, Nat.sub_add_cancel hn] at h⟩

end LeanNative.Loop.MaxSub
