import LeanNative.Roadmap.Loop.HistogramK
import LeanNative.Roadmap.Loop.HistogramSource
import LeanNative.Roadmap.Loop.WalshProof

/-! # `histK` computes the source function -/

namespace LeanNative.Loop.Hist

open LeanNative.Backend.TargetIR LeanNative.Loop.Demo LeanNative.Loop.Walsh

/-! ## Counting -/

/-- How many of the first `n` bytes of `a` are `v`, modulo `2^32`. -/
def cnt (a : ByteArray) (v : Nat) : Nat → BitVec 32
  | 0 => 0#32
  | n + 1 => if (getB a n).toNat = v then cnt a v n + 1#32 else cnt a v n

theorem count_eq (a : ByteArray) (b : UInt8) :
    (Histogram.count a b).toBitVec = cnt a b.toNat a.size := by
  have key : ∀ m (hm : m ≤ a.size), (m.fold (fun i h c => if a[i]'(Nat.lt_of_lt_of_le h hm) == b
      then c + 1 else c) (0 : UInt32)).toBitVec = cnt a b.toNat m := by
    intro m
    induction m with
    | zero => intro _; rfl
    | succ m ih =>
      intro hm
      have g : getB a m = a[m]'hm := by unfold getB; exact dite_eq_left hm
      rw [Nat.fold_succ, cnt, g, ← ih (by omega)]
      by_cases e : a[m]'hm = b
      · rw [ite_eq_left (by simp [e]), ite_eq_left (by rw [e])]; rfl
      · rw [ite_eq_right (by simp [e]), ite_eq_right (fun h => e (UInt8.toNat_inj.mp h))]
  exact key a.size (Nat.le_refl _)

theorem slots_histogram (a : ByteArray) :
    slots (Histogram.histogram a) = packW .i64 256 fun i => box32 (cnt a i a.size) := by
  have hs : (Histogram.histogram a).size = 256 := by simp [Histogram.histogram]
  refine eq_packW (by decide) (by rw [size_slots, hs]; rfl) fun i hi => ?_
  have hv : _root_.Walsh.val (Histogram.histogram a) i = (Histogram.histogram a)[i]'(by omega) := by
    unfold _root_.Walsh.val; rw [Array.getElem?_eq_getElem (by omega)]; rfl
  rw [rd_slots _ (by omega), hv]
  have e : (Histogram.histogram a)[i]'(by omega) = Histogram.count a i.toUInt8 := by
    simp [Histogram.histogram]
  rw [e, count_eq, show i.toUInt8.toNat = i from (UInt8.toNat_ofNat').trans (Nat.mod_eq_of_lt hi)]

/-- `f 0 + ... + f (T - 1)`. -/
def sumT (f : Nat → BitVec 32) : Nat → BitVec 32
  | 0 => 0#32
  | t + 1 => sumT f t + f t

theorem sumT_congr {f g : Nat → BitVec 32} {T : Nat} (h : ∀ t, t < T → f t = g t) :
    sumT f T = sumT g T := by
  induction T with
  | zero => rfl
  | succ T ih => rw [sumT, sumT, ih fun t ht => h t (by omega), h T (by omega)]

/-- One more in one table is one more in the sum. -/
theorem sumT_one {f g : Nat → BitVec 32} {T k : Nat} (hk : k < T) (e : g k = f k + 1#32)
    (h : ∀ t, t ≠ k → g t = f t) : sumT g T = sumT f T + 1#32 := by
  induction T with
  | zero => omega
  | succ T ih =>
    rw [sumT, sumT]
    by_cases c : k = T
    · subst c
      rw [e, sumT_congr (g := f) fun t ht => h t (by omega), BitVec.add_assoc]
    · rw [ih (by omega), h T (Ne.symm c), BitVec.add_assoc, BitVec.add_assoc, BitVec.add_comm 1#32]

/-! ## The tables -/

/-- The tables together hold the counts of the first `n` bytes. -/
structure Tab (a : ByteArray) (T n : Nat) (s : St) : Prop where
  size : (s.bufs.get 1).size = 1024 * T
  sum : ∀ v, v < 256 → sumT (fun k => rd .i32 (s.bufs.get 1) (256 * k + v)) T = cnt a v n

theorem Tab.of_bufs {a : ByteArray} {T n : Nat} {s t : St} (h : Tab a T n s)
    (e : t.bufs.get 1 = s.bufs.get 1) : Tab a T n t :=
  ⟨by rw [e]; exact h.size, by rw [e]; exact h.sum⟩

variable {inp : Nat → ByteArray}

theorem get_ne (s : St) (x y : Var) (a : x.1.Val) (h : y ≠ x) :
    (s.setVar x a).vars.get y = s.vars.get y := Env.get_set_ne _ _ h

theorem ev_ne {s : St} {i n : Nat} (x : Var) (a : x.1.Val) (h : (.i64, i) ≠ x)
    (e : EvN s.vars (v64 i) n) : EvN (s.setVar x a).vars (v64 i) n :=
  (congrArg (BitVec.toNat (w := 64)) (get_ne s x (.i64, i) a h)).trans e

theorem at_ev {env : Env} {e : Exp .i64} {t v : Nat} (h : EvN env e v) (hv : v < 256) (ht : t < 8) :
    EvN env (at_ t e) ((256 * t + v) * 4) :=
  ((h.shl (k := 2) (by omega) (by omega)).add (.lit (1024 * t) (by omega)) (by omega)).to (by omega)

theorem inc_exec {a : ByteArray} {T n k : Nat} {s : St} {e : Exp .i64} (hT : T ≤ 8) (hk : k < T)
    (h : Tab a T n s) (he : EvN s.vars e (getB a n).toNat) :
    ((inc k e).exec inp s).ok = s.ok ∧ Tab a T (n + 1) ((inc k e).exec inp s) := by
  have hv := (getB a n).toNat_lt
  generalize hx : (getB a n).toNat = v at he hv
  let s1 := s.setVar (.i64, 4) ((at_ k e).eval s.vars)
  have o1 : EvN s1.vars (v64 4) ((256 * k + v) * 4) :=
    (congrArg (BitVec.toNat (w := 64)) (setVar_same s (.i64, 4) _)).trans (at_ev he hv (by omega))
  have z1 : (256 * k + v) * 4 + 4 ≤ (s1.bufs.get 1).size := by
    show _ ≤ (s.bufs.get 1).size
    rw [h.size]; omega
  let c : BitVec 32 := rd .i32 (s.bufs.get 1) (256 * k + v)
  let s2 := s1.setVar (.int .i32, 0) c
  have l : (Stmt.load .i32 0 (.priv 1) (v64 4)).exec inp s1 = s2 :=
    exec_load (w := .i32) (src := .priv 1) (i := 256 * k + v) o1 z1
  have o2 : EvN s2.vars (v64 4) ((256 * k + v) * 4) :=
    ev_ne (.int .i32, 0) c (by simp) o1
  have w : (Stmt.store .i32 1 (v64 4) (v32 0 + .lit 1#32)).exec inp s2 =
      s2.put .i32 1 (256 * k + v) (c + 1#32) :=
    (exec_store (w := .i32) (i := 256 * k + v) o2 z1).trans
      (congrArg (s2.put .i32 1 (256 * k + v)) (congrArg (· + 1#32) (setVar_same s1 (.int .i32, 0) c)))
  have r : (inc k e).exec inp s = s2.put .i32 1 (256 * k + v) (c + 1#32) := by
    show (Stmt.store .i32 1 (v64 4) (v32 0 + .lit 1#32)).exec inp
      ((Stmt.load .i32 0 (.priv 1) (v64 4)).exec inp s1) = _
    rw [l, w]
  rw [r]
  have p : ∀ j, rd .i32 ((s2.put .i32 1 (256 * k + v) (c + 1#32)).bufs.get 1) j =
      if j = 256 * k + v then c + 1#32 else rd .i32 (s.bufs.get 1) j :=
    fun j => put_rd (s := s2) (by decide) _ j z1
  refine ⟨rfl, (put_size (s := s2) _ 1 z1).trans h.size, fun u hu => ?_⟩
  rw [cnt, hx, ← h.sum u hu]
  by_cases q : v = u
  · subst q
    rw [ite_eq_left rfl]
    exact sumT_one hk ((p _).trans (ite_eq_left rfl)) fun t ht => (p _).trans (ite_eq_right (by omega))
  · rw [ite_eq_right q]
    exact sumT_congr fun t _ => (p _).trans (ite_eq_right (by omega))

/-! ## Blocks -/

theorem exec_block (l : List Stmt) (s : St) :
    (block l).exec inp s = l.foldl (fun t c => c.exec inp t) s := by
  induction l generalizing s with
  | nil => rfl
  | cons c r ih =>
    cases r with
    | nil => rfl
    | cons d r => exact ih _

/-- An invariant over the parts `f 0, ..., f (n - 1)` of a block. -/
theorem block_rule {f : Nat → Stmt} {n : Nat} {s : St} (P : Nat → St → Prop) (h0 : P 0 s)
    (hs : ∀ j t, j < n → P j t → P (j + 1) ((f j).exec inp t)) :
    P n ((block ((List.range n).map f)).exec inp s) := by
  rw [exec_block]
  induction n with
  | zero => exact h0
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.foldl_append]
    exact hs n _ (by omega) (ih fun j t hj => hs j t (by omega))

/-! ## The loops -/

theorem byteOf_ev {env : Env} {a : ByteArray} {o j : Nat} (hj : j < 8)
    (h : env.get (.i64, 3) = BitVec.ofNat 64 (readLE a o 8)) :
    EvN env (byteOf j) (getB a (o + j)).toNat := by
  have hw : EvN env (v64 3) (readLE a o 8) :=
    (congrArg (BitVec.toNat (w := 64)) h).trans ((BitVec.toNat_ofNat _ _).trans
      (Nat.mod_eq_of_lt (readLE_lt a o 8)))
  have hs : EvN env (lshr (v64 3) (8 * j)) (readLE a o 8 / 2 ^ (8 * j)) := hw.lshr (by omega)
  have e : (byteOf j).eval env = (show BitVec 64 from (lshr (v64 3) (8 * j)).eval env) &&& 255#64 := rfl
  unfold EvN at hs ⊢
  rw [e]
  refine (BitVec.toNat_and _ _).trans ?_
  rw [hs, ← readLE_digit a o 8 j hj, Nat.pow_mul]
  exact Nat.and_two_pow_sub_one_eq_mod _ 8

theorem eight_exec {T n : Nat} {s : St} (h0 : 0 < T) (hT : T ≤ 8) (h : Tab (inp 0) T n s)
    (h2 : EvN s.vars (v64 2) n) (hn : n + 8 ≤ (inp 0).size) :
    ((eight T).exec inp s).ok = s.ok ∧ Tab (inp 0) T (n + 8) ((eight T).exec inp s) := by
  let w : BitVec 64 := BitVec.ofNat 64 (readLE (inp 0) n 8)
  let s1 := s.setVar (.i64, 3) w
  have l : (Stmt.load .i64 3 (.inp 0) (v64 2)).exec inp s = s1 := by
    unfold EvN at h2
    simp only [Stmt.exec, h2]
    rw [need_true _ (decide_eq_true (show n + IntWidth.i64.byteSize ≤ (Src.get inp s (.inp 0)).size from hn))]; rfl
  have k := block_rule (inp := inp) (f := fun j => inc (j % T) (byteOf j)) (n := 8) (s := s1)
    (fun j t => t.vars.get (.i64, 3) = w ∧ t.ok = s.ok ∧ Tab (inp 0) T (n + j) t)
    ⟨setVar_same s (.i64, 3) w, rfl, h.of_bufs rfl⟩ fun j t hj ⟨p3, pk, pt⟩ => by
      obtain ⟨r1, r2⟩ := inc_exec (inp := inp) hT (Nat.mod_lt j h0) pt (byteOf_ev hj p3)
      exact ⟨(exec_vars inp (inc (j % T) (byteOf j)) (v := (.i64, 3))
        (by simp [inc, Stmt.assigned]) t).trans p3, r1.trans pk, r2⟩
  have e : (eight T).exec inp s =
      (block ((List.range 8).map fun j => inc (j % T) (byteOf j))).exec inp s1 := by
    rw [← l]; rfl
  rw [e]; exact k.2

theorem one_exec {T n : Nat} {s : St} (h0 : 0 < T) (hT : T ≤ 8) (h : Tab (inp 0) T n s)
    (h2 : EvN s.vars (v64 2) n) (hn : n < (inp 0).size) :
    (one.exec inp s).ok = s.ok ∧ Tab (inp 0) T (n + 1) (one.exec inp s) := by
  let w : BitVec 8 := BitVec.ofNat 8 (readLE (inp 0) n 1)
  let s1 := s.setVar (.int .i8, 0) w
  have l : (Stmt.load .i8 0 (.inp 0) (v64 2)).exec inp s = s1 := by
    unfold EvN at h2
    simp only [Stmt.exec, h2]
    rw [need_true _ (decide_eq_true (show n + IntWidth.i8.byteSize ≤ (Src.get inp s (.inp 0)).size from hn))]; rfl
  have hw : w.toNat = (getB (inp 0) n).toNat := by
    have := (getB (inp 0) n).toNat_lt
    show (BitVec.ofNat 8 _).toNat = _
    rw [BitVec.toNat_ofNat, readLE, readLE]; omega
  have ev : EvN s1.vars (.conv false .i64 (.var 0 : Exp .i8)) (getB (inp 0) n).toNat := by
    have e : (Exp.conv false .i64 (.var 0 : Exp .i8)).eval s1.vars = w.setWidth 64 :=
      congrArg (BitVec.setWidth 64) (setVar_same s (.int .i8, 0) w)
    unfold EvN; rw [e]
    refine (BitVec.toNat_setWidth _ _).trans ?_
    rw [hw]
    exact Nat.mod_eq_of_lt (Nat.lt_trans (getB (inp 0) n).toNat_lt (by decide))
  have e : one.exec inp s = (inc 0 (.conv false .i64 (.var 0 : Exp .i8))).exec inp s1 := by
    rw [← l]; rfl
  rw [e]
  exact inc_exec (s := s1) hT h0 (h.of_bufs rfl) ev

/-- The first `n` slots of the result are written. -/
def Out (a : ByteArray) (n : Nat) (s : St) : Prop :=
  (s.bufs.get 0).size = 2048 ∧ ∀ i, i < n → rd .i64 (s.bufs.get 0) i = box32 (cnt a i a.size)

theorem merge_exec {a : ByteArray} {T n : Nat} {s : St} (hT : T ≤ 8) (h : Tab a T a.size s)
    (o : Out a n s) (h2 : EvN s.vars (v64 2) n) (hn : n < 256) :
    ((merge T).exec inp s).ok = s.ok ∧ Tab a T a.size ((merge T).exec inp s) ∧
      Out a (n + 1) ((merge T).exec inp s) := by
  let f : Nat → BitVec 32 := fun k => rd .i32 (s.bufs.get 1) (256 * k + n)
  let s1 := s.setVar (.int .i32, 1) 0#32
  obtain ⟨p1, p2, pk, pb⟩ := block_rule (inp := inp) (f := addT) (n := T) (s := s1)
    (fun k t => t.vars.get (.int .i32, 1) = sumT f k ∧ EvN t.vars (v64 2) n ∧ t.ok = s.ok ∧
      t.bufs = s.bufs)
    ⟨setVar_same s (.int .i32, 1) _,
      ev_ne (.int .i32, 1) _ (by simp) h2, rfl, rfl⟩
    fun k t hk ⟨q1, q2, qk, qb⟩ => by
      let t1 := t.setVar (.int .i32, 0) (f k)
      have l : (Stmt.load .i32 0 (.priv 1) (at_ k (v64 2))).exec inp t = t1 := by
        have := exec_load (inp := inp) (s := t) (w := .i32) (x := 0) (src := .priv 1) (i := 256 * k + n)
          (at_ev q2 hn (by omega)) (by
            show _ ≤ (t.bufs.get 1).size
            rw [qb, h.size]; show (256 * k + n) * 4 + 4 ≤ _; omega)
        rw [this]
        exact congrArg (fun b => t.setVar (.int .i32, 0) (rd .i32 (Bufs.get b 1) (256 * k + n))) qb
      have e : (addT k).exec inp t = t1.setVar (.int .i32, 1) (sumT f (k + 1)) := by
        show (Stmt.set .i32 1 (v32 1 + v32 0)).exec inp
          ((Stmt.load .i32 0 (.priv 1) (at_ k (v64 2))).exec inp t) = _
        rw [l]
        refine congrArg (t1.setVar (.int .i32, 1)) ?_
        exact congr (congrArg HAdd.hAdd ((get_ne t (.int .i32, 0) (.int .i32, 1) _
          (by simp)).trans q1)) (setVar_same t (.int .i32, 0) _)
      rw [e]
      exact ⟨setVar_same t1 (.int .i32, 1) _,
        ev_ne (.int .i32, 1) _ (by simp) (ev_ne (.int .i32, 0) _ (by simp) q2), qk, qb⟩
  have e : (merge T).exec inp s = (Stmt.store .i64 0 (shl (v64 2) 3)
      (shl (.conv false .i64 (v32 1)) 1 + c64 1)).exec inp
        ((block ((List.range T).map addT)).exec inp s1) := rfl
  rw [e]
  generalize (block ((List.range T).map addT)).exec inp s1 = t at p1 p2 pk pb ⊢
  have z : n * 8 + 8 ≤ (t.bufs.get 0).size := by rw [pb, o.1]; omega
  have v : (shl (.conv false .i64 (v32 1)) 1 + c64 1).eval t.vars = box32 (cnt a n a.size) := by
    rw [← h.sum n hn, ← box32_eq, ← p1]; rfl
  have w : (Stmt.store .i64 0 (shl (v64 2) 3) (shl (.conv false .i64 (v32 1)) 1 + c64 1)).exec inp t =
      t.put .i64 0 n (box32 (cnt a n a.size)) :=
    (exec_store (w := .i64) (i := n) (p2.shl (k := 3) (by omega) (by omega)) z).trans
      (congrArg (t.put .i64 0 n) v)
  rw [w]
  refine ⟨pk, h.of_bufs ((put_get_ne t .i64 (b := 0) (c := 1) n _ (by decide)).trans (by rw [pb])),
    (put_size _ 0 z).trans (by rw [pb]; exact o.1), fun i hi => ?_⟩
  refine (put_rd (by decide) _ _ z).trans ?_
  by_cases c : i = n
  · exact (ite_eq_left c).trans (by rw [c])
  · exact (ite_eq_right c).trans (by rw [pb]; exact o.2 i (by omega))

theorem sumT_zero (T : Nat) : sumT (fun _ => 0#32) T = 0#32 := by
  induction T with
  | zero => rfl
  | succ T ih => rw [sumT, ih]; rfl

theorem body_exec {T : Nat} {s : St} (h0 : 0 < T) (hT : T ≤ 8) (small : (inp 0).size < 2 ^ 63)
    (v0 : EvN s.vars (v64 0) (inp 0).size) (ok : s.ok = true) (tab : Tab (inp 0) T 0 s)
    (o : (s.bufs.get 0).size = 2048) :
    ((body T).exec inp s).ok = true ∧ Out (inp 0) 256 ((body T).exec inp s) := by
  generalize hn : (inp 0).size = n at small v0
  let s1 := (Stmt.set .i64 1 (shl (lshr (v64 0) 3) 3)).exec inp s
  have a1 : EvN s1.vars (v64 1) (n / 8 * 8) :=
    (congrArg (BitVec.toNat (w := 64)) (setVar_same s (.i64, 1) _)).trans
      ((v0.lshr (k := 3) (by omega)).shl (k := 3) (by omega) (by omega))
  have a0 : EvN s1.vars (v64 0) n :=
    ev_ne (.i64, 1) _ (by simp) v0
  obtain ⟨k2, t2⟩ := for_rule (inp := inp) (x := 2) (lo := c64 0) (hi := v64 1) (step := c64 8)
    (body := eight T) (s := s1) (l := 0) (h := n / 8 * 8) (d := 8)
    (fun k t => Tab (inp 0) T (8 * k) t) (.lit 0 (by omega)) a1 (.lit 8 (by omega)) (by omega)
    (by omega) ok (fun _ _ _ h => h.of_bufs rfl) (tab.of_bufs rfl) fun k t hk hP hok _ hv => by
      have r := eight_exec (inp := inp) h0 hT hP (hv.trans (by omega)) (by omega)
      exact ⟨r.1.trans hok, r.2⟩
  have e2 : 8 * trip 0 (n / 8 * 8) 8 = n / 8 * 8 := by
    unfold trip; rw [ite_eq_right (by omega)]; omega
  rw [e2] at t2
  let s2 := (Stmt.for_ 2 (c64 0) (v64 1) (c64 8) (eight T)).exec inp s1
  have keep : ∀ i, i < 2 → s2.vars.get (.i64, i) = s1.vars.get (.i64, i) := fun i hi =>
    exec_vars inp _ (fun h => by
      simp [Stmt.assigned, eight, block, inc, List.range, List.range.loop] at h; omega) s1
  obtain ⟨k3, t3⟩ := for_rule (inp := inp) (x := 2) (lo := v64 1) (hi := v64 0) (step := c64 1)
    (body := one) (s := s2) (l := n / 8 * 8) (h := n) (d := 1)
    (fun k t => Tab (inp 0) T (n / 8 * 8 + k) t)
    ((congrArg (BitVec.toNat (w := 64)) (keep 1 (by omega))).trans a1)
    ((congrArg (BitVec.toNat (w := 64)) (keep 0 (by omega))).trans a0) (.lit 1 (by omega)) (by omega)
    (by omega) k2 (fun _ _ _ h => h.of_bufs rfl) t2 fun k t hk hP hok _ hv => by
      have r := one_exec (inp := inp) h0 hT hP (hv.trans (by omega)) (by omega)
      exact ⟨r.1.trans hok, r.2⟩
  have e3 : n / 8 * 8 + trip (n / 8 * 8) n 1 = (inp 0).size := by
    unfold trip; rw [ite_eq_right (by omega)]; omega
  rw [e3] at t3
  let s3 := (Stmt.for_ 2 (v64 1) (v64 0) (c64 1) one).exec inp s2
  have o3 : (s3.bufs.get 0).size = 2048 :=
    ((exec_size inp _ s2 0).trans (exec_size inp _ s1 0)).trans o
  obtain ⟨k4, _, t4⟩ := for_rule (inp := inp) (x := 2) (lo := c64 0) (hi := c64 256) (step := c64 1)
    (body := merge T) (s := s3) (l := 0) (h := 256) (d := 1)
    (fun k t => Tab (inp 0) T (inp 0).size t ∧ Out (inp 0) k t) (.lit 0 (by omega))
    (.lit 256 (by omega)) (.lit 1 (by omega)) (by omega) (by omega) k3
    (fun _ _ _ h => ⟨h.1.of_bufs rfl, h.2⟩) ⟨t3, o3, fun _ h => by omega⟩
    fun k t hk hP hok _ hv => by
      have r := merge_exec (inp := inp) hT hP.1 hP.2 (hv.trans (by omega)) (by omega)
      exact ⟨r.1.trans hok, r.2⟩
  exact ⟨k4, t4⟩

/-! ## The program -/

theorem rd_zeros (n i : Nat) : rd .i32 (zeros n) i = 0#32 := by
  have z : ∀ k off, readLE (zeros n) off k = 0 := by
    intro k
    induction k with
    | zero => intro _; rfl
    | succ k ih =>
      intro off
      rw [readLE, ih, getB_zeros]; rfl
  unfold rd; rw [z]; rfl

theorem block_allocs {l : List Stmt} (h : ∀ c ∈ l, c.allocs = false) : (block l).allocs = false := by
  induction l with
  | nil => rfl
  | cons c r ih =>
    cases r with
    | nil => exact h c (by simp)
    | cons d r =>
      show (c.allocs || (block (d :: r)).allocs) = false
      rw [h c (by simp), ih fun x hx => h x (List.mem_cons_of_mem _ hx)]; rfl

theorem body_allocs (T : Nat) : (body T).allocs = false := by
  have b1 := block_allocs (l := (List.range 8).map fun j => inc (j % T) (byteOf j)) (by
    intro c hc; obtain ⟨j, _, rfl⟩ := List.mem_map.mp hc; rfl)
  have b2 := block_allocs (l := (List.range T).map addT) (by
    intro c hc; obtain ⟨j, _, rfl⟩ := List.mem_map.mp hc; rfl)
  have b3 : ∀ e, (inc 0 e).allocs = false := fun _ => rfl
  simp [body, eight, one, merge, Stmt.allocs, b1, b2, b3]

theorem start_ok (T : Nat) (a : ByteArray) (small : a.size < 2 ^ 63) :
    let s := (histK T).start [.bytes a]
    EvN s.vars (v64 0) a.size ∧ s.bufs.get 0 = zeros 2048 ∧ s.ok = true ∧ s.used = 0 :=
  ⟨(BitVec.toNat_ofNat _ _).trans (Nat.mod_eq_of_lt (show a.size < 2 ^ 64 by omega)),
    Bufs.get_put_same _ _ _, rfl, rfl⟩

theorem histK_run {T : Nat} (h0 : 0 < T) (hT : T ≤ 8) (a : ByteArray) (small : a.size < 2 ^ 63) :
    ((histK T).run [.bytes a]).ok = true ∧
      ((histK T).run [.bytes a]).bufs.get 0 = slots (Histogram.histogram a) ∧
      ((histK T).run [.bytes a]).used = 1024 * T + 32 := by
  have hrun : (histK T).run [.bytes a] = (Stmt.alloc 1 (c64 (1024 * T)) (body T)).exec
      (inputBuf [.bytes a]) ((histK T).start [.bytes a]) := rfl
  have hin : inputBuf [.bytes a] 0 = a := rfl
  obtain ⟨v0, b0, ok0, u0⟩ := start_ok T a small
  rw [hrun]
  generalize (histK T).start [.bytes a] = s at v0 b0 ok0 u0 ⊢
  generalize inputBuf [.bytes a] = inp at hin ⊢
  subst hin
  have hz : ((c64 (1024 * T)).eval s.vars).toNat = 1024 * T := EvN.lit (env := s.vars) _ (by omega)
  obtain ⟨a1, a2, a3⟩ := alloc_exec (inp := inp) (s := s) (b := body T) hz (body_allocs T)
  have b1 : (s.push 1 (1024 * T)).bufs.get 1 = zeros (1024 * T) := Bufs.get_put_same _ _ _
  have b2 : (s.push 1 (1024 * T)).bufs.get 0 = zeros 2048 :=
    (Bufs.get_put_ne s.bufs _ (by decide)).trans b0
  have tab : Tab (inp 0) T 0 (s.push 1 (1024 * T)) := by
    refine ⟨by rw [b1, size_zeros], fun v _ => ?_⟩
    rw [b1, cnt, ← sumT_zero T]
    exact sumT_congr fun _ _ => rd_zeros _ _
  have ok : (s.push 1 (1024 * T)).ok = true := by
    show (s.ok && decide (1024 * T < 2 ^ 63)) = true
    rw [ok0, Bool.true_and]; exact decide_eq_true (by omega)
  obtain ⟨r1, r2, r3⟩ := body_exec (inp := inp) (s := s.push 1 (1024 * T)) h0 hT small v0 ok tab
    (by rw [b2, size_zeros])
  refine ⟨a1.trans r1, a2.trans ?_, a3.trans (by rw [u0]; omega)⟩
  rw [slots_histogram]
  exact eq_packW (by decide) r2 r3

/-- **Source equality, for 1 to 8 tables.** For every byte array below `2^63` bytes the program stays in
its buffers, returns the payload of the source function's answer, and asks for `1024 * T + 32` bytes. -/
theorem histK_correct {T : Nat} (h0 : 0 < T) (hT : T ≤ 8) (a : ByteArray) (small : a.size < 2 ^ 63) :
    (histK T).inBounds [.bytes a] = true ∧
      (histK T).denote [.bytes a] = .buf (slots (Histogram.histogram a)) ∧
      (histK T).used [.bytes a] = 1024 * T + 32 :=
  have h := histK_run h0 hT a small
  ⟨h.1, congrArg Res.buf h.2.1, h.2.2⟩

theorem hist_check : hist.check = true := by decide +kernel

/-- For the function of the user, by `Eq.refl`. -/
theorem user_histogram {f : ByteArray → Array UInt32} (h : f = Histogram.histogram) (a : ByteArray)
    (small : a.size < 2 ^ 63) :
    hist.inBounds [.bytes a] = true ∧ hist.denote [.bytes a] = .buf (slots (f a)) ∧
      hist.used [.bytes a] = 2080 := by
  subst h; exact histK_correct (T := 2) (by decide) (by decide) a small

#print axioms histK_correct
#print axioms hist_check
#print axioms user_histogram

end LeanNative.Loop.Hist
