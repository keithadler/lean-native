import LeanNative.Roadmap.Loop.MaxSubLanesProof
import LeanNative.Roadmap.Loop.SSAProof

/-! # `maxlanesK`: the loops around the lanes, the join, and the final theorems -/

namespace LeanNative.Loop.MaxSub

open LeanNative.Backend.TargetIR LeanNative.Backend.LLVMAst LeanNative.Loop.Demo
open _root_.MaxSub (val val_eq onePass maxSubarray onePass_eq el Ln LaneOk smax32 laneOk_zero
  or_small join_eq)

variable {inp : Nat → ByteArray}

theorem lv_setVar (s : St) {v : Var} (b : v.1.Val) {x : Nat} (h : V16 x ≠ v) (l : Nat) :
    lv (s.setVar v b) x l = lv s x l := congrArg (at16 · l) (setVar_ne s b h)

/-! ## All steps of the lanes -/

theorem clear_exec (s : St) : (clear.exec inp s).ok = s.ok ∧
    ∀ x, x < 5 → ∀ l, l < 16 → lv (clear.exec inp s) x l = 0#32 :=
  block_range (fun x => vs x (lit16 0)) (fun K t => t.ok = s.ok ∧
      ∀ x, x < K → ∀ l, l < 16 → lv t x l = 0#32) (s := s) ⟨rfl, fun x h => by omega⟩ 5
    fun K t _ ⟨P1, P2⟩ => ⟨P1, fun x hx l hl => by
      by_cases e : x = K
      · subst e; rw [lv_same, le_lit _ hl]
      · rw [lv_ne _ _ _ e]; exact P2 x (by omega) l hl⟩

theorem Lanes.setVar {s : St} {a : Array Int32} {p m i : Nat} (h : Lanes a p m i s) (x : Nat)
    (b : BitVec 64) : Lanes a p m i (s.setVar (.i64, x) b) := fun l hl => by
  have e : ∀ y, lv (s.setVar (.i64, x) b) y l = lv s y l := fun y => lv_setVar s (v := (.i64, x)) b (x := y) (by simp) l
  have e' : lnOf (s.setVar (.i64, x) b) l = lnOf s l := by simp only [lnOf, e]
  rw [e', e]; exact h l hl

theorem down_ev {s : St} {m j : Nat} (h6 : Num s 26 m) (hj : j < 64) (hm : m ≤ 8128) :
    EvN s.vars (down j) (m / 2 ^ j * 2 ^ j) :=
  (h6.ev.lshr hj).shl hj (Nat.lt_of_le_of_lt (Nat.div_mul_le_self m _) (by omega))

theorem frame27 {c : Stmt} (h : (c.assigned.all fun v => decide (v.1 = .i64 → v.2 = 27)) = true)
    {x : Nat} (hx : x ≠ 27) (s : St) : (c.exec inp s).vars.get (.i64, x) = s.vars.get (.i64, x) :=
  exec_vars inp c (fun m => hx (of_decide_eq_true (List.all_eq_true.1 h _ m) rfl)) s

/-- The last positions: from `u` to `w`, where `w = u` or `w = u + 2 ^ j`. -/
theorem more_exec {s : St} {a : Array Int32} {p m j u w : Nat} (hin : inp 0 = slots32 a)
    (h11 : Num s 31 p) (h6 : Num s 26 m) (hu : EvN s.vars (down (j + 1)) u) (hw : EvN s.vars (down j) w)
    (hj : 2 ^ j ≤ 8) (huw : w = u ∨ w = u + 2 ^ j ∧ 8 ≤ w) (hwm : w ≤ m) (hm : m ≤ 8128)
    (hb : p + 16 * m ≤ a.size) (hN : a.size ≤ 2 ^ 32) (H : Lanes a p m u s) :
    ((more j).exec inp s).ok = s.ok ∧ Lanes a p m w ((more j).exec inp s) := by
  have hc : (more j).exec inp s = if u < w then
      (Stmt.seq (set 27 (down j - c64 8)) (roundOf (2 ^ j))).exec inp s else Stmt.skip.exec inp s :=
    exec_ite (hu.ult hw)
  rw [hc]
  by_cases c : u < w
  · rw [ite_eq_left c]
    have ha : w - 8 + (8 - 2 ^ j) = u := by generalize 2 ^ j = q at hj huw ⊢; omega
    let s1 := s.setVar (.i64, 27) ((down j - c64 8).eval s.vars)
    have e : (Stmt.seq (set 27 (down j - c64 8)) (roundOf (2 ^ j))).exec inp s =
      (roundOf (2 ^ j)).exec inp s1 := rfl
    have h7 : Num s1 27 (w - 8) := (congrArg _ (setVar_same s (.i64, 27) _)).trans
      (hw.sub (.lit 8 (by omega)) (by omega))
    have r := roundOf_exec (inp := inp) (s := s1) (n := 2 ^ j) hin hj
      (h11.congr (setVar_ne s _ (by simp))) h7 (h6.congr (setVar_ne s _ (by simp))) (by omega) (by omega) hN
      (by rw [ha]; exact H.setVar 27 _)
    rw [e]; rw [show w - 8 + 8 = w by omega] at r; exact r
  · rw [ite_eq_right c, show w = u by generalize 2 ^ j = q at huw; omega]; exact ⟨rfl, H⟩

theorem lanes_exec {s : St} {a : Array Int32} {p m : Nat} (hin : inp 0 = slots32 a)
    (ok : s.ok = true) (h11 : Num s 31 p) (h6 : Num s 26 m) (hm : m ≤ 8128) (h8 : m = 0 ∨ 8 ≤ m)
    (hb : p + 16 * m ≤ a.size) (hN : a.size ≤ 2 ^ 32) (H : Lanes a p m 0 s) :
    (lanes.exec inp s).ok = true ∧ Lanes a p m m (lanes.exec inp s) := by
  let l0 : Stmt := .for_ 27 (c64 0) (down 3) (c64 8) (roundOf 8)
  have key := for_rule (inp := inp) (x := 27) (lo := c64 0) (hi := down 3) (step := c64 8)
    (body := roundOf 8) (s := s) (fun k t => Lanes a p m (k * 8) t)
    (.lit 0 (by omega)) (down_ev h6 (by omega) hm) (.lit 8 (by omega)) (by omega) (by omega) ok
    (fun k t b h => h.setVar 27 b) (by rw [Nat.zero_mul]; exact H) (by
      intro k t hk P ht ar h7
      rw [Nat.zero_add] at hk h7
      obtain ⟨r1, r2⟩ := roundOf_exec (inp := inp) (n := 8) hin (by omega)
        (h11.congr (ar.vars (.i64, 31) (by decide) (by decide +kernel))) h7
        (h6.congr (ar.vars (.i64, 26) (by decide) (by decide +kernel))) (by omega) (by omega) hN P
      exact ⟨r1.trans ht, by rw [Nat.succ_mul]; exact r2⟩)
  rw [show (2 : Nat) ^ 3 = 8 from rfl, trip_mul (by omega)] at key
  let s0 := l0.exec inp s
  let s1 := (more 2).exec inp s0
  let s2 := (more 1).exec inp s1
  have e : lanes.exec inp s = (more 0).exec inp s2 := rfl
  have f0 := fun x (hx : x ≠ 27) => frame27 (inp := inp) (c := l0) (by decide +kernel) hx s
  have f1 := fun x (hx : x ≠ 27) => frame27 (inp := inp) (c := more 2) (by decide +kernel) hx s0
  have f2 := fun x (hx : x ≠ 27) => frame27 (inp := inp) (c := more 1) (by decide +kernel) hx s1
  have a6 : Num s0 26 m := h6.congr (f0 26 (by omega))
  have a11 : Num s0 31 p := h11.congr (f0 31 (by omega))
  have b6 : Num s1 26 m := a6.congr (f1 26 (by omega))
  have b11 : Num s1 31 p := a11.congr (f1 31 (by omega))
  have c6 : Num s2 26 m := b6.congr (f2 26 (by omega))
  have c11 : Num s2 31 p := b11.congr (f2 31 (by omega))
  have r1 := more_exec (inp := inp) (j := 2) hin a11 a6 (down_ev a6 (by omega) hm) (down_ev a6 (by omega) hm)
    (by omega) (by omega) (by omega) hm hb hN key.2
  have r2 := more_exec (inp := inp) (j := 1) hin b11 b6 (down_ev b6 (by omega) hm) (down_ev b6 (by omega) hm)
    (by omega) (by omega) (by omega) hm hb hN r1.2
  have r3 := more_exec (inp := inp) (j := 0) hin c11 c6 (down_ev c6 (by omega) hm) (down_ev c6 (by omega) hm)
    (by omega) (by omega) (by omega) hm hb hN r2.2
  rw [e]
  exact ⟨r3.1.trans (r2.1.trans (r1.1.trans key.1)), by simpa using r3.2⟩

/-! ## The magnitude test -/

theorem orRot_small (s : St) {n : Nat} (hn : n ≤ 8)
    (hm : ∀ l, l < n → maskAt ((List.range 16).map (· + n)) 16 l = l + n)
    (h : ∀ l, l < n → (lv ((orRot n).exec inp s) 4 l).toNat < 2 ^ 18) :
    ∀ l, l < 2 * n → (lv s 4 l).toNat < 2 ^ 18 := by
  have e : ∀ l, l < n → lv ((orRot n).exec inp s) 4 l = lv s 4 l ||| lv s 4 (l + n) := fun l hl => by
    rw [orRot, lv_same, le_bin _ _ _ (by omega), rot, le_shuffle _ _ _ (by omega), hm l hl,
      ite_eq_left (by omega)]; rfl
  intro l hl
  by_cases c : l < n
  · exact (or_small (e l c ▸ h l c)).1
  · have := (or_small (e (l - n) (by omega) ▸ h (l - n) (by omega))).2
    rwa [show l - n + n = l by omega] at this

theorem bits_exec (s : St) : (bits.exec inp s).ok = s.ok ∧
    ((show BitVec 32 from (bits.exec inp s).vars.get (.int .i32, 0)).toNat < 2 ^ 18 →
      ∀ l, l < 16 → (lv s 4 l).toNat < 2 ^ 18) := by
  let s1 := (orRot 8).exec inp s
  let s2 := (orRot 4).exec inp s1
  let s3 := (orRot 2).exec inp s2
  let s4 := (orRot 1).exec inp s3
  have e : bits.exec inp s = s4.setVar (.int .i32, 0) (lv s4 4 0) := rfl
  refine ⟨rfl, fun h => ?_⟩
  rw [e] at h
  have h0 : (lv s4 4 0).toNat < 2 ^ 18 :=
    (congrArg BitVec.toNat (setVar_same s4 (.int .i32, 0) (lv s4 4 0))) ▸ h
  have r3 := orRot_small (inp := inp) s3 (n := 1) (by omega) (by decide) fun l hl => by
    obtain rfl : l = 0 := by omega
    exact h0
  have r2 := orRot_small (inp := inp) s2 (n := 2) (by omega) (by decide) r3
  have r1 := orRot_small (inp := inp) s1 (n := 4) (by omega) (by decide) r2
  exact orRot_small (inp := inp) s (n := 8) (by omega) (by decide) r1

/-! ## The join -/

/-- The state of the scan after `k` elements. -/
def At (a : Array Int32) (k : Nat) (s : St) : Prop :=
  s.vars.get (.i64, 4) = (_root_.MaxSub.scan a k).1.toBitVec ∧
    s.vars.get (.i64, 3) = (_root_.MaxSub.scan a k).2.toBitVec

theorem At.congr {a : Array Int32} {k : Nat} {s t : St} (h : At a k s)
    (e4 : t.vars.get (.i64, 4) = s.vars.get (.i64, 4))
    (e3 : t.vars.get (.i64, 3) = s.vars.get (.i64, 3)) : At a k t := ⟨e4.trans h.1, e3.trans h.2⟩

theorem smax_ev {env : Env} {a b : Exp .i64} {x y : Int64} (ha : a.eval env = x.toBitVec)
    (hb : b.eval env = y.toBitVec) : (smax a b).eval env = (if x < y then y else x).toBitVec := by
  have e : (smax a b).eval env =
    if truth (BitVec.ofBool ((a.eval env).slt (b.eval env))) then b.eval env else a.eval env := rfl
  rw [e, ha, hb]; exact smax_eq x y

theorem add_ev {env : Env} {a b : Exp .i64} {x y : Int64} (ha : a.eval env = x.toBitVec)
    (hb : b.eval env = y.toBitVec) : (a + b).eval env = (x + y).toBitVec := by
  have e : (a + b).eval env = a.eval env + b.eval env := rfl
  rw [e, ha, hb]; exact Int64.toBitVec_add.symm

theorem wide_ev {env : Env} {x : Nat} {v : BitVec 32} (h : env.get (.int .i32, x) = v) :
    (wide x).eval env = (Int32.ofBitVec v).toInt64.toBitVec := by
  have e : (wide x).eval env = (show BitVec 32 from env.get (.int .i32, x)).signExtend 64 := rfl
  rw [e, h, Int32.toBitVec_toInt64]; rfl

theorem join_exec (s : St) (g : Nat) {u z : Int64} (h4 : s.vars.get (.i64, 4) = u.toBitVec)
    (h3 : s.vars.get (.i64, 3) = z.toBitVec) : ((join g).exec inp s).ok = s.ok ∧
      ((join g).exec inp s).vars.get (.i64, 4) = ((lnOf s (laneOf g)).join u z).1.toBitVec ∧
      ((join g).exec inp s).vars.get (.i64, 3) = ((lnOf s (laneOf g)).join u z).2.toBitVec := by
  let l := laneOf g
  let s1 := s.setVar (.int .i32, 1) (lv s 0 l)
  let s2 := s1.setVar (.int .i32, 2) (lv s1 1 l)
  let s3 := s2.setVar (.int .i32, 3) (lv s2 2 l)
  let s4 := s3.setVar (.int .i32, 4) (lv s3 3 l)
  let e3 := smax (v64 3) (smax (wide 4) (v64 4 + wide 2))
  let e4 := smax (wide 3) (v64 4 + wide 1)
  let s5 := s4.setVar (.i64, 3) (e3.eval s4.vars)
  let s6 := s5.setVar (.i64, 4) (e4.eval s5.vars)
  have e : (join g).exec inp s = s6 := rfl
  have a2 : lv s1 1 l = lv s 1 l := lv_setVar _ _ (by simp) _
  have a3 : lv s2 2 l = lv s 2 l := (lv_setVar _ _ (by simp) _).trans (lv_setVar _ _ (by simp) _)
  have a4 : lv s3 3 l = lv s 3 l :=
    (lv_setVar _ _ (by simp) _).trans ((lv_setVar _ _ (by simp) _).trans (lv_setVar _ _ (by simp) _))
  have g64 : ∀ x, s4.vars.get (.i64, x) = s.vars.get (.i64, x) := fun x =>
    (setVar_ne s3 _ (by simp)).trans ((setVar_ne s2 _ (by simp)).trans
      ((setVar_ne s1 _ (by simp)).trans (setVar_ne s _ (by simp))))
  have r4 : s4.vars.get (.int .i32, 4) = lv s 3 l := (setVar_same s3 (.int .i32, 4) _).trans a4
  have r3 : s4.vars.get (.int .i32, 3) = lv s 2 l :=
    (setVar_ne s3 _ (by simp)).trans ((setVar_same s2 (.int .i32, 3) _).trans a3)
  have r2 : s4.vars.get (.int .i32, 2) = lv s 1 l :=
    (setVar_ne s3 _ (by simp)).trans ((setVar_ne s2 _ (by simp)).trans
      ((setVar_same s1 (.int .i32, 2) _).trans a2))
  have r1 : s4.vars.get (.int .i32, 1) = lv s 0 l :=
    (setVar_ne s3 _ (by simp)).trans ((setVar_ne s2 _ (by simp)).trans
      ((setVar_ne s1 _ (by simp)).trans (setVar_same s (.int .i32, 1) _)))
  have k3 : e3.eval s4.vars = ((lnOf s l).join u z).2.toBitVec := smax_ev (env := s4.vars) (a := v64 3) ((g64 3).trans h3)
    (smax_ev (wide_ev r4) (add_ev (a := v64 4) ((g64 4).trans h4) (wide_ev r2)))
  have k4 : e4.eval s5.vars = ((lnOf s l).join u z).1.toBitVec := smax_ev (env := s5.vars) (wide_ev (x := 3) ((setVar_ne s4 _ (by simp)).trans r3))
    (add_ev (a := v64 4) (((setVar_ne s4 _ (by simp)).trans (g64 4)).trans h4)
      (wide_ev (x := 1) ((setVar_ne s4 _ (by simp)).trans r1)))
  rw [e]
  have q4 : s6.vars.get (.i64, 4) = e4.eval s5.vars := setVar_same s5 (.i64, 4) (e4.eval s5.vars)
  have q3 : s6.vars.get (.i64, 3) = s5.vars.get (.i64, 3) :=
    setVar_ne s5 (v := (.i64, 4)) (e4.eval s5.vars) (by simp)
  have q3' : s5.vars.get (.i64, 3) = e3.eval s4.vars := setVar_same s4 (.i64, 3) (e3.eval s4.vars)
  exact ⟨rfl, q4.trans k4, q3.trans (q3'.trans k3)⟩

theorem lane_seg : ∀ g, g < 16 → laneOf g < 16 ∧ segOf (laneOf g) = g := by decide

theorem join_frame (g x : Nat) : V16 x ∉ (join g).assigned := by
  simp [join, block, Stmt.assigned, set]

/-- One join. -/
theorem join_next {s t : St} {a : Array Int32} {p m K : Nat} (hK : K < 16) (hm : m ≤ 8128)
    (hb : p + 16 * m ≤ 2 ^ 32)
    (HL : ∀ l, l < 16 → ∃ M : BitVec 32, M.toNat < 2 ^ 18 ∧
      LaneOk (fun k => el a (p + segOf l * m + k)) m (lnOf s l) M)
    (P2 : ∀ l, lnOf t l = lnOf s l) (P3 : At a (p + K * m) t) :
    ((join K).exec inp t).ok = t.ok ∧ (∀ l, lnOf ((join K).exec inp t) l = lnOf s l) ∧
      At a (p + (K + 1) * m) ((join K).exec inp t) := by
  obtain ⟨r1, r2, r3⟩ := join_exec (inp := inp) t K P3.1 P3.2
  obtain ⟨g1, g2⟩ := lane_seg K hK
  obtain ⟨M, m1, m2⟩ := HL _ g1
  rw [g2] at m2
  have hKm : K * m + m ≤ 16 * m := by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ hK
  have j := join_eq m2 m1 hm (by omega)
  rw [P2, j] at r2 r3
  refine ⟨r1, fun l => ?_, ?_⟩
  · rw [← P2 l]; unfold lnOf
    rw [lv_frame _ (join_frame K 0), lv_frame _ (join_frame K 1), lv_frame _ (join_frame K 2),
      lv_frame _ (join_frame K 3)]
  · rw [Nat.succ_mul, ← Nat.add_assoc]; exact ⟨r2, r3⟩

def allJoins : Stmt := block ((List.range 16).map join)

theorem allJoins_exec {s : St} {a : Array Int32} {p m : Nat} (hm : m ≤ 8128)
    (hb : p + 16 * m ≤ 2 ^ 32)
    (HL : ∀ l, l < 16 → ∃ M : BitVec 32, M.toNat < 2 ^ 18 ∧
      LaneOk (fun k => el a (p + segOf l * m + k)) m (lnOf s l) M) (H : At a p s) :
    (allJoins.exec inp s).ok = s.ok ∧ At a (p + 16 * m) (allJoins.exec inp s) := by
  have key := block_range (inp := inp) join (fun K t => t.ok = s.ok ∧ (∀ l, lnOf t l = lnOf s l) ∧
      At a (p + K * m) t) (s := s) ⟨rfl, fun _ => rfl, by rw [Nat.zero_mul]; exact H⟩ 16
    fun K t hK P => by
      have r := join_next (inp := inp) hK hm hb HL P.2.1 P.2.2
      exact ⟨r.1.trans P.1, r.2⟩
  exact ⟨key.1, key.2.2⟩

theorem allJoins_keeps : ((.i64, 31) : Var) ∉ allJoins.assigned ∧
    ((.i64, 26) : Var) ∉ allJoins.assigned := by decide +kernel

theorem frame64' {c : Stmt} {x : Nat} (h : ((.i64, x) : Var) ∉ c.assigned) (s : St) :
    (c.exec inp s).vars.get (.i64, x) = s.vars.get (.i64, x) := exec_vars inp c h s

def setRest : Stmt := set 28 (v64 31 + .bin .shl (v64 26) (c64 4))

theorem setRest_exec {t : St} {a : Array Int32} {p m k : Nat} (h11 : Num t 31 p) (h6 : Num t 26 m)
    (hb : p + 16 * m ≤ 2 ^ 32) (H : At a k t) : (setRest.exec inp t).ok = t.ok ∧
      Num (setRest.exec inp t) 28 (p + 16 * m) ∧ At a k (setRest.exec inp t) := by
  have e : setRest.exec inp t =
    t.setVar (.i64, 28) ((v64 31 + .bin .shl (v64 26) (c64 4)).eval t.vars) := rfl
  rw [e]
  refine ⟨rfl, ?_, H.congr (setVar_ne t _ (by simp)) (setVar_ne t _ (by simp))⟩
  exact (congrArg _ (setVar_same t (.i64, 28) _)).trans
    ((h11.ev.add (h6.ev.shl (k := 4) (by omega) (by omega)) (by omega)).to (by omega))

theorem seq_exec (c d : Stmt) (s : St) : (Stmt.seq c d).exec inp s = d.exec inp (c.exec inp s) := rfl

theorem joins_eq : joins = .seq allJoins setRest := by unfold joins allJoins setRest; with_reducible rfl

theorem joins_exec {s : St} {a : Array Int32} {p m : Nat} (h11 : Num s 31 p)
    (h6 : Num s 26 m) (hq : m ≤ 8128) (hb : p + 16 * m ≤ 2 ^ 32)
    (HL : ∀ l, l < 16 → ∃ M : BitVec 32, M.toNat < 2 ^ 18 ∧
      LaneOk (fun k => el a (p + segOf l * m + k)) m (lnOf s l) M) (H : At a p s) :
    (joins.exec inp s).ok = s.ok ∧ Num (joins.exec inp s) 28 (p + 16 * m) ∧
      At a (p + 16 * m) (joins.exec inp s) := by
  have key := allJoins_exec (inp := inp) hq hb HL H
  have k11 := h11.congr (frame64' (inp := inp) allJoins_keeps.1 s)
  have k6 := h6.congr (frame64' (inp := inp) allJoins_keeps.2 s)
  have r := setRest_exec (inp := inp) k11 k6 hb key.2
  rw [joins_eq, seq_exec]
  exact ⟨r.1.trans key.1, r.2⟩

/-! ## The scalar loop -/

theorem loop_from {s : St} {a : Array Int32} {q e : Nat} (hN : a.size ≤ 2 ^ 32)
    (hin : inp 0 = slots32 a) (ok : s.ok = true) (h8 : Num s 28 q) (h10 : Num s 30 e) (hq : q ≤ e)
    (he : e ≤ a.size) (H : At a q s) :
    let t := (Stmt.for_ 2 (v64 28) (v64 30) (c64 1) step).exec inp s
    t.ok = true ∧ At a e t := by
  have key := for_rule (inp := inp) (x := 2) (lo := v64 28) (step := c64 1) (body := step) (s := s)
    (fun k t => At a (q + k) t) h8.ev h10.ev (.lit 1 (by omega)) (by omega) (by omega) ok
    (fun k t b h => h.congr (setVar_ne t b (by simp)) (setVar_ne t b (by simp))) H ?_
  · have e1 : q + trip q e 1 = e := by
      unfold trip; rw [ite_eq_right (by omega), Nat.div_one]; omega
    rw [e1] at key; exact key
  · intro k t hk ⟨P4, P3⟩ ht _ h2
    rw [Nat.mul_one] at hk h2
    have hz : (inp 0).size = a.size * 8 := by rw [hin, size_slots32]
    let t1 := t.setVar (.i64, 9) (rd .i64 (inp 0) (q + k))
    have ld : (Stmt.load .i64 9 (.inp 0) (.bin .shl (v64 2) (c64 3))).exec inp t = t1 :=
      exec_load (w := .i64) (i := q + k) ((EvN.var h2).shl (k := 3) (by omega) (by omega))
        (show (q + k) * 8 + 8 ≤ (inp 0).size by omega)
    have ex : step.exec inp t = scan.exec inp t1 := congrArg (scan.exec inp) ld
    obtain ⟨r1, r2, r3⟩ := scan_exec inp t1 (v := val a (q + k))
      (s := (_root_.MaxSub.scan a (q + k)).1) (b := (_root_.MaxSub.scan a (q + k)).2)
      ((setVar_same t (.i64, 9) _).trans (by rw [hin, rd_slots32 a (by omega)]))
      ((setVar_ne t _ (by simp)).trans P4) ((setVar_ne t _ (by simp)).trans P3)
    rw [ex]
    exact ⟨r1.trans ht, r2, r3⟩

/-! ## One chunk -/

/-- The length of a segment in a chunk of `n` elements. -/
def seg (n : Nat) : Nat := if n < 128 then 0 else n / 16 - n / 16384 * 8

theorem seg_le {n : Nat} (h : n ≤ 130048) : seg n ≤ 8128 ∧ (seg n = 0 ∨ 8 ≤ seg n) ∧ 16 * seg n ≤ n := by
  unfold seg; split <;> omega

theorem bounds_exec {s : St} {n p e : Nat} (eq : e = if n < p + 130048 then n else p + 130048) (h1 : Num s 1 n) (h11 : Num s 31 p) (hp : p < n)
    (hn : n ≤ 2 ^ 32) :
    let t := bounds.exec inp s
    t.ok = s.ok ∧ Num t 30 e ∧ Num t 26 (seg (e - p)) ∧ Num t 28 p := by
  intro t
  have he : p ≤ e := by rw [eq]; split <;> omega
  have he' : e ≤ n := by rw [eq]; split <;> omega
  let s1 := s.setVar (.i64, 30)
    ((Exp.sel (.cmp .ult (v64 1) (v64 31 + c64 130048)) (v64 1) (v64 31 + c64 130048)).eval s.vars)
  let s2 := s1.setVar (.i64, 26)
    ((segLen (v64 30 - v64 31)).eval s1.vars)
  have et : t = s2.setVar (.i64, 28) ((v64 31).eval s2.vars) := rfl
  have b : EvN s.vars (v64 31 + c64 130048) (p + 130048) := h11.ev.add (.lit _ (by omega)) (by omega)
  have a10 : Num s1 30 e :=
    (congrArg _ (setVar_same s (.i64, 30) _)).trans ((EvN.sel (h1.ev.ult b) h1.ev b).trans eq.symm)
  have a11 : Num s1 31 p := h11.congr (setVar_ne s _ (by simp))
  have d := a10.ev.sub a11.ev he
  have a6 : Num s2 26 (seg (e - p)) := (congrArg _ (setVar_same s1 (.i64, 26) _)).trans
    (EvN.sel (d.ult (.lit 128 (by omega))) (.lit 0 (by omega)) ((d.lshr (k := 4) (by omega)).sub
      ((d.lshr (k := 14) (by omega)).shl (k := 3) (by omega) (by omega)) (by omega)))
  rw [et]
  exact ⟨rfl, (a10.congr (setVar_ne s1 _ (by simp))).congr (setVar_ne s2 _ (by simp)),
    a6.congr (setVar_ne s2 _ (by simp)),
    (congrArg _ (setVar_same s2 (.i64, 28) _)).trans (a11.congr (setVar_ne s1 _ (by simp)))⟩

/-- The part of a chunk before the join: it finds the bounds and runs the lanes. -/
def lanesOnly : Stmt := .seq bounds (.seq clear (.seq lanes bits))

/-- The end of the chunk that starts at `p`. -/
def endOf (n p : Nat) : Nat := if n < p + 130048 then n else p + 130048

theorem endOf_le {n p : Nat} (h : p < n) : p ≤ endOf n p ∧ endOf n p ≤ n ∧ endOf n p ≤ p + 130048 := by
  unfold endOf; split <;> omega

/-- The parts in order; without it `whnf` unfolds the lanes to compare the two sides. -/
theorem lanesOnly_run (s : St) : lanesOnly.exec inp s =
    bits.exec inp (lanes.exec inp (clear.exec inp (bounds.exec inp s))) := by
  unfold lanesOnly; rw [seq_exec, seq_exec, seq_exec]

/-- The test does not change the summaries. -/
theorem bits_lanes (s : St) {f : Nat → Int} {m l : Nat} {M : BitVec 32} (h : LaneOk f m (lnOf s l) M) :
    LaneOk f m (lnOf (bits.exec inp s) l) M := by
  have hf : ∀ x, x < 4 → V16 x ∉ bits.assigned := by decide +kernel
  have : lnOf (bits.exec inp s) l = lnOf s l := by
    unfold lnOf; rw [lv_frame _ (hf 0 (by omega)), lv_frame _ (hf 1 (by omega)),
      lv_frame _ (hf 2 (by omega)), lv_frame _ (hf 3 (by omega))]
  rw [this]; exact h

theorem lanesOnly_exec {s : St} {a : Array Int32} {p : Nat} (hN : a.size ≤ 2 ^ 32)
    (hin : inp 0 = slots32 a) (ok : s.ok = true) (h1 : Num s 1 a.size) (h11 : Num s 31 p) (hp : p < a.size) :
    let t := lanesOnly.exec inp s
    let m := seg (endOf a.size p - p)
    t.ok = true ∧ (∀ x, x ∉ [26, 27, 28, 30] → t.vars.get (.i64, x) = s.vars.get (.i64, x)) ∧
      Num t 31 p ∧ Num t 30 (endOf a.size p) ∧ Num t 28 p ∧ Num t 26 m ∧
      ((show BitVec 32 from t.vars.get (.int .i32, 0)).toNat < 2 ^ 18 → ∀ l, l < 16 →
        ∃ M : BitVec 32, M.toNat < 2 ^ 18 ∧
          LaneOk (fun k => el a (p + segOf l * m + k)) m (lnOf t l) M) := by
  rw [lanesOnly_run]
  obtain ⟨o1, a10, a6, a8⟩ := bounds_exec (inp := inp) rfl h1 h11 hp hN
  obtain ⟨he, he', he2⟩ := endOf_le hp
  change Num _ 30 (endOf a.size p) at a10
  change Num _ 26 (seg (endOf a.size p - p)) at a6
  generalize endOf a.size p = e at *
  have sl := seg_le (n := e - p) (by omega)
  let s1 := bounds.exec inp s
  let s2 := clear.exec inp s1
  let s3 := lanes.exec inp s2
  let s4 := bits.exec inp s3
  have f1 : ∀ x, x ∉ [26, 27, 28, 30] → s1.vars.get (.i64, x) = s.vars.get (.i64, x) := fun x hx =>
    exec_vars inp bounds (by
      have h : (bounds.assigned.all fun v => decide (v.2 ∈ [26, 27, 28, 30])) = true := by decide +kernel
      exact fun m => hx (of_decide_eq_true (List.all_eq_true.1 h _ m))) s
  have f4 : ∀ x, x ≠ 27 → s4.vars.get (.i64, x) = s1.vars.get (.i64, x) := fun x hx =>
    (frame64 (c := bits) (by decide +kernel) s3 x).trans
      ((exec_vars inp lanes (by
        have h : (lanes.assigned.all fun v => decide (v.1 = .i64 → v.2 = 27)) = true := by decide +kernel
        exact fun m => hx (of_decide_eq_true (List.all_eq_true.1 h _ m) rfl)) s2).trans
        (frame64 (c := clear) (by decide +kernel) s1 x))
  obtain ⟨o2, z2⟩ := clear_exec (inp := inp) s1
  have b11 : Num s1 31 p := h11.congr (f1 31 (by simp))
  have g64 := fun x => frame64 (inp := inp) (c := clear) (by decide +kernel) s1 x
  obtain ⟨o3, L3⟩ := lanes_exec (inp := inp) (s := s2) (m := seg (e - p)) hin
    (o2.trans (o1.trans ok)) (b11.congr (g64 _)) (a6.congr (g64 _)) sl.1 sl.2.1 (by omega) hN
    fun l hl => by
      have : lnOf s2 l = ⟨0#32, 0#32, 0#32, 0#32⟩ := by
        unfold lnOf; rw [z2 0 (by omega) l hl, z2 1 (by omega) l hl, z2 2 (by omega) l hl,
          z2 3 (by omega) l hl]
      rw [this]; exact laneOk_zero _ _
  obtain ⟨o4, B4⟩ := bits_exec (inp := inp) s3
  refine ⟨o4.trans o3, fun x hx => (f4 x fun h => hx (by simp [h])).trans (f1 x hx),
    b11.congr (f4 31 (by omega)), a10.congr (f4 30 (by omega)), a8.congr (f4 28 (by omega)),
    a6.congr (f4 26 (by omega)), fun w l hl => ⟨_, B4 w l hl, bits_lanes s3 (L3 l hl)⟩⟩

/-- A statement that runs if the bits are small. -/
theorem ifSmall_exec (c : Stmt) (s : St) :
    (Stmt.ite (.cmp .ult (v32 0) (.lit (BitVec.ofNat 32 (2 ^ 18)))) c .skip).exec inp s =
      if (show BitVec 32 from s.vars.get (.int .i32, 0)).toNat < 2 ^ 18 then c.exec inp s else s :=
  exec_ite (inp := inp) (a := c) (b := .skip) (by
    show truth (BitVec.ofBool (BitVec.ult (show BitVec 32 from s.vars.get (.int .i32, 0)) _)) = _
    exact truth_ofBool _)

theorem chunk_exec {s : St} {a : Array Int32} {p : Nat} (hN : a.size ≤ 2 ^ 32)
    (hin : inp 0 = slots32 a) (ok : s.ok = true) (h1 : Num s 1 a.size) (h11 : Num s 31 p)
    (hp : p < a.size) (H : At a p s) :
    (chunk.exec inp s).ok = true ∧ At a (endOf a.size p) (chunk.exec inp s) := by
  obtain ⟨o4, f4, k11, k10, k8, k6, HL⟩ := lanesOnly_exec (inp := inp) hN hin ok h1 h11 hp
  obtain ⟨he, he', he2⟩ := endOf_le hp
  generalize endOf a.size p = e at *
  have sl := seg_le (n := e - p) (by omega)
  let s4 := lanesOnly.exec inp s
  let c : Stmt := .ite (.cmp .ult (v32 0) (.lit (BitVec.ofNat 32 (2 ^ 18)))) joins .skip
  let s5 := c.exec inp s4
  have ex : chunk.exec inp s = (Stmt.for_ 2 (v64 28) (v64 30) (c64 1) step).exec inp s5 := rfl
  have H4 : At a p s4 := H.congr (f4 4 (by simp)) (f4 3 (by simp))
  have hc : s5 = if (show BitVec 32 from s4.vars.get (.int .i32, 0)).toNat < 2 ^ 18 then
      joins.exec inp s4 else s4 := ifSmall_exec joins s4
  have k5 : Num s5 30 e := k10.congr (exec_vars inp c (by decide +kernel) s4)
  have fin : ∃ q, p ≤ q ∧ q ≤ e ∧ s5.ok = true ∧ Num s5 28 q ∧ At a q s5 := by
    by_cases w : (show BitVec 32 from s4.vars.get (.int .i32, 0)).toNat < 2 ^ 18
    · rw [hc, ite_eq_left w]
      obtain ⟨r1, r2, r3⟩ := joins_exec (inp := inp) k11 k6 (by omega) (by omega) (HL w) H4
      exact ⟨_, by omega, by omega, r1.trans o4, r2, r3⟩
    · rw [hc, ite_eq_right w]
      exact ⟨p, by omega, he, o4, k8, H4⟩
  obtain ⟨q, q1, q2, q3, q4, q5⟩ := fin
  rw [ex]
  exact loop_from hN hin q3 q4 k5 q2 he' q5

/-! ## The program -/

def outer : Stmt := .for_ 31 (c64 0) (v64 1) (c64 130048) chunk

theorem outer_exec {s : St} {a : Array Int32} (hN : a.size ≤ 2 ^ 32) (hin : inp 0 = slots32 a)
    (ok : s.ok = true) (h1 : Num s 1 a.size) (H : At a 0 s) :
    (outer.exec inp s).ok = true ∧ At a a.size (outer.exec inp s) := by
  have key := for_rule (inp := inp) (x := 31) (lo := c64 0) (step := c64 130048) (body := chunk)
    (s := s) (fun k t => At a (if a.size < k * 130048 then a.size else k * 130048) t)
    (.lit 0 (by omega)) h1.ev (.lit 130048 (by omega)) (by omega) (by omega) ok
    (fun k t b h => h.congr (setVar_ne t b (by simp)) (setVar_ne t b (by simp)))
    (by rw [Nat.zero_mul, ite_eq_right (by omega)]; exact H) ?_
  · have e : (if a.size < trip 0 a.size 130048 * 130048 then a.size else trip 0 a.size 130048 * 130048) =
        a.size := by
      unfold trip; rw [ite_eq_right (show ¬(130048 = 0) by omega)]; split <;> omega
    rw [e] at key; exact key
  · intro k t hk P ht ar h11
    rw [Nat.zero_add] at hk h11
    rw [ite_eq_right (by omega)] at P
    have := chunk_exec (inp := inp) hN hin ht
      (h1.congr (ar.vars (.i64, 1) (by decide) (by decide +kernel))) h11 hk P
    rwa [Nat.succ_mul]

theorem lanes_run_eq (xs : List Arg) : maxlanesPlain.run xs = outer.exec (inputBuf xs)
    ((set 1 (.bin .lshr (v64 0) (c64 3))).exec (inputBuf xs) (maxlanesPlain.start xs)) := rfl

theorem lanes_denote_eq (xs : List Arg) :
    maxlanesPlain.denote xs = .word .i64 ((maxlanesPlain.run xs).vars.get (.i64, 3)) := rfl

theorem lanes_used_eq (xs : List Arg) : maxlanesK.used xs = (maxlanesK.start xs).used :=
  exec_used (inputBuf xs) maxlanesK.body (by decide +kernel) (maxlanesK.start xs)

theorem lanes_start_ok (b : ByteArray) (hb : b.size < 2 ^ 63) :
    (maxlanesK.start [.bytes b]).ok = true ∧
    ((maxlanesK.start [.bytes b]).vars.get (.i64, 0)).toNat = b.size ∧
    (maxlanesK.start [.bytes b]).vars.get (.i64, 3) = 0#64 ∧
    (maxlanesK.start [.bytes b]).vars.get (.i64, 4) = 0#64 ∧
    (maxlanesK.start [.bytes b]).used = 0 := by
  have v0 : (BitVec.ofNat 64 b.size).toNat = b.size := by
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  exact ⟨rfl, v0, rfl, rfl, rfl⟩

/-- `maxlanes_denote` before the prefetches. -/
theorem plain_denote (a : Array Int32) (hN : a.size ≤ 2 ^ 32) :
    maxlanesPlain.inBounds [.bytes (slots32 a)] = true ∧
      maxlanesPlain.denote [.bytes (slots32 a)] = .word .i64 (maxSubarray a).toBitVec := by
  rw [← onePass_eq a hN]
  have start := lanes_start_ok (slots32 a) (by rw [size_slots32]; omega)
  rw [show maxlanesK.start [.bytes (slots32 a)] = maxlanesPlain.start [.bytes (slots32 a)] from rfl] at start
  obtain ⟨ok, h0, h3, h4, _⟩ := start
  rw [inBounds_eq, lanes_denote_eq, lanes_run_eq]
  have hin : inputBuf [.bytes (slots32 a)] 0 = slots32 a := rfl
  generalize maxlanesPlain.start [.bytes (slots32 a)] = s at *
  generalize inputBuf [.bytes (slots32 a)] = inp at *
  let s1 := s.setVar (.i64, 1) ((Exp.bin .lshr (v64 0) (c64 3)).eval s.vars)
  have e : (set 1 (.bin .lshr (v64 0) (c64 3))).exec inp s = s1 := rfl
  have h1 : Num s1 1 a.size := (congrArg _ (setVar_same s (.i64, 1) _)).trans
    (((EvN.var h0).lshr (k := 3) (by omega)).trans (by rw [size_slots32]; omega))
  obtain ⟨r1, r2⟩ := outer_exec (inp := inp) (s := s1) hN hin ok h1
    ⟨(setVar_ne s _ (by simp)).trans h4, (setVar_ne s _ (by simp)).trans h3⟩
  rw [e]
  exact ⟨r1, congrArg (Res.word .i64) r2.2⟩

theorem plain_sized (b : ByteArray) (hb : b.size < 2 ^ 63) :
    Sized maxlanesPlain.inputs (inputBuf [.bytes b]) (maxlanesPlain.start [.bytes b]) := by
  have e : maxlanesPlain.inputs = [0] := by decide +kernel
  rw [e]
  intro j hj
  obtain rfl := List.mem_singleton.mp hj
  exact (lanes_start_ok b hb).2.1

/-- **The lane kernel.** For every array of at most `2 ^ 32` elements, with any `Int32` in it,
`maxlanesK` returns the answer of the unchanged naive program. -/
theorem maxlanes_denote (a : Array Int32) (hN : a.size ≤ 2 ^ 32) :
    maxlanesK.inBounds [.bytes (slots32 a)] = true ∧
      maxlanesK.denote [.bytes (slots32 a)] = .word .i64 (maxSubarray a).toBitVec := by
  have e := maxlanesPlain.ahead_eq eightSteps (plain_sized (slots32 a) (by rw [size_slots32]; omega))
  exact ⟨e.2.1.trans (plain_denote a hN).1, e.1.trans (plain_denote a hN).2⟩

/-- Both kernels return the same word. -/
theorem maxlanes_eq_maxsub (a : Array Int32) (hN : a.size ≤ 2 ^ 32) :
    maxlanesK.denote [.bytes (slots32 a)] = maxsubK.denote [.bytes (slots32 a)] :=
  (maxlanes_denote a hN).2.trans (maxsub_denote a hN).2.symm

theorem maxlanesK_check : maxlanesK.check = true := by decide +kernel

/-- The emitted module is valid SSA. -/
theorem maxlanes_ssa : SSA (lower maxlanesK) := lower_ssa maxlanesK maxlanesK_check

/-- **The machine version.** In every module that contains `lower maxlanesK`, from every well-formed
state where the payload of `a` lies at `p`, the call returns the naive answer for all large fuels.
The live blocks are the same as before and keep their bytes. -/
theorem maxlanes_machine (A : Allocator) (M : LLVMModule) (hM : Hosts M maxlanesK) (st : ExecState)
    (hm : WF st.mem) (a : Array Int32) (hN : a.size ≤ 2 ^ 32) (p : BitVec 64)
    (hb : Borrowed st.mem p (slots32 a)) (hr : A.Room 0 st.mem) :
    ∃ F m', (Keeps (fun _ => True) st.mem m' ∧ m'.allocs = st.mem.allocs) ∧ ∀ f, F ≤ f → ∀ dst,
      runCallWith M f st (some dst) .ccc (.int .i64) "k1_max_subarray_lanes"
          [.ptr p, .bits .i64 (BitVec.ofNat 64 (slots32 a).size)] A.oracle =
        .inr (bindReg { st with mem := m' } dst (.bits .i64 (maxSubarray a).toBitVec)) := by
  have h := maxlanes_denote a hN
  have hu : maxlanesK.used [.bytes (slots32 a)] = 0 := by
    rw [lanes_used_eq]; exact (lanes_start_ok _ (by rw [size_slots32]; omega)).2.2.2.2
  obtain ⟨F, v, m', h1, run⟩ := lower_correct A maxlanesK M maxlanesK_check hM st hm
    (.bytes (slots32 a) p hb .nil) h.1 (hu ▸ hr)
  rw [h.2] at h1
  obtain ⟨k0, rfl, k1⟩ := h1
  exact ⟨F, m', ⟨k0, k1⟩, run⟩

/-- Every premise of `maxlanes_machine` is discharged on the memory of `five`. -/
theorem maxlanes_machine_five : ∃ (F : Nat) (m' : ByteMem), ∀ f, F ≤ f → ∀ dst,
    runCallWith (lowerModule maxlanesK) f { mem := fiveMem } (some dst) .ccc (.int .i64)
        "k1_max_subarray_lanes" [.ptr 4096, .bits .i64 40] bump.oracle =
      .inr (bindReg { mem := m' } dst (.bits .i64 6#64)) := by
  have hv : (maxSubarray five).toBitVec = 6#64 := by
    rw [← onePass_eq five (by decide)]; decide +kernel
  obtain ⟨F, m', _, run⟩ := maxlanes_machine bump (lowerModule maxlanesK)
    (lowerModule_hosts maxlanesK_check) { mem := fiveMem } fiveMem_wf five (by decide) 4096
    fiveMem_borrowed
    ⟨fun k h => by obtain rfl := List.mem_singleton.mp h; decide, by decide⟩
  exact ⟨F, m', hv ▸ run⟩

#print axioms maxlanes_denote
#print axioms maxlanes_eq_maxsub
#print axioms maxlanes_ssa
#print axioms maxlanes_machine
#print axioms maxlanes_machine_five

end LeanNative.Loop.MaxSub
