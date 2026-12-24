import LeanNative.Roadmap.Loop.MaxSubPar
import LeanNative.Roadmap.Loop.MaxSubLanesMain
import LeanNative.Roadmap.Loop.WrapStage
import LeanNative.Roadmap.Loop.WrapInt32

/-!
# `maxlanesK` on several threads: the obligation

The summaries are those of `sm`, in exact integers. For at most `2 ^ 32` elements none of them leaves the range
of `Int64`: the sum of `n` elements lies between `-2 ^ 31 * n` and `(2 ^ 31 - 1) * n`.
-/

namespace MaxSub

/-- The summary of two neighbours. -/
def Sm.append (l r : Sm) : Sm :=
  ⟨l.su + r.su, max l.pr (l.su + r.pr), max r.sf (l.sf + r.su), max (max l.be r.be) (l.sf + r.pr)⟩

theorem sm_ge (f : Nat → Int) : ∀ m, (sm f m).su ≤ (sm f m).sf ∧ (sm f m).su ≤ (sm f m).pr ∧ 0 ≤ (sm f m).pr ∧
    0 ≤ (sm f m).sf ∧ (sm f m).sf ≤ (sm f m).be ∧ (sm f m).pr ≤ (sm f m).be
  | 0 => by simp [sm]
  | m + 1 => by have := sm_ge f m; simp only [sm]; omega

theorem sm_append (f : Nat → Int) (p : Nat) : ∀ m,
    sm f (p + m) = (sm f p).append (sm (fun i => f (p + i)) m)
  | 0 => by
    have := sm_ge f p
    apply Sm.ext <;> simp only [Sm.append, sm, Nat.add_zero] <;> omega
  | m + 1 => by
    have ih := sm_append f p m
    have g1 := sm_ge f p
    have g2 := sm_ge (fun i => f (p + i)) m
    rw [show p + (m + 1) = p + m + 1 from rfl]
    have e : ∀ g : Nat → Int, ∀ k, sm g (k + 1) = ⟨(sm g k).su + g k, max (sm g k).pr ((sm g k).su + g k),
      max 0 ((sm g k).sf + g k), max (sm g k).be (max 0 ((sm g k).sf + g k))⟩ := fun _ _ => rfl
    rw [e, e, ih]
    apply Sm.ext <;> simp only [Sm.append] <;> omega

/-- The range of a summary of `m` elements. -/
def Sm.In (r : Sm) (m : Nat) : Prop :=
  -(2147483648 * (m : Int)) ≤ r.su ∧ r.su ≤ 2147483647 * m ∧ 0 ≤ r.pr ∧ r.pr ≤ 2147483647 * m ∧
    0 ≤ r.sf ∧ r.sf ≤ 2147483647 * m ∧ 0 ≤ r.be ∧ r.be ≤ 2147483647 * m

/-- The summary of `m` elements from `b` on. -/
def part (a : Array Int32) (b m : Nat) : Sm := sm (fun i => el a (b + i)) m

theorem part_in (a : Array Int32) (b : Nat) : ∀ m, (part a b m).In m
  | 0 => by simp [part, sm, Sm.In]
  | m + 1 => by
    have := part_in a b m
    have := el_range a (b + m)
    simp only [part, sm, Sm.In] at *
    omega

theorem part_append (a : Array Int32) (b p m : Nat) :
    part a b (p + m) = (part a b p).append (part a (b + p) m) := by
  simp only [part, sm_append, Nat.add_assoc]

/-- The best part of everything is the answer. -/
theorem part_best (a : Array Int32) (h : a.size ≤ 2 ^ 32) :
    (part a 0 a.size).be = (maxSubarray a).toInt := by
  rw [← onePass_eq a h]
  have e := (kad_join (el a) 0 a.size).2
  have g := sm_ge (fun i => el a (0 + i)) a.size
  rw [Nat.zero_add] at e
  have s := (scan_kad a a.size h).2
  show _ = (scan a a.size).2.toInt
  rw [s, e]
  simp only [part, kad]
  omega

end MaxSub

namespace LeanNative.Loop.MaxSub

open LeanNative.Backend.TargetIR
open LeanNative.Loop.Demo hiding Sm
open _root_.MaxSub (val val_eq maxSubarray el Ln LaneOk Sm sm part part_in part_append part_best el_range)
local notation "c64" => LeanNative.Loop.Demo.c64

variable {inp : Nat → ByteArray} {env : Env}

/-! ## Words for integers -/

def wordsOf (r : Sm) : List (BitVec 64) :=
  [BitVec.ofInt 64 r.su, BitVec.ofInt 64 r.pr, BitVec.ofInt 64 r.sf, BitVec.ofInt 64 r.be]

/-- The expression has the value `x`. -/
def EvI (env : Env) (e : Exp .i64) (x : Int) : Prop := e.eval env = BitVec.ofInt 64 x

theorem EvI.add {a b : Exp .i64} {x y : Int} (ha : EvI env a x) (hb : EvI env b y) :
    EvI env (a + b) (x + y) := by
  have e : (a + b).eval env = a.eval env + b.eval env := rfl
  unfold EvI at *
  rw [e, ha, hb]; exact (BitVec.ofInt_add _ _).symm

theorem EvI.max {a b : Exp .i64} {x y : Int} (ha : EvI env a x) (hb : EvI env b y)
    (h : -(2 ^ 63) ≤ x ∧ x < 2 ^ 63 ∧ -(2 ^ 63) ≤ y ∧ y < 2 ^ 63) : EvI env (smax a b) (max x y) :=
  by
  have e1 : (smax a b).eval env =
      if truth (BitVec.ofBool ((a.eval env).slt (b.eval env))) then b.eval env else a.eval env := rfl
  have e : (BitVec.ofInt 64 x).slt (BitVec.ofInt 64 y) = decide (x < y) := by
    rw [BitVec.slt, BitVec.toInt_ofInt_eq_self (by decide) h.1 h.2.1,
      BitVec.toInt_ofInt_eq_self (by decide) h.2.2.1 h.2.2.2]
  unfold EvI at *
  rw [e1, ha, hb]
  show (if truth (BitVec.ofBool ((BitVec.ofInt 64 x).slt (BitVec.ofInt 64 y))) then
    BitVec.ofInt 64 y else BitVec.ofInt 64 x) = _
  rw [e]
  by_cases h : x < y
  · rw [decide_eq_true h, Int.max_eq_right (by omega)]; rfl
  · rw [decide_eq_false h, Int.max_eq_left (by omega)]; rfl

theorem EvI.wide {x : Nat} {v : BitVec 32} (h : env.get (.int .i32, x) = v) : EvI env (wide x) v.toInt := by
  have e : (MaxSub.wide x).eval env = (show BitVec 32 from env.get (.int .i32, x)).signExtend 64 := rfl
  unfold EvI; rw [e, h]; rfl

/-- The variables 20 to 23 hold the summary `r`. -/
def Has (s : St) (r : Sm) : Prop :=
  s.vars.get (.i64, 20) = BitVec.ofInt 64 r.su ∧ s.vars.get (.i64, 21) = BitVec.ofInt 64 r.pr ∧
    s.vars.get (.i64, 22) = BitVec.ofInt 64 r.sf ∧ s.vars.get (.i64, 23) = BitVec.ofInt 64 r.be

theorem Has.congr {s t : St} {r : Sm} (h : Has s r)
    (e : ∀ x, x ∈ [20, 21, 22, 23] → t.vars.get (.i64, x) = s.vars.get (.i64, x)) : Has t r :=
  ⟨(e 20 (by simp)).trans h.1, (e 21 (by simp)).trans h.2.1, (e 22 (by simp)).trans h.2.2.1,
    (e 23 (by simp)).trans h.2.2.2⟩

/-! ## Joining a lane -/

def takeP (l : Nat) : Stmt :=
  block [.lane 16 .i32 1 (w32 0) l, .lane 16 .i32 2 (w32 1) l, .lane 16 .i32 3 (w32 2) l,
    .lane 16 .i32 4 (w32 3) l]

theorem takeP_exec (s : St) (l : Nat) : ((takeP l).exec inp s).ok = s.ok ∧
    (∀ x, ((takeP l).exec inp s).vars.get (.i64, x) = s.vars.get (.i64, x)) ∧
    ((takeP l).exec inp s).vars.get (.int .i32, 1) = (lnOf s l).su ∧
    ((takeP l).exec inp s).vars.get (.int .i32, 2) = (lnOf s l).pr ∧
    ((takeP l).exec inp s).vars.get (.int .i32, 3) = (lnOf s l).sf ∧
    ((takeP l).exec inp s).vars.get (.int .i32, 4) = (lnOf s l).be := by
  let s1 := s.setVar (.int .i32, 1) (lv s 0 l)
  let s2 := s1.setVar (.int .i32, 2) (lv s1 1 l)
  let s3 := s2.setVar (.int .i32, 3) (lv s2 2 l)
  let s4 := s3.setVar (.int .i32, 4) (lv s3 3 l)
  have e : (takeP l).exec inp s = s4 := rfl
  have a2 : lv s1 1 l = lv s 1 l := lv_setVar _ _ (by simp) _
  have a3 : lv s2 2 l = lv s 2 l := (lv_setVar _ _ (by simp) _).trans (lv_setVar _ _ (by simp) _)
  have a4 : lv s3 3 l = lv s 3 l :=
    (lv_setVar _ _ (by simp) _).trans ((lv_setVar _ _ (by simp) _).trans (lv_setVar _ _ (by simp) _))
  rw [e]
  refine ⟨rfl, fun x => (setVar_ne s3 _ (by simp)).trans ((setVar_ne s2 _ (by simp)).trans
    ((setVar_ne s1 _ (by simp)).trans (setVar_ne s _ (by simp)))), ?_, ?_, ?_, ?_⟩
  · exact (setVar_ne s3 _ (by simp)).trans ((setVar_ne s2 _ (by simp)).trans
      ((setVar_ne s1 _ (by simp)).trans (setVar_same s (.int .i32, 1) _)))
  · exact (setVar_ne s3 _ (by simp)).trans ((setVar_ne s2 _ (by simp)).trans
      ((setVar_same s1 (.int .i32, 2) _).trans a2))
  · exact (setVar_ne s3 _ (by simp)).trans ((setVar_same s2 (.int .i32, 3) _).trans a3)
  · exact (setVar_same s3 (.int .i32, 4) _).trans a4

def appendP : Stmt :=
  block [set 23 (smax (smax (v64 23) (wide 4)) (v64 22 + wide 2)), set 22 (smax (wide 3) (v64 22 + wide 1)),
    set 21 (smax (v64 21) (v64 20 + wide 2)), set 20 (v64 20 + wide 1)]

theorem appendP_exec {s : St} {r q : Sm} {m k : Nat} (h : Has s r) (hr : r.In m) (hq : q.In k)
    (hm : m + k ≤ 2 ^ 32) (g1 : EvI s.vars (wide 1) q.su) (g2 : EvI s.vars (wide 2) q.pr)
    (g3 : EvI s.vars (wide 3) q.sf) (g4 : EvI s.vars (wide 4) q.be) :
    (appendP.exec inp s).ok = s.ok ∧ Has (appendP.exec inp s) (r.append q) := by
  obtain ⟨h1, h2, _⟩ := exec_straight inp appendP (by decide) s
  obtain ⟨v0, v1, v2, v3⟩ := h
  have v0 : EvI s.vars (v64 20) r.su := v0
  have v1 : EvI s.vars (v64 21) r.pr := v1
  have v2 : EvI s.vars (v64 22) r.sf := v2
  have v3 : EvI s.vars (v64 23) r.be := v3
  unfold _root_.MaxSub.Sm.In at hr hq
  refine ⟨h2, ?_, ?_, ?_, ?_⟩ <;> rw [h1]
  · exact v0.add g1
  · exact v1.max (v0.add g2) (by omega)
  · exact g3.max (v2.add g1) (by omega)
  · exact (v3.max g4 (by omega)).max (v2.add g2) (by omega)

theorem joinP_exec {s : St} {a : Array Int32} {g b p m : Nat} {M : BitVec 32} (h : Has s (part a b p))
    (hM : M.toNat < 2 ^ 18) (hL : LaneOk (fun k => el a (b + p + k)) m (lnOf s (laneOf g)) M)
    (hm : p + m ≤ 2 ^ 32) : ((joinP g).exec inp s).ok = s.ok ∧
      Has ((joinP g).exec inp s) (part a b (p + m)) := by
  obtain ⟨-, l1, l2, l3, l4⟩ := hL hM
  obtain ⟨t0, t1, t2, t3, t4, t5⟩ := takeP_exec (inp := inp) s (laneOf g)
  have e : (joinP g).exec inp s = appendP.exec inp ((takeP (laneOf g)).exec inp s) := rfl
  obtain ⟨r1, r2⟩ := appendP_exec (inp := inp) (h.congr fun x _ => t1 x) (part_in a b p)
    (part_in a (b + p) m) hm (l1 ▸ EvI.wide t2) (l2 ▸ EvI.wide t3) (l3 ▸ EvI.wide t4) (l4 ▸ EvI.wide t5)
  rw [e, part_append]
  exact ⟨r1.trans t0, r2⟩

theorem joinP_frame (g x : Nat) : V16 x ∉ (joinP g).assigned := by
  simp [joinP, block, Stmt.assigned, set]

def allJoinsP : Stmt := block ((List.range 16).map joinP)

theorem allJoinsP_exec {s : St} {a : Array Int32} {b m : Nat} (hb : 16 * m ≤ 2 ^ 32)
    (HL : ∀ l, l < 16 → ∃ M : BitVec 32, M.toNat < 2 ^ 18 ∧
      LaneOk (fun k => el a (b + segOf l * m + k)) m (lnOf s l) M) (H : Has s (part a b 0)) :
    (allJoinsP.exec inp s).ok = s.ok ∧ Has (allJoinsP.exec inp s) (part a b (16 * m)) := by
  have key := block_range (inp := inp) joinP (fun K t => t.ok = s.ok ∧ (∀ l, lnOf t l = lnOf s l) ∧
      Has t (part a b (K * m))) (s := s) ⟨rfl, fun _ => rfl, by rw [Nat.zero_mul]; exact H⟩ 16
    fun K t hK ⟨P1, P2, P3⟩ => by
      obtain ⟨g1, g2⟩ := lane_seg K hK
      obtain ⟨M, m1, m2⟩ := HL _ g1
      rw [g2, ← P2] at m2
      have hKm : K * m + m ≤ 16 * m := by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ hK
      obtain ⟨r1, r2⟩ := joinP_exec (inp := inp) P3 m1 m2 (by omega)
      refine ⟨r1.trans P1, fun l => ?_, by rw [Nat.succ_mul]; exact r2⟩
      rw [← P2 l]; unfold lnOf
      rw [lv_frame _ (joinP_frame K 0), lv_frame _ (joinP_frame K 1), lv_frame _ (joinP_frame K 2),
        lv_frame _ (joinP_frame K 3)]
  exact ⟨key.1, key.2.2⟩

theorem allJoinsP_keeps : ((.i64, 31) : Var) ∉ allJoinsP.assigned ∧
    ((.i64, 26) : Var) ∉ allJoinsP.assigned := by decide +kernel

theorem place_exec {t : St} {b m : Nat} {r : Sm} (k11 : Num t 31 b) (k6 : Num t 26 m) (hb : b + 16 * m ≤ 2 ^ 32)
    (H : Has t r) : Num (t.setVar (.i64, 28) ((v64 31 + .bin .shl (v64 26) (c64 4)).eval t.vars)) 28 (b + 16 * m) ∧
      Has (t.setVar (.i64, 28) ((v64 31 + .bin .shl (v64 26) (c64 4)).eval t.vars)) r := by
  refine ⟨?_, H.congr fun x hx => setVar_ne _ _ (by simp at hx ⊢; omega)⟩
  exact (congrArg _ (setVar_same _ (.i64, 28) _)).trans
    ((k11.ev.add (k6.ev.shl (k := 4) (by omega) (by omega)) (by omega)).to (by omega))

theorem then_place {c : Stmt} {s : St} {b m : Nat} {r : Sm} (c1 : ((.i64, 31) : Var) ∉ c.assigned)
    (c2 : ((.i64, 26) : Var) ∉ c.assigned) (h11 : Num s 31 b) (h6 : Num s 26 m) (hb : b + 16 * m ≤ 2 ^ 32)
    (hc : (c.exec inp s).ok = s.ok ∧ Has (c.exec inp s) r) :
    let t := (Stmt.seq c (set 28 (v64 31 + .bin .shl (v64 26) (c64 4)))).exec inp s
    t.ok = s.ok ∧ Num t 28 (b + 16 * m) ∧ Has t r :=
  ⟨hc.1, place_exec (h11.congr (frame64' (inp := inp) c1 s)) (h6.congr (frame64' (inp := inp) c2 s)) hb hc.2⟩

theorem joinsP_eq : joinsP = .seq allJoinsP (set 28 (v64 31 + .bin .shl (v64 26) (c64 4))) := rfl

theorem joinsP_exec {s : St} {a : Array Int32} {b m : Nat} (h11 : Num s 31 b) (h6 : Num s 26 m)
    (hb : b + 16 * m ≤ 2 ^ 32)
    (HL : ∀ l, l < 16 → ∃ M : BitVec 32, M.toNat < 2 ^ 18 ∧
      LaneOk (fun k => el a (b + segOf l * m + k)) m (lnOf s l) M) (H : Has s (part a b 0)) :
    (joinsP.exec inp s).ok = s.ok ∧ Num (joinsP.exec inp s) 28 (b + 16 * m) ∧
      Has (joinsP.exec inp s) (part a b (16 * m)) := by
  have hc := allJoinsP_exec (inp := inp) (by omega) HL H
  rw [joinsP_eq]
  exact then_place allJoinsP_keeps.1 allJoinsP_keeps.2 h11 h6 hb hc

/-! ## The scalar loop -/

theorem set_exec (s : St) (x : Nat) (e : Exp .i64) {v : Int} (h : EvI s.vars e v) :
    (s.setVar (.i64, x) (e.eval s.vars)).vars.get (.i64, x) = BitVec.ofInt 64 v :=
  (setVar_same s (.i64, x) _).trans h

theorem scanP_exec {s : St} {a : Array Int32} {b k : Nat} (h : Has s (part a b k)) (hk : k + 1 ≤ 2 ^ 32)
    (h9 : s.vars.get (.i64, 24) = box32 (val a (b + k)).toBitVec) :
    (scanP.exec inp s).ok = s.ok ∧ Has (scanP.exec inp s) (part a b (k + 1)) := by
  let ue : Exp .i64 := .conv true .i64 (.conv false .i32 (.bin .lshr (v64 24) (c64 1)))
  let s1 := s.setVar (.i64, 25) (ue.eval s.vars)
  let s2 := s1.setVar (.i64, 20) ((v64 20 + v64 25).eval s1.vars)
  let s3 := s2.setVar (.i64, 21) ((smax (v64 21) (v64 20)).eval s2.vars)
  let s4 := s3.setVar (.i64, 22) ((smax (c64 0) (v64 22 + v64 25)).eval s3.vars)
  let s5 := s4.setVar (.i64, 23) ((smax (v64 23) (v64 22)).eval s4.vars)
  have e : scanP.exec inp s = s5 := rfl
  have hr := part_in a b k
  have hx := el_range a (b + k)
  unfold _root_.MaxSub.Sm.In at hr
  obtain ⟨v0, v1, v2, v3⟩ := h
  have x0 : EvI s.vars ue (el a (b + k)) := by
    have e : ue.eval s.vars =
      (((show BitVec 64 from s.vars.get (.i64, 24)) >>> 1).setWidth 32).signExtend 64 := rfl
    unfold EvI; rw [e, h9]; exact unbox_signed _
  have x1 : EvI s1.vars (v64 25) (el a (b + k)) := set_exec s 25 ue x0
  have a20 : EvI s1.vars (v64 20) (part a b k).su := (setVar_ne s _ (by simp)).trans v0
  have b20 : EvI s2.vars (v64 20) ((part a b k).su + el a (b + k)) := set_exec s1 20 _ (a20.add x1)
  have b25 : EvI s2.vars (v64 25) (el a (b + k)) := (setVar_ne s1 _ (by simp)).trans x1
  have b21 : EvI s2.vars (v64 21) (part a b k).pr :=
    (setVar_ne s1 _ (by simp)).trans ((setVar_ne s _ (by simp)).trans v1)
  have m21 := b21.max b20 (by omega)
  have c21 : EvI s3.vars (v64 21) (part a b (k + 1)).pr := set_exec s2 21 _ m21
  have c25 : EvI s3.vars (v64 25) (el a (b + k)) := (setVar_ne s2 _ (by simp)).trans b25
  have c20 : EvI s3.vars (v64 20) (part a b (k + 1)).su := (setVar_ne s2 _ (by simp)).trans b20
  have c22 : EvI s3.vars (v64 22) (part a b k).sf := (setVar_ne s2 _ (by simp)).trans
    ((setVar_ne s1 _ (by simp)).trans ((setVar_ne s _ (by simp)).trans v2))
  have z : EvI s3.vars (c64 0) 0 := rfl
  have d22 : EvI s4.vars (v64 22) (max 0 ((part a b k).sf + el a (b + k))) :=
    set_exec s3 22 _ (z.max (c22.add c25) (by omega))
  have d23 : EvI s4.vars (v64 23) (part a b k).be := (setVar_ne s3 _ (by simp)).trans
    ((setVar_ne s2 _ (by simp)).trans ((setVar_ne s1 _ (by simp)).trans ((setVar_ne s _ (by simp)).trans v3)))
  have m23 := d23.max d22 (by omega)
  rw [e]
  refine ⟨rfl, ?_, ?_, ?_, ?_⟩
  · exact (setVar_ne s4 _ (by simp)).trans ((setVar_ne s3 _ (by simp)).trans c20)
  · exact (setVar_ne s4 _ (by simp)).trans ((setVar_ne s3 _ (by simp)).trans c21)
  · exact (setVar_ne s4 _ (by simp)).trans d22
  · exact set_exec s4 23 _ m23

theorem loopP_exec {s : St} {a : Array Int32} {b q e : Nat} (hN : a.size ≤ 2 ^ 32)
    (hin : inp 0 = slots32 a) (ok : s.ok = true) (h8 : Num s 28 (b + q)) (h10 : Num s 30 e) (hq : b + q ≤ e)
    (he : e ≤ a.size) (H : Has s (part a b q)) :
    let t := (Stmt.for_ 29 (v64 28) (v64 30) (c64 1) stepP).exec inp s
    t.ok = true ∧ Has t (part a b (e - b)) := by
  have key := for_rule (inp := inp) (x := 29) (lo := v64 28) (step := c64 1) (body := stepP) (s := s)
    (fun k t => Has t (part a b (q + k))) h8.ev h10.ev (.lit 1 (by omega)) (by omega) (by omega) ok
    (fun k t c h => h.congr fun x hx => setVar_ne t c (by simp at hx ⊢; omega))
    (by rw [Nat.add_zero]; exact H) ?_
  · have e1 : q + trip (b + q) e 1 = e - b := by
      unfold trip; rw [ite_eq_right (by omega), Nat.div_one]; omega
    rw [e1] at key; exact key
  · intro k t hk P ht _ h2
    rw [Nat.mul_one] at hk h2
    have hz : (inp 0).size = a.size * 8 := by rw [hin, size_slots32]
    let t1 := t.setVar (.i64, 24) (rd .i64 (inp 0) (b + q + k))
    have ld : (Stmt.load .i64 24 (.inp 0) (.bin .shl (v64 29) (c64 3))).exec inp t = t1 :=
      exec_load (w := .i64) (i := b + q + k) ((EvN.var h2).shl (k := 3) (by omega) (by omega))
        (show (b + q + k) * 8 + 8 ≤ (inp 0).size by omega)
    have ex : stepP.exec inp t = scanP.exec inp t1 := congrArg (scanP.exec inp) ld
    obtain ⟨r1, r2⟩ := scanP_exec (inp := inp) (s := t1) (k := q + k)
      (P.congr fun x hx => setVar_ne t _ (by simp at hx ⊢; omega)) (by omega)
      ((setVar_same t (.i64, 24) _).trans (by
        rw [hin, rd_slots32 a (by omega), show b + (q + k) = b + q + k by omega]))
    rw [ex]
    exact ⟨r1.trans ht, r2⟩

/-! ## One round -/

theorem freshP_exec {s : St} {i : Nat} (h4 : Num s 4 i) (hi : i * 130048 < 2 ^ 64) (a : Array Int32) (b : Nat) :
    (freshP.exec inp s).ok = s.ok ∧ Num (freshP.exec inp s) 31 (i * 130048) ∧ Has (freshP.exec inp s) (part a b 0) := by
  obtain ⟨h1, h2, _⟩ := exec_straight inp freshP (by decide) s
  refine ⟨h2, ?_, ?_, ?_, ?_, ?_⟩
  · unfold Num; rw [h1]; exact h4.ev.mul (.lit 130048 (by omega)) hi
  all_goals rw [h1]; rfl

theorem chunkP_exec {s : St} {a : Array Int32} {i : Nat} (hN : a.size ≤ 2 ^ 32)
    (hin : inp 0 = slots32 a) (ok : s.ok = true) (h1 : Num s 1 a.size) (h4 : Num s 4 i)
    (hp : i * 130048 < a.size) : (chunkP.exec inp s).ok = true ∧
      Has (chunkP.exec inp s) (part a (i * 130048) (endOf a.size (i * 130048) - i * 130048)) := by
  obtain ⟨u1, u2, u3⟩ := freshP_exec (inp := inp) h4 (by omega) a (i * 130048)
  generalize i * 130048 = p at *
  let s0 := freshP.exec inp s
  obtain ⟨o4, f4, k11, k10, k8, k6, HL⟩ := lanesOnly_exec (inp := inp) (s := s0) hN hin (u1.trans ok)
    (h1.congr (exec_vars inp freshP (by decide +kernel) s)) u2 hp
  obtain ⟨he, he', he2⟩ := endOf_le hp
  generalize endOf a.size p = e at *
  have sl := seg_le (n := e - p) (by omega)
  let s4 := lanesOnly.exec inp s0
  let c : Stmt := .ite (.cmp .ult (v32 0) (.lit (BitVec.ofNat 32 (2 ^ 18)))) joinsP .skip
  let s5 := c.exec inp s4
  have ex : chunkP.exec inp s = (Stmt.for_ 29 (v64 28) (v64 30) (c64 1) stepP).exec inp s5 := rfl
  have H4 : Has s4 (part a p 0) := u3.congr fun x hx => f4 x (by simp at hx ⊢; omega)
  have hc : s5 = if (show BitVec 32 from s4.vars.get (.int .i32, 0)).toNat < 2 ^ 18 then
      joinsP.exec inp s4 else s4 := ifSmall_exec joinsP s4
  have k5 : Num s5 30 e := k10.congr (exec_vars inp c (by decide +kernel) s4)
  have fin : ∃ q, p + q ≤ e ∧ s5.ok = true ∧ Num s5 28 (p + q) ∧ Has s5 (part a p q) := by
    by_cases w : (show BitVec 32 from s4.vars.get (.int .i32, 0)).toNat < 2 ^ 18
    · rw [hc, ite_eq_left w]
      obtain ⟨r1, r2, r3⟩ := joinsP_exec (inp := inp) k11 k6 (by omega) (HL w) H4
      exact ⟨_, by omega, r1.trans o4, r2, r3⟩
    · rw [hc, ite_eq_right w]
      exact ⟨0, he, o4, k8, H4⟩
  obtain ⟨q, q2, q3, q4, q5⟩ := fin
  rw [ex]
  exact loopP_exec hN hin q3 q4 k5 q2 he' q5

/-! ## All rounds -/

abbrev argsP (a : Array Int32) : List Arg := [.bytes (slots32 a), .word .i64 (BitVec.ofNat 64 a.size)]

def oneP : List (Exp .i64) := [v64 20, v64 21, v64 22, v64 23]

theorem chunksP_rounds (a : Array Int32) (hN : a.size ≤ 2 ^ 32) :
    chunksP.rounds (argsP a) = (a.size + 130047) / 130048 := by
  show ((BitVec.ofNat 64 a.size + 130047#64) / 130048#64).toNat = _
  rw [BitVec.toNat_udiv, BitVec.toNat_add, BitVec.toNat_ofNat]
  show (a.size % 2 ^ 64 + 130047) % 2 ^ 64 / 130048 = _
  rw [Nat.mod_eq_of_lt (a := a.size) (by omega), Nat.mod_eq_of_lt (by omega)]

/-- Round `i` starts here. -/
def cutAt (n i : Nat) : Nat := min (i * 130048) n

theorem chunksP_round (a : Array Int32) (hN : a.size ≤ 2 ^ 32) {i : Nat} (hi : i * 130048 < a.size) :
    (chunksP.after 0 (argsP a) i).ok = true ∧ chunksP.value oneP (argsP a) i =
      wordsOf (part a (cutAt a.size i) (cutAt a.size (i + 1) - cutAt a.size i)) := by
  have hn : (BitVec.ofNat 64 a.size).toNat = a.size := by rw [BitVec.toNat_ofNat]; omega
  have hi' : (BitVec.ofNat 64 i).toNat = i := by rw [BitVec.toNat_ofNat]; omega
  obtain ⟨r1, r2, r3, r4, r5⟩ := chunkP_exec (inp := inputBuf (argsP a)) (s := chunksP.before 0 (argsP a) i)
    hN rfl rfl hn hi' hi
  have e1 : cutAt a.size i = i * 130048 := by unfold cutAt; omega
  have e2 : cutAt a.size (i + 1) = endOf a.size (i * 130048) := by unfold cutAt endOf; split <;> omega
  rw [e1, e2]
  refine ⟨r1, ?_⟩
  show [_, _, _, _] = [_, _, _, _]
  exact congr (congrArg List.cons r2) (congr (congrArg List.cons r3)
    (congr (congrArg List.cons r4) (congrArg (· :: []) r5)))

theorem smJoin_words {x y : Sm} {m k : Nat} (hx : x.In m) (hy : y.In k) (hm : m + k ≤ 2 ^ 32) :
    chunksP.joinW smJoin (wordsOf x) (wordsOf y) = wordsOf (x.append y) := by
  generalize he : envOf 5 (wordsOf x ++ wordsOf y) = env
  have g5 : EvI env (v64 5) x.su := by rw [← he]; rfl
  have g6 : EvI env (v64 6) x.pr := by rw [← he]; rfl
  have g7 : EvI env (v64 7) x.sf := by rw [← he]; rfl
  have g8 : EvI env (v64 8) x.be := by rw [← he]; rfl
  have g9 : EvI env (v64 9) y.su := by rw [← he]; rfl
  have g10 : EvI env (v64 10) y.pr := by rw [← he]; rfl
  have g11 : EvI env (v64 11) y.sf := by rw [← he]; rfl
  have g12 : EvI env (v64 12) y.be := by rw [← he]; rfl
  have : chunksP.joinW smJoin (wordsOf x) (wordsOf y) = smJoin.map (·.eval env) := by rw [← he]; rfl
  rw [this]
  unfold _root_.MaxSub.Sm.In at hx hy
  exact congr (congrArg List.cons (g5.add g9)) (congr (congrArg List.cons (g6.max (g5.add g10) (by omega)))
    (congr (congrArg List.cons (g11.max (g7.add g9) (by omega)))
      (congrArg (· :: []) ((g8.max g12 (by omega)).max (g7.add g10) (by omega)))))

theorem chunksP_splits (a : Array Int32) (hN : a.size ≤ 2 ^ 32) :
    Splits (chunksP.joinW smJoin) [0, 0, 0, 0] (chunksP.value oneP (argsP a)) (chunksP.rounds (argsP a))
      fun i j => wordsOf (part a (cutAt a.size i) (cutAt a.size j - cutAt a.size i)) := by
  have mono : ∀ {i j : Nat}, i ≤ j → cutAt a.size i ≤ cutAt a.size j := fun h => by unfold cutAt; omega
  have top : ∀ i, cutAt a.size i ≤ a.size := fun i => Nat.min_le_right _ _
  have join : ∀ i j k, i ≤ j → j ≤ k → chunksP.joinW smJoin
      (wordsOf (part a (cutAt a.size i) (cutAt a.size j - cutAt a.size i)))
      (wordsOf (part a (cutAt a.size j) (cutAt a.size k - cutAt a.size j))) =
      wordsOf (part a (cutAt a.size i) (cutAt a.size k - cutAt a.size i)) := fun i j k h1 h2 => by
    have := mono h1; have := mono h2; have := top k
    rw [smJoin_words (part_in ..) (part_in ..) (by omega)]
    have e := part_append a (cutAt a.size i) (cutAt a.size j - cutAt a.size i) (cutAt a.size k - cutAt a.size j)
    rw [show cutAt a.size i + (cutAt a.size j - cutAt a.size i) = cutAt a.size j by omega,
      show cutAt a.size j - cutAt a.size i + (cutAt a.size k - cutAt a.size j) =
        cutAt a.size k - cutAt a.size i by omega] at e
    rw [e]
  rw [chunksP_rounds a hN]
  refine ⟨fun i _ => by rw [Nat.sub_self]; rfl, fun i j h1 h2 => ?_, fun i j k h1 h2 _ => join i j k h1 h2⟩
  rw [(chunksP_round a hN (i := j) (by omega)).2]
  exact join i j (j + 1) h1 (by omega)

/-- **The rounds as one loop** give the summary of the array. -/
theorem chunksP_seq (a : Array Int32) (hN : a.size ≤ 2 ^ 32) :
    chunksP.seq.inBounds (argsP a) = true ∧
      chunksP.seq.denote (argsP a) = .buf (enc (wordsOf (part a 0 a.size))) := by
  have f := Par.seq_fold (P := chunksP) (xs := argsP a) rfl (by decide +kernel) rfl
  refine ⟨f.ok.mpr fun j _ hj => (chunksP_round a hN ?_).1, f.res.trans ?_⟩
  · rw [chunksP_rounds a hN] at hj; omega
  · have S := (chunksP_splits a hN).fold (a := 0) (chunksP.rounds (argsP a)) (by omega)
    unfold Par.foldW
    rw [Nat.sub_zero]
    refine congrArg (fun w => Res.buf (enc w)) (S.trans ?_)
    have e0 : cutAt a.size 0 = 0 := by unfold cutAt; omega
    have e1 : cutAt a.size (0 + chunksP.rounds (argsP a)) = a.size := by
      rw [chunksP_rounds a hN]; unfold cutAt; omega
    show wordsOf (part a (cutAt a.size 0) (cutAt a.size (0 + chunksP.rounds (argsP a)) - cutAt a.size 0)) = _
    rw [e0, e1, Nat.sub_zero]

/-! ## Before and after -/

theorem sizeK_ok (a : Array Int32) (hN : a.size ≤ 2 ^ 32) : sizeK.inBounds [.bytes (slots32 a)] = true ∧
    sizeK.denote [.bytes (slots32 a)] = .word .i64 (BitVec.ofNat 64 a.size) := by
  refine ⟨rfl, ?_⟩
  show Res.word .i64 (BitVec.ofNat 64 (slots32 a).size >>> 3) = _
  refine congrArg _ (BitVec.eq_of_toNat_eq ?_)
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, BitVec.toNat_ofNat, BitVec.toNat_ofNat, size_slots32]
  omega

theorem bestK_ok (a : Array Int32) (r : Sm) :
    bestK.inBounds (argsP a ++ [.bytes (enc (wordsOf r))]) = true ∧
      bestK.denote (argsP a ++ [.bytes (enc (wordsOf r))]) = .word .i64 (BitVec.ofInt 64 r.be) := by
  have hs : (enc (wordsOf r)).size = 32 := size_enc _
  have hx : BitVec.ofNat 64 (readLE (enc (wordsOf r)) 24 8) = BitVec.ofInt 64 r.be :=
    (List.cons.inj (List.cons.inj (List.cons.inj (List.cons.inj (readWords_enc (wordsOf r))).2).2).2).1
  constructor
  · show (true && decide (24 + 8 ≤ (enc (wordsOf r)).size)) = true
    rw [hs]; rfl
  · exact congrArg (Res.word .i64) hx

/-- **The obligation**, for every array of at most `2 ^ 32` elements and every number of chunks. -/
theorem maxsub_fits (W : Nat) (a : Array Int32) (hN : a.size ≤ 2 ^ 32) :
    maxsubS.Fits W [.bytes (slots32 a)] := by
  obtain ⟨d1, d2⟩ := maxlanes_denote a hN
  obtain ⟨p1, p2⟩ := sizeK_ok a hN
  refine ⟨d1, p1, fun w hw _ => ?_⟩
  obtain rfl : BitVec.ofNat 64 a.size = w := by
    have := p2.symm.trans hw
    injection this
  obtain ⟨q1, q2⟩ := chunksP_seq a hN
  refine ⟨q1, ⟨_, chunksP_splits a hN⟩, fun B hB => ?_⟩
  obtain rfl : enc (wordsOf (part a 0 a.size)) = B := by
    have := q2.symm.trans hB
    injection this
  obtain ⟨s1, s2⟩ := bestK_ok a (part a 0 a.size)
  refine ⟨s1, s2.trans (Eq.trans ?_ d2.symm)⟩
  rw [part_best a hN]
  exact congrArg (Res.word .i64) (BitVec.ofInt_toInt (x := (maxSubarray a).toBitVec))

end LeanNative.Loop.MaxSub
