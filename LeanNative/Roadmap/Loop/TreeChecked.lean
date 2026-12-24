import LeanNative.Roadmap.Loop.TreeWalkTwo
import LeanNative.Roadmap.Loop.CheckCall

/-!
# A walk with two children that looks for shared objects first

`top` reads the whole tree with `check`. If every object has the count 1, `own` rewrites the leaves in place and
`top` returns its argument. Else nothing has been written, and the call is the call of `old`, the function as Lean
compiled it. `check` and `own` are called for nodes only: a leaf is read by its parent, so it costs no call.
Both call themselves for the first child and loop on the last one.

The data of a leaf go through a list of expressions, one after the other: a composition of passes is one walk.
-/

set_option linter.unusedSimpArgs false

namespace LeanNative.Loop.Tree.Two.Checked

open LeanNative.Backend.TargetIR LeanNative.Backend.LLVMAst
open LeanNative.LoopABI (Ptr offset)

/-! ## The code -/

def one1 (o : Operand) : VMap := VMap.set (fun v => v.1.zeroOp) (.i32, 0) o

/-- The expressions one after the other; each has the result of the one before as variable 0. -/
def chain : List (Exp .i32) → Operand → Nat → ECode
  | [], o, n => ⟨[], o, n⟩
  | e :: es, o, n =>
    let c := lowerE (one1 o) e n
    let d := chain es c.op c.n
    ⟨c.is ++ d.is, d.op, d.n⟩

structure Walk where
  /-- The function the program calls. -/
  top : GlobalSym
  /-- Has everything below a node the count 1? -/
  check : GlobalSym
  /-- Rewrite the leaves below a node. -/
  own : GlobalSym
  /-- The original function. -/
  old : GlobalSym
  data : List (Exp .i32)

def leafTest (n j : Nat) : List LLVMInstr :=
  [gep n (reg j) (c64 7), .load (rn (n + 1)) false (.int .i8) (reg n) 1,
    .icmp (rn (n + 2)) .eq (.int .i8) (reg (n + 1)) (.constInt .i8 0)]

/-- The pointer at offset `i` of the object in register 1. -/
def child (n i : Nat) : List LLVMInstr := [gep n (reg 1) (c64 i), .load (rn (n + 1)) false ptrTy (reg n) 1]

variable (w : Walk)

namespace Walk

def code (n : Nat) : ECode := chain w.data (reg (n + 1)) (n + 2)

/-- Rewrite the leaf in register `j`. -/
def rewrite (n j : Nat) : List LLVMInstr :=
  [gep n (reg j) (c64 8), .load (rn (n + 1)) false (.int .i32) (reg n) 1] ++ ((w.code n).is ++
    [.store false (.int .i32) (w.code n).op (reg n) 1])

def entry : LLVMBlock := ⟨"entry", [], [], .br "loop"⟩

/-- The first register after the code for a first child that is a leaf. -/
def a : Nat := (w.code 7).n

def ownPhis : List PhiNode := [⟨rn 1, ptrTy, [(reg 0, "entry"), (reg (w.a + 1), "right")]⟩]
def ownLoop (ph : List PhiNode) : LLVMBlock := ⟨"loop", ph, child 2 8 ++ leafTest 4 3, .condBr (reg 6) "leaf" "node"⟩
def ownLeaf : LLVMBlock := ⟨"leaf", [], w.rewrite 7 3, .br "right"⟩
def ownNode : LLVMBlock := ⟨"node", [], [.call none .void w.own [(ptrTy, reg 3)]], .br "right"⟩
def ownRight : LLVMBlock :=
  ⟨"right", [], child w.a 16 ++ leafTest (w.a + 2) (w.a + 1), .condBr (reg (w.a + 4)) "last" "loop"⟩
def ownLast : LLVMBlock := ⟨"last", [], w.rewrite (w.a + 5) (w.a + 1), .ret none⟩

def ownFn : LLVMFn :=
  { name := w.own, retTy := .void, params := [⟨rn 0, ptrTy, []⟩]
    blocks := [entry, ownLoop w.ownPhis, w.ownLeaf, w.ownNode, w.ownRight, w.ownLast] }

def checkPhis : List PhiNode := [⟨rn 1, ptrTy, [(reg 0, "entry"), (reg 7, "right")]⟩]
def checkLoop (ph : List PhiNode) : LLVMBlock :=
  ⟨"loop", ph, child 2 8 ++ (oneTest 4 3 ++ (child 6 16 ++ (oneTest 8 7 ++ [.and_ (rn 10) .i1 (reg 5) (reg 9)]))),
    .condBr (reg 10) "kind" "no"⟩
def checkKind : LLVMBlock := ⟨"kind", [], leafTest 11 3, .condBr (reg 13) "right" "left"⟩
def checkLeft : LLVMBlock :=
  ⟨"left", [], [.call (some (rn 14)) (.int .i1) w.check [(ptrTy, reg 3)]], .condBr (reg 14) "right" "no"⟩
def checkRight : LLVMBlock := ⟨"right", [], leafTest 15 7, .condBr (reg 17) "yes" "loop"⟩
def checkYes : LLVMBlock := ⟨"yes", [], [], .ret (some (.int .i1, .constInt .i1 1))⟩
def checkNo : LLVMBlock := ⟨"no", [], [], .ret (some (.int .i1, .constInt .i1 0))⟩

def checkFn : LLVMFn :=
  { name := w.check, retTy := .int .i1, params := [⟨rn 0, ptrTy, []⟩]
    blocks := [entry, checkLoop checkPhis, checkKind, w.checkLeft, checkRight, checkYes, checkNo] }

def topEntry : LLVMBlock := ⟨"entry", [], oneTest 1 0, .condBr (reg 2) "kind" "old"⟩
def topKind : LLVMBlock := ⟨"kind", [], leafTest 3 0, .condBr (reg 5) "leaf" "node"⟩
def topLeaf : LLVMBlock := ⟨"leaf", [], w.rewrite 8 0, .ret (some (ptrTy, reg 0))⟩
def topNode : LLVMBlock :=
  ⟨"node", [], [.call (some (rn 6)) (.int .i1) w.check [(ptrTy, reg 0)]], .condBr (reg 6) "own" "old"⟩
def topOwn : LLVMBlock := ⟨"own", [], [.call none .void w.own [(ptrTy, reg 0)]], .ret (some (ptrTy, reg 0))⟩
def topOld : LLVMBlock :=
  ⟨"old", [], [] ++ [.call (some (rn 7)) ptrTy w.old [(ptrTy, reg 0)]], .ret (some (ptrTy, reg 7))⟩

def topFn : LLVMFn :=
  { name := w.top, retTy := ptrTy, params := [⟨rn 0, ptrTy, []⟩]
    blocks := [topEntry, topKind, w.topLeaf, w.topNode, w.topOwn, w.topOld] }

def fns : List LLVMFn := [w.checkFn, w.ownFn, w.topFn]

/-- The names of the new functions differ and do not meet those of `M`. -/
def fresh (M : LLVMModule) : Bool :=
  [w.top, w.check, w.own, w.old].Nodup && ![w.top, w.check, w.own, w.old].any wrapTaken.contains &&
  M.fns.all fun f => ![w.top, w.check, w.own].contains f.name

/-- **What the theorem asks of the module that is printed**: the three names stand for these functions. -/
def placed (M : LLVMModule) : Bool :=
  fnOf M w.top == some w.topFn && fnOf M w.check == some w.checkFn && fnOf M w.own == some w.ownFn &&
  !reserved.contains w.top && !reserved.contains w.check && !reserved.contains w.own

end Walk

/-! ## Trees whose objects may have any count and may be shared -/

abbrev LeafC (m : ByteMem) (p : Ptr) (c : BitVec 32) (v : BitVec 32) : Prop :=
  Obj m p 16 [(0, .int .i32, .bits .i32 c), (6, .int .i8, .bits .i8 0#8), (7, .int .i8, .bits .i8 0#8), (8, .int .i32, .bits .i32 v)]
abbrev NodeC (m : ByteMem) (p : Ptr) (c : BitVec 32) (k : BitVec 8) (a b : Ptr) : Prop :=
  Obj m p 24 [(0, .int .i32, .bits .i32 c), (6, .int .i8, .bits .i8 2#8), (7, .int .i8, .bits .i8 k), (8, ptrTy, .ptr a), (16, ptrTy, .ptr b)]

/-- The tree `t` is at `p`. `ps` are its objects in the order of the walk; an object that is reached twice is in
`ps` twice. -/
inductive Rep (m : ByteMem) : Tree → Ptr → List Ptr → Prop where
  | leaf {v p c} (h : LeafC m p c v) : Rep m (.leaf v) p [p]
  | node {k l r p c a b as bs} (h : NodeC m p c k a b) (hk : k ≠ 0#8) (hl : Rep m l a as) (hr : Rep m r b bs) :
      Rep m (.node k l r) p (p :: (as ++ bs))

/-- The count at `p` is 1: one owner, in one thread. -/
def one (m : ByteMem) (p : Ptr) : Bool := decide (loadVal m p (.int .i32) = .bits .i32 1#32)

def ones (m : ByteMem) (ps : List Ptr) : Bool := ps.all (one m)

/-- **What the counts mean**: if all objects of the tree have the count 1, none is reached twice. -/
def Counted (m : ByteMem) (ps : List Ptr) : Prop := ones m ps = true → ps.Nodup

theorem ones_append (m : ByteMem) (as bs : List Ptr) : ones m (as ++ bs) = (ones m as && ones m bs) := List.all_append

def tagOf : Tree → BitVec 8
  | .leaf _ => 0#8
  | .node k _ _ => k

theorem Rep.head {m t p ps} (h : Rep m t p ps) : ∃ sz fs c, Obj m p sz fs ∧ (0, .int .i32, .bits .i32 c) ∈ fs ∧
    (7, .int .i8, .bits .i8 (tagOf t)) ∈ fs ∧ ps = p :: ps.tail := by
  cases h with
  | leaf h => exact ⟨_, _, _, h, .head _, by simp [tagOf], rfl⟩
  | node h => exact ⟨_, _, _, h, .head _, by simp [tagOf], rfl⟩

theorem one_eq {m p sz fs c} (h : Obj m p sz fs) (hf : (0, .int .i32, .bits .i32 c) ∈ fs) : one m p = (c == 1#32) := by
  have := (h.fld _ hf).2.2
  rw [show offset p 0 = p by simp [LoopABI.offset]] at this
  have this : loadVal m p (.int .i32) = .bits .i32 c := this
  unfold one
  rw [this]
  by_cases e : c = 1#32
  · subst e; simp
  · rw [beq_eq_false_iff_ne.mpr e]
    exact decide_eq_false fun h => e (by injection h)

theorem Rep.own {m t p ps} (h : Rep m t p ps) (h1 : ones m ps = true) (hd : ps.Nodup) : Own m t p ps := by
  induction h with
  | leaf h =>
    have := one_eq h (.head _)
    simp only [ones, List.all_cons, List.all_nil, Bool.and_true] at h1
    obtain rfl := by simpa [this] using h1
    exact .leaf h
  | @node k l r p c a b as bs h hk _ _ il ir =>
    have e := one_eq h (.head _)
    simp only [ones, List.all_cons, List.all_append, Bool.and_eq_true] at h1
    obtain ⟨h1, h2, h3⟩ := h1
    obtain rfl := by simpa [e] using h1
    simp only [List.nodup_cons, List.mem_append, not_or, List.nodup_append] at hd
    obtain ⟨⟨d1, d2⟩, d3, d4, d5⟩ := hd
    exact .node h hk (il h2 d3) (ir h3 d4) d1 d2 fun q hq hq' => d5 q hq q hq' rfl

/-! ## The pieces of code -/

theorem leafTest_ok {s : ExecState} {n j : Nat} {p sz fs k} (hm : WF s.mem) (h : evalOperand s (reg j) = .ptr p)
    (hc : Obj s.mem p sz fs) (hf : (7, .int .i8, .bits .i8 k) ∈ fs) :
    ∃ s', Fresh' n s (leafTest n j) s' ∧ evalOperand s' (reg (n + 2)) = .bits .i1 (BitVec.ofBool (k == 0#8)) := by
  obtain ⟨s1, f1, _, a2⟩ := field_ok (n := n) hm h hc hf (show 7 < 2 ^ 63 by decide)
  exact ⟨_, f1.append (.one (Nat.le_refl _) fun rc => step_icmp rc s1 _ .eq .i8 a2 rfl) (by omega), eval_reg_bind _ _ _⟩

theorem oneTest_ok {s : ExecState} {n j : Nat} {p sz fs c} (hm : WF s.mem) (h : evalOperand s (reg j) = .ptr p)
    (hc : Obj s.mem p sz fs) (hf : (0, .int .i32, .bits .i32 c) ∈ fs) :
    ∃ s', Fresh' n s (oneTest n j) s' ∧ evalOperand s' (reg (n + 1)) = .bits .i1 (BitVec.ofBool (one s.mem p)) := by
  obtain ⟨f1, f2, f3⟩ := hc.fld _ hf
  have e : offset p 0 = p := by simp [LoopABI.offset]
  have acc := hc.acc hm f2 f1 false
  rw [e] at acc f3
  let s1 := bindReg s (rn n) (.bits .i32 c)
  have c1 : ∀ rc, stepInstrBy rc s (.load (rn n) false (.int .i32) (reg j) 1) = .inr s1 := fun rc => by
    rw [step_loadT rc s _ (.int .i32) h acc]; exact congrArg (fun v => Sum.inr (bindReg s (rn n) v)) f3
  refine ⟨_, (Fresh'.one (Nat.le_refl _) c1).append
    (.one (Nat.le_refl _) fun rc => step_icmp rc s1 _ .eq .i32 (eval_reg_bind _ _ _) rfl) (by omega), ?_⟩
  rw [one_eq hc hf]
  exact eval_reg_bind _ _ _

/-- What a list of expressions computes. -/
def evalL (es : List (Exp .i32)) (v : BitVec 32) : BitVec 32 := es.foldl (fun v e => e.eval (Env.set [] (.i32, 0) v)) v

def Walk.g (v : BitVec 32) : BitVec 32 := evalL w.data v

theorem chain_ok (es : List (Exp .i32)) : ∀ {o : Operand} {n : Nat} {s : ExecState} {v : BitVec 32},
    Op n o → evalOperand s o = .bits .i32 v → ERuns n s (chain es o n) (.bits .i32 (evalL es v)) := by
  induction es with
  | nil => intro o n s v ho h; exact ⟨⟨s, fun _ => rfl, h, .refl _ _, rfl⟩, Nat.le_refl _, ho⟩
  | cons e es ih =>
    intro o n s v ho h
    have hc := lowerE_ok e (vm := one1 o) ((zero_bound n).set (.i32, 0) (ho.int _))
      ((zero_rel s).set (.i32, 0) (b := v) h)
    exact hc.append (d := chain es _ _) (fun s1 _ e1 => ih hc.op e1) rfl rfl rfl

theorem rewrite_ok {M : LLVMModule} {O : Oracle} {s : ExecState} {n j : Nat} {p : Ptr} {v : BitVec 32} (hm : WF s.mem)
    (hc : Leaf s.mem p v) (h1 : evalOperand s (reg j) = .ptr p) :
    n ≤ (w.code n).n ∧ ∃ s', Steps M O s (w.rewrite n j) s' ∧ Frame n s s' ∧ Post s.mem s'.mem (.leaf (w.g v)) p [p] := by
  obtain ⟨s1, f1, a1, a2⟩ := field_ok (n := n) hm h1 hc (f := (8, .int .i32, .bits .i32 v)) (by simp) (show 8 < 2 ^ 63 by decide)
  have er := chain_ok w.data (n := n + 2) (.reg _ (by omega)) a2
  obtain ⟨s2, f2, b2⟩ := er.fresh
  have b2 : evalTypedOperand s2 (.int .i32) (w.code n).op = .bits .i32 (w.g v) := (er.op.typed s2 .i32).trans b2
  have m2 : s2.mem = s.mem := f2.mem.trans f1.mem
  have p2 : evalOperand s2 (reg n) = .ptr (offset p 8) := frame_reg f2.frame (by omega) a1
  let s3 : ExecState := { s2 with mem := storeTypedVal s.mem (offset p 8) (.int .i32) (.bits .i32 (w.g v)) }
  have c3 : ∀ rc, stepInstrBy rc s2 (.store false (.int .i32) (w.code n).op (reg n) 1) = .inr s3 := fun rc => by
    rw [step_storeT rc s2 _ p2 (by rw [m2]; exact hc.acc hm (by decide) (by decide) true), b2, m2]
  have al := store_allocs s.mem (offset p 8) (.int .i32) (.bits .i32 (w.g v))
  refine ⟨Nat.le_trans (by omega) er.le, s3, (Steps.of_all f1.run).append ((Steps.of_all f2.run).append (.one c3)),
    f1.frame.trans (f2.frame) (by omega), .leaf ?_,
    hc.touch hm (.int .i32 _) (by decide) (by decide), al.1, al.2, hm.same al.1⟩
  refine hc.set hm (.int .i32 _) (by decide) (by decide) fun g hg => ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl <;> simp [LLVMType.byteSize, IntWidth.byteSize]

/-! ## The links -/

variable {w} {M : LLVMModule} {O : Oracle}

structure Walk.Linked (w : Walk) (M : LLVMModule) : Prop where
  top : fnOf M w.top = some w.topFn
  check : fnOf M w.check = some w.checkFn
  own : fnOf M w.own = some w.ownFn
  topName : reserved.contains w.top = false
  checkName : reserved.contains w.check = false
  ownName : reserved.contains w.own = false

theorem Walk.placed_links (h : w.placed M = true) : w.Linked M := by
  simp only [Walk.placed, Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := h
  exact ⟨h1, h2, h3, h4, h5, h6⟩

/-- The registers of a function with one pointer argument at its start. -/
abbrev start (st : ExecState) (p : Ptr) : ExecState := bindReg { mem := st.mem, globals := st.globals } (rn 0) (.ptr p)

/-- From the entry to the loop. -/
theorem enter {fn : LLVMFn} {ph : List PhiNode} {b : LLVMBlock} {l : BlockLabel} {o : Operand} {s : ExecState} {p : Ptr} {res}
    (h0 : evalOperand s (reg 0) = .ptr p) (hf : findBlock fn "loop" = some { b with phis := ph })
    (hp : ph = [⟨rn 1, ptrTy, [(reg 0, "entry"), (o, l)]⟩]) (hb : b.phis = [])
    (h : ∀ s1, s1.mem = s.mem → evalOperand s1 (reg 1) = .ptr p → Ends M O fn s1 b res) : Ends M O fn s Walk.entry res := by
  let s1 : ExecState := { s with prevBlock := some "entry" }
  have e : commitPhis s1 (evalPhis s1 s1.prevBlock ph) = bindReg s1 (rn 1) (.ptr p) := by
    subst hp
    show bindReg s1 (rn 1) (evalOperand s1 (reg 0)) = _
    rw [show evalOperand s1 (reg 0) = .ptr p from h0]
  obtain ⟨bl, bp, bb, bt⟩ := b
  obtain rfl : bp = [] := hb
  exact Ends.jump rfl (.nil s) rfl hf (Ends.phis (e.symm ▸ h _ rfl (eval_reg_bind _ _ _)))

/-! ## The check -/

/-- `check`, entered at the loop with a node. -/
def CheckOk (w : Walk) (M : LLVMModule) (O : Oracle) (t : Tree) : Prop :=
  ∀ {p : Ptr} {ps : List Ptr} {s : ExecState}, Rep s.mem t p ps → tagOf t ≠ 0#8 → WF s.mem →
    evalOperand s (reg 1) = .ptr p →
    Ends M O w.checkFn s (Walk.checkLoop []) (.returned (some (.bits .i1 (BitVec.ofBool (ones s.mem ps.tail)))) s.mem)

theorem check_call (hL : w.Linked M) {t : Tree} (h : CheckOk w M O t) {p : Ptr} {ps : List Ptr} {st : ExecState}
    (ho : Rep st.mem t p ps) (ht : tagOf t ≠ 0#8) (hm : WF st.mem) (d : Nat) :
    Calls M O st (some (rn d)) (.int .i1) w.check [.ptr p]
      (bindReg st (rn d) (.bits .i1 (BitVec.ofBool (ones st.mem ps.tail)))) := by
  refine Calls.fn (st := st) (dst := some (rn d)) (ty := .int .i1) (args := [.ptr p]) (fn := w.checkFn) (entry := Walk.entry)
    (s := start st p) (rv := some _) (m := st.mem) hL.checkName hL.check rfl rfl rfl ?_
  refine enter (b := Walk.checkLoop []) (eval_reg_bind _ _ _) rfl rfl rfl fun s1 e1 a1 => ?_
  have := h (s := s1) (e1 ▸ ho) ht (e1 ▸ hm) a1
  rwa [e1] at this

theorem no_ok (s : ExecState) : Ends M O w.checkFn s Walk.checkNo (.returned (some (.bits .i1 (BitVec.ofBool false))) s.mem) :=
  Ends.ret rfl (.nil s) fun _ _ => rfl

theorem and_ok (rc : RunCall) (s : ExecState) (d : Nat) {a b : Operand} {x y : Bool} (ha : evalOperand s a = .bits .i1 (BitVec.ofBool x))
    (hb : evalOperand s b = .bits .i1 (BitVec.ofBool y)) :
    stepInstrBy rc s (.and_ (rn d) .i1 a b) = .inr (bindReg s (rn d) (.bits .i1 (BitVec.ofBool (x && y)))) := by
  simp only [stepInstrBy, ha, hb]
  cases x <;> cases y <;> rfl

theorem check_ok (hL : w.Linked M) (t : Tree) : CheckOk w M O t := by
  induction t with
  | leaf v => intro p ps s _ h; exact absurd rfl h
  | node k l r il ir =>
    intro p ps s ho _ hm h1
    cases ho with
    | @node _ _ _ _ c a b as bs hc hk hl hr =>
    obtain ⟨_, _, ca, oa, ca1, ca2, ea⟩ := hl.head
    obtain ⟨_, _, cb, ob, cb1, cb2, eb⟩ := hr.head
    obtain ⟨s1, f1, _, a1⟩ := field_ok (n := 2) hm h1 hc (f := (8, ptrTy, .ptr a)) (by simp) (show 8 < 2 ^ 63 by decide)
    obtain ⟨s2, f2, a2⟩ := oneTest_ok (n := 4) (f1.mem ▸ hm) a1 (f1.mem ▸ oa) ca1
    have g2 := f1.append f2 (by omega)
    obtain ⟨s3, f3, _, a3⟩ := field_ok (n := 6) (g2.mem ▸ hm) (frame_reg g2.frame (by omega) h1) (g2.mem ▸ hc)
      (f := (16, ptrTy, .ptr b)) (by simp) (show 16 < 2 ^ 63 by decide)
    have g3 := g2.append f3 (by omega)
    obtain ⟨s4, f4, a4⟩ := oneTest_ok (n := 8) (g3.mem ▸ hm) a3 (g3.mem ▸ ob) cb1
    rw [f1.mem] at a2
    rw [g3.mem] at a4
    have f34 := f3.append f4 (by omega)
    let s5 := bindReg s4 (rn 10) (.bits .i1 (BitVec.ofBool (one s.mem a && one s.mem b)))
    have f5 : Fresh' 10 s4 [.and_ (rn 10) .i1 (reg 5) (reg 9)] s5 :=
      .one (Nat.le_refl _) fun rc => and_ok rc s4 10 (frame_reg f34.frame (by omega) a2) a4
    have run := f1.append (f2.append (f3.append (f4.append f5 (by omega)) (by omega)) (by omega)) (by omega)
    have a5 : evalOperand s5 (reg 10) = .bits .i1 (BitVec.ofBool (one s.mem a && one s.mem b)) := eval_reg_bind _ _ _
    have b3 : evalOperand s5 (reg 3) = .ptr a := frame_reg (n := 4) (s := s1) ((f2.append (f34.append f5 (by omega)) (by omega)).frame) (by omega) a1
    have b7 : evalOperand s5 (reg 7) = .ptr b := frame_reg (n := 8) (s := s3) ((f4.append f5 (by omega)).frame) (by omega) a3
    have m5 : s5.mem = s.mem := run.mem
    rw [show ones s.mem (p :: (as ++ bs)).tail = ((one s.mem a && ones s.mem as.tail) && (one s.mem b && ones s.mem bs.tail)) by
      show ones s.mem (as ++ bs) = _
      rw [ones_append]; conv => lhs; rw [ea, eb]
      rfl]
    generalize s5 = s5 at *
    -- the last child
    have right : ∀ s6 : ExecState, s6.mem = s.mem → evalOperand s6 (reg 7) = .ptr b →
        Ends M O w.checkFn s6 Walk.checkRight (.returned (some (.bits .i1 (BitVec.ofBool (ones s.mem bs.tail)))) s.mem) := by
      intro s6 m6 b6
      obtain ⟨s7, f7, a7⟩ := leafTest_ok (n := 15) (m6 ▸ hm) b6 (m6 ▸ ob) cb2
      have m7 : s7.mem = s.mem := f7.mem.trans m6
      cases r with
      | leaf v =>
        refine Ends.cond (b' := Walk.checkYes) rfl (.of_all f7.run) a7 rfl rfl ?_
        cases hr
        rw [← m7]
        exact Ends.ret (st' := { s7 with prevBlock := some "right" }) rfl (.nil _) fun _ _ => rfl
      | node k' l' r' =>
        have hk' : k' ≠ 0#8 := by cases hr; assumption
        rw [show (tagOf (.node k' l' r') == 0#8) = false from beq_eq_false_iff_ne.mpr hk'] at a7
        refine Ends.cond (b' := Walk.checkLoop Walk.checkPhis) rfl (.of_all f7.run) a7 rfl rfl ?_
        let t7 : ExecState := { s7 with prevBlock := some "right" }
        let t8 : ExecState := bindReg t7 (rn 1) (.ptr b)
        have ph : commitPhis t7 (evalPhis t7 t7.prevBlock Walk.checkPhis) = t8 := by
          show bindReg t7 (rn 1) (evalOperand t7 (reg 7)) = _
          rw [show evalOperand t7 (reg 7) = .ptr b from frame_reg (s' := s7) f7.frame (by omega) b6]
        have m8 : t8.mem = s.mem := m7
        have := ir (s := t8) (m8 ▸ hr) hk' (m8 ▸ hm) (eval_reg_bind _ _ _)
        rw [m8] at this
        exact Ends.phis (ph.symm ▸ this)
    cases h2 : one s.mem a && one s.mem b with
    | false =>
      rw [h2] at a5
      refine Ends.cond (b' := Walk.checkNo) rfl (.of_all run.run) a5 rfl rfl ?_
      have : ((one s.mem a && ones s.mem as.tail) && (one s.mem b && ones s.mem bs.tail)) = false := by
        revert h2
        generalize one s.mem a = x, one s.mem b = y, ones s.mem as.tail = z, ones s.mem bs.tail = u
        revert x y z u
        decide
      rw [this, ← m5]
      exact no_ok { s5 with prevBlock := some "loop" }
    | true =>
      rw [h2] at a5
      obtain ⟨h3, h4⟩ := Bool.and_eq_true_iff.mp h2
      rw [h3, h4, Bool.true_and, Bool.true_and]
      refine Ends.cond (b' := Walk.checkKind) rfl (.of_all run.run) a5 rfl rfl ?_
      obtain ⟨s6, f6, a6⟩ := leafTest_ok (s := { s5 with prevBlock := some "loop" }) (n := 11) (m5 ▸ hm) b3 (m5 ▸ oa) ca2
      have m6 : s6.mem = s.mem := f6.mem.trans m5
      have b6 : evalOperand s6 (reg 7) = .ptr b := frame_reg f6.frame (by omega) b7
      cases l with
      | leaf v =>
        refine Ends.cond (b' := Walk.checkRight) rfl (.of_all f6.run) a6 rfl rfl ?_
        have : as.tail = [] := by cases hl; rfl
        rw [this]
        exact right _ m6 b6
      | node k' l' r' =>
        have hk' : k' ≠ 0#8 := by cases hl; assumption
        rw [show (tagOf (.node k' l' r') == 0#8) = false from beq_eq_false_iff_ne.mpr hk'] at a6
        refine Ends.cond (b' := w.checkLeft) rfl (.of_all f6.run) a6 rfl rfl ?_
        let t6 : ExecState := { s6 with prevBlock := some "kind" }
        have m6' : t6.mem = s.mem := m6
        have ca := check_call hL il (st := t6) (m6' ▸ hl) hk' (m6' ▸ hm) 14
        rw [m6'] at ca
        have st := Steps.call (st := t6) (args := [(ptrTy, reg 3)]) (vs := [.ptr a])
          (congrArg (fun x => [x]) (frame_reg (s' := s6) f6.frame (by omega) b3)) ca
        have b8 := past (t := t6) (v := .bits .i1 (BitVec.ofBool (ones s.mem as.tail))) (n := 14) b6 (by omega)
        have a8 := eval_reg_bind t6 14 (.bits .i1 (BitVec.ofBool (ones s.mem as.tail)))
        cases h5 : ones s.mem as.tail with
        | true =>
          rw [h5] at a8 st b8
          exact Ends.cond (b' := Walk.checkRight) rfl st a8 rfl rfl (right _ m6 b8)
        | false =>
          rw [h5] at a8 st
          refine Ends.cond (b' := Walk.checkNo) rfl st a8 rfl rfl ?_
          rw [Bool.false_and, ← m6]
          exact no_ok { bindReg t6 (rn 14) (.bits .i1 (BitVec.ofBool false)) with prevBlock := some "left" }

/-! ## The walk -/

/-- `own`, entered at the loop with a node. -/
def OwnOk (w : Walk) (M : LLVMModule) (O : Oracle) (t : Tree) : Prop :=
  ∀ {p : Ptr} {ps : List Ptr} {s : ExecState}, Own s.mem t p ps → tagOf t ≠ 0#8 → WF s.mem → evalOperand s (reg 1) = .ptr p →
    ∃ m', Ends M O w.ownFn s (Walk.ownLoop []) (.returned none m') ∧ Post s.mem m' (t.map w.g) p ps

theorem own_call (hL : w.Linked M) {t : Tree} (h : OwnOk w M O t) {p : Ptr} {ps : List Ptr} {st : ExecState}
    (ho : Own st.mem t p ps) (ht : tagOf t ≠ 0#8) (hm : WF st.mem) :
    ∃ m', Calls M O st none .void w.own [.ptr p] { st with mem := m' } ∧ Post st.mem m' (t.map w.g) p ps := by
  let s1 : ExecState := { start st p with prevBlock := some "entry" }
  have ph : commitPhis s1 (evalPhis s1 s1.prevBlock w.ownPhis) = bindReg s1 (rn 1) (.ptr p) := by
    show bindReg s1 (rn 1) (evalOperand s1 (reg 0)) = _
    rw [show evalOperand s1 (reg 0) = .ptr p from eval_reg_bind _ _ _]
  obtain ⟨m', en, po⟩ := h (s := bindReg s1 (rn 1) (.ptr p)) ho ht hm (eval_reg_bind _ _ _)
  refine ⟨m', Calls.fn (st := st) (dst := none) (ty := .void) (args := [.ptr p]) (fn := w.ownFn) (entry := Walk.entry)
    (s := start st p) (rv := none) (m := m') hL.ownName hL.own rfl rfl rfl ?_, po⟩
  exact Ends.jump (b' := Walk.ownLoop w.ownPhis) rfl (.nil _) rfl rfl (Ends.phis (ph.symm ▸ en))

theorem own_obj {m t p ps} (h : Own m t p ps) : ∃ sz fs, Obj m p sz fs ∧ (7, .int .i8, .bits .i8 (tagOf t)) ∈ fs := by
  cases h with
  | leaf h => exact ⟨_, _, h, by simp [tagOf]⟩
  | node h => exact ⟨_, _, h, by simp [tagOf]⟩

/-- Load a child and look at its constructor. -/
theorem kidTag_ok {s : ExecState} {n i : Nat} {p sz fs} (hm : WF s.mem) (h : evalOperand s (reg 1) = .ptr p)
    (hc : Obj s.mem p sz fs) {c : Ptr} (hf : (i, ptrTy, .ptr c) ∈ fs) (hi : i < 2 ^ 63) {t ps} (ho : Own s.mem t c ps) :
    ∃ s', Fresh' n s (child n i ++ leafTest (n + 2) (n + 1)) s' ∧ evalOperand s' (reg (n + 1)) = .ptr c ∧
      evalOperand s' (reg (n + 4)) = .bits .i1 (BitVec.ofBool (tagOf t == 0#8)) := by
  obtain ⟨s1, f1, _, a2⟩ := field_ok (n := n) hm h hc hf hi
  obtain ⟨_, _, o, ot⟩ := own_obj ho
  obtain ⟨s2, f2, b2⟩ := leafTest_ok (n := n + 2) (f1.mem ▸ hm) a2 (f1.mem ▸ o) ot
  exact ⟨s2, f1.append f2 (by omega), frame_reg f2.frame (by omega) a2, b2⟩

theorem own_ok (hL : w.Linked M) (t : Tree) : OwnOk w M O t := by
  induction t with
  | leaf v => intro p ps s _ h; exact absurd rfl h
  | node k l r il ir =>
    intro p ps s ho _ hm h1
    cases ho with
    | @node _ _ _ _ a b as bs hc hk hl hr ha hb hd =>
    have le : 7 ≤ w.a := Nat.le_trans (by omega)
      (chain_ok w.data (o := reg 8) (n := 9) (s := bindReg {} (rn 8) (.bits .i32 0#32)) (.reg _ (by omega)) (eval_reg_bind _ _ _)).le
    obtain ⟨s1, f1, a1, b1⟩ := kidTag_ok (n := 2) (i := 8) hm h1 hc (c := a) (by simp) (by decide) hl
    -- the first child
    have left : ∃ s2 : ExecState, Post s.mem s2.mem (l.map w.g) a as ∧ evalOperand s2 (reg 1) = .ptr p ∧
        ∀ res, Ends M O w.ownFn s2 w.ownRight res → Ends M O w.ownFn s (Walk.ownLoop []) res := by
      let t1 : ExecState := { s1 with prevBlock := some "loop" }
      have m1 : t1.mem = s.mem := f1.mem
      have c1 : evalOperand t1 (reg 1) = .ptr p := frame_reg (s' := s1) f1.frame (by omega) h1
      cases l with
      | leaf v =>
        cases hl with
        | leaf hl =>
        obtain ⟨_, s2, r2, fr, po⟩ := rewrite_ok (M := M) (O := O) w (s := t1) (n := 7) (j := 3) (m1 ▸ hm) (m1 ▸ hl) a1
        rw [m1] at po
        exact ⟨{ s2 with prevBlock := some "leaf" }, po, frame_reg (s' := s2) fr (by omega) c1, fun res h =>
          Ends.cond (b' := w.ownLeaf) rfl (.of_all f1.run) b1 rfl rfl (Ends.jump rfl r2 rfl rfl h)⟩
      | node k' l' r' =>
        have hk' : k' ≠ 0#8 := by cases hl; assumption
        rw [show (tagOf (.node k' l' r') == 0#8) = false from beq_eq_false_iff_ne.mpr hk'] at b1
        obtain ⟨m3, ca, po⟩ := own_call hL il (st := t1) (m1 ▸ hl) hk' (m1 ▸ hm)
        rw [m1] at po
        exact ⟨{ t1 with mem := m3, prevBlock := some "node" }, po, c1, fun res h =>
          Ends.cond (b' := w.ownNode) rfl (.of_all f1.run) b1 rfl rfl
            (Ends.jump (st' := { t1 with mem := m3 }) rfl (Steps.call (st := t1) (args := [(ptrTy, reg 3)]) (vs := [.ptr a])
              (congrArg (fun x => [x]) a1) ca) rfl rfl h)⟩
    obtain ⟨s2, po, c2, go⟩ := left
    have hc2 : Node s2.mem p k a b := hc.congr hm po.touch ha
    have hr2 : Own s2.mem r b bs := hr.congr hm po.touch fun q hq h => hd q h hq
    -- the last child
    obtain ⟨s3, f3, a3, b3⟩ := kidTag_ok (n := w.a) (i := 16) po.wf c2 hc2 (c := b) (by simp) (by decide) hr2
    let t3 : ExecState := { s3 with prevBlock := some "right" }
    have m3 : t3.mem = s2.mem := f3.mem
    have done : ∀ m', Post s2.mem m' (r.map w.g) b bs → Post s.mem m' ((Tree.node k l r).map w.g) p (p :: (as ++ bs)) :=
      fun m' pr => ⟨.node (hc2.congr po.wf pr.touch hb) hk (po.own.congr po.wf pr.touch hd) pr.own ha hb hd,
        po.touch.trans pr.touch (by simp +contextual) (by simp +contextual), pr.allocs.trans po.allocs, pr.next.trans po.next, pr.wf⟩
    cases r with
    | leaf v =>
      cases hr2 with
      | leaf hr2 =>
      obtain ⟨_, s4, r4, _, pr⟩ := rewrite_ok (M := M) (O := O) w (s := t3) (n := w.a + 5) (j := w.a + 1) (m3 ▸ po.wf) (m3 ▸ hr2) a3
      rw [m3] at pr
      exact ⟨s4.mem, go _ (Ends.cond (b' := w.ownLast) rfl (.of_all f3.run) b3 rfl rfl (Ends.ret rfl r4 fun _ _ => rfl)), done _ pr⟩
    | node k' l' r' =>
      have hk' : k' ≠ 0#8 := by cases hr; assumption
      rw [show (tagOf (.node k' l' r') == 0#8) = false from beq_eq_false_iff_ne.mpr hk'] at b3
      let t4 : ExecState := bindReg t3 (rn 1) (.ptr b)
      have m4 : t4.mem = s2.mem := m3
      have ph : commitPhis t3 (evalPhis t3 t3.prevBlock w.ownPhis) = t4 := by
        show bindReg t3 (rn 1) (evalOperand t3 (reg (w.a + 1))) = _
        rw [show evalOperand t3 (reg (w.a + 1)) = .ptr b from a3]
      obtain ⟨m5, en, pr⟩ := ir (s := t4) (m4 ▸ hr2) hk' (m4 ▸ po.wf) (eval_reg_bind _ _ _)
      rw [m4] at pr
      exact ⟨m5, go _ (Ends.cond (b' := Walk.ownLoop w.ownPhis) rfl (.of_all f3.run) b3 rfl rfl (Ends.phis (ph.symm ▸ en))), done _ pr⟩

/-! ## The function in front -/

theorem ends_of {fn : LLVMFn} {n s b s' b' res} (h : Arrives M O fn n s b s' b') (h' : Ends M O fn s' b' res) :
    Ends M O fn s b res := by
  obtain ⟨F, h⟩ := h
  obtain ⟨F', h'⟩ := h'
  refine ⟨max F F' + n, fun f k h1 h2 => ?_⟩
  obtain ⟨j, rfl⟩ : ∃ j, k = j + n := ⟨k - n, by omega⟩
  exact (h f (by omega) j).trans (h' f j (by omega) (by omega))

/-- **The emitted functions**, called with any tree. If every object has the count 1, `top` returns its argument, which
is now the rewritten tree, in the same objects, still with the count 1 each; no block is new or gone and no other live
byte has changed. Else the call of `top` is the call of `old` with the same argument in the same state. -/
theorem checked_ok (hL : w.Linked M) (st : ExecState) {t p ps} (h : Rep st.mem t p ps) (hc : Counted st.mem ps) (hm : WF st.mem) :
    (ones st.mem ps = true → ∃ m', (∀ dst, Calls M O st (some dst) ptrTy w.top [.ptr p] (bindReg { st with mem := m' } dst (.ptr p))) ∧
      Post st.mem m' (t.map w.g) p ps) ∧
    (ones st.mem ps = false → Leads M O st w.top [.ptr p] w.old [.ptr p]) := by
  have a0 : evalOperand (start st p) (reg 0) = .ptr p := eval_reg_bind _ _ _
  obtain ⟨_, _, c, o, o1, o2, ep⟩ := h.head
  have eo : ones st.mem ps = (one st.mem p && ones st.mem ps.tail) := by conv => lhs; rw [ep]
                                                                         rfl
  -- the original function
  have old : ∀ {n s'}, Arrives M O w.topFn n (start st p) Walk.topEntry s' w.topOld → s'.mem = st.mem → s'.globals = st.globals →
      evalOperand s' (reg 0) = .ptr p → Leads M O st w.top [.ptr p] w.old [.ptr p] := fun h1 h2 h3 h4 =>
    Arrives.leads (s := start st p) hL.topName hL.top rfl rfl rfl h1 (fun _ => rfl) h2 h3 (congrArg (fun x => [x]) h4)
  -- a result in place
  have fin : ∀ {n s' b' m'}, Arrives M O w.topFn n (start st p) Walk.topEntry s' b' →
      Ends M O w.topFn s' b' (.returned (some (.ptr p)) m') →
      ∀ dst, Calls M O st (some dst) ptrTy w.top [.ptr p] (bindReg { st with mem := m' } dst (.ptr p)) := fun {n s' b' m'} h1 h2 dst =>
    Calls.fn (st := st) (dst := some dst) (ty := ptrTy) (args := [.ptr p]) (fn := w.topFn) (entry := Walk.topEntry)
      (s := start st p) (rv := some (.ptr p)) (m := m') hL.topName hL.top rfl rfl rfl (ends_of h1 h2)
  obtain ⟨s1, f1, b1⟩ := oneTest_ok (n := 1) (s := start st p) (j := 0) hm a0 o o1
  let t1 : ExecState := { s1 with prevBlock := some "entry" }
  have m1 : t1.mem = st.mem := f1.mem
  have a1 : evalOperand t1 (reg 0) = .ptr p := frame_reg (s' := s1) f1.frame (by omega) a0
  have b1 : evalOperand s1 (reg 2) = .bits .i1 (BitVec.ofBool (one st.mem p)) := b1
  cases h1 : one st.mem p with
  | false =>
    rw [h1] at b1
    rw [eo, h1]
    exact ⟨fun h => Bool.noConfusion h, fun _ => old (Arrives.cond (.of_all f1.run) b1 rfl) m1 f1.globals a1⟩
  | true =>
  rw [h1] at b1
  have r1 : Arrives M O w.topFn 1 (start st p) Walk.topEntry t1 Walk.topKind := Arrives.cond (.of_all f1.run) b1 rfl
  obtain ⟨s2, f2, b2⟩ := leafTest_ok (n := 3) (s := t1) (m1 ▸ hm) a1 (m1 ▸ o) o2
  let t2 : ExecState := { s2 with prevBlock := some "kind" }
  have m2 : t2.mem = st.mem := f2.mem.trans m1
  have a2 : evalOperand t2 (reg 0) = .ptr p := frame_reg (s' := s2) f2.frame (by omega) a1
  cases t with
  | leaf v =>
    refine ⟨fun h2 => ?_, fun h2 => ?_⟩
    · have r2 : Arrives M O w.topFn 1 t1 Walk.topKind t2 w.topLeaf := Arrives.cond (.of_all f2.run) b2 rfl
      have ho := h.own h2 (hc h2)
      cases ho with
      | leaf ho =>
      obtain ⟨_, s3, r3, fr, po⟩ := rewrite_ok (M := M) (O := O) w (s := t2) (n := 8) (j := 0) (m2 ▸ hm) (m2 ▸ ho) a2
      rw [m2] at po
      exact ⟨s3.mem, fin (r1.trans r2) (Ends.ret rfl r3 fun _ _ =>
        congrArg (fun x => CalleeRes.returned (some x) s3.mem) (frame_reg fr (by omega) a2)), po⟩
    · cases h; rw [eo, h1] at h2; exact absurd h2 (by simp [ones])
  | node k l r =>
    have hk : k ≠ 0#8 := by cases h; assumption
    rw [show (tagOf (.node k l r) == 0#8) = false from beq_eq_false_iff_ne.mpr hk] at b2
    have r2 : Arrives M O w.topFn 1 t1 Walk.topKind t2 w.topNode := Arrives.cond (.of_all f2.run) b2 rfl
    have ca := check_call hL (check_ok hL (.node k l r)) (st := t2) (O := O) (m2 ▸ h) hk (m2 ▸ hm) 6
    rw [m2] at ca
    let s3 := bindReg t2 (rn 6) (.bits .i1 (BitVec.ofBool (ones st.mem ps.tail)))
    have r3 := Steps.call (st := t2) (args := [(ptrTy, reg 0)]) (vs := [.ptr p]) (congrArg (fun x => [x]) a2) ca
    let t3 : ExecState := { s3 with prevBlock := some "node" }
    have a3 : evalOperand t3 (reg 0) = .ptr p := past (t := t2) a2 (by omega)
    have m3 : t3.mem = st.mem := m2
    have b3 : evalOperand s3 (reg 6) = .bits .i1 (BitVec.ofBool (ones st.mem ps.tail)) := eval_reg_bind _ _ _
    rw [eo, h1, Bool.true_and]
    refine ⟨fun h2 => ?_, fun h2 => ?_⟩
    · have r4 : Arrives M O w.topFn 1 t2 w.topNode t3 w.topOwn := Arrives.cond r3 b3 (by rw [h2]; rfl)
      have hs : ones st.mem ps = true := by rw [eo, h1, h2]; rfl
      obtain ⟨m', cb, po⟩ := own_call hL (own_ok hL (.node k l r)) (st := t3) (O := O) (m3 ▸ h.own hs (hc hs)) hk (m3 ▸ hm)
      rw [m3] at po
      exact ⟨m', fin ((r1.trans r2).trans r4) (Ends.ret (st' := { t3 with mem := m' }) rfl
        (Steps.call (st := t3) (args := [(ptrTy, reg 0)]) (vs := [.ptr p]) (congrArg (fun x => [x]) a3) cb)
        fun _ _ => congrArg (fun x => CalleeRes.returned (some x) m') a3), po⟩
    · have r4 : Arrives M O w.topFn 1 t2 w.topNode t3 w.topOld := Arrives.cond r3 b3 (by rw [h2]; rfl)
      exact old ((r1.trans r2).trans r4) m3 (f2.globals.trans f1.globals) a3

end LeanNative.Loop.Tree.Two.Checked
