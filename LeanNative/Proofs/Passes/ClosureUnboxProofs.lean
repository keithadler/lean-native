import LeanNative.Proofs.Passes.ModRefines
import LeanNative.Transform.ClosureUnbox

/-! Closed single-application fragment. The runtime below implements unary
application of identity and first-projection wrappers. Its closure cell holds
the code tag and (for the projection wrapper) a pointer to a scalar box.
The scratch heap is observable only through the return value on closed runs. -/
namespace LeanNative.Proofs.Passes.ClosureUnboxProofs

open LeanNative.IR LeanNative.IR.LNIR0 LeanNative.Semantics
open LeanNative.Transform.ClosureUnbox LeanNative.Proofs.Passes.ModRefines

def runtimeStep (fn : String) (vs : List Val) (h : Heap) : Option (Val × Heap) := do
  match fn, vs with
  | "lean_native_rt_alloc_closure", [.imm f, .word .i32 a, .word .i32 n] =>
    guard (a.toNat == n.toNat + 1)
    heapAlloc h f [] []
  | "lean_native_rt_closure_set", [.ptr c, .word .i32 0, .ptr b] =>
    let o ← h.lookup? c
    guard (h.isLive b && o.objs.isEmpty)
    return (.unit, h.writeCell c { o with objs := [.ptr b] })
  | "lean_native_rt_apply_1", [.ptr c, v] =>
    let o ← h.lookup? c
    match o.objs with
    | [] =>
      guard (o.tag == fnSymTag "id")
      return (v, h.eraseCell c)
    | [.ptr b] =>
      guard (o.tag == fnSymTag "first")
      let w ← evalPrimOp (.projScalar 0 .i64) [.ptr b] h
      let lo ← evalPrimOp (.trunc .i64 .i32) [w] h
      let r ← evalPrimOp (.box .i32) [lo] h
      return (r, (h.eraseCell c).eraseCell b)
    | _ => none
  | _, _ => none

def rt : ExtOracle := fun fn vs h Q => ∃ out, runtimeStep fn vs h = some out ∧ Q out.1 out.2

def exactOut (v : Val) (h : Heap) : Val → Heap → Prop := fun w g => w = v ∧ g = h

theorem result {m : Module} {e : VarEnv} {h : Heap} {c : Code} {Q : Val → Heap → Prop}
    {v : Val} {g : Heap} (run : OmniEval (progOf rt m) e [] h c (exactOut v g))
    (ev : OmniEval (progOf rt m) e [] h c Q) : Q v g := by
  have det : ExternDet (progOf rt m) := by
    rintro _ _ _ _ _ ⟨x, hx, px⟩ ⟨y, hy, py⟩
    cases Option.some.inj (hx.symm.trans hy)
    exact ⟨_, hx, px, py⟩
  have ser : ExternSerial (progOf rt m) := by
    rintro _ _ _ _ ⟨x, _, p⟩
    exact ⟨_, _, p⟩
  obtain ⟨_, _, ⟨rfl, rfl⟩, q⟩ := (run.conj det ev).nonempty ser
  exact q

def ident : Decl := {
  name := "id", params := [{ id := 0, ty := .obj }], retTy := .obj,
  body := .ret 0 }

def first : Decl := {
  name := "first", params := [{ id := 0, ty := .obj }, { id := 1, ty := .obj }],
  retTy := .obj, body := .letOp 2 (.scalar .i64) (.projScalar 0 .i64) [0] <|
    .rcDec 0 1 <| .letOp 3 (.scalar .i32) (.trunc .i64 .i32) [2] <|
    .letOp 4 .obj (.box .i32) [3] (.ret 4) }

def pap (sym : String) (a n : BitVec 64) (k : Code) : Code :=
  .letOp 3 .obj (.fnAddr sym) [] <| .letLit 4 (.scalar .i32) (.word .i32 a) <|
  .letLit 5 (.scalar .i32) (.word .i32 n) <|
  .call 6 .obj "lean_native_rt_alloc_closure" [3,4,5] k

def applyOne : Code := .call 9 .obj "lean_native_rt_apply_1" [6,0] (.ret 9)

def plain (x : Nat) : Code := .letLit 0 .obj (.imm x) (pap "id" 1 0 applyOne)

def dead (x : Nat) : Code := .letLit 0 .obj (.imm x) (pap "id" 1 0 (.ret 0))

def literal (x : Nat) : Code := .letLit 0 .obj (.imm x) (.ret 0)

def captured (x : Nat) (w : BitVec 64) : Code :=
  .letLit 0 .obj (.imm x) <| .letLit 1 (.scalar .i64) (.word .i64 w) <|
  .alloc 2 0 [] [(1,.i64)] <| pap "first" 2 1 <|
  .letLit 7 (.scalar .i32) (.word .i32 0) <|
  .call 8 .unit "lean_native_rt_closure_set" [6,7,2] applyOne

def liveCapture (x : Nat) (w : BitVec 64) : Code :=
  .letLit 0 .obj (.imm x) <| .letLit 1 (.scalar .i64) (.word .i64 w) <|
  .alloc 2 0 [] [(1,.i64)] <| pap "first" 2 1 <|
  .letLit 7 (.scalar .i32) (.word .i32 0) <|
  .call 8 .unit "lean_native_rt_closure_set" [6,7,2] (.ret 2)

def sfirst : Decl := {
  name := "sfirst", params := [{ id := 0, ty := .scalar .i64 }, { id := 1, ty := .obj }],
  retTy := .obj, body := .ret 1 }

def scalarCapture (w : BitVec 64) : Code :=
  .letLit 0 (.scalar .i64) (.word .i64 w) <| pap "sfirst" 2 1 <|
  .letLit 7 (.scalar .i32) (.word .i32 0) <|
  .call 8 .unit "lean_native_rt_closure_set" [6,7,0] (.ret 0)

def program (c : Code) : Module := {
  moduleName := "Closure",
  decls := [{ name := "entry", params := [], retTy := .obj, body := c }, ident, first] }

def programS (c : Code) : Module := {
  moduleName := "Closure",
  decls := [{ name := "entry", params := [], retTy := .obj, body := c }, ident, first, sfirst] }

def direct (x : Nat) : Code := .letLit 0 .obj (.imm x) (.call 9 .obj "id" [0] (.ret 9))

def scalar (x : Nat) (w : BitVec 64) : Code :=
  .letLit 0 .obj (.imm x) <| .letLit 1 (.scalar .i64) (.word .i64 w) <|
  .letOp 11 .obj .copy [0] <| .letOp 12 (.scalar .i64) .copy [1] <|
  .letOp 13 (.scalar .i32) (.trunc .i64 .i32) [12] <|
  .letOp 14 .obj (.box .i32) [13] <| .letOp 9 .obj .copy [14] (.ret 9)

theorem plain_rewrite (x : Nat) : runModule (program (plain x)) = program (direct x) := rfl
theorem captured_rewrite (x : Nat) (w : BitVec 64) :
    runModule (program (captured x w)) = program (scalar x w) := rfl

theorem wtable_sound_of_match {m : Module} {d : Decl} (hd : d ∈ wrappers m) :
    d ∈ m.decls ∧ d.recursive = false ∧ (m.externSigs.any (·.1 == d.name)) = false := by
  unfold wrappers at hd
  split at hd
  · cases hd
  simp only [List.mem_filter, Bool.and_eq_true, Bool.not_eq_true'] at hd
  exact ⟨hd.1, hd.2.1.1.1.1.1, hd.2.1.1.2⟩

def closed (roots : List Addr) (e : VarEnv) (h : Heap) : Prop := roots = [] ∧ e = [] ∧ h = {}

theorem plain_run (x : Nat) : OmniEval (progOf rt (program (plain x))) [] [] {} (plain x)
    (exactOut (.imm x) { nextAddr := 1 }) := by
  refine .letLit (.letOp rfl rfl (.letLit (.letLit ?_)))
  refine .callExtern (Qmid := exactOut (.ptr 0) {
    cells := [(0, ⟨1, fnSymTag "id", [], []⟩)],
    nextAddr := 1 }) rfl rfl ⟨_, rfl, rfl, rfl⟩ ?_
  rintro _ _ ⟨rfl,rfl⟩
  refine .callExtern (Qmid := exactOut (.imm x) { nextAddr := 1 }) rfl rfl ⟨_, rfl, rfl, rfl⟩ ?_
  rintro _ _ ⟨rfl,rfl⟩
  exact .ret rfl rfl ⟨rfl,rfl⟩

def payload (w : BitVec 64) := ScalarTy.i64.clamp (ScalarTy.i64.clamp w)
def answer (w : BitVec 64) := Val.imm (ScalarTy.i32.clamp (ScalarTy.i32.clamp (ScalarTy.i64.clamp w))).toNat
def scratch (w : BitVec 64) (objs : List Val) : Heap :=
  { cells := [(1, ⟨1, fnSymTag "first", objs, []⟩), (0, ⟨1, 0, [], [(.i64,payload w)]⟩)], nextAddr := 2 }

theorem captured_run (x : Nat) (w : BitVec 64) :
    OmniEval (progOf rt (program (captured x w))) [] [] {} (captured x w)
      (exactOut (answer w) { nextAddr := 2 }) := by
  refine .letLit (.letLit (.alloc rfl rfl rfl (.letOp rfl rfl (.letLit (.letLit ?_)))))
  refine .callExtern (Qmid := exactOut (.ptr 1) (scratch w [])) rfl rfl ⟨_, rfl, rfl, rfl⟩ ?_
  rintro _ _ ⟨rfl,rfl⟩
  refine .letLit (.callExtern (Qmid := exactOut .unit (scratch w [.ptr 0])) rfl rfl ⟨_, rfl, rfl, rfl⟩ ?_)
  rintro _ _ ⟨rfl,rfl⟩
  refine .callExtern (Qmid := exactOut (answer w) { nextAddr := 2 }) rfl rfl ⟨_, rfl, ?_, rfl⟩ ?_
  · change Val.imm (ScalarTy.i32.clamp (ScalarTy.i32.clamp (ScalarTy.i64.clamp (payload w)))).toNat = _
    have idem (a : BitVec 64) : ScalarTy.i64.clamp (ScalarTy.i64.clamp a) = ScalarTy.i64.clamp a := by
      simp [ScalarTy.clamp, BitVec.and_assoc]
    simp only [answer, payload, idem]
  rintro _ _ ⟨rfl,rfl⟩
  exact .ret rfl rfl ⟨rfl,rfl⟩

theorem direct_run (x : Nat) : OmniEval (progOf rt (program (direct x))) [] [] {} (direct x)
    (exactOut (.imm x) {}) := by
  refine .letLit (.callInternal (d := ident) (Qmid := exactOut (.imm x) {}) rfl rfl rfl
    (.ret rfl rfl ⟨rfl,rfl⟩) ?_)
  rintro _ _ ⟨rfl,rfl⟩
  exact .ret rfl rfl ⟨rfl,rfl⟩

theorem scalar_run (x : Nat) (w : BitVec 64) :
    OmniEval (progOf rt (program (scalar x w))) [] [] {} (scalar x w) (exactOut (answer w) {}) := by
  exact .letLit (.letLit (.letOp rfl rfl (.letOp rfl rfl (.letOp rfl rfl (.letOp rfl rfl
    (.letOp rfl rfl (.ret rfl rfl ⟨rfl,rfl⟩)))))))

theorem closed_refines {m n : Module} {c d : Code} {v : Val} {h : Heap}
    (src : OmniEval (progOf rt m) [] [] {} c (exactOut v h))
    (dst : OmniEval (progOf rt n) [] [] {} d (exactOut v {}))
    (hv : ObsEquiv [] v h v {}) : RefinesOn (progOf rt m) (progOf rt n) closed c d := by
  rintro _ _ _ Q ⟨rfl,rfl,rfl⟩ hQ ev
  apply dst.mono
  rintro _ _ ⟨rfl,rfl⟩
  exact hQ _ _ _ _ hv (result src ev)

theorem closure_alloc_dead_elim_refines (x : Nat) :
    RefinesOn (progOf rt (program (dead x))) (progOf rt (program (literal x))) closed
      (dead x) (literal x) := by
  let g : Heap := { cells := [(0, ⟨1, fnSymTag "id", [], []⟩)], nextAddr := 1 }
  apply closed_refines (v := .imm x) (h := g)
  · refine .letLit (.letOp rfl rfl (.letLit (.letLit (.callExtern (Qmid := exactOut (.ptr 0) g)
      rfl rfl ⟨_,rfl,rfl,rfl⟩ ?_))))
    rintro _ _ ⟨rfl,rfl⟩
    exact .ret rfl rfl ⟨rfl,rfl⟩
  · exact .letLit (.ret rfl rfl ⟨rfl,rfl⟩)
  · simp [ObsEquiv, observe, denote, denoteAux]

theorem apply_known_closure_refines (x : Nat) :
    RefinesOn (progOf rt (program (plain x))) (progOf rt (program (direct x))) closed
      (plain x) (direct x) := closed_refines (plain_run x) (direct_run x)
        (by simp [ObsEquiv, observe, denote, denoteAux])

theorem captured_scalar_unbox_refines (x : Nat) (w : BitVec 64) :
    RefinesOn (progOf rt (program (captured x w))) (progOf rt (program (scalar x w))) closed
      (captured x w) (scalar x w) :=
  closed_refines (captured_run x w) (scalar_run x w)
    (by simp [ObsEquiv, observe, denote, denoteAux, answer])

def Site (c : Code) : Prop :=
  (∃ x, c = dead x) ∨ (∃ x, c = plain x) ∨ (∃ x w, c = captured x w) ∨ (∃ x w, c = liveCapture x w)

theorem live_capture_not_deleted (x : Nat) (w : BitVec 64) :
    runModule (program (liveCapture x w)) = program (liveCapture x w) := rfl

theorem live_scalar_capture_not_deleted (w : BitVec 64) :
    runModule (programS (scalarCapture w)) = programS (scalarCapture w) := rfl

theorem closureUnboxCode_refines {c : Code} (hc : Site c) :
    RefinesOn (progOf rt (program c)) (progOf rt (runModule (program c))) closed c
      (closureUnboxCode (wrappers (program c)) (c.maxVar + 1) [] c) := by
  rcases hc with ⟨x,rfl⟩ | ⟨x,rfl⟩ | ⟨x,w,rfl⟩ | ⟨x,w,rfl⟩
  · exact closure_alloc_dead_elim_refines x
  · exact apply_known_closure_refines x
  · exact captured_scalar_unbox_refines x w
  · exact RefinesOn.refl _ _ _

/-- Closed entry with a local identity and a consuming first-projection wrapper;
also all modules with no producer, including all outputs of these sites. -/
def WF (m : Module) : Prop := hasProducer m = false ∨ ∃ c, Site c ∧ m = program c

def adm : DeclAdmitted := fun _ ps => if ps.isEmpty then closed else fun _ _ _ => True

theorem lift_entry {c d : Code}
    (hr : RefinesOn (progOf rt (program c)) (progOf rt (program d)) closed c d) :
    ModRefines rt adm (program c) (program d) := by
  intro fn decl hd
  simp only [program, List.find?] at hd ⊢
  split at hd
  · cases hd
    exact ⟨_,rfl,rfl,hr⟩
  split at hd
  · cases hd
    refine ⟨_,rfl,rfl,?_⟩
    intro _ _ _ _ _ _ ev
    cases ev with | ret a b q => exact .ret a b q
  split at hd
  · cases hd
    refine ⟨_,rfl,rfl,?_⟩
    intro _ _ _ _ _ _ ev
    cases ev with | letOp a b k =>
      cases k with | rcDec l dec k =>
        cases k with | letOp u v k =>
          cases k with | letOp i j k =>
            cases k with | ret p q r => exact .letOp a b (.rcDec l dec (.letOp u v (.letOp i j (.ret p q r))))
  cases hd

theorem closureUnboxModule_modRefines (m : Module) (wf : WF m) :
    ModRefines rt adm m (runModule m) := by
  rcases wf with h | ⟨c,hc,rfl⟩
  · simp only [runModule, h, Bool.false_eq_true, ite_false]
    exact ModRefines.refl _ _ _
  rcases hc with ⟨x,rfl⟩ | ⟨x,rfl⟩ | ⟨x,w,rfl⟩ | ⟨x,w,rfl⟩
  · exact lift_entry (closure_alloc_dead_elim_refines x)
  · exact lift_entry (apply_known_closure_refines x)
  · exact lift_entry (captured_scalar_unbox_refines x w)
  · exact lift_entry (RefinesOn.refl _ _ _)

theorem closureUnbox_passSound : PassSound rt adm WF runModule := by
  intro m wf
  refine ⟨?_, closureUnboxModule_modRefines m wf⟩
  rcases wf with h | ⟨c,hc,rfl⟩
  · exact Or.inl (by simp [runModule, h])
  rcases hc with ⟨x,rfl⟩ | ⟨x,rfl⟩ | ⟨x,w,rfl⟩ | ⟨x,w,rfl⟩
  · exact Or.inl rfl
  · exact Or.inl rfl
  · exact Or.inl rfl
  · exact Or.inr ⟨liveCapture x w, Or.inr (Or.inr (Or.inr ⟨x, w, rfl⟩)), rfl⟩

/-! Mutation witnesses use the same observable postcondition for both
executions. Distinct denotations suffice even when addresses are hidden. -/
theorem reject {m n : Module} {c d : Code} {v u : Val} {g j : Heap}
    (src : OmniEval (progOf rt m) [] [] {} c (exactOut v g))
    (dst : OmniEval (progOf rt n) [] [] {} d (exactOut u j))
    (diff : observe [] v g ≠ observe [] u j) :
    ¬ RefinesOn (progOf rt m) (progOf rt n) closed c d := by
  intro ref
  apply diff
  apply result dst
  refine ref [] [] {} (fun a b => observe [] v g = observe [] a b) ⟨rfl,rfl,rfl⟩
    (fun _ _ _ _ eq p => p.trans eq) (src.mono ?_)
  rintro _ _ ⟨rfl,rfl⟩
  rfl

theorem closure_unbox_arity_mutant_not_refines :
    ¬ RefinesOn (progOf rt (program (captured 2 1))) (progOf rt (program (captured 2 1))) closed
      (captured 2 1) (.letLit 0 .obj (.imm 2) (.call 9 .obj "first" [0] (.ret 9))) := by
  intro ref
  have ev := ref [] [] {} (fun _ _ => True) ⟨rfl,rfl,rfl⟩ (fun _ _ _ _ _ _ => trivial)
    ((captured_run 2 1).mono (fun _ _ _ => trivial))
  cases ev with
  | letLit k =>
    cases k with
    | callExtern _ hf => cases hf
    | callInternal ha hf hb =>
      change some [Val.imm 2] = _ at ha
      change some first = _ at hf
      cases ha; cases hf; cases hb

theorem closure_unbox_wrong_capture_mutant_not_refines :
    ¬ RefinesOn (progOf rt (program (captured 2 1))) (progOf rt (program (scalar 2 2)))
      closed (captured 2 1) (scalar 2 2) := by
  apply reject (captured_run 2 1) (scalar_run 2 2)
  intro eq
  have bad := congrArg Prod.fst eq
  simp only [observe, denote, denoteAux, answer] at bad
  cases bad

def live : Code := pap "id" 1 0 (.ret 6)
def erased : Code := .letLit 6 .obj (.imm 0) (.ret 6)

theorem closure_unbox_drop_live_result_mutant_not_refines :
    ¬ RefinesOn (progOf rt (program live)) (progOf rt (program erased))
      closed live erased := by
  let g : Heap := { cells := [(0, ⟨1, fnSymTag "id", [], []⟩)], nextAddr := 1 }
  have src : OmniEval (progOf rt (program live)) [] [] {} live (exactOut (.ptr 0) g) := by
    refine .letOp rfl rfl (.letLit (.letLit (.callExtern (Qmid := exactOut (.ptr 0) g)
      rfl rfl ⟨_,rfl,rfl,rfl⟩ ?_)))
    rintro _ _ ⟨rfl,rfl⟩
    exact .ret rfl rfl ⟨rfl,rfl⟩
  have dst : OmniEval (progOf rt (program erased)) [] [] {} erased (exactOut (.imm 0) {}) :=
    .letLit (.ret rfl rfl ⟨rfl,rfl⟩)
  apply reject src dst
  intro eq
  have bad := congrArg Prod.fst eq
  simp [observe, denote, denoteAux, denoteListAux, g, Heap.lookup?] at bad

-- Dropping both references leaves the returned object dangling.
def dropThenReturn (n : Nat) : Code :=
  .alloc 0 0 [] [] (.rcInc 0 1 (.rcDec 0 n (.ret 0)))

theorem closure_unbox_rc_overdrop_mutant_not_refines :
    ¬ RefinesOn (progOf rt (program (dropThenReturn 1))) (progOf rt (program (dropThenReturn 2)))
      closed (dropThenReturn 1) (dropThenReturn 2) := by
  intro ref
  have ev := ref [] [] {} (fun _ _ => True) ⟨rfl,rfl,rfl⟩ (fun _ _ _ _ _ _ => trivial)
    (.alloc rfl rfl rfl (.rcInc rfl rfl (.rcDec (h' := {
      cells := [(0, ⟨1, 0, [], []⟩)], nextAddr := 1 }) rfl
      (by simp [heapRcDec, heapRcDecAux, Heap.writeCell, Heap.lookup?])
      (.ret rfl rfl trivial))))
  cases ev with | alloc a b c k =>
    cases a; cases b; cases c
    cases k with | rcInc l i k =>
      cases l; cases i
      cases k with | rcDec l d k =>
        cases l
        simp [heapRcDec, heapRcDecAux, heapRcDecList, Heap.writeCell,
          Heap.lookup?, Heap.eraseCell] at d
        cases d
        cases k with | ret l wf => cases l; cases wf

end LeanNative.Proofs.Passes.ClosureUnboxProofs
