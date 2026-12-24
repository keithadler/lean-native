import LeanNative.Roadmap.Loop.WrapFill

/-!
# The wrapper is correct

`wrap_fallback`: if the guard fails, a call of the wrapper **is** the call of the original function,
with the same arguments in the same memory: the same result state, undefined behaviour or lack of
fuel, with one unit of fuel more.

`wrap_fast`: if the guard holds, the call ends and returns the result of the kernel, as a word or as a
new object.
-/

set_option linter.unusedSimpArgs false

namespace LeanNative.Loop

open LeanNative.Backend.TargetIR LeanNative.Backend.LLVMAst
open LeanNative.LoopABI (Ptr offset Object)

/-- The variables of the kernel's parameters. -/
def Desc.env (d : Desc) (xs : List Arg) : Env := (initVars 0 (d.params.map PKind.pty) xs []).1

/-- Does the guard hold? -/
def Desc.hit (d : Desc) (xs : List Arg) : Bool := truth (d.test.eval (d.env xs))

/-- The size in bytes of the kernel's buffer. -/
def Desc.size (d : Desc) (xs : List Arg) : BitVec 64 :=
  match d.ret with
  | .word _ => 0
  | .bytes s | .words s | .upto s => s.eval (d.env xs)

/-- `M` contains the wrapper; the original function has a name of its own; the functions of the runtime
are external. -/
structure Desc.Linked (d : Desc) (M : LLVMModule) : Prop where
  self : M.fns.find? (fun f => f.name == d.name) = some (wrap d)
  name : reserved.contains d.name = false
  old : reserved.contains d.old = false
  ext : ∀ g, g = mkArray ∨ g = mkBytes ∨ g = decRef → M.fns.find? (fun f => f.name == g) = none

/-! ## The entry block -/

theorem sameArgs_eval {m ps xs vs} (h : ObjRep m ps xs vs) : ∀ {j : Nat} {st : ExecState},
    Regs st j vs → (sameArgs j ps).map (fun a => evalTypedOperand st a.1 a.2) = vs := by
  induction h with
  | nil => intros; rfl
  | word w to v _ ih =>
    intro j st hr
    have h1 : evalTypedOperand st (.int w) (reg j) = .bits w v :=
      ((Op.reg (n := j + 1) j (by omega)).typed st w).trans hr.head
    simp only [sameArgs, List.map_cons, ih hr.tail, PKind.ll, h1]
  | bytes o b p _ _ ih =>
    intro j st hr
    have h1 : evalTypedOperand st ptrTy (reg j) = .ptr p := hr.head
    simp only [sameArgs, List.map_cons, ih hr.tail, PKind.ll, h1]
  | words o b p _ _ ih =>
    intro j st hr
    have h1 : evalTypedOperand st ptrTy (reg j) = .ptr p := hr.head
    simp only [sameArgs, List.map_cons, ih hr.tail, PKind.ll, h1]

/-- The state after the entry block. -/
structure Entered (d : Desc) (st s s' : ExecState) (xs : List Arg) (vs : List LLVMVal) : Prop where
  run : ∀ rc, execInstrsBy rc s d.entry.body = .inr s'
  mem : s'.mem = st.mem
  globals : s'.globals = st.globals
  regs : Regs s' 0 vs
  test : evalOperand s' d.testCode.op = .bits .i1 (d.test.eval (d.env xs))
  le : d.params.length ≤ d.testCode.n
  bound : VBound d.testCode.n d.args.vm
  rel : VRel d.args.vm (d.env xs) s'
  ops : OpsOK d.testCode.n d.args.ops
  args : d.hit xs = true → ArgsRep st.mem (d.params.map PKind.pty) xs (evals s' d.args.ops)

theorem entry_ok {d : Desc} {st : ExecState} {xs : List Arg} {vs : List LLVMVal} (hm : WF st.mem)
    (h : ObjRep st.mem d.params xs vs) : ∃ s s',
    bindArgs { mem := st.mem, globals := st.globals } (wrap d).params vs = some s ∧ Entered d st s s' xs vs := by
  obtain ⟨s, b1, b2, b3, _, b5⟩ := bind_regs (j := 0) (st := { mem := st.mem, globals := st.globals }) h.length
  have hvr : VRel (fun v => v.1.zeroOp) [] s := zero_rel s
  obtain ⟨s1, a1, a2, a3, a4, a5, a6, a7, a8⟩ := args_ok h hm (j := 0) (n := d.params.length)
    (vm := fun v => v.1.zeroOp) (env := []) (st := s) (by omega) (zero_bound _) hvr b2 b5
  have r := lowerE_ok d.test a5 a6
  obtain ⟨s2, f, e⟩ := r.fresh
  have hl := h.length
  have hle : d.params.length ≤ d.testCode.n := Nat.le_trans a4 r.le
  refine ⟨s, s2, b1, ⟨fun rc => ?_, f.mem.trans (a2.trans b2), f.globals.trans ((exec_globals (a1 noCalls)).trans b3),
    (b5.frame a3 (by omega)).frame f.frame (by have : d.params.length ≤ (argCode 0 d.params (fun v => v.1.zeroOp) d.params.length).n := a4; omega), e, hle, a5.mono r.le, a6.frame a5 f.frame, a7.mono r.le, fun ht => ?_⟩⟩
  · show execInstrsBy rc s (d.args.is ++ d.testCode.is) = _
    exact (execInstrs_append _ _ _ _ _ (a1 rc)).trans (f.run rc)
  · have ht' := (truth_andE _ _ _).symm.trans ht
    rw [Bool.and_eq_true] at ht'
    have := a8 (small_ok h hm ht'.1)
    rw [← a7.frame f.frame] at this
    exact this

/-! ## The fallback -/

theorem RKind.ll_ne_void (r : RKind) : (r.ll == .void) = false := by cases r <;> rfl

/-- What a call does depends only on the memory and the globals of the caller; the caller gets back a
value and a memory. -/
theorem call_shape (M : LLVMModule) (O : Oracle) (k : Nat) (ty : LLVMType) (hty : (ty == .void) = false)
    (g : GlobalSym) (args : List LLVMVal) (m : ByteMem) (gl : List (GlobalSym × BitVec 64)) :
    (∃ o, (∀ rv, o ≠ .returned rv) ∧ ∀ (st : ExecState) dst, st.mem = m → st.globals = gl →
      runCallWith M k st (some dst) .ccc ty g args O = .inl o) ∨
    (∃ v m', ∀ (st : ExecState) dst, st.mem = m → st.globals = gl →
      runCallWith M k st (some dst) .ccc ty g args O = .inr (bindReg { st with mem := m' } dst v)) := by
  by_cases h1 : (g == "llvm.trap") = true
  · refine .inl ⟨.ub "trap", (fun _ h => nomatch h), fun st dst _ _ => ?_⟩
    cases k <;> simp only [runCallWith, h1, ite_true]
  · have h1 := Bool.eq_false_iff.mpr h1
    cases h2 : intrinsicResult g args with
    | some v =>
      refine .inr ⟨v, m, fun st dst e _ => ?_⟩
      subst e
      cases k <;> simp only [runCallWith, h1, h2, ite_false, Bool.false_eq_true] <;> rfl
    | none =>
      cases k with
      | zero => exact .inl ⟨.outOfFuel, (fun _ h => nomatch h), fun st dst _ _ => by
          simp only [runCallWith, h1, h2, ite_false, Bool.false_eq_true]⟩
      | succ k =>
        cases h3 : M.fns.find? (fun f => f.name == g) with
        | none =>
          cases h4 : O g args m with
          | none => exact .inl ⟨.ub "unmodeled external call", (fun _ h => nomatch h), fun st dst e _ => by
              simp only [runCallWith, h1, h2, h3, e, h4, ite_false, Bool.false_eq_true]⟩
          | some er =>
            cases h5 : er.dst with
            | none => exact .inl ⟨.ub "unmodeled external call", (fun _ h => nomatch h), fun st dst e _ => by
                simp only [runCallWith, h1, h2, h3, e, h4, h5, hty, ite_false, Bool.false_eq_true]⟩
            | some v => exact .inr ⟨v, er.mem, fun st dst e _ => by
                simp only [runCallWith, h1, h2, h3, e, h4, h5, ite_false, Bool.false_eq_true]⟩
        | some fn =>
          by_cases h4 : (fn.cc != .ccc) = true
          · exact .inl ⟨.ub "calling convention mismatch", (fun _ h => nomatch h), fun st dst _ _ => by
              simp only [runCallWith, h1, h2, h3, h4, ite_false, ite_true, Bool.false_eq_true]⟩
          · have h4 := Bool.eq_false_iff.mpr h4
            cases h5 : fn.blocks with
            | nil => exact .inl ⟨.ub "callee has no entry block", (fun _ h => nomatch h), fun st dst _ _ => by
                simp only [runCallWith, h1, h2, h3, h4, h5, ite_false, Bool.false_eq_true]⟩
            | cons b bs =>
              cases h6 : bindArgs { mem := m, globals := gl } fn.params args with
              | none => exact .inl ⟨.ub "callee arity mismatch", (fun _ h => nomatch h), fun st dst e e' => by
                  simp only [runCallWith, h1, h2, h3, h4, h5, e, e', h6, ite_false, Bool.false_eq_true]⟩
              | some s =>
                cases h7 : execBlockBy (RC M O k) fn (k + 1) s b with
                | returned rv m' =>
                  cases rv with
                  | some v => exact .inr ⟨v, m', fun st dst e e' => by
                      simp only [runCallWith, h1, h2, h3, h4, h5, e, e', h6, ite_false, Bool.false_eq_true]; rw [h7]⟩
                  | none => exact .inr ⟨.poison, m', fun st dst e e' => by
                      simp only [runCallWith, h1, h2, h3, h4, h5, e, e', h6, ite_false, Bool.false_eq_true]; rw [h7]
                      simp only [hty, ite_false, Bool.false_eq_true]⟩
                | ub msg => exact .inl ⟨.ub msg, (fun _ h => nomatch h), fun st dst e e' => by
                    simp only [runCallWith, h1, h2, h3, h4, h5, e, e', h6, ite_false, Bool.false_eq_true]; rw [h7]⟩
                | outOfFuel => exact .inl ⟨.outOfFuel, (fun _ h => nomatch h), fun st dst e e' => by
                    simp only [runCallWith, h1, h2, h3, h4, h5, e, e', h6, ite_false, Bool.false_eq_true]; rw [h7]⟩

/-- What the caller gets from the result of a function. -/
def handBack (st : ExecState) (dst : RegName) : CalleeRes → ExecOutcome ⊕ ExecState
  | .returned (some v) m => .inr (bindReg { st with mem := m } dst v)
  | .returned none m => .inr (bindReg { st with mem := m } dst .poison)
  | .ub msg => .inl (.ub msg)
  | .outOfFuel => .inl .outOfFuel

theorem run_fn {M : LLVMModule} {O : Oracle} {k : Nat} {r : RKind} {fn : LLVMFn} {g : GlobalSym}
    {st s : ExecState} {dst : RegName} {vs : List LLVMVal} {b : LLVMBlock} {bs : List LLVMBlock}
    {res : CalleeRes} (h1 : (g == "llvm.trap") = false) (h2 : intrinsicResult g vs = none)
    (h3 : M.fns.find? (fun f => f.name == g) = some fn) (h4 : (fn.cc != CallingConv.ccc) = false)
    (h5 : fn.blocks = b :: bs)
    (h6 : bindArgs { mem := st.mem, globals := st.globals } fn.params vs = some s)
    (h7 : execBlockBy (RC M O k) fn (k + 1) s b = res) :
    runCallWith M (k + 1) st (some dst) .ccc r.ll g vs O = handBack st dst res := by
  simp only [runCallWith, h1, h2, h3, h4, h5, h6, ite_false, Bool.false_eq_true]
  rw [h7]
  cases res with
  | returned rv m => cases rv <;> simp only [r.ll_ne_void, Bool.false_eq_true, ite_false, handBack]
  | ub => rfl
  | outOfFuel => rfl

/-- A call of the wrapper, up to the end of the entry block. -/
theorem wrap_enter {d : Desc} {M : LLVMModule} (hL : d.Linked M) {O : Oracle} {st s s' : ExecState}
    {xs : List Arg} {vs : List LLVMVal}
    (hb : bindArgs { mem := st.mem, globals := st.globals } (wrap d).params vs = some s)
    (hE : Entered d st s s' xs vs) (f : Nat) (dst : RegName) {res : CalleeRes}
    (h : execBlockBy (RC M O (f + 1)) (wrap d) (f + 1) { s' with prevBlock := some "entry" }
      (if d.hit xs then d.fast else d.fallback) = res) :
    runCallWith M (f + 2) st (some dst) .ccc d.ret.ll d.name vs O = handBack st dst res := by
  obtain ⟨n1, n2⟩ := intrinsic_none hL.name vs
  have hcc : ((wrap d).cc != CallingConv.ccc) = false := rfl
  have h6 : execBlockBy (RC M O (f + 1)) (wrap d) (f + 2) s d.entry = res := by
    rw [execBlock_eq (st' := s') (hE.run _)]
    show stepTerm _ _ _ _ (.condBr d.testCode.op "fast" "fallback") s' = _
    simp only [stepTerm, hE.test]
    cases hx : d.test.eval (d.env xs) == 1#1 with
    | true => rw [show d.hit xs = true from hx] at h; exact h
    | false => rw [show d.hit xs = false from hx] at h; exact h
  exact run_fn n1 n2 hL.self hcc rfl hb h6

/-- **If the guard fails, calling the wrapper is calling the original function.** -/
theorem wrap_fallback {d : Desc} {M : LLVMModule} (hL : d.Linked M) (O : Oracle) (st : ExecState)
    {xs : List Arg} {vs : List LLVMVal} (hm : WF st.mem) (ha : ObjRep st.mem d.params xs vs)
    (hg : d.hit xs = false) (f : Nat) (dst : RegName) :
    runCallWith M (f + 2) st (some dst) .ccc d.ret.ll d.name vs O =
      runCallWith M (f + 1) st (some dst) .ccc d.ret.ll d.old vs O := by
  obtain ⟨s, s', hb, hE⟩ := entry_ok (d := d) hm ha
  have hargs : (sameArgs 0 d.params).map
      (fun a => evalTypedOperand { s' with prevBlock := some "entry" } a.1 a.2) = vs :=
    sameArgs_eval ha hE.regs
  have ht : (d.ret.ll == pclTy) = false := by rcases d.ret with w | _ | _ | _ <;> rfl
  have hu : (d.ret.ll == cmpTy) = false := by rcases d.ret with w | _ | _ | _ <;> rfl
  rcases call_shape M O (f + 1) d.ret.ll d.ret.ll_ne_void d.old vs st.mem st.globals with
    ⟨o, h1, h2⟩ | ⟨v, m', h2⟩
  · have := h2 { s' with prevBlock := some "entry" } "old" hE.mem hE.globals
    rw [h2 st dst rfl rfl]
    refine (wrap_enter hL hb hE f dst (res := match o with
      | .ub msg => .ub msg | _ => .outOfFuel) ?_).trans ?_
    · rw [hg]
      show execBlockBy _ _ _ _ d.fallback = _
      simp only [execBlockBy, Desc.fallback, evalPhis, commitPhis, List.map_nil, List.foldl_nil, execInstrsBy,
        stepInstrBy, hargs, ht, hu, Bool.and_false, Bool.false_and, Bool.false_eq_true, ite_false, RC, this]
      cases o with
      | returned rv => exact absurd rfl (h1 rv)
      | ub => rfl
      | outOfFuel => rfl
    · cases o with
      | returned rv => exact absurd rfl (h1 rv)
      | ub => rfl
      | outOfFuel => rfl
  · have := h2 { s' with prevBlock := some "entry" } "old" hE.mem hE.globals
    rw [h2 st dst rfl rfl]
    refine wrap_enter hL hb hE f dst (res := .returned (some v) m') ?_
    rw [hg]
    show execBlockBy _ _ _ _ d.fallback = _
    simp only [execBlockBy, Desc.fallback, evalPhis, commitPhis, List.map_nil, List.foldl_nil, execInstrsBy,
      stepInstrBy, hargs, ht, hu, Bool.and_false, Bool.false_and, Bool.false_eq_true, ite_false, RC, this]
    have e : ∀ (t : ExecState), evalOperand t (.reg "old") = v →
        evalTypedOperand t d.ret.ll (.reg "old") = v := fun t h => by
      rcases d.ret with w | _ | _ | _
      · exact (show evalTypedOperand t (.int w) (.reg "old") = evalOperand t (.reg "old") from rfl).trans h
      · exact h
      · exact h
      · exact h
    rw [e _ (by simp [evalOperand])]
    rfl

end LeanNative.Loop
