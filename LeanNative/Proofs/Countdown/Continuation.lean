import LeanNative.Backend.CountdownSlow
import LeanNative.Proofs.Countdown.SlowBranch
import LeanNative.Proofs.Countdown.Arithmetic
import LeanNative.Proofs.Countdown.Function

namespace LeanNative.Countdown.Continuation

open LeanNative.IR LeanNative.Backend.TargetIR LeanNative.Backend.LLVMAst
open LeanNative.Countdown.Primitives LeanNative.Countdown.Ownership

structure Plan where
  ptr : LLVMParam
  seed : LLVMParam
  r : Names
  t : RegName
  z : RegName
  dst : RegName
  chunks : List Arithmetic.Chunk
  result : Arithmetic.Arg

def Plan.tail (w : Plan) (self : GlobalSym) : List LLVMInstr :=
  w.chunks.flatMap Arithmetic.Chunk.code ++
    [.call (some w.dst) (.int .i64) self
      [(.ptr 0, .reg w.r.pred), (.int .i64, w.result.op)] .ccc none []]

def Plan.ret (w : Plan) : Terminator := .ret (some (.int .i64, .reg w.dst))

/-- Structural and symbolic obligations on the original entry and the
actual selected function. All references are to the same module. -/
structure Bound (w : Plan) (slow fn : LLVMFn) (mod : LLVMModule) (step : WordExpr) : Prop where
  validated : CountdownSlow.validate slow step = .ok ()
  accepted : check slow true step fn = some true
  resolve : mod.fns.find? (fun f => f.name == fn.name) = some fn
  cc : fn.cc = .ccc
  safe : fn.name ≠ "llvm.trap"
  params : slow.params = [w.ptr, w.seed]
  entry : slow.blocks.head? = some (slowEntry w.ptr.name w.r w.t)
  second : findBlock fn "b1" = some (nonzero w.r w.z)
  body : findBlock fn "b2" = some
    { label := "b2", body := subCalls w.ptr.name w.r ++ w.tail fn.name, term := w.ret }
  fresh : w.ptr.name ∉ [w.r.zero, w.r.equal, w.t, w.z, w.r.one, w.r.pred]
  seedLive : w.seed.name ∉ [w.r.zero, w.r.equal, w.t, w.z, w.r.one, w.r.pred, w.r.word]
  cmp : w.r.equal ≠ w.t
  word : w.r.pred ≠ w.r.word
  recover : Arithmetic.recover w.seed.name w.r.word w.r.pred w.chunks w.result = some step

variable {frame : Store} {oracle : Oracle} {src : LNIR0.Module} {mod : LLVMModule}
  {slow fn : LLVMFn} {w : Plan} {step : WordExpr}

private theorem arg_eval (st : ExecState) (x : Arithmetic.Arg) :
    evalTypedOperand st (.int .i64) x.op = evalOperand st x.op := by
  cases x <;> rfl

/-- A single heap level. The conclusion exposes the exact recursive call.
Only the continuation after *that call* consumes its return and memory. -/
theorem one_level (model : Model frame oracle) (abi : Runtime.check src mod = true)
    (bound : Bound w slow fn mod step) (fuel k : Nat) (st : ExecState)
    {h : Store} {p : Ptr} {m : Nat} {a : BitVec 64}
    (rep : model.represents h st.mem) (own : Own frame p (m+1) h) (big : 2^63 ≤ m+1)
    (hp : lookupReg st w.ptr.name = some (.ptr p))
    (ha : lookupReg st w.seed.name = some (.bits .i64 a)) :
    ∃ q next s, model.represents next s.mem ∧ Own frame q m next ∧
      ∀ value mem,
        runCallWith mod (fuel+1) s (some w.dst) .ccc (.int .i64) fn.name
          [.ptr q, .bits .i64 (step.denote a (BitVec.ofNat 64 m))] oracle =
          .inr (bindReg {s with mem := mem} w.dst (.bits .i64 value)) →
        execBlockBy (handler mod (fuel+1) oracle) fn (k+3) st (slowEntry w.ptr.name w.r w.t) =
          .returned (some (.bits .i64 value)) mem := by
  obtain ⟨q, next, out, prefixRun, pred, converted, _, last, owner, other⟩ :=
    slow_prefix model abi fuel k fn st w.ptr.name w.r w.t w.z _ _ bound.second bound.body
      rep own big hp bound.fresh bound.cmp bound.word
  have seed := (other w.seed.name bound.seedLive).trans ha
  obtain ⟨s, run, arg, keep, same, _⟩ :=
    Arithmetic.recover_ok (handler mod (fuel+1) oracle) seed converted bound.recover
  have hp' := keep.trans pred
  refine ⟨q, next, s, same.symm ▸ last, owner, ?_⟩
  intro value mem call
  rw [prefixRun]
  unfold finishSub Plan.tail
  rw [execInstrsBy_append, run]
  have ptrArg : evalTypedOperand s (.ptr 0) (.reg w.r.pred) = .ptr q := by
    simp only [evalTypedOperand, evalOperand, hp', Option.getD_some]
  simp only [execInstrsBy, stepInstrBy, handler, List.map_cons, List.map_nil,
    ptrArg, arg_eval, arg, call]
  rw [execBlockBy]
  simp [Plan.ret, evalPhis, commitPhis, execInstrsBy, evalTypedOperand, evalOperand,
    lookupReg, bindReg]


private def Body (model : Model frame oracle) (w : Plan) (fn : LLVMFn) (mod : LLVMModule)
    (step : WordExpr) (n : Nat) : Prop :=
  ∀ {h p} (a : BitVec 64) (st : ExecState) (k j : Nat),
    model.represents h st.mem → Own frame p n h →
    lookupReg st w.ptr.name = some (.ptr p) →
    lookupReg st w.seed.name = some (.bits .i64 a) →
    ∃ mem, model.represents frame mem ∧
      execBlockBy (handler mod (2*n+3+j) oracle) fn (2*n+4+k) st (Entry.entryBlock w.ptr.name) =
        .returned (some (.bits .i64 (Fold.countdown step n a))) mem

private theorem setup (bound : Bound w slow fn mod step) (caller : ExecState)
    (p : Ptr) (a : BitVec 64) :
    ∃ rest st, fn.blocks = Entry.entryBlock w.ptr.name :: rest ∧
      bindArgs { mem := caller.mem, globals := caller.globals } fn.params
        [.ptr p, .bits .i64 a] = some st ∧ st.mem = caller.mem ∧
      lookupReg st w.ptr.name = some (.ptr p) ∧
      lookupReg st w.seed.name = some (.bits .i64 a) := by
  obtain ⟨x, y, hp, hc, head, _⟩ := Checked.checked_odd bound.accepted
  rw [bound.params] at hp
  obtain ⟨rfl, rfl⟩ : w.ptr = x ∧ w.seed = y := by simpa using hp
  obtain ⟨x, y, hp, ne⟩ := check_true_params_distinct bound.accepted
  rw [bound.params] at hp
  obtain ⟨rfl, rfl⟩ : w.ptr = x ∧ w.seed = y := by simpa using hp
  have params : fn.params = [w.ptr, w.seed] := by rw [hc]; exact bound.params
  obtain ⟨rest, blocks⟩ : ∃ rest, fn.blocks = Entry.entryBlock w.ptr.name :: rest := by
    revert head
    cases fn.blocks with
    | nil => simp
    | cons b rest => intro hb; exact ⟨rest, by simpa using hb⟩
  rw [params, Function.bindArgs_two]
  exact ⟨rest, _, blocks, rfl, rfl, by simp [lookupReg, List.lookup, beq_false_of_ne ne],
    by simp [lookupReg, List.lookup]⟩

private theorem reenter (model : Model frame oracle) (bound : Bound w slow fn mod step)
    {n : Nat} (body : Body model w fn mod step n) {h : Store} {p : Ptr}
    (caller : ExecState) (dst : RegName) (a : BitVec 64) (k : Nat)
    (rep : model.represents h caller.mem) (own : Own frame p n h) :
    ∃ mem, model.represents frame mem ∧
      runCallWith mod (2*n+4+k) caller (some dst) .ccc (.int .i64) fn.name
        [.ptr p, .bits .i64 a] oracle =
        .inr (bindReg {caller with mem := mem} dst (.bits .i64 (Fold.countdown step n a))) := by
  obtain ⟨rest, st, hb, ha, same, hp, hs⟩ := setup bound caller p a
  obtain ⟨mem, valid, run⟩ := body a st k k (same.symm ▸ rep) own hp hs
  refine ⟨mem, valid, ?_⟩
  have hi : intrinsicResult fn.name [.ptr p, .bits .i64 a] = none := by
    unfold intrinsicResult
    split <;> first | rfl | (rename_i hargs; cases hargs)
  have hf : 2*n+4+k = (2*n+3+k)+1 := by omega
  unfold handler at run
  rw [hf] at run ⊢
  rw [runCallWith]
  simp only [beq_false_of_ne bound.safe, Bool.false_eq_true, ↓reduceIte, hi, bound.resolve,
    bound.cc, bne_self_eq_false, hb, ha, run]

/-- Block and call fuel have separate slack. Reentry consumes one unit of
call fuel and restarts the block budget, as in the actual evaluator. -/
private theorem body_run (model : Model frame oracle) (abi : Runtime.check src mod = true)
    (bound : Bound w slow fn mod step) (n : Nat) : Body model w fn mod step n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro h p a st k j rep own hp ha
    cases own with
    | immediate small =>
      obtain ⟨x, y, params, _, _, odd⟩ := Checked.checked_odd bound.accepted
      rw [bound.params] at params
      obtain ⟨rfl, rfl⟩ : w.ptr = x ∧ w.seed = y := by simpa using params
      exact ⟨_, rep, odd _ n k a st small hp ha⟩
    | heap addr big cell =>
      cases n with
      | zero => omega
      | succ m =>
        obtain ⟨x, y, b, rest, params, _, blocks, _, even⟩ := Checked.checked_even bound.accepted
        rw [bound.params] at params
        obtain ⟨rfl, rfl⟩ : w.ptr = x ∧ w.seed = y := by simpa using params
        have first := bound.entry
        rw [blocks] at first
        have beq : b = slowEntry w.ptr.name w.r w.t := by simpa using first
        subst b
        let f := 2*m+4+j
        let l := 2*m+2+k
        have hf : 2*(m+1)+3+j = f+1 := by unfold f; omega
        have hl : 2*(m+1)+4+k = l+3+1 := by unfold l; omega
        obtain ⟨s, guard, same, _, _, ptr, seed⟩ :=
          even (handler mod (f+1) oracle) (l+3) st p hp addr.2
        rw [hf, hl, guard]
        obtain ⟨q, next, out, saved, owner, cont⟩ :=
          one_level model abi bound f l s (same.symm ▸ rep) (.heap addr big cell)
            big (ptr.trans hp) (seed.trans ha)
        obtain ⟨mem, valid, call⟩ :=
          reenter model bound (ih m (Nat.lt_succ_self m)) out w.dst
            (step.denote a (BitVec.ofNat 64 m)) (j+1) saved owner
        refine ⟨mem, valid, ?_⟩
        rw [Fold.countdown]
        exact cont _ _ call

/-- The selected function returns the mathematical fold and consumes the
input owner, under the explicit store representation and runtime contract. -/
theorem run_owned (model : Model frame oracle) (abi : Runtime.check src mod = true)
    (bound : Bound w slow fn mod step) {n : Nat} {h : Store} {p : Ptr}
    (caller : ExecState) (dst : RegName) (a : BitVec 64) (k : Nat)
    (rep : model.represents h caller.mem) (own : Own frame p n h) :
    ∃ mem, model.represents frame mem ∧
      runCallWith mod (2*n+4+k) caller (some dst) .ccc (.int .i64) fn.name
        [.ptr p, .bits .i64 a] oracle =
        .inr (bindReg {caller with mem := mem} dst (.bits .i64 (Fold.countdown step n a))) :=
  reenter model bound (body_run model abi bound n) caller dst a k rep own

/-- Top-level execution uses the same block budget as its call handler.
The evaluator discards returned memory at this boundary. -/
theorem exec_owned (model : Model frame oracle) (abi : Runtime.check src mod = true)
    (bound : Bound w slow fn mod step) {n : Nat} {h : Store} {p : Ptr}
    {mem : ByteMem} {globals : List (GlobalSym × BitVec 64)}
    (init : initGlobals mod = some (mem, globals)) (a : BitVec 64) (k : Nat)
    (rep : model.represents h mem) (own : Own frame p n h) :
    execFn mod fn [.ptr p, .bits .i64 a] (2*n+4+k) oracle =
      .returned (some (.bits .i64 (Fold.countdown step n a))) := by
  obtain ⟨rest, st, hb, ha, same, hp, hs⟩ :=
    setup bound { mem := mem, globals := globals } p a
  change st.mem = mem at same
  obtain ⟨_, _, run⟩ := body_run model abi bound n a st k (k+1) (same.symm ▸ rep) own hp hs
  rw [show 2*n+3+(k+1) = 2*n+4+k by omega] at run
  unfold handler at run
  simp only [execFn, init, hb, ha, execBlock, run, calleeResToOutcome]

end LeanNative.Countdown.Continuation
