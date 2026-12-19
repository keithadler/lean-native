import LeanNative.Proofs.Countdown.Continuation
import LeanNative.Proofs.Countdown.Composition

/-! Replay an untrusted register and arithmetic witness on the two actual
modules. This is a standalone checker. Source equality, original lowering,
the runtime model and ABI eligibility remain separate obligations. -/
namespace LeanNative.Countdown.Continuation

open LeanNative.IR LeanNative.Backend.TargetIR LeanNative.Backend.LLVMAst
open LeanNative.Countdown.Primitives LeanNative.Countdown.Ownership
open LeanNative.CountdownSplice (selected checkModule)
open LeanNative.Countdown.Bridge (wordStep srcFold_wordStep)

private def matchesPlan (w : Plan) (slow fn : LLVMFn) (step : WordExpr) : Bool :=
  decide (fn.cc = .ccc ∧ fn.name ≠ "llvm.trap" ∧
    slow.params = [w.ptr, w.seed] ∧
    slow.blocks.head? = some (slowEntry w.ptr.name w.r w.t) ∧
    findBlock fn "b1" = some (nonzero w.r w.z) ∧
    findBlock fn "b2" = some
      { label := "b2", body := subCalls w.ptr.name w.r ++ w.tail fn.name, term := w.ret } ∧
    w.ptr.name ∉ [w.r.zero, w.r.equal, w.t, w.z, w.r.one, w.r.pred] ∧
    w.seed.name ∉ [w.r.zero, w.r.equal, w.t, w.z, w.r.one, w.r.pred, w.r.word] ∧
    w.r.equal ≠ w.t ∧ w.r.pred ≠ w.r.word) &&
  decide (Arithmetic.recover w.seed.name w.r.word w.r.pred w.chunks w.result = some step)

/-- Validate the original bounded arithmetic before generating a template
or expanding the witness. Compare the entire replacement module. -/
def certify (src : LNIR0.Module) (orig out : LLVMModule) (sym : GlobalSym)
    (eligible : Bool) (step : WordExpr) (w : Plan) : Bool :=
  match selected orig sym, selected out sym with
  | some slow, some fn =>
    (CountdownSlow.validate slow step).toOption.isSome &&
    decide (w.chunks.length ≤ CountdownSlow.maxInstrs) &&
    checkModule orig sym eligible step out &&
    Runtime.check src out && decide (fn.name = sym) && matchesPlan w slow fn step
  | _, _ => false

variable {src : LNIR0.Module} {orig out : LLVMModule} {sym : GlobalSym}
  {eligible : Bool} {step : WordExpr} {w : Plan}

theorem certify_sound (ok : certify src orig out sym eligible step w = true) :
    eligible = true ∧ checkModule orig sym eligible step out = true ∧
    Runtime.check src out = true ∧ ∃ slow fn,
      selected orig sym = some slow ∧ selected out sym = some fn ∧ fn.name = sym ∧
      Bound w slow fn out step := by
  unfold certify at ok
  split at ok
  · rename_i slow fn hs hf
    simp only [Bool.and_eq_true, decide_eq_true_eq] at ok
    obtain ⟨⟨⟨⟨⟨valid, _⟩, moduleOk⟩, abi⟩, name⟩, plan⟩ := ok
    have facts := moduleOk
    unfold checkModule at facts
    rw [hs, hf] at facts
    simp only [Bool.and_eq_true, beq_iff_eq] at facts
    obtain ⟨⟨⟨he, _⟩, _⟩, hc, _⟩ := facts
    subst eligible
    simp only [matchesPlan, Bool.and_eq_true, decide_eq_true_eq] at plan
    obtain ⟨⟨cc, safe, params, entry, second, body, fresh, seed, cmp, word⟩, recover⟩ := plan
    refine ⟨rfl, moduleOk, abi, slow, fn, hs, hf, name,
      ⟨?_, hc, ?_, cc, safe, params, entry, second, body, fresh, seed, cmp, word, recover⟩⟩
    · revert valid
      cases CountdownSlow.validate slow step <;> simp [Except.toOption]
    · rw [name]; exact hf
  · contradiction

/-- The caller sees the source value and gets its frame back. The target
symbol and both arguments are fixed by the statement, not existential. -/
theorem certified_call {frame : Store} {oracle : Oracle} {f : Nat → UInt64 → UInt64}
    (ok : certify src orig out sym eligible step w = true)
    (source : ∀ n a, f n a = srcFold (wordStep step) n a)
    (model : Model frame oracle) {n : Nat} {h : Store} {p : Ptr}
    (caller : ExecState) (dst : RegName) (a : UInt64) (k : Nat)
    (rep : model.represents h caller.mem) (own : Own frame p n h) :
    ∃ mem, model.represents frame mem ∧
      runCallWith out (2*n+4+k) caller (some dst) .ccc (.int .i64) sym
        [.ptr p, .bits .i64 a.toBitVec] oracle =
        .inr (bindReg {caller with mem := mem} dst (.bits .i64 (f n a).toBitVec)) := by
  obtain ⟨_, _, abi, _, fn, _, _, name, bound⟩ := certify_sound ok
  have run := run_owned model abi bound caller dst a.toBitVec k rep own
  rw [name, ← srcFold_wordStep step n a, ← source n a] at run
  exact run

end LeanNative.Countdown.Continuation

#print axioms LeanNative.Countdown.Continuation.certify_sound
#print axioms LeanNative.Countdown.Continuation.certified_call
