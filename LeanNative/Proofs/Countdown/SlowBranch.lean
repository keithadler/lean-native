import LeanNative.Proofs.Countdown.Preamble
import LeanNative.Proofs.Countdown.Word

/-! Heap dispatch inside the original slow body. The two comparisons consume
the runtime equality byte. The result is a transfer to the actual b2 block. -/
namespace LeanNative.Countdown.Primitives

open LeanNative.IR LeanNative.Backend.TargetIR LeanNative.Backend.LLVMAst
open LeanNative.Countdown.Ownership

def slowEntry (ptr : RegName) (r : Names) (t : RegName) : LLVMBlock :=
  { label := "entry"
    body := zeroCalls ptr r ++ [.icmp t .eq (.int .i8) (.reg r.equal) (.constInt .i8 1)]
    term := .condBr (.reg t) "b0" "b1" }

def nonzero (r : Names) (z : RegName) : LLVMBlock :=
  { label := "b1"
    body := [.icmp z .eq (.int .i8) (.reg r.equal) (.constInt .i8 0)]
    term := .condBr (.reg z) "b2" "b3" }

private def compared (st : ExecState) (r : Names) (t : RegName) : ExecState :=
  { bindReg (bindReg (bindReg st r.zero (.ptr 1)) r.equal (.bits .i8 0)) t (.bits .i1 0)
    with prevBlock := some "entry" }

def beforeSub (st : ExecState) (r : Names) (t z : RegName) : ExecState :=
  { bindReg (compared st r t) z (.bits .i1 1) with prevBlock := some "b1" }

theorem beforeSub_lookup (st : ExecState) (r : Names) (t z a : RegName)
    (fresh : a ∉ [r.zero, r.equal, t, z]) :
    lookupReg (beforeSub st r t z) a = lookupReg st a := by
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at fresh
  obtain ⟨h0, he, ht, hz⟩ := fresh
  simp [beforeSub, compared, lookupReg, bindReg, List.lookup,
    beq_false_of_ne h0, beq_false_of_ne he, beq_false_of_ne ht, beq_false_of_ne hz]

theorem slow_branch {frame : Store} {oracle : Oracle} (model : Model frame oracle)
    {src : LNIR0.Module} {mod : LLVMModule} (abi : Runtime.check src mod = true)
    (fuel k : Nat) (fn : LLVMFn) (st : ExecState) (ptr : RegName) (r : Names)
    (t z : RegName) (b2 : LLVMBlock)
    (hb1 : findBlock fn "b1" = some (nonzero r z)) (hb2 : findBlock fn "b2" = some b2)
    {h : Store} {p : Ptr} {n : Nat}
    (rep : model.represents h st.mem) (own : Own frame p n h) (big : 2^63 ≤ n)
    (hp : lookupReg st ptr = some (.ptr p)) (hz : ptr ≠ r.zero) (ht : r.equal ≠ t) :
    execBlockBy (handler mod (fuel+1) oracle) fn (k+2) st (slowEntry ptr r t) =
      execBlockBy (handler mod (fuel+1) oracle) fn k (beforeSub st r t z) b2 := by
  have he := zeroCalls_exec model abi fuel st ptr r rep own big hp hz
  have hcmp : lookupReg (compared st r t) r.equal = some (.bits .i8 0) := by
    simp [compared, lookupReg, bindReg, List.lookup, beq_false_of_ne ht]
  rw [execBlockBy]
  simp only [slowEntry, evalPhis, List.map_nil, commitPhis, List.foldl_nil, execInstrsBy_append, he]
  have head (s : ExecState) (a : RegName) (v : LLVMVal) :
      lookupReg (bindReg s a v) a = some v := by simp [lookupReg, bindReg]
  simp only [execInstrsBy, stepInstrBy, evalOperand, head, Option.getD_some, icmpEval,
    dite_true, show ((0 : BitVec IntWidth.i8.bits) == 1) = false from rfl, Bool.false_eq_true, ite_false]
  erw [hb1]
  change execBlockBy _ fn (k+1) (compared st r t) (nonzero r z) = _
  rw [execBlockBy]
  simp only [nonzero, evalPhis, List.map_nil, commitPhis, List.foldl_nil, execInstrsBy,
    stepInstrBy, evalOperand, hcmp, Option.getD_some, icmpEval, dite_true, beq_self_eq_true,
    ite_true, head]
  erw [hb2]
  rfl

/-- The evaluator uses the block's initial memory on an early instruction
return. Keep it separate from the memory after the runtime calls. On ordinary
fallthrough only the original terminator remains, at the same block fuel. -/
def finishSub (mod : LLVMModule) (oracle : Oracle) (fuel k : Nat) (fn : LLVMFn)
    (initial : ByteMem) (out : ExecState) (tail : List LLVMInstr) (term : Terminator) :
    CalleeRes :=
  match execInstrsBy (handler mod (fuel+1) oracle) out tail with
  | .inl (.returned rv) => .returned rv initial
  | .inl (.ub msg) => .ub msg
  | .inl .outOfFuel => .outOfFuel
  | .inr st => execBlockBy (handler mod (fuel+1) oracle) fn (k+1) st
      {label := "b2", term := term}

/-- The two branches and the b2 prefix leave an owned predecessor, its
low word and the original seed if it is outside the written registers. -/
theorem slow_prefix {frame : Store} {oracle : Oracle} (model : Model frame oracle)
    {src : LNIR0.Module} {mod : LLVMModule} (abi : Runtime.check src mod = true)
    (fuel k : Nat) (fn : LLVMFn) (st : ExecState) (ptr : RegName) (r : Names)
    (t z : RegName) (tail : List LLVMInstr) (term : Terminator)
    (hb1 : findBlock fn "b1" = some (nonzero r z))
    (hb2 : findBlock fn "b2" = some
      { label := "b2", body := subCalls ptr r ++ tail, term := term })
    {h : Store} {p : Ptr} {m : Nat}
    (rep : model.represents h st.mem) (own : Own frame p (m+1) h) (big : 2^63 ≤ m+1)
    (hp : lookupReg st ptr = some (.ptr p))
    (fresh : ptr ∉ [r.zero, r.equal, t, z, r.one, r.pred])
    (ht : r.equal ≠ t) (hw : r.pred ≠ r.word) :
    ∃ q final out,
      execBlockBy (handler mod (fuel+1) oracle) fn (k+3) st (slowEntry ptr r t) =
        finishSub mod oracle fuel k fn st.mem out tail term ∧
      lookupReg out r.pred = some (.ptr q) ∧
      lookupReg out r.word = some (.bits .i64 (BitVec.ofNat 64 m)) ∧
      out.globals = st.globals ∧ model.represents final out.mem ∧ Own frame q m final ∧
      ∀ a, a ∉ [r.zero, r.equal, t, z, r.one, r.pred, r.word] → lookupReg out a = lookupReg st a := by
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at fresh
  obtain ⟨hz, he, ht', hz', hu, hq⟩ := fresh
  have keep := beforeSub_lookup st r t z ptr (by simp [hz, he, ht', hz'])
  have branch := slow_branch model abi fuel (k+1) fn st ptr r t z _ hb1 hb2 rep own big hp hz ht
  obtain ⟨q, final, out, run, pred, converted, globals, last, owner, other⟩ :=
    subCalls_exec model abi fuel (beforeSub st r t z) ptr r rep own big (keep.trans hp) hu hq hw
  refine ⟨q, final, out, branch.trans ?_, pred, converted, globals, last, owner, ?_⟩
  · rw [execBlockBy]
    simp only [evalPhis, List.map_nil, commitPhis, List.foldl_nil, execInstrsBy_append, run]
    unfold finishSub
    cases execInstrsBy (handler mod (fuel+1) oracle) out tail with
    | inl e => cases e <;> rfl
    | inr s => rfl
  · intro a ha
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at ha
    obtain ⟨a0, ae, at', az, au, aq, aw⟩ := ha
    exact (other a au aq aw).trans (beforeSub_lookup st r t z a (by simp [a0, ae, at', az]))

end LeanNative.Countdown.Primitives
#print axioms LeanNative.Countdown.Primitives.slow_branch
#print axioms LeanNative.Countdown.Primitives.slow_prefix
