import LeanNative.Proofs.Countdown.Calls

/-! Exact runtime instruction sequences in the original slow body. -/
namespace LeanNative.Countdown.Primitives

open LeanNative.IR LeanNative.Backend.TargetIR LeanNative.Backend.LLVMAst
open LeanNative.Countdown.Ownership

def zeroCalls (ptr : RegName) (r : Names) : List LLVMInstr :=
  [.call (some r.zero) (.ptr 0) "lean_native_rt_box"
      [(.int .i64, .constInt .i64 0)] .ccc none [],
   .call (some r.equal) (.int .i8) "lean_native_rt_nat_dec_eq"
      [(.ptr 0, .reg ptr), (.ptr 0, .reg r.zero)] .ccc (some .zeroext) []]

def subCalls (ptr : RegName) (r : Names) : List LLVMInstr :=
  [.call (some r.one) (.ptr 0) "lean_native_rt_box"
      [(.int .i64, .constInt .i64 1)] .ccc none [],
   .call (some r.pred) (.ptr 0) "lean_native_rt_nat_sub"
      [(.ptr 0, .reg ptr), (.ptr 0, .reg r.one)] .ccc none [],
   .call none .void "lean_native_rt_dec" [(.ptr 0, .reg ptr)] .ccc none [],
   .call (some r.word) (.int .i64) "lean_native_rt_uint64_of_nat"
      [(.ptr 0, .reg r.pred)] .ccc none []]

def handler (mod : LLVMModule) (fuel : Nat) (oracle : Oracle) :=
  fun st dst cc ty callee args => runCallWith mod fuel st dst cc ty callee args oracle

theorem zeroCalls_exec {frame : Store} {oracle : Oracle} (model : Model frame oracle)
    {src : LNIR0.Module} {mod : LLVMModule} (abi : Runtime.check src mod = true)
    (fuel : Nat) (st : ExecState) (ptr : RegName) (r : Names)
    {h : Store} {p : Ptr} {n : Nat}
    (rep : model.represents h st.mem) (own : Own frame p n h) (big : 2^63 ≤ n)
    (hp : lookupReg st ptr = some (.ptr p)) (hz : ptr ≠ r.zero) :
    execInstrsBy (handler mod (fuel+1) oracle) st (zeroCalls ptr r) =
      .inr (bindReg (bindReg st r.zero (.ptr 1)) r.equal (.bits .i8 0)) := by
  obtain ⟨box, eq⟩ := compare_zero model abi fuel st r rep own big
  have hp' : lookupReg (bindReg st r.zero (.ptr 1)) ptr = some (.ptr p) := by
    simpa [lookupReg, bindReg, List.lookup, beq_false_of_ne hz] using hp
  have hz' : lookupReg (bindReg st r.zero (.ptr 1)) r.zero = some (.ptr 1) := by
    simp [lookupReg, bindReg]
  simp only [zeroCalls, execInstrsBy, stepInstrBy, handler, List.map_cons, List.map_nil,
    evalTypedOperand, evalOperand, box, hp', hz', Option.getD_some, eq]

theorem subCalls_exec {frame : Store} {oracle : Oracle} (model : Model frame oracle)
    {src : LNIR0.Module} {mod : LLVMModule} (abi : Runtime.check src mod = true)
    (fuel : Nat) (st : ExecState) (ptr : RegName) (r : Names)
    {h : Store} {p : Ptr} {m : Nat}
    (rep : model.represents h st.mem) (own : Own frame p (m+1) h) (big : 2^63 ≤ m+1)
    (hp : lookupReg st ptr = some (.ptr p)) (hu : ptr ≠ r.one) (hq : ptr ≠ r.pred)
    (hw : r.pred ≠ r.word) :
    ∃ q final out,
      execInstrsBy (handler mod (fuel+1) oracle) st (subCalls ptr r) = .inr out ∧
      lookupReg out r.pred = some (.ptr q) ∧
      lookupReg out r.word = some (.bits .i64 (BitVec.ofNat 64 m)) ∧
      out.globals = st.globals ∧ model.represents final out.mem ∧ Own frame q m final ∧
      ∀ a, a ≠ r.one → a ≠ r.pred → a ≠ r.word → lookupReg out a = lookupReg st a := by
  obtain ⟨q, _, mid, final, mem', box, sub, dec, word, _, _, _, last, ownership, _⟩ :=
    step_calls model abi fuel st r rep own big
  let boxed := bindReg st r.one (.ptr 3)
  let allocated := bindReg {boxed with mem := mid} r.pred (.ptr q)
  let released := {allocated with mem := mem'}
  let out := bindReg released r.word (.bits .i64 (BitVec.ofNat 64 m))
  have hp' : lookupReg boxed ptr = some (.ptr p) := by
    simpa [boxed, lookupReg, bindReg, List.lookup, beq_false_of_ne hu] using hp
  have hu' : lookupReg boxed r.one = some (.ptr 3) := by
    simp [boxed, lookupReg, bindReg]
  have hp'' : lookupReg allocated ptr = some (.ptr p) := by
    simpa [allocated, lookupReg, bindReg, List.lookup, beq_false_of_ne hq] using hp'
  have hq' : lookupReg released r.pred = some (.ptr q) := by
    simp [released, allocated, lookupReg, bindReg]
  refine ⟨q, final, out, ?_, ?_, ?_, rfl, last, ownership, ?_⟩
  · dsimp only [released, allocated, boxed] at hp' hu' hp'' hq'
    simp only [subCalls, execInstrsBy, stepInstrBy, handler, List.map_cons, List.map_nil,
      evalTypedOperand, evalOperand, box, hp', hu', Option.getD_some, sub, hp'', dec, hq', word]
    rfl
  · simpa [out, lookupReg, bindReg, List.lookup, beq_false_of_ne hw] using hq'
  · simp [out, lookupReg, bindReg]
  · intro a au aq aw
    simp [out, released, allocated, boxed, bindReg, lookupReg, List.lookup,
      beq_false_of_ne au, beq_false_of_ne aq, beq_false_of_ne aw]

end LeanNative.Countdown.Primitives
#print axioms LeanNative.Countdown.Primitives.zeroCalls_exec
#print axioms LeanNative.Countdown.Primitives.subCalls_exec
