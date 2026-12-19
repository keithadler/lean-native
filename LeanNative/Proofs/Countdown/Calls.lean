import LeanNative.Proofs.Countdown.Primitives

/-! Primitive calls in the heap path, evaluated on their specified argument
values. Instruction-level SSA binding and recursive execution are separate. -/
namespace LeanNative.Countdown.Primitives

open LeanNative.IR LeanNative.Backend.TargetIR LeanNative.Backend.LLVMAst
open LeanNative.Countdown.Ownership

structure Names where
  zero : RegName
  equal : RegName
  one : RegName
  pred : RegName
  word : RegName

/-- Equality test calls, up to the point where the first comparison runs. -/
theorem compare_zero {frame : Store} {oracle : Oracle} (model : Model frame oracle)
    {src : LNIR0.Module} {mod : LLVMModule} (abi : Runtime.check src mod = true)
    (fuel : Nat) (st : ExecState) (names : Names)
    {h : Store} {p : Ptr} {n : Nat}
    (rep : model.represents h st.mem) (own : Own frame p n h) (big : 2^63 ≤ n) :
    let boxed := bindReg st names.zero (.ptr 1)
    runCallWith mod (fuel+1) st (some names.zero) .ccc (.ptr 0) "lean_native_rt_box"
        [.bits .i64 0] oracle = .inr boxed ∧
    runCallWith mod (fuel+1) boxed (some names.equal) .ccc (.int .i8)
        "lean_native_rt_nat_dec_eq" [.ptr p, .ptr 1] oracle =
      .inr (bindReg boxed names.equal (.bits .i8 0)) := by
  intro boxed
  constructor
  · erw [Runtime.wrapper_call abi (by decide), model.box rep 0 (.inl rfl)]
    rfl
  · have eq := model.eqZero rep own big
    change oracle _ _ boxed.mem = _ at eq
    rw [Runtime.wrapper_call abi (by decide), eq]
    rfl

/-- The nonzero block calls. The final state is described exactly, including
the result registers and the post-release memory. Operands are explicit here,
so the statement does not by itself guarantee SSA freshness or argument order
in a particular LLVM instruction list. -/
theorem step_calls {frame : Store} {oracle : Oracle} (model : Model frame oracle)
    {src : LNIR0.Module} {mod : LLVMModule} (abi : Runtime.check src mod = true)
    (fuel : Nat) (st : ExecState) (names : Names)
    {h : Store} {p : Ptr} {m : Nat}
    (rep : model.represents h st.mem) (own : Own frame p (m+1) h) (big : 2^63 ≤ m+1) :
    ∃ q next mid final mem',
      let boxed := bindReg st names.one (.ptr 3)
      let allocated := bindReg {boxed with mem := mid} names.pred (.ptr q)
      let released := {allocated with mem := mem'}
      runCallWith mod (fuel+1) st (some names.one) .ccc (.ptr 0) "lean_native_rt_box"
          [.bits .i64 1] oracle = .inr boxed ∧
      runCallWith mod (fuel+1) boxed (some names.pred) .ccc (.ptr 0) "lean_native_rt_nat_sub"
          [.ptr p, .ptr 3] oracle = .inr allocated ∧
      runCallWith mod (fuel+1) allocated none .ccc .void "lean_native_rt_dec" [.ptr p] oracle =
        .inr released ∧
      runCallWith mod (fuel+1) released (some names.word) .ccc (.int .i64)
          "lean_native_rt_uint64_of_nat" [.ptr q] oracle =
        .inr (bindReg released names.word (.bits .i64 (BitVec.ofNat 64 m))) ∧
      Fresh h q m next ∧ model.represents next mid ∧ final = drop next p ∧
      model.represents final mem' ∧ Own frame q m final ∧ Valid final ∧ model.client mem' := by
  obtain ⟨q, next, mid, final, mem', sub, fresh, intermediate, dec, post, last, ownership, word⟩ :=
    predecessor model rep own big
  refine ⟨q, next, mid, final, mem', ?_⟩
  intro boxed allocated released
  refine ⟨?_, ?_, ?_, ?_, fresh, intermediate, post, last, ownership, model.valid last⟩
  · erw [Runtime.wrapper_call abi (by decide), model.box rep 1 (.inr rfl)]
    rfl
  · change oracle _ _ boxed.mem = _ at sub
    rw [Runtime.wrapper_call abi (by decide), sub]
  · change oracle _ _ allocated.mem = _ at dec
    rw [Runtime.wrapper_call abi (by decide), dec]
  · change oracle _ _ released.mem = _ at word
    rw [Runtime.wrapper_call abi (by decide), word]

end LeanNative.Countdown.Primitives
#print axioms LeanNative.Countdown.Primitives.compare_zero
#print axioms LeanNative.Countdown.Primitives.step_calls
