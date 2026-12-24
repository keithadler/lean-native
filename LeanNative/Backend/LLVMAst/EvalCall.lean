import LeanNative.Backend.LLVMAst.Eval

/-! # A call in the evaluator

`stepInstrBy` computes the carry-less multiply and the vector compress itself. Their result types are `pclTy` and
`cmpTy`, so a call with another result type is the call of a function. -/

namespace LeanNative.Backend.LLVMAst

open LeanNative.Backend.TargetIR

variable {R : ExecState → Option RegName → CallingConv → LLVMType → GlobalSym → List LLVMVal → ExecOutcome ⊕ ExecState}

theorem stepInstrBy_call {st : ExecState} {dst : Option RegName} {ty : LLVMType} {g : GlobalSym}
    {args : List (LLVMType × Operand)} {cc : CallingConv} {e : Option ParamAttr} {as : List (Option ParamAttr)}
    (ht : (ty == pclTy) = false) (hu : (ty == cmpTy) = false) :
    stepInstrBy R st (.call dst ty g args cc e as) =
      R st dst cc ty g (args.map fun a => evalTypedOperand st a.1 a.2) := by
  simp only [stepInstrBy, ht, hu, Bool.and_false, Bool.false_and, Bool.false_eq_true, ite_false]

/-! The same for the three result types of the generated calls; for `simp only`, there is no side condition. -/

section
variable {st : ExecState} {dst : Option RegName} {g : GlobalSym} {args : List (LLVMType × Operand)} {cc : CallingConv}
  {e : Option ParamAttr} {as : List (Option ParamAttr)}

theorem stepInstrBy_callVoid : stepInstrBy R st (.call dst .void g args cc e as) =
    R st dst cc .void g (args.map fun a => evalTypedOperand st a.1 a.2) := stepInstrBy_call rfl rfl

theorem stepInstrBy_callPtr {n : Nat} : stepInstrBy R st (.call dst (.ptr n) g args cc e as) =
    R st dst cc (.ptr n) g (args.map fun a => evalTypedOperand st a.1 a.2) := stepInstrBy_call rfl rfl

theorem stepInstrBy_callInt {w : IntWidth} : stepInstrBy R st (.call dst (.int w) g args cc e as) =
    R st dst cc (.int w) g (args.map fun a => evalTypedOperand st a.1 a.2) := stepInstrBy_call rfl rfl

end

end LeanNative.Backend.LLVMAst
