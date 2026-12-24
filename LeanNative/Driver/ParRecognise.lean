import LeanNative.Dataflow.Extract
import LeanNative.Transform.ParCheck

/-! # P1, rule 2: the loop term of a source definition

Definitions only, moved unchanged from `Roadmap/Par/Recognise.lean`; its theorems stay there. -/

namespace ThreadRules
open LeanNative.IR LeanNative.IR.LNIR0 LeanNative.Dataflow LeanNative.Dataflow.Extract
open LeanNative.Replace (Exp K lower)

/-- One `u64` parameter and a `u64` result. -/
def wordFn (d : Decl) : Bool :=
  match d.params, d.retTy with
  | [p], .scalar .i64 => p.ty == .scalar .i64
  | _, _ => false

/-- The loop term of a source definition, if the recogniser knows it. -/
def parTerm? (d : Decl) (src : Lean.Expr) : Option Exp :=
  if wordFn d then
    match extractNormalized src 0 with
    | some (.fusedMapReduce _ z .square .u64Add) => if z = 0 then some sqE else none
    | _ => none
  else none

/-- What production writes in place of the ingested declaration. -/
def markPar (d : Decl) (src : Lean.Expr) : Option (Exp × Decl) :=
  (parTerm? d src).map fun e => (e, { lower d.name (seqK e) with recursive := true })

end ThreadRules
