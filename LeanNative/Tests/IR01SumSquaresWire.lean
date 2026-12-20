import Lean
import LeanNative.Dataflow.Extract
import LeanNative.Dataflow.Lower
import LeanNative.Driver.BuildExe
import LeanNative.IR.LNIR0
import LeanNative.Semantics.HeapAndPrim

/-!
IR-01 Lane B: a parameterized Lean `sumSquares (n : UInt64)` (a `let`-bound loop index)
is zeta-normalized once, recognized, and lowered by `lowerCheckedSeq?` to
`squareBodyParam`, whose loop bound is the declaration's own parameter.
`LNIR0.Code` stays at 13 constructors. Subtraction stays on the caller's code.
The handwritten C `fold` is not on this path.
-/

namespace LeanNative.Tests.IR01SumSquaresWire

open Lean Meta
open LeanNative.Dataflow
open LeanNative.IR
open LeanNative.IR.LNIR0
open LeanNative.Driver.BuildExe
open LeanNative.Semantics

def sumSquares (n : UInt64) : UInt64 :=
  (List.range n.toNat).foldl (fun acc i =>
    let x := UInt64.ofNat i
    acc + x * x) 0

def refused (n : UInt64) : UInt64 :=
  (List.range n.toNat).foldl (fun acc i =>
    let x := UInt64.ofNat i
    acc - x * x) 0

def report (n : UInt64) : IO Unit :=
  IO.println s!"sumSquares {n} = {sumSquares n}"

def main : IO UInt32 := do
  report 0
  report 3
  report 5
  report 10000
  return 0

def digestAt (n : Nat) : UInt64 :=
  match n with
  | 0 => 0
  | 3 => 5
  | 5 => 30
  | 10000 => 333283335000
  | _ => 0

private def ctorCount : Nat := 13

def originalBody : Code := .ret 0

def planIsSquare (p : DataflowPlan) : Bool :=
  match p with
  | .fusedMapReduce _ z .square .u64Add => z == 0
  | _ => false

def usesParamBound (c : Code) (bound : VarId) : Bool :=
  match c with
  | .jp _ _ (.guard (.wordUlt .i64 _ b) _ _) _ => b == bound
  | _ => false

def usesOnlySquareCtors (c : Code) : Bool :=
  match c with
  | .jp _ _ b k => usesOnlySquareCtors b && usesOnlySquareCtors k
  | .letLit _ _ _ k => usesOnlySquareCtors k
  | .letOp _ _ _ _ k => usesOnlySquareCtors k
  | .guard _ a b => usesOnlySquareCtors a && usesOnlySquareCtors b
  | .jmp _ _ => true
  | .ret _ => true
  | _ => false

/-- Same lexical join, environment, guard and primitive semantics as `DataflowLowerTests.runCode`. -/
def runCode : Nat → Code → VarEnv → JPEnv → Option UInt64
  | 0, _, _, _ => none
  | fuel+1, c, env, jps => do
    match c with
    | .ret id =>
      let .word .i64 bits ← env.lookup? id | none
      return UInt64.ofBitVec bits
    | .letLit dst _ lit k => runCode fuel k (env.bind dst (evalLit lit)) jps
    | .letOp dst _ op args k =>
      let v ← evalPrimOp op (← args.mapM env.lookup?) {}
      runCode fuel k (env.bind dst v) jps
    | .guard g a b => runCode fuel (if ← evalGuard g env {} then a else b) env jps
    | .jp id ps body k =>
      runCode fuel k env (.mk id ps env jps body :: jps.filter (·.id != id))
    | .jmp id args =>
      let some (.mk _ ps cap outer body) := jps.find? (·.id == id) | none
      let fresh ← bindParamList ps (← args.mapM env.lookup?) cap
      runCode fuel body fresh (.mk id ps cap outer body :: outer.filter (·.id != id))
    | _ => none

def evalSquare (bound : VarId) (n : UInt64) : Option UInt64 :=
  runCode 100000 (squareBodyParam bound 0) [(bound, .word .i64 n.toBitVec)] []

run_meta do
  let some (.inductInfo ind) := (← getEnv).find? ``LeanNative.IR.LNIR0.Code
    | throwError "missing LNIR0.Code"
  unless ind.ctors.length == ctorCount do
    throwError s!"LNIR0.Code constructors {ind.ctors.length} != {ctorCount}"
  for n in [0, 3, 5, 10000] do
    unless sumSquares (UInt64.ofNat n) == digestAt n do
      throwError s!"sumSquares {n} = {sumSquares (UInt64.ofNat n)} != {digestAt n}"
    for bound in [9, 100, 101] do
      match evalSquare bound (UInt64.ofNat n) with
      | some got =>
        unless got == digestAt n do
          throwError s!"squareBodyParam bound={bound} n={n} = {got} != {digestAt n}"
      | none => throwError s!"squareBodyParam bound={bound} n={n} did not evaluate"
  let some src := (← getConstInfo ``sumSquares).value? | throwError "no sumSquares value"
  let some z := Extract.zetaNorm 64 src | throwError "zeta refused sumSquares"
  let mz ← Meta.zetaReduce src
  unless z == mz do
    throwError "zetaNorm disagrees with Meta.zetaReduce"
  let some p := extractNormalized src 0 | throwError "extractNormalized refused sumSquares"
  unless planIsSquare p do throwError "plan is not fusedMapReduce square/add"
  unless checkScheduleLegal p {} .seq do throwError "seq schedule refused"
  let paramId : VarId := 9
  let some body := lowerCheckedSeq? originalBody p paramId {} | throwError "lowerCheckedSeq? refused"
  unless body == squareBodyParam paramId 0 do throwError "lowered body is not squareBodyParam"
  unless usesParamBound body paramId do throwError "loop bound is not the declaration parameter"
  unless usesOnlySquareCtors body do throwError "lowered body uses a constructor outside the square loop"
  let d : Decl := {
    name := "l_sumSquares"
    params := [{ id := paramId, name := "n", ty := .scalar .i64 }]
    retTy := .scalar .i64
    body := originalBody
  }
  unless dataflowSig? d == some paramId do throwError "signature check rejected the UInt64 parameter"
  let wired := tryCheckedDataflow d src
  unless wired.body == squareBodyParam paramId 0 do
    throwError "tryCheckedDataflow did not install squareBodyParam"
  unless wired.params == d.params do throwError "parameter list changed"
  let some bad := (← getConstInfo ``refused).value? | throwError "no refused value"
  let refusedDecl := tryCheckedDataflow d bad
  unless refusedDecl.body == originalBody do throwError "refused body was rewritten"
  let nullary : Decl := { d with params := [] }
  unless (tryCheckedDataflow nullary src).body == originalBody do
    throwError "nullary declaration must be refused"
  let wrongParam : Decl := { d with params := [{ id := paramId, name := "n", ty := .obj }] }
  unless (tryCheckedDataflow wrongParam src).body == originalBody do
    throwError "non-i64 parameter must be refused"
  let binary : Decl := { d with params := d.params ++ [{ id := paramId + 1, name := "m", ty := .scalar .i64 }] }
  unless (tryCheckedDataflow binary src).body == originalBody do
    throwError "two-parameter declaration must be refused"
  let wrongTy : Decl := { d with retTy := .obj }
  unless (tryCheckedDataflow wrongTy src).body == originalBody do
    throwError "non-i64 result must be refused"
  let wiredMod := wireCheckedDataflowModule
    { moduleName := "ir01", decls := [
        d,
        { d with name := "l_refused" }] }
    [("l_sumSquares", src), ("l_refused", bad)]
  unless wiredMod.1.decls[0]!.body == squareBodyParam paramId 0 do
    throwError "module wiring did not rewrite sumSquares"
  unless wiredMod.1.decls[1]!.body == originalBody do
    throwError "module wiring rewrote the refused subtraction"
  unless wiredMod.2 == { rewritten := 1, fallback := 1 } do
    throwError s!"wireCheckedDataflowModule stats {repr wiredMod.2}"
  IO.println s!"IR01 dataflow_rewritten={wiredMod.2.rewritten} dataflow_fallback={wiredMod.2.fallback} ctors={ind.ctors.length} param={paramId} bound100={evalSquare 100 5} bound101={evalSquare 101 5}"

end LeanNative.Tests.IR01SumSquaresWire
