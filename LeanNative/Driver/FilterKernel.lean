import Lean
import LeanNative.Roadmap.Loop.CompactPred

/-!
# Filters of packed numbers

`pred?` reads the test of `a.filter test` as a `Pred`, the tests for which there is a proved kernel (`WrapCompact.lean`).
It is only a proposal: `Wrapped.certify` lets the kernel of Lean compare `Pred.keep` with the test of the program.
-/

open Lean Meta

namespace LeanNative.Driver.FilterKernel

open LeanNative.Loop.Compact (Pred)

/-- The inverse of an odd number modulo `2 ^ 32`. -/
def inverse (d : UInt32) : UInt32 := (List.range 5).foldl (fun i _ => i * (2 - d * i)) d

partial def test? (x : Expr) (e : Expr) (fuel : Nat := 32) : MetaM (Option Pred) := withDefault do
  let fuel + 1 := fuel | return none
  let e := (← instantiateMVars e).consumeMData.headBeta
  let num (e : Expr) : MetaM (Option UInt32) := do
    if e.hasFVar then return none
    if let some v ← getUInt32Value? e then return some v
    let e ← withReducibleAndInstances (whnf e)
    if let some v ← getUInt32Value? e then return some v
    -- a constant of the program
    match ← unfoldDefinition? e with
    | some e => getUInt32Value? e
    | none => return none
  let isX (e : Expr) : Bool := e.consumeMData == x
  let equal (a b : Expr) : MetaM (Option Pred) := do
    let some c ← num b | return none
    if isX a then return some (.eq c)
    match_expr a with
    | HMod.hMod _ _ _ _ y d =>
      let some d ← num d | return none
      if isX y && c == 0 && d % 2 == 1 then return some (.dvd d (inverse d)) else return none
    | HAnd.hAnd _ _ _ _ y m =>
      let some m ← num m | return none
      if isX y then return some (.mask m c) else return none
    | _ => return none
  let order (strict : Bool) (a b : Expr) : MetaM (Option Pred) := do
    if isX a then return (← num b).map (if strict then .lt else .le)
    if isX b then return (← num a).map (if strict then .gt else .ge)
    return none
  match_expr e with
  | BEq.beq t _ a b => if t.isConstOf ``UInt32 then equal a b else return none
  | bne t _ a b =>
    unless t.isConstOf ``UInt32 do return none
    match ← equal a b with
    | some (.eq c) => return some (.ne c)
    | r => return r.map .neg
  | and a b => return Pred.conj <$> (← test? x a fuel) <*> (← test? x b fuel)
  | or a b => return Pred.disj <$> (← test? x a fuel) <*> (← test? x b fuel)
  | not a => return (← test? x a fuel).map .neg
  | Decidable.decide p _ =>
    match_expr p with
    | LT.lt t _ a b => if t.isConstOf ``UInt32 then order true a b else return none
    | LE.le t _ a b => if t.isConstOf ``UInt32 then order false a b else return none
    | GT.gt t _ a b => if t.isConstOf ``UInt32 then order true b a else return none
    | GE.ge t _ a b => if t.isConstOf ``UInt32 then order false b a else return none
    | _ => return none
  | _ => match ← unfoldDefinition? e with
    | some e => test? x e fuel
    | none => return none

/-- The test `p : UInt32 → Bool`, if it is closed and one of those the kernel knows. -/
def pred? (p : Expr) : MetaM (Option Pred) := do
  let p ← instantiateMVars p
  if p.hasFVar || p.hasMVar then return none
  let r ← withLocalDeclD `x (mkConst ``UInt32) fun x => test? x (mkApp p x)
  return r.filter (·.good)

def exprOf : Pred → Expr
  | .dvd d i => mkApp2 (mkConst ``Pred.dvd) (toExpr d) (toExpr i)
  | .eq c => mkApp (mkConst ``Pred.eq) (toExpr c)
  | .ne c => mkApp (mkConst ``Pred.ne) (toExpr c)
  | .lt c => mkApp (mkConst ``Pred.lt) (toExpr c)
  | .le c => mkApp (mkConst ``Pred.le) (toExpr c)
  | .gt c => mkApp (mkConst ``Pred.gt) (toExpr c)
  | .ge c => mkApp (mkConst ``Pred.ge) (toExpr c)
  | .mask m c => mkApp2 (mkConst ``Pred.mask) (toExpr m) (toExpr c)
  | .conj a b => mkApp2 (mkConst ``Pred.conj) (exprOf a) (exprOf b)
  | .disj a b => mkApp2 (mkConst ``Pred.disj) (exprOf a) (exprOf b)
  | .neg a => mkApp (mkConst ``Pred.neg) (exprOf a)

/-- The name of filter `i` of the program. -/
def nameOf (i : Nat) : Name := `LeanNative.Rules.Packed ++ Name.mkSimple s!"filter_{i}"

end LeanNative.Driver.FilterKernel
