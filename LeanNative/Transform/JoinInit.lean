import LeanNative.Transform.FoldScalarInit

namespace LeanNative.Transform.JoinInit
open LeanNative.IR LeanNative.IR.LNIR0 FoldScalarInit

/-- One complete byte setter, with the same checks as `FoldScalarInit.collect`.
The caller supplies the field offset independently of the execution order. -/
def step (ds : List Decl) (ts : Facts) (d : VarId) (pos : Nat) (bound : List VarId)
    (z : VarId) (s : ScalarTy) : Code → Option (VarId × List VarId × Code)
  | .letLit i (.scalar .i32) (.word .i32 off) (.call r .unit fn [a,b,x] k) =>
    if a = d ∧ b = i ∧ i ≠ d ∧ r ≠ d ∧ x ≠ i ∧ x ∉ bound ∧ i ∉ bound ∧ r ∉ bound ∧
        shim s = some fn ∧ ds.find? (·.name == fn) = none ∧
        (ScalarTy.i32.clamp off).toNat = pos ∧ off.toNat = pos ∧
        pos % s.byteSize = 0 ∧ safeStep ts z i r x s k then
      some (x, r::i::bound, k)
    else none
  | _ => none

def isJump (d : VarId) (j : JoinPointId) : Code → Bool
  | .jmp i [x] => i == j && x == d
  | _ => false

private def startsAtZero : Code → Bool
  | .letLit _ _ (.word _ off) _ => off.toNat == 0
  | _ => false

/-- At a scalar join edge, accept an immediate jump or exactly two setters
in either order. Only the object crosses the edge. -/
def sources (ds : List Decl) (ts : Facts) (d : VarId) (j : JoinPointId)
    (ss : Slots) (k : Code) : Option Slots :=
  if isJump d j k then some ss else
  match ss with
  | [(z,s),(u,t)] =>
    if startsAtZero k then do
      let (x, bound, rest) ← step ds ts d 0 [d] z s k
      let (y, _, last) ← step ds ts d s.byteSize bound u t rest
      if isJump d j last then some [(x,s),(y,t)] else none
    else do
      let (y, bound, rest) ← step ds ts d s.byteSize [d] u t k
      let (x, _, last) ← step ds ts d 0 bound z s rest
      if isJump d j last then some [(x,s),(y,t)] else none
  | _ => none

end LeanNative.Transform.JoinInit
