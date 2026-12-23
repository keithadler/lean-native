/-! # Kernel terms for parallel folds and maps

The recogniser turns an elaborated definition into these terms; `Emit` turns them into LNIR0.
No correctness theorem is stated here. -/
namespace LeanNative.Par

inductive Ty where
  | u8 | u32 | u64 | nat | bool
  deriving Repr, DecidableEq, Inhabited, BEq

inductive BinOp where
  | add | sub | mul | div | mod | and | or | xor | shl | shr
  deriving Repr, DecidableEq, Inhabited, BEq

inductive CmpOp where
  | eq | lt | le
  deriving Repr, DecidableEq, Inhabited, BEq

/-- An array held by a parameter, directly or in an object field of a structure parameter. -/
structure ArrRef where
  param : Nat
  field : Option Nat := none
  bytes : Bool := false
  deriving Repr, DecidableEq, Inhabited, BEq

inductive Exp where
  | lit (t : Ty) (v : Nat)
  | var (t : Ty) (id : Nat)
  | size (a : ArrRef)
  /-- `a[i]`. `bang` marks `a[i]!`, whose bounds must be established by a run-time guard. -/
  | read (a : ArrRef) (t : Ty) (i : Exp) (bang : Bool)
  | bin (op : BinOp) (t : Ty) (a b : Exp)
  | cmp (op : CmpOp) (t : Ty) (a b : Exp)
  | not (a : Exp)
  | ite (t : Ty) (c a b : Exp)
  | cast (src dst : Ty) (a : Exp)
  | letE (id : Nat) (v body : Exp)
  | loop (t : Ty) (count : Exp) (idx acc : Nat) (init body : Exp)
  /-- First index below `count` satisfying `pred`, else `count`. -/
  | find (count : Exp) (idx : Nat) (pred : Exp)
  /-- First index of the sorted array `a` whose key is at least `q`, else its size. -/
  | lowerBound (a : ArrRef) (q : Exp)
  deriving Repr, Inhabited, BEq

inductive PKind where
  | u64 | nat | array | bytes | struct
  deriving Repr, DecidableEq, Inhabited, BEq

inductive Outer where
  /-- `acc ⊕ body i` for `i < count`, started at the identity of `op`. -/
  | reduce (op : BinOp) (t : Ty) (count : Exp) (idx : Nat) (body : Exp)
  /-- A `UInt32` array whose slot `i * m + j` is `body i j`. -/
  | build (count : Exp) (idx : Nat) (inner : Option (Exp × Nat)) (body : Exp)
  deriving Repr, Inhabited, BEq

structure Plan where
  params : List PKind
  outer : Outer
  deriving Repr, Inhabited, BEq

def Exp.children : Exp → List Exp
  | .lit .. | .var .. | .size .. => []
  | .read _ _ i _ => [i]
  | .bin _ _ a b | .cmp _ _ a b => [a, b]
  | .not a => [a]
  | .ite _ c a b => [c, a, b]
  | .cast _ _ a => [a]
  | .letE _ v b => [v, b]
  | .loop _ n _ _ z b => [n, z, b]
  | .find n _ p => [n, p]
  | .lowerBound _ q => [q]

/-- No memory access and no loop: safe to evaluate on both sides of a `select`. -/
partial def Exp.pure : Exp → Bool
  | .read .. | .loop .. | .find .. | .lowerBound .. => false
  | e => e.children.all Exp.pure

end LeanNative.Par
