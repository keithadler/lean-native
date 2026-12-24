import Lean
import Std.Data.HashMap

/-!
# Pure machine-word element functions (`LeanNative.Dataflow.ScalarFn`)

`reify` turns the elaborated body of an element function (`fun x : UInt32 => x * 3 + 1`) into a
small first-order tree, `toLean` rebuilds a Lean term from it, and `reifyChecked` accepts a tree
only when `isDefEq` or `simp` identifies the rebuilt term with the source. `Emit` prints a tree as
LLVM IR, scalar or vector.
-/

namespace LeanNative.Dataflow.ScalarFn

open Lean Meta

inductive Ty where
  | bool | u8 | u16 | u32 | u64
  deriving BEq, Hashable, Repr, Inhabited, DecidableEq

def Ty.bits : Ty → Nat
  | .bool => 1 | .u8 => 8 | .u16 => 16 | .u32 => 32 | .u64 => 64


def Ty.leanName : Ty → Name
  | .bool => ``Bool | .u8 => ``UInt8 | .u16 => ``UInt16 | .u32 => ``UInt32 | .u64 => ``UInt64

def Ty.expr (t : Ty) : Expr := mkConst t.leanName

def Ty.ofExpr? (e : Expr) : MetaM (Option Ty) := do
  let e ← whnfR e
  return [Ty.bool, .u8, .u16, .u32, .u64].find? fun t => e.isConstOf t.leanName

inductive BinOp where
  | add | sub | mul | div | mod | and | or | xor | shl | shr
  deriving BEq, Hashable, Repr, Inhabited

/-- Unsigned comparisons. -/
inductive CmpOp where
  | eq | lt | le
  deriving BEq, Hashable, Repr, Inhabited

inductive Fn where
  | var (i : Nat) (t : Ty)
  | lit (t : Ty) (n : Nat)
  | bin (op : BinOp) (t : Ty) (a b : Fn)
  | compl (t : Ty) (a : Fn)
  | cmp (op : CmpOp) (t : Ty) (a b : Fn)
  | cast (src dst : Ty) (a : Fn)
  | ite (t : Ty) (c a b : Fn)
  deriving BEq, Hashable, Repr, Inhabited

namespace Fn

def ty : Fn → Ty
  | .var _ t | .lit t _ | .bin _ t _ _ | .compl t _ | .cast _ t _ | .ite t _ _ _ => t
  | .cmp .. => .bool

def size : Fn → Nat
  | .var .. | .lit .. => 1
  | .compl _ a | .cast _ _ a => a.size + 1
  | .bin _ _ a b | .cmp _ _ a b => a.size + b.size + 1
  | .ite _ c a b => c.size + a.size + b.size + 1

def not (a : Fn) : Fn := .bin .xor .bool a (.lit .bool 1)

/-- Replace variable `i` by `s`. -/
def subst (i : Nat) (s : Fn) : Fn → Fn
  | .var j t => if i == j then s else .var j t
  | .lit t n => .lit t n
  | .bin op t a b => .bin op t (subst i s a) (subst i s b)
  | .compl t a => .compl t (subst i s a)
  | .cmp op t a b => .cmp op t (subst i s a) (subst i s b)
  | .cast x y a => .cast x y (subst i s a)
  | .ite t c a b => .ite t (subst i s c) (subst i s a) (subst i s b)

end Fn

/-- Trees above this size are not reified: `let` and helper bodies are substituted. -/
def maxSize : Nat := 400

private def castFn? (n : Name) : Option (Ty × Ty) :=
  let tys := [Ty.u8, .u16, .u32, .u64]
  tys.findSome? fun a => tys.findSome? fun b =>
    if a != b && n == a.leanName ++ .mkSimple s!"to{b.leanName}" then some (a, b) else none

private def isLocalOrGlue (n : Name) : MetaM Bool := do
  return n == ``Function.comp || n == ``id || ((← getEnv).getModuleIdxFor? n).isNone

private def tyOf (e : Expr) : OptionT MetaM Ty := OptionT.mk (Ty.ofExpr? e)

mutual
partial def reify (vars : Array Expr) (e : Expr) : OptionT MetaM Fn := do
  let e := e.consumeMData
  if let some i := vars.findIdx? (· == e) then
    let t ← tyOf (← inferType e)
    return .var i t
  let bin (op : BinOp) (t a b : Expr) : OptionT MetaM Fn := do
    let t ← tyOf t
    guard (t != .bool)
    return .bin op t (← reify vars a) (← reify vars b)
  let cmp (op : CmpOp) (t a b : Expr) : OptionT MetaM Fn := do
    let t ← tyOf t
    guard (t != .bool || op == .eq)
    return .cmp op t (← reify vars a) (← reify vars b)
  match e.getAppFnArgs with
  | (``HAdd.hAdd, #[_, _, t, _, a, b]) => bin .add t a b
  | (``HSub.hSub, #[_, _, t, _, a, b]) => bin .sub t a b
  | (``HMul.hMul, #[_, _, t, _, a, b]) => bin .mul t a b
  | (``HDiv.hDiv, #[_, _, t, _, a, b]) => bin .div t a b
  | (``HMod.hMod, #[_, _, t, _, a, b]) => bin .mod t a b
  | (``HAnd.hAnd, #[_, _, t, _, a, b]) => bin .and t a b
  | (``HOr.hOr, #[_, _, t, _, a, b]) => bin .or t a b
  | (``HXor.hXor, #[_, _, t, _, a, b]) => bin .xor t a b
  | (``HShiftLeft.hShiftLeft, #[_, _, t, _, a, b]) => bin .shl t a b
  | (``HShiftRight.hShiftRight, #[_, _, t, _, a, b]) => bin .shr t a b
  | (``Complement.complement, #[t, _, a]) =>
    let t ← tyOf t
    guard (t != .bool)
    return .compl t (← reify vars a)
  | (``BEq.beq, #[t, _, a, b]) => cmp .eq t a b
  | (``bne, #[t, _, a, b]) => return (← cmp .eq t a b).not
  | (``Decidable.decide, #[p, _]) => reifyProp vars p
  | (``Bool.true, #[]) => return .lit .bool 1
  | (``Bool.false, #[]) => return .lit .bool 0
  | (``Bool.not, #[a]) => return (← reify vars a).not
  | (``Bool.and, #[a, b]) => return .bin .and .bool (← reify vars a) (← reify vars b)
  | (``Bool.or, #[a, b]) => return .bin .or .bool (← reify vars a) (← reify vars b)
  | (``ite, #[t, c, _, a, b]) =>
    let t ← tyOf t
    return .ite t (← reifyProp vars c) (← reify vars a) (← reify vars b)
  | (``OfNat.ofNat, #[t, n, _]) =>
    let t ← tyOf t
    let some n := n.rawNatLit? | failure
    guard (t != .bool)
    return .lit t (n % 2 ^ t.bits)
  | (f, args) =>
    if let some (a, b) := castFn? f then
      if h : args.size = 1 then return .cast a b (← reify vars args[0])
    let e' ← whnfCore e
    if e' != e then return ← reify vars e'
    guard (← isLocalOrGlue f)
    let some e' ← delta? e | failure
    reify vars e'.headBeta

partial def reifyProp (vars : Array Expr) (p : Expr) : OptionT MetaM Fn := do
  let cmp (op : CmpOp) (t a b : Expr) : OptionT MetaM Fn := do
    let t ← tyOf t
    guard (t != .bool || op == .eq)
    return .cmp op t (← reify vars a) (← reify vars b)
  match p.consumeMData.getAppFnArgs with
  | (``Eq, #[_, a, .const ``Bool.true _]) => reify vars a
  | (``Eq, #[_, a, .const ``Bool.false _]) => return (← reify vars a).not
  | (``Eq, #[t, a, b]) => cmp .eq t a b
  | (``Ne, #[t, a, b]) => return (← cmp .eq t a b).not
  | (``LT.lt, #[t, _, a, b]) => cmp .lt t a b
  | (``LE.le, #[t, _, a, b]) => cmp .le t a b
  | (``GT.gt, #[t, _, a, b]) => cmp .lt t b a
  | (``GE.ge, #[t, _, a, b]) => cmp .le t b a
  | (``Not, #[a]) => return (← reifyProp vars a).not
  | (``And, #[a, b]) => return .bin .and .bool (← reifyProp vars a) (← reifyProp vars b)
  | (``Or, #[a, b]) => return .bin .or .bool (← reifyProp vars a) (← reifyProp vars b)
  | _ => failure
end

/-- The Lean term denoted by a tree. -/
partial def toLean (vars : Array Expr) : Fn → MetaM Expr
  | .var i _ => return vars[i]!
  | .lit .bool n => return mkConst (if n == 1 then ``Bool.true else ``Bool.false)
  | .lit t n => mkNumeral t.expr n
  | .bin .xor .bool a (.lit .bool 1) => return mkApp (mkConst ``Bool.not) (← toLean vars a)
  | .bin op .bool a b => do
    let f := match op with | .and => ``Bool.and | .or => ``Bool.or | _ => ``Bool.xor
    return mkApp2 (mkConst f) (← toLean vars a) (← toLean vars b)
  | .bin op _ a b => do
    let f := match op with
      | .add => ``HAdd.hAdd | .sub => ``HSub.hSub | .mul => ``HMul.hMul | .div => ``HDiv.hDiv
      | .mod => ``HMod.hMod | .and => ``HAnd.hAnd | .or => ``HOr.hOr | .xor => ``HXor.hXor
      | .shl => ``HShiftLeft.hShiftLeft | .shr => ``HShiftRight.hShiftRight
    mkAppM f #[← toLean vars a, ← toLean vars b]
  | .compl _ a => do mkAppM ``Complement.complement #[← toLean vars a]
  | .cmp .eq _ a b => do mkDecide (← mkEq (← toLean vars a) (← toLean vars b))
  | .cmp .lt _ a b => do mkDecide (← mkAppM ``LT.lt #[← toLean vars a, ← toLean vars b])
  | .cmp .le _ a b => do mkDecide (← mkAppM ``LE.le #[← toLean vars a, ← toLean vars b])
  | .cast a b x => return mkApp (mkConst (a.leanName ++ .mkSimple s!"to{b.leanName}")) (← toLean vars x)
  | .ite _ c a b => do
    mkAppM ``ite #[← mkEq (← toLean vars c) (mkConst ``Bool.true), ← toLean vars a, ← toLean vars b]

/-- Every constant of `e` comes from Lean's core library. An instance the program or a dependency
    declares for `+`, `<` or a numeral on a machine word must not be mistaken for the core one. -/
def onlyCore (e : Expr) : MetaM Bool := do
  let env ← getEnv
  return e.getUsedConstants.all fun c => match env.getModuleIdxFor? c with
    | some i => (env.header.moduleNames[i.toNat]!).getRoot == `Init
    | none => false

/-- `reify`, accepted only if the tree's Lean term is identified with `e` by `isDefEq` or `simp`. -/
def reifyChecked (vars : Array Expr) (e : Expr) : MetaM (Option Fn) := 
  tryCatchRuntimeEx (withCurrHeartbeats check) fun _ => return none
where check : MetaM (Option Fn) := do
  let some f ← (reify vars e).run | return none
  if f.size > maxSize then return none
  let e' ← toLean vars f
  unless ← onlyCore e' do return none
  if ← withNewMCtxDepth (isDefEq e e') then return some f
  let goal ← mkFreshExprMVar (← mkEq e e')
  let ctx ← Simp.mkContext (simpTheorems := #[← getSimpTheorems]) (congrTheorems := ← getSimpCongrTheorems)
  let (r?, _) ← simpGoal goal.mvarId! ctx
  return if r?.isNone then some f else none

end LeanNative.Dataflow.ScalarFn
