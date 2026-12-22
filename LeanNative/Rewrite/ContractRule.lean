import LeanNative.Rewrite.MaxSubarrayRule
import LeanNative.Rewrite.Contract

/-! # Recognizing matrix-style triple loops -/

namespace LeanNative.Rewrite.Engine
open Lean Meta

/-- A `Nat.fold` whose step ignores the bound proof: count, start value and step `fun i acc => _`. -/
def simpleFold? (e : Expr) : MetaM (Option (Expr × Expr × Expr)) := do
  let_expr Nat.fold _ n f a := e.consumeMData | return none
  lambdaBoundedTelescope f 3 fun xs body => do
    if xs.size != 3 || body.containsFVar xs[1]!.fvarId! then return none
    return some (n, a, ← mkLambdaFVars #[xs[0]!, xs[2]!] (← Core.betaReduce (← zetaReduce body)))

/-- The factor of variable `v` in `e`, a sum of products; `none` when it does not occur. Terms
without `v` are ignored: the proof that follows catches what this misses. -/
partial def stride? (v : Expr) (e : Expr) : MetaM (Option Expr) := do
  if !e.containsFVar v.fvarId! then return none
  if e == v then return some (mkNatLit 1)
  match_expr e with
  | HAdd.hAdd _ _ _ _ x y => return (← stride? v x) <|> (← stride? v y)
  | HMul.hMul _ _ _ _ x y =>
    match ← stride? v x, ← stride? v y with
    | some s, none => if s == mkNatLit 1 then return some y else return some (← mkAppM ``HMul.hMul #[s, y])
    | none, some s => if s == mkNatLit 1 then return some x else return some (← mkAppM ``HMul.hMul #[s, x])
    | _, _ => throwError "index is not linear: {e}"
  | _ => throwError "index is not linear: {e}"

def contraction : Rule where
  name := "matrix product: tiled, in SIMD, on all threads, or on the GPU"
  apply e := do
    let_expr Nat.fold α _ _ _ := e | return none
    let_expr Array β := α | return none
    let some (I, init, fi) ← simpleFold? e | return none
    lambdaBoundedTelescope fi 2 fun xi bi => do
    let some (J, oi, fj) ← simpleFold? bi | return none
    if xi.size != 2 || oi != xi[1]! then return none
    lambdaBoundedTelescope fj 2 fun xj bj => do
    let_expr Array.push _ oj entry := bj | return none
    if xj.size != 2 || oj != xj[1]! then return none
    let some (K, zero, fk) ← simpleFold? entry | return none
    lambdaBoundedTelescope fk 2 fun xk bk => do
    if xk.size != 2 then return none
    let uint32 := mkConst ``UInt32
    unless (← whnfR β) == uint32 do throwError "sums of {β} may not be reordered"
    unless ← isDefEq zero (← mkNumeral uint32 0) do return none
    let (i, j, k) := (xi[0]!, xj[0]!, xk[0]!)
    let vars := #[i, j, k, xi[1]!, xj[1]!, xk[1]!].map (·.fvarId!)
    if #[I, J, K, init].any (·.hasAnyFVar vars.contains) then return none
    -- the two operands: one indexed by i and k, the other by k and j
    let mut reads : Array (Expr × Expr) := #[]
    let mut todo := #[bk]
    while h : todo.size > 0 do
      let t := todo.back
      todo := todo.pop
      if t.isAppOf ``getElem! then
        let args := t.getAppArgs
        if let some p := args.findIdx? (·.hasAnyFVar vars.contains) then
          if p > 0 then reads := reads.push (args[p - 1]!, args[p]!)
      else if let .app f x := t then todo := (todo.push f).push x
    let some (a, ia) := reads.find? fun r => r.2.containsFVar i.fvarId! | return none
    let some (b, ib) := reads.find? fun r => r.2.containsFVar j.fvarId! | return none
    if reads.size != 2 || a.hasAnyFVar vars.contains || b.hasAnyFVar vars.contains then return none
    let some ra ← stride? i ia | return none
    let some ca ← stride? k ia | return none
    let some rb ← stride? k ib | return none
    let some cb ← stride? j ib | return none
    if #[ra, ca, rb, cb].any (·.hasAnyFVar vars.contains) then return none
    let nats := #[I, J, K, ra, ca, rb, cb]
    let hyp (thm : Expr) : MetaM Expr := do
      let .forallE _ t _ _ ← whnfCore (← inferType thm) | throwError "unexpected theorem shape"
      Core.betaReduce t
    let empty ← mkAppOptM ``Array.empty #[uint32]
    let empty ← mkAppM ``List.toArray #[← mkAppOptM ``List.nil #[uint32]] <|> pure empty
    let hinit ← mkAuxTheorem (← mkEq init empty) (← mkEqRefl empty)
    let thm := mkAppN (mkConst ``Contract.contract_rewrite) (nats ++ #[a, b, init, hinit, ← mkLambdaFVars #[i, j, k, xk[1]!] bk])
    check thm
    let thm := mkApp thm (← prove (← hyp thm) `(tactic| contract_step))
    let nat := mkConst ``Nat
    let arr := markBorrowed (← mkAppM ``Array #[uint32])
    let decls := (#["I", "J", "K", "ra", "ca", "rb", "cb"].map fun n => (Name.mkSimple n, nat)) ++ #[(`a, arr), (`b, arr)]
    let kernel ← withLocalDeclsDND decls fun xs => do
      let size := mkApp2 (mkConst ``Array.size [0]) uint32
      let fits ← mkEq (mkApp3 (mkConst ``Contract.Shape.fits) (mkAppN (mkConst ``Contract.Shape.mk) xs[0:7]) (size xs[7]!) (size xs[8]!)) (mkConst ``true)
      withLocalDeclD `h fits fun h => do
        addKernel (← mkLambdaFVars (xs.push h) (mkAppN (mkConst ``Contract.contract) xs))
          fun sym => s!"#include \"ln_contract.h\"\nLN_CONTRACT({sym})\n"
    let call := mkAppN kernel (nats ++ #[a, b])
    let .forallE _ fits _ _ ← whnfCore (← inferType call) | throwError "unexpected kernel shape"
    let fast ← withLocalDeclD `h fits fun h => mkLambdaFVars #[h] (mkApp call h)
    let slow ← withLocalDeclD `h (mkNot fits) fun h => mkLambdaFVars #[h] e
    let rhs ← mkAppOptM ``dite #[α, fits, none, fast, slow]
    return some { expr := rhs, proof? := ← mkAuxTheorem (← mkEq e rhs) thm }

end LeanNative.Rewrite.Engine
