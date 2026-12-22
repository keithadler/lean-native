import LeanNative.Rewrite.Kernel
import LeanNative.Rewrite.MaxSubarray

/-! # Recognizing the all-starts, all-ends maximum subarray loop -/

namespace LeanNative.Rewrite.Engine
open Lean Meta

/-- Prove `goal` with the tactic `tac`, or fail. -/
def prove (goal : Expr) (tac : MetaM Syntax) : MetaM Expr := do
  let mvar ← mkFreshExprSyntheticOpaqueMVar goal
  let (rest, _) ← Elab.runTactic mvar.mvarId! (← tac)
  unless rest.isEmpty do throwError "side condition not proved: {goal}"
  let pf ← instantiateMVars mvar
  if pf.hasSorry || pf.hasExprMVar then throwError "side condition not proved: {goal}"
  return pf

/-- Element types small enough that no sum of fewer than 2^30 of them overflows `Int64`:
conversion, its bound, and the C type. -/
def smallInt? : Expr → Option (Name × Name × String)
  | .const ``Int32 _ => some (``Int32.toInt64, ``MaxSubarray.bound_int32, "i32")
  | .const ``Int16 _ => some (``Int16.toInt64, ``MaxSubarray.bound_int16, "int16_t")
  | .const ``Int8 _ => some (``Int8.toInt64, ``MaxSubarray.bound_int8, "int8_t")
  | _ => none

def maxSubarray : Rule where
  name := "maximum subarray: one linear pass, in SIMD, on all threads"
  apply e := do
    let_expr Nat.fold α n f init := e | return none
    let int64 := mkConst ``Int64
    unless α.isConstOf ``Int64 do return none
    let_expr Array.size β a := n | return none
    let some (g, call) ← lambdaBoundedTelescope f 3 fun xs body => do
        let #[i, _, b] := xs | return none
        let body := body.consumeMData
        let some g := body.getAppFn.constName? | return none
        let args := body.getAppArgs
        let some ki := args.idxOf? i | return none
        let some kb := args.idxOf? b | return none
        for ks in [0:args.size] do
          if ks != ki && ks != kb && !args[ks]!.hasAnyFVar (xs.map (·.fvarId!)).contains then
            if ← isDefEq (← inferType args[ks]!) int64 then
              if ← isDefEq args[ks]! (← mkNumeral int64 0) then
                let call ← withLocalDeclD `s int64 fun s => mkLambdaFVars #[i, s, b] (mkAppN (mkConst g body.getAppFn.constLevels!) (args.set! ks s))
                unless call.hasAnyFVar (xs.map (·.fvarId!)).contains do return some (g, call)
        return none
      | return none
    let some (conv, bound, cty) := smallInt? (← whnfR β)
      | throwError "sums of {β} may overflow, and then the linear pass gives another result"
    let hyp (thm : Expr) : MetaM Expr := do
      let .forallE _ t _ _ ← whnfCore (← inferType thm) | throwError "unexpected theorem shape"
      Core.betaReduce t
    let thm ← mkAppOptM ``MaxSubarray.max_subarray_guarded #[β, a, mkConst conv, mkConst bound, call]
    let g := mkIdent g
    let thm := mkApp thm (← prove (← hyp thm) `(tactic| max_step $g))
    let thm := mkApp thm (← prove (← hyp thm) `(tactic| max_stop $g))
    let kernel ← withLocalDeclD `a (markBorrowed (mkApp (mkConst ``Array [0]) β)) fun a => withLocalDeclD `init int64 fun init => do
      let .forallE _ small _ _ ← whnfCore (← inferType (← mkAppM ``MaxSubarray.best #[mkConst conv, a, init])) | throwError "unexpected kernel shape"
      withLocalDeclD `small small fun h => do
        addKernel (← mkLambdaFVars #[a, init, h] (← mkAppM ``MaxSubarray.best #[mkConst conv, a, init, h]))
          fun sym => s!"#include \"ln_max_subarray.h\"\nLN_MAX_SUBARRAY({sym}, {cty})\n"
    let small ← mkAppM ``LT.lt #[n, ← mkAppM ``HPow.hPow #[mkNatLit 2, mkNatLit 30]]
    let fast ← withLocalDeclD `h small fun h => mkLambdaFVars #[h] (mkApp3 kernel a init h)
    let slow ← withLocalDeclD `h (mkNot small) fun h => mkLambdaFVars #[h] e
    let rhs ← mkAppOptM ``dite #[int64, small, none, fast, slow]
    return some { expr := rhs, proof? := ← mkAuxTheorem (← mkEq e rhs) (mkApp thm init) }

end LeanNative.Rewrite.Engine
