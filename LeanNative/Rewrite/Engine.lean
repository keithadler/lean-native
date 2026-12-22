import Lean
import LeanNative.Rewrite.Side
import LeanNative.Rewrite.KeystreamRule
import LeanNative.Rewrite.MaxSubarrayRule
import LeanNative.Rewrite.ContractRule

/-!
# Automatic algorithm rewrites

After each definition of the user's file is elaborated, `optimizeDecl` looks for terms that match
an algorithm theorem from `LeanNative.Rewrite`, states the theorem's side conditions for that
program, and tries to prove them. On success it adds a new definition together with a
kernel-checked proof that it equals the original, and tells Lean's compiler to use it from then
on. On failure the program is compiled as written.

Nothing here is trusted: the kernel checks `original = optimized` for every rewritten program.
-/

namespace LeanNative.Rewrite.Engine
open Lean Meta

/-- `fun i _ a => body` as `fun i a => body`, if the bound proof is unused. -/
def dropIndexProof? (f : Expr) : MetaM (Option Expr) :=
  lambdaBoundedTelescope f 3 fun xs body => do
    if xs.size != 3 || body.containsFVar xs[1]!.fvarId! then return none
    return some (← mkLambdaFVars #[xs[0]!, xs[2]!] body)

/-- `Nat.fold n.toNat step init`, where `step` does nothing off the divisors of `n`. -/
def divisorFold : Rule where
  name := "fold over divisors: search up to √n, in SIMD, on all threads"
  apply e := do
    let_expr Nat.fold α n f a := e | return none
    let_expr UInt64.toNat w := n | return none
    let some g ← dropIndexProof? f | return none
    unless (g.find? fun t => t.isConstOf ``HMod.hMod || t.isConstOf ``Dvd.dvd).isSome do return none
    let thm ← mkAppOptM ``fold_small_divisors #[α, w, g, a]
    let .forallE _ skip _ _ ← instantiateForall (← inferType thm) #[] | return none
    let hs ← prove (← Core.betaReduce skip) `(tactic| divisor_skip)
    let .forallE _ comm _ _ ← inferType (mkApp thm hs) | return none
    let hc ← prove (← Core.betaReduce comm) `(tactic| steps_commute)
    let pf := mkApp2 thm hs hc
    let some (_, _, rhs) := (← inferType pf).eq? | return none
    let kernel ← withLocalDeclD `n (mkConst ``UInt64) fun n => do
      addKernel (← mkLambdaFVars #[n] (mkApp (mkConst ``smallDivisors) n))
        fun sym => s!"#include \"ln_divisors.h\"\nLN_SMALL_DIVISORS({sym})\n"
    let rhs := rhs.replace fun t => if t.isConstOf ``smallDivisors then some kernel else none
    return some { expr := rhs, proof? := ← mkAuxTheorem (← mkEq e rhs) pf }

def rules : List Rule := [divisorFold, keystream, maxSubarray, contraction]

initialize registerTraceClass `lean_native.rewrite

/-- First rule that matches `e`. A rule that fails is a refusal, not an error. -/
def tryRules (log : IO.Ref (Array String)) (e : Expr) : MetaM (Option Simp.Result) := do
  if e.hasLooseBVars then return none
  for r in rules do
    let s ← saveState
    try
      if let some res ← withDefault (r.apply e) then
        log.modify (·.push r.name)
        return some res
      s.restore
    catch ex =>
      s.restore
      trace[lean_native.rewrite] "{r.name} refused: {ex.toMessageData}"
  return none

/-- Rewrite every matching subterm of `e`. -/
def rewriteExpr (e : Expr) : MetaM (Simp.Result × Array String) := do
  let log ← IO.mkRef #[]
  let ctx ← Simp.mkContext
    (config := { zeta := false, beta := false, eta := false, iota := false, proj := false, ground := false, failIfUnchanged := false })
  let pre (e : Expr) : SimpM Simp.Step := do
    match ← tryRules log e with
    | some r => return .done r
    | none => return .continue
  let (r, _) ← Simp.mainCore e ctx (methods := { pre })
  return (r, ← log.get)

/-- Rewrite `declName` if possible. Returns the names of the applied rules. -/
def optimizeDecl (declName : Name) : MetaM (Array String) :=
  -- a rule is refused when the kernel rejects its proof, so wait for the kernel
  withOptions (Elab.async.set · false) do
  let some (.defnInfo d) := (← getEnv).find? declName | return #[]
  if d.safety != .safe then return #[]
  let (r, used) ← rewriteExpr d.value
  if used.isEmpty then return #[]
  let some pf := r.proof? | return #[]
  let fast := declName ++ `lean_native
  let thm := declName ++ `lean_native_eq
  let us := d.levelParams.map mkLevelParam
  addDecl <| .defnDecl { d with name := fast, value := r.expr, all := [fast], hints := .abbrev }
  let ty ← mkEq (mkConst declName us) (mkConst fast us)
  addDecl <| .thmDecl { name := thm, levelParams := d.levelParams, type := ty, value := ← mkExpectedTypeHint pf ty }
  Compiler.CSimp.ext.add { fromDeclName := declName, toDeclName := fast, thmName := thm }
  compileDecl (.defnDecl { d with name := fast, value := r.expr, all := [fast], hints := .abbrev })
  return used

end LeanNative.Rewrite.Engine
