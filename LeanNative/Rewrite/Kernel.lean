import Lean

/-!
# Generated kernels

A kernel is a Lean definition whose compiled code is C printed by `Rewrite.Emit`. The definition is
what theorems talk about; that the C computes it is trusted.
-/

namespace LeanNative.Rewrite.Engine
open Lean Meta

/-- A rewrite takes a term and returns an equal, faster one with its proof. -/
structure Rule where
  name : String
  apply : Expr → MetaM (Option Simp.Result)

/-- C source of the kernels generated so far. -/
initialize kernelExt : EnvExtension (Array String) ← registerEnvExtension (pure #[])

/-- Add `value` as a definition implemented by the C function that `emit` prints. -/
def addKernel (value : Expr) (emit : String → String) : MetaM Expr := do
  let name ← mkAuxDeclName `_kernel
  let sym := s!"ln_kernel_{(kernelExt.getState (← getEnv)).size}"
  let decl := { name, levelParams := [], type := ← inferType value, value, hints := .abbrev, safety := .safe }
  addDecl (.defnDecl decl)
  let stx ← `(attr| extern $(quote sym):str)
  let attr ← ofExcept <| getAttributeImpl (← getEnv) `extern
  attr.add name stx.raw .global
  compileDecl (.defnDecl decl)
  modifyEnv fun env => kernelExt.modifyState env (·.push (emit sym))
  return mkConst name

end LeanNative.Rewrite.Engine
