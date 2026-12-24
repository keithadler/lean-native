import Lean

/-! K1's replay and source checks, without the unrelated rewrite rules. -/
open Lean Elab
namespace LeanNative.Driver.RuleEngine

def allowedAxioms : List Name := [``propext, ``Classical.choice, ``Quot.sound]

/-- Restrict the proposed source to ordinary safe definitions over toolchain imports. -/
def checkCone (sysroot : System.FilePath) (roots : List Expr) : CoreM (Option String) := do
  let env ← getEnv
  let lib := (← IO.FS.realPath (sysroot / "lib" / "lean")).toString ++ "/"
  for m in env.header.moduleNames do
    unless (← IO.FS.realPath (← findOLean m)).toString.startsWith lib do
      return some s!"non-toolchain import {m}"
  let mut seen : NameSet := {}
  let mut todo := roots.flatMap (·.getUsedConstants.toList)
  while true do
    let n :: rest := todo | break
    todo := rest
    if seen.contains n then continue
    seen := seen.insert n
    if (env.getModuleIdxFor? n).isSome then continue
    if (Compiler.getImplementedBy? env n).isSome || isExtern env n || hasInitAttr env n ||
        env.contains (Compiler.mkUnsafeRecName n) then return some s!"compiled override for {n}"
    let some c := env.find? n | return some s!"missing {n}"
    match c with
    | .defnInfo d =>
      if d.safety != .safe then return some s!"unsafe or partial {n}"
      todo := d.value.getUsedConstants.toList ++ todo
    | .thmInfo _ => pure ()
    | _ => return some s!"unsupported local constant {n}"
  return none

/-- Replay the local dependency cone and the new theorem over fresh imports. -/
def recheck (thms : Array Name) (libs : Array Import) (more : Array ConstantInfo) :
    CoreM Kernel.Environment := do
  let env ← getEnv
  let base ← importModules (env.header.imports ++ libs) {}
  let mut todo := thms.toList
  let mut news : Std.HashMap Name ConstantInfo := {}
  while true do
    let n :: rest := todo | break
    todo := rest
    if news.contains n then continue
    if base.contains n then
      if thms.contains n || (env.contains n && (env.getModuleIdxFor? n).isNone) then
        throwError "{n} is also a name of an imported library"
      continue
    let some c := (more.find? (·.name == n)).or (env.find? n) | throwError "{n} not found"
    if c.isUnsafe || c.isPartial then throwError "{n} is unsafe or partial"
    news := news.insert n c
    todo := c.getUsedConstantsAsSet.toList ++ (match c with | .inductInfo i => i.ctors ++ i.all | _ => []) ++ todo
  let r ← base.toKernelEnv.replay news
  for n in thms do
    unless (r.find? n).isSome do throwError "{n} was not checked"
  return r
end LeanNative.Driver.RuleEngine
