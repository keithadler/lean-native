import Lean.Compiler.LCNF.Passes
import Lean.Compiler.LCNF.PassManager

/-!
# Programs that change the compiler

A `@[cpass]` installer can give a function other code than its definition, and every theorem of the driver is about the
definition. So neither the proved kernels nor the source rules may be used for a program that has one. What counts is
what is installed, in the file or in any module it imports, directly or not: stock Lean runs the installers of all
imported modules before it compiles the first function of the file. Lean itself has no such installer.
-/

open Lean Compiler.LCNF

namespace LeanNative.Driver.CompilerPasses

/-- The passes the driver itself adds while it elaborates the program (`Algorithm.frontend`). -/
def ours : List Name := [`e2ExplicitBorrow, `e2OwnStream]

/-- The registered installers with their modules; `none` is the program's own file. -/
def installers (env : Environment) : Array (Option Name × Name) := Id.run do
  let mut r := (passManagerExt.getState env).1.reverse.toArray.map ((none, ·))
  for m in env.header.moduleNames, i in [0:env.header.moduleNames.size] do
    r := r ++ (passManagerExt.getModuleEntries env i).map ((some m, ·))
  return r

/-- Is `found`, without the passes in `ours`, the list `own` of the toolchain? Compared by address: a pass is a function. -/
def unchanged (own found : Array Pass) : Bool :=
  let found := found.filter fun p => !ours.contains p.name
  own.size == found.size && (own.zip found).all fun (a, b) => unsafe ptrEq a b

/-- Why the compiled code of the program need not follow its definitions, if the program changes the compiler. The second
test finds a pass that was put into the state of the extension without being registered. -/
def changed? (env : Environment) : Option String :=
  if let some (m, n) := (installers env)[0]? then
    some s!"{n}, declared in {match m with | some m => s!"the module {m}" | none => "this file"}, installs a compiler pass"
  else
    let (a, b) := (builtinPassManager, (passManagerExt.getState env).2)
    if unchanged a.basePasses b.basePasses && unchanged a.monoPasses b.monoPasses &&
        unchanged a.monoPassesNoLambda b.monoPassesNoLambda && unchanged a.impurePasses b.impurePasses then none
    else some "the list of compiler passes is not the toolchain's"

end LeanNative.Driver.CompilerPasses
