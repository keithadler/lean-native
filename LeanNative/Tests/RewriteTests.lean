import LeanNative.Rewrite.Engine
import LeanNative.Tests.RewritePrograms

/-!
# Which programs the automatic rewrites accept

Every accepted program gets a kernel-checked equation with its original and only standard axioms;
every lookalike is left alone.
-/

namespace LeanNative.Tests.RewriteTests
open Lean Meta Elab LeanNative.Rewrite.Engine

/-- Run the rewriter on `n`; it must apply exactly `want` rules. -/
def expect (n : Name) (want : Nat) : MetaM Unit := do
  let used ← optimizeDecl n
  unless used.size == want do throwError "{n}: expected {want} rewrites, got {used}"
  if want == 0 then
    if (← getEnv).contains (n ++ `lean_native) then throwError "{n}: refused but still changed"
  else
    let thm := n ++ `lean_native_eq
    let ty := (← getConstInfo thm).type
    unless ← isDefEq ty (← mkEq (mkConst n) (mkConst (n ++ `lean_native))) do throwError "{thm}: unexpected statement {ty}"
    for a in ← collectAxioms thm do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains a do throwError "{thm} uses axiom {a}"

run_meta do
  for n in [`divisorCount, `divisorCubesXor, `salsa8, `pad8, `peak, `bestRun, `gram, `cross] do
    expect (`RewritePrograms ++ n) 1
  for n in [`divisorDigits, `residueOne, `chained, `wrapping, `late, `floats, `alternating] do
    expect (`RewritePrograms ++ n) 0

end LeanNative.Tests.RewriteTests
