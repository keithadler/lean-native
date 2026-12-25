import Kernels.Example

/-! What the two results rest on. The build fails if they use an axiom beyond Lean's three. -/

open Lean in
run_cmd do
  for name in [``Kernels.Sum.correct, ``Kernels.Crc32c.correct, ``Kernels.Reaches.halts,
      ``Kernels.Call.satisfiable] do
    let used ← collectAxioms name
    logInfo m!"{name}: {used}"
    for ax in used do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{name} uses {ax}"
