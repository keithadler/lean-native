import Kernels.Example
import Kernels.VecExample
import Kernels.CompactExample

/-! What the results rest on. The build fails if they use an axiom beyond Lean's three. -/

open Lean in
run_cmd do
  for name in [``Kernels.Sum.correct, ``Kernels.Crc32c.correct, ``Kernels.Reaches.halts,
      ``Kernels.Call.satisfiable, ``Kernels.AddConst.correct, ``Kernels.AddConst.memory,
      ``Kernels.AddConst.satisfiable, ``Kernels.Vec.Reaches.halts, ``Kernels.Vec.Halts.total,
      ``Kernels.Vec.load_rule, ``Kernels.Vec.store_rule, ``Kernels.Vec.loadReg_rule,
      ``Kernels.Vec.storeReg_rule, ``Kernels.Vec.broadcastGpr_rule, ``Kernels.Vec.binary_rule,
      ``Kernels.Vec.vzeroupper_rule, ``Kernels.Vec.compare_rule, ``Kernels.Vec.compress_rule,
      ``Kernels.Vec.kmovToGpr_rule, ``Kernels.popcnt32_rule, ``Kernels.leaWords_rule,
      ``Kernels.Compact.step, ``Kernels.Compact.correct, ``Kernels.Compact.memory,
      ``Kernels.Compact.satisfiable] do
    let used ← collectAxioms name
    logInfo m!"{name}: {used}"
    for ax in used do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{name} uses {ax}"
