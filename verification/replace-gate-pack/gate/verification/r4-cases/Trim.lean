import Lean.Environment
open Lean
/-- Trim in out drop...: writes the module without the listed declarations. -/
def main (a : List String) : IO Unit := do
  let i :: o :: drop := a | throw (IO.userError "usage")
  let (d, _) ← readModuleData i
  let keep := d.constants.filter fun c => !drop.contains c.name.toString
  unless keep.size + drop.length == d.constants.size do throw (IO.userError "name not found")
  if drop.isEmpty then IO.println (d.constNames.filter fun n => (n.toString.splitOn "rec").length > 1)
  let names := keep.map (·.name)
  -- Lean 4.37 `import` reads the index, not the arrays; `writeModule` derives it the same way.
  saveModuleData o (System.FilePath.mk i).fileStem.get!.toName
    { d with constants := keep, constNames := names, constTrie? := some (.ofArrays names keep) }
