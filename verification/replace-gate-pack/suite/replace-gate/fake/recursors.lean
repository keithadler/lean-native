/- The rules A4.1 and A6.1 of `naive_gate.py` alone, with one way to get it wrong chosen by the first argument. -/
import Lean.Environment
open Lean

unsafe def main (args : List String) : IO UInt32 := do
  let fault :: top :: mods := args | return 2
  initSearchPath (← findSysroot)
  let tops := (top.splitOn ",").toArray.map fun m => ({ module := m.toName } : Import)
  let env ← importModules tops {} (trustLevel := 1024)
  let mut todo := [`t]
  let mut seen : NameSet := {}
  while !todo.isEmpty do
    let n := todo.head!
    todo := todo.tail!
    if seen.contains n then continue
    seen := seen.insert n
    if let some c := env.find? n then
      let more := match c with
        | .inductInfo v => v.ctors
        | .ctorInfo v => [v.induct]
        | _ => []
      todo := more ++ c.type.getUsedConstants.toList
        ++ ((c.value? true).map (·.getUsedConstants.toList)).getD [] ++ todo
  let files ← mods.mapM fun m => return (← readModuleData (← findOLean m.toName)).1
  let anywhere := files.flatMap (·.constNames.toList)
  for d in files do
    for c in d.constants do
      let .inductInfo v := c | continue
      unless v.name == v.all.head! do continue
      if fault == "reached-only" && !v.all.any seen.contains then continue
      let types := if fault == "first-type-only" then [v.name] else v.all
      let nested := match fault with
        | "no-nested" => 0
        | "short-of-last" => v.numNested - 1
        | _ => v.numNested
      let want := types.map (·.str "rec") ++ (List.range nested).map fun i => v.name.str s!"rec_{i + 1}"
      let block := types ++ types.flatMap fun t => match env.find? t with
        | some (.inductInfo u) => u.ctors
        | _ => []
      for r in block ++ want do
        let stored := if fault == "block-anywhere" then anywhere.contains r else d.constNames.contains r
        unless stored do IO.println s!"LACKING {r}"
  return 0
