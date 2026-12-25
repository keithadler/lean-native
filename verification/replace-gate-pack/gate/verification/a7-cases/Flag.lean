import Lean
open Lean
unsafe def main (args : List String) : IO Unit := do
  let [src, dst, target] := args | throw (IO.userError "args")
  let (d, _) ← readModuleData src
  let cs := d.constants.map fun c => match c with
    | .recInfo v => if v.name == target.toName then .recInfo {v with isUnsafe := true} else c
    | .ctorInfo v => if v.name == target.toName then .ctorInfo {v with isUnsafe := true} else c
    | _ => c
  saveModuleData dst `F {d with constants := cs, constTrie? := some (.ofArrays d.constNames cs)}
  let (after, _) ← readModuleData dst
  for c in after.constants do
    if c.name == `Box || c.name == target.toName || c.name == `user || c.name == `useRec then
      IO.println s!"stored {c.name} unsafe={c.isUnsafe} deps={c.getUsedConstantsAsSet.toList}"
  initSearchPath (← findSysroot)
  let base ← importModules #[{module := `Init}] {} (trustLevel := 0)
  let env ← base.toKernelEnv.replay (.ofList (after.constants.toList.map fun c => (c.name,c)))
  for n in [target.toName, `user, `useRec] do
    if let some c := env.find? n then IO.println s!"replayed {n} unsafe={c.isUnsafe}"
