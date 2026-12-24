import LeanNative.Driver.Wrapped
/-! `lean --run Gate.lean <build dir> <sysroot> <file.lean> <walsh|queens|matmul> <function>`: the kernel gate alone, without
the matcher. Prints ACCEPTED or REFUSED with the reason. -/
open Lean LeanNative

unsafe def main (args : List String) : IO UInt32 := do
  let [build, root, file, kind, f] := args | return 2
  initSearchPath root
  enableInitializersExecution
  let input ← IO.FS.readFile file
  let ictx := Parser.mkInputContext input file
  let (header, ps, msgs) ← Parser.parseHeader ictx
  let (env, msgs) ← Elab.processHeader header {} msgs ictx
  let st ← Elab.IO.processCommands ictx ps (Elab.Command.mkState (env.setMainModule `Main) msgs {})
  if st.commandState.messages.hasErrors then
    for m in st.commandState.messages.toList do IO.println (← m.toString)
    IO.println "ELABORATION ERROR"; return 2
  let some q := Wrapped.table.find? (·.lib == if kind == "walsh" then `LeanNative.Loop.user_walsh
      else if kind == "queens" then `LeanNative.Loop.user_queens else `LeanNative.Loop.E3.user_matmul) | return 2
  let f := f.toName
  let act : CoreM Unit := try
      Wrapped.certify build root q f (f.mangle "l_"); IO.println s!"ACCEPTED {f}"
    catch e => IO.println s!"REFUSED {f}: {(← e.toMessageData.toString).replace "\n" " "}"
  discard <| act.toIO { fileName := "<gate>", fileMap := default, maxHeartbeats := 0, maxRecDepth := 100000 } { env := st.commandState.env }
  return 0
