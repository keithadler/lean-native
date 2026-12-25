import LeanNative.Tests.StockCodegenPrograms

/-! Sequential builds of the programs in `StockCodegenPrograms`, from source, from an `.olean` and over an
imported module. -/
namespace LeanNative.Tests.StockCodegen

run_cmd withHarness fun h => do
  for (name, src, rewritten, expected, _) in programs do
    IO.FS.writeFile (h.path s!"{name}.lean") src
    let r ← h.build [h.path s!"{name}.lean"] name
    h.counted name r rewritten
    if r.exitCode != 0 then h.fail s!"{name}: build failed: {r.stderr.take 600}"
    else h.printsAs name name expected
    -- Ingestion alone must not call the compiled helper where stock prints its attribute.
    if name.startsWith "Helper" then
      let p ← h.build [h.path s!"{name}.lean"] s!"{name}Plain" (dataflow := false)
      if p.exitCode != 0 then h.fail s!"{name} without dataflow: build failed: {p.stderr.take 600}"
      else h.printsAs s!"{name} without dataflow" s!"{name}Plain" expected
  -- The stored code of `PassRestored` has a variable whose number the compiler hands out again.
  for (name, src, rewritten, expected, _) in programs do
    if name == "Plain" || name.endsWith "Restored" then
      let mod := name ++ "Olean"
      h.compile mod src
      let r ← h.build ["--from-olean", mod] mod
      h.counted mod r rewritten
      if r.exitCode != 0 then h.fail s!"{mod}: build failed: {r.stderr.take 600}"
      else h.printsAs mod mod expected
  for (name, dep, rest, rewritten) in imported do
    h.compile s!"{name}Dep" dep
    h.compile name (s!"import {name}Dep\n" ++ rest)
    h.counted name (← h.build [h.path s!"{name}.lean"] name) rewritten
    h.counted s!"{name} --from-olean" (← h.build ["--from-olean", name] name) rewritten

end LeanNative.Tests.StockCodegen
