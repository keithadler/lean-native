import LeanNative.Driver.Main

/-! `--enable-dataflow` rewrites from the definition, so it must leave alone a program for which stock Lean
compiles something else: an added compiler pass or constant folder, a `@[csimp]` replacement, or an attribute
of the generated helper that changes how `EmitC` prints a call of it. -/
namespace LeanNative.Tests.StockCodegen
open LeanNative.Driver.BuildExe

private def fn := "
@[noinline] def sumSquares (n : UInt64) : UInt64 :=
  (List.range n.toNat).foldl (fun acc i =>
    let x := UInt64.ofNat i
    acc + x * x) 0
"

private def main' := "
def main (args : List String) : IO UInt32 := do
  let n := (args[0]?.bind String.toNat?).getD 0
  IO.println s!\"{sumSquares (UInt64.ofNat n)}\"
  return 0
"

private def pass := "import Lean
open Lean Compiler LCNF
@[cpass] def changes : PassInstaller :=
  .installAtEnd .base (.mkPerDeclaration `changes .base fun d =>
    if d.name == `sumSquares then return { d with value := .code (.return d.params[0]!.fvarId) } else return d)
"

/-- A pass is put into the compiler's state while `sumSquares` is compiled, and taken out again. It changes
    every declaration whose name starts with `target`. -/
private def restored (target : String) := "import Lean
open Lean Compiler LCNF
run_cmd modifyEnv fun env => passManagerExt.setState env ([], { builtinPassManager with
  monoPasses := builtinPassManager.monoPasses.push <| .mkPerDeclaration `changes .mono fun d =>
    if (toString d.name).startsWith \"" ++ target ++ "\" then
      return { d with value := .code (.return (d.params.find? (·.type.isConstOf ``UInt64)).get!.fvarId) } else return d })
" ++ fn ++ "run_cmd modifyEnv fun env => passManagerExt.setState env ([], builtinPassManager)\n"

private def folder := "import Lean
open Lean Compiler LCNF Simp
def subFolder : ConstantFold.Folder := fun args => return some (.const ``UInt64.sub [] args)
run_cmd Lean.Elab.Command.liftCoreM <| ConstantFold.registerFolder ``UInt64.add ``subFolder
"

private def traced := "
def myRange (n : Nat) : List Nat := dbgTrace \"replaced\" fun _ => List.range n
theorem range_my : @List.range = @myRange := rfl
"

private def csimp := traced ++ "attribute [csimp] range_my\n" ++ fn
private def localCsimp := traced ++ "section\nattribute [local csimp] range_my" ++ fn ++ "end\n"

/-- The code stays as it is; `entry` changes what `EmitC` prints for calls of the generated helper. -/
private def helperAttr (entry : String) := "import Lean\nopen Lean\n" ++ fn ++
  "def other (b : UInt64) (l : List Nat) : UInt64 := b + l.length.toUInt64\n" ++
  "run_cmd modifyEnv fun env => " ++ entry ++ "\n"
private def helperExtern (data : String) :=
  helperAttr s!"externAttr.ext.addEntry env (`List.foldl._at_.sumSquares.spec_0, \{ entries := [{data}] })"

private def refused (reason : String) := s!"\"dataflow_parallel_refused\":\"{reason}\""

/-- `(name, source, rewritten, stdout and stderr of the executable run with 5,
    what the receipt of a build with workers says)` -/
private def programs : List (String × String × Nat × String × String) :=
  [ ("Plain", "import Lean\n" ++ fn ++ main', 1, "30\n", "\"dataflow_parallel\":[{")
  , ("Pass", pass ++ fn ++ main', 0, "5\n", refused "recognition")
  , ("PassRestored", restored "sumSquares" ++ main', 0, "5\n", refused "recognition")
  , ("HelperRestored", restored "List.foldl" ++ main', 0, "0\n", refused "recognition")
  , ("Folder", folder ++ fn ++ main', 0, "18446744073709551586\n", refused "recognition")
  , ("Csimp", csimp ++ main', 0, "replaced\n30\n", refused "recognition")
  , ("LocalCsimp", localCsimp ++ main', 0, "replaced\n30\n", refused "recognition")
  , ("HelperInline", helperExtern ".inline `all \"0\"" ++ main', 0, "0\n", refused "recognition")
  , ("HelperExtern", helperExtern ".standard `all \"l_other\"" ++ main', 0, "5\n", refused "recognition")
  , ("HelperExport", helperAttr "exportAttr.ext.addEntry env (`List.foldl._at_.sumSquares.spec_0, `renamed)" ++
      main', 0, "30\n", refused "recognition")
  , ("RootExport", fn ++ "attribute [export my_sum] sumSquares\n" ++ main', 1, "30\n", "\"dataflow_parallel\":[{") ]

/-- Programs over an imported module of the user's: `(name, imported module, rest, rewritten)`.
    `build-exe` cannot link such a module, so only the rewrite counter is read. -/
private def imported : List (String × String × String × Nat) :=
  [ ("OverPlain", "def unused := 0\n", fn ++ main', 1)
  , ("OverPass", pass, fn ++ main', 0)
  , ("OverFolder", folder, fn ++ main', 0)
  , ("OverCsimp", traced ++ "attribute [csimp] range_my\n", fn ++ main', 0) ]

private def exercise (dir : System.FilePath) : IO Unit := do
  let root ← resolveLeanSysroot
  let lean := (root / "bin/lean").toString
  let path (name : String) := (dir / name).toString
  let search := s!"{dir}:{(← IO.getEnv "LEAN_PATH").getD ""}"
  let env := #[("LEAN_PATH", some search), ("LEAN_NATIVE_RUNTIME_DIR", some "runtime"),
    ("LEAN_NATIVE_TELEMETRY", some "off"), ("LEAN_NATIVE_CACHE_DIR", some (path "cache"))]
  IO.FS.writeFile (path "Cli.lean") "import LeanNative.Driver.Main\n"
  let failed ← IO.mkRef ([] : List String)
  let build (input : List String) (out : String) (dataflow := true) : IO IO.Process.Output :=
    IO.Process.output {
      cmd := lean, env := env
      args := (["--run", path "Cli.lean", "build-exe"] ++ input ++
        ["--backend=hybrid"] ++ (if dataflow then ["--enable-dataflow"] else []) ++ ["-o", path out]).toArray }
  let counted (name : String) (r : IO.Process.Output) (want : Nat) : IO Unit := do
    unless r.stderr.contains s!"dataflow_rewritten={want} " do
      failed.modify (s!"{name}: want dataflow_rewritten={want}, got {r.stderr.take 300}" :: ·)
  let printsAs (label out expected : String) (n : String := "5") : IO Unit := do
    let run ← IO.Process.output { cmd := path out, args := #[n] }
    unless run.stderr ++ run.stdout == expected do
      failed.modify (s!"{label}: printed {repr (run.stderr ++ run.stdout)}, stock prints {repr expected}" :: ·)
  let compile (mod : String) (src : String) : IO Unit := do
    IO.FS.writeFile (path s!"{mod}.lean") src
    let r ← IO.Process.output {
      cmd := lean, env := env, cwd := some dir
      args := #["-o", path s!"{mod}.olean", s!"{mod}.lean"] }
    unless r.exitCode == 0 do throw <| IO.userError s!"{mod}: {r.stdout}{r.stderr}"
  for (name, src, rewritten, expected, receipt) in programs do
    IO.FS.writeFile (path s!"{name}.lean") src
    let r ← build [path s!"{name}.lean"] name
    counted name r rewritten
    if r.exitCode != 0 then
      failed.modify (s!"{name}: build failed: {r.stderr.take 600}" :: ·)
    else printsAs name name expected
    let w ← build [path s!"{name}.lean", "--dataflow-workers=4"] s!"{name}4"
    -- Ingestion alone must not call the compiled helper where stock prints its attribute.
    if name.startsWith "Helper" then
      let p ← build [path s!"{name}.lean"] s!"{name}Plain" (dataflow := false)
      if p.exitCode != 0 then
        failed.modify (s!"{name} without dataflow: build failed: {p.stderr.take 600}" :: ·)
      else printsAs s!"{name} without dataflow" s!"{name}Plain" expected
    unless w.stdout.contains receipt do
      failed.modify (s!"{name} with workers: receipt lacks {receipt}: {w.stdout.take 600}" :: ·)
    if w.exitCode != 0 then
      failed.modify (s!"{name} with workers: build failed: {w.stderr.take 600}" :: ·)
    else
      printsAs s!"{name} with workers" s!"{name}4" expected
      -- Above the threshold of 65536 the threads run.
      if name == "Plain" then printsAs "Plain on threads" "Plain4" "333328333350000\n" "100000"
  -- The stored code of `PassRestored` has a variable whose number the compiler hands out again.
  for (name, src, rewritten, expected, _) in programs do
    if name == "Plain" || name.endsWith "Restored" then
      let mod := name ++ "Olean"
      compile mod src
      let r ← build ["--from-olean", mod] mod
      counted mod r rewritten
      if r.exitCode != 0 then
        failed.modify (s!"{mod}: build failed: {r.stderr.take 600}" :: ·)
      else printsAs mod mod expected
  for (name, dep, rest, rewritten) in imported do
    compile s!"{name}Dep" dep
    compile name (s!"import {name}Dep\n" ++ rest)
    counted name (← build [path s!"{name}.lean"] name) rewritten
    counted s!"{name} --from-olean" (← build ["--from-olean", name] name) rewritten
    if name == "OverPass" then
      let w ← build [path s!"{name}.lean", "--dataflow-workers=4"] name
      unless w.stderr.contains "built sequentially (recognition)" do
        failed.modify (s!"{name} with workers: {w.stderr.take 600}" :: ·)
      counted s!"{name} with workers" w 0
  unless (← failed.get).isEmpty do
    throw <| IO.userError ("\n".intercalate (← failed.get).reverse)

run_cmd do
  let dir := System.FilePath.mk ((← IO.getEnv "TMPDIR").getD "/tmp") / s!"ln-stock-{← IO.monoNanosNow}"
  IO.FS.createDirAll dir
  try exercise dir finally IO.FS.removeDirAll dir

end LeanNative.Tests.StockCodegen
