import LeanNative.Driver.Main

/-! `--enable-dataflow` rewrites from the definition, so it must leave alone a program for which stock Lean
compiles something else: an added compiler pass or constant folder, a `@[csimp]` replacement, or an attribute
of the generated helper that changes how `EmitC` prints a call of it.

This module holds the programs and the harness. `StockCodegenTests` builds them sequentially and
`StockCodegenWorkerTests` with `--dataflow-workers`: each module has its own time limit. -/
namespace LeanNative.Tests.StockCodegen
open LeanNative.Driver.BuildExe

def fn := "
@[noinline] def sumSquares (n : UInt64) : UInt64 :=
  (List.range n.toNat).foldl (fun acc i =>
    let x := UInt64.ofNat i
    acc + x * x) 0
"

def main' := "
def main (args : List String) : IO UInt32 := do
  let n := (args[0]?.bind String.toNat?).getD 0
  IO.println s!\"{sumSquares (UInt64.ofNat n)}\"
  return 0
"

def pass := "import Lean
open Lean Compiler LCNF
@[cpass] def changes : PassInstaller :=
  .installAtEnd .base (.mkPerDeclaration `changes .base fun d =>
    if d.name == `sumSquares then return { d with value := .code (.return d.params[0]!.fvarId) } else return d)
"

/-- A pass is put into the compiler's state while `sumSquares` is compiled, and taken out again. It changes
    every declaration whose name starts with `target`. -/
def restored (target : String) := "import Lean
open Lean Compiler LCNF
run_cmd modifyEnv fun env => passManagerExt.setState env ([], { builtinPassManager with
  monoPasses := builtinPassManager.monoPasses.push <| .mkPerDeclaration `changes .mono fun d =>
    if (toString d.name).startsWith \"" ++ target ++ "\" then
      return { d with value := .code (.return (d.params.find? (·.type.isConstOf ``UInt64)).get!.fvarId) } else return d })
" ++ fn ++ "run_cmd modifyEnv fun env => passManagerExt.setState env ([], builtinPassManager)\n"

def folder := "import Lean
open Lean Compiler LCNF Simp
def subFolder : ConstantFold.Folder := fun args => return some (.const ``UInt64.sub [] args)
run_cmd Lean.Elab.Command.liftCoreM <| ConstantFold.registerFolder ``UInt64.add ``subFolder
"

def traced := "
def myRange (n : Nat) : List Nat := dbgTrace \"replaced\" fun _ => List.range n
theorem range_my : @List.range = @myRange := rfl
"

def csimp := traced ++ "attribute [csimp] range_my\n" ++ fn
def localCsimp := traced ++ "section\nattribute [local csimp] range_my" ++ fn ++ "end\n"

/-- The code stays as it is; `entry` changes what `EmitC` prints for calls of the generated helper. -/
def helperAttr (entry : String) := "import Lean\nopen Lean\n" ++ fn ++
  "def other (b : UInt64) (l : List Nat) : UInt64 := b + l.length.toUInt64\n" ++
  "run_cmd modifyEnv fun env => " ++ entry ++ "\n"
def helperExtern (data : String) :=
  helperAttr s!"externAttr.ext.addEntry env (`List.foldl._at_.sumSquares.spec_0, \{ entries := [{data}] })"

/-- A fold over bytes with a joining law, whose step also prints. -/
def foldTrace := "
@[noinline] def total (d : ByteArray) : UInt32 :=
  d.foldl (fun s x => s + (dbgTrace \"step\" fun _ => x.toUInt32)) 17
def main : IO Unit := IO.println (total \"abc\".toUTF8)
"

def refused (reason : String) := s!"\"dataflow_parallel_refused\":\"{reason}\""

/-- `(name, source, rewritten, stdout and stderr of the executable run with 5,
    what the receipt of a build with workers says)` -/
def programs : List (String × String × Nat × String × String) :=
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
  , ("RootExport", fn ++ "attribute [export my_sum] sumSquares\n" ++ main', 1, "30\n", "\"dataflow_parallel\":[{")
  , ("Startup", "import Lean\ninitialize started : IO.Ref Nat ← IO.mkRef 0\n" ++ fn ++ main', 1, "30\n", refused "startup")
  -- Stock's code is that of the definition, but the check without workers does not know `unused`.
  , ("StartupUses", "import Lean\ninitialize started : IO.Ref Nat ← IO.mkRef 0\ndef unused : UInt64 := 17\n" ++
      fn.replace "(List.range" "let _y := unused\n  (List.range" ++ main', 0, "30\n", refused "startup")
  -- Definitional equality does not see the trace, so the fold is refused by what its code calls.
  , ("FoldTrace", foldTrace, 0, "step\nstep\nstep\n311\n", refused "recognition") ]

/-- Programs over an imported module of the user's: `(name, imported module, rest, rewritten)`.
    `build-exe` cannot link such a module, so only the rewrite counter is read. -/
def imported : List (String × String × String × Nat) :=
  [ ("OverPlain", "def unused := 0\n", fn ++ main', 1)
  , ("OverPass", pass, fn ++ main', 0)
  , ("OverFolder", folder, fn ++ main', 0)
  , ("OverCsimp", traced ++ "attribute [csimp] range_my\n", fn ++ main', 0) ]

structure Harness where
  dir : System.FilePath
  lean : String
  env : Array (String × Option String)
  failed : IO.Ref (List String)

namespace Harness

def path (h : Harness) (name : String) : String := (h.dir / name).toString

def fail (h : Harness) (message : String) : IO Unit := h.failed.modify (message :: ·)

def build (h : Harness) (input : List String) (out : String) (dataflow := true) : IO IO.Process.Output :=
  IO.Process.output {
    cmd := h.lean, env := h.env
    args := (["--run", h.path "Cli.lean", "build-exe"] ++ input ++
      ["--backend=hybrid"] ++ (if dataflow then ["--enable-dataflow"] else []) ++ ["-o", h.path out]).toArray }

/-- Reads the last counter: a refused parallel build prints one for its own attempt first. -/
def counted (h : Harness) (name : String) (r : IO.Process.Output) (want : Nat) : IO Unit := do
  let parts := r.stderr.splitOn "dataflow_rewritten="
  unless parts.length > 1 && (parts.getLast?.getD "").startsWith s!"{want} " do
    h.fail s!"{name}: want dataflow_rewritten={want}, got {r.stderr.take 300}"

def printsAs (h : Harness) (label out expected : String) (n : String := "5") : IO Unit := do
  let run ← IO.Process.output { cmd := h.path out, args := #[n] }
  unless run.stderr ++ run.stdout == expected do
    h.fail s!"{label}: printed {repr (run.stderr ++ run.stdout)}, stock prints {repr expected}"

def compile (h : Harness) (mod : String) (src : String) : IO Unit := do
  IO.FS.writeFile (h.path s!"{mod}.lean") src
  let r ← IO.Process.output {
    cmd := h.lean, env := h.env, cwd := some h.dir
    args := #["-o", h.path s!"{mod}.olean", s!"{mod}.lean"] }
  unless r.exitCode == 0 do throw <| IO.userError s!"{mod}: {r.stdout}{r.stderr}"

end Harness

/-- Runs `exercise` in a fresh directory and reports every failure it recorded. -/
def withHarness (exercise : Harness → IO Unit) : IO Unit := do
  let dir := System.FilePath.mk ((← IO.getEnv "TMPDIR").getD "/tmp") / s!"ln-stock-{← IO.monoNanosNow}"
  IO.FS.createDirAll dir
  try
    let root ← resolveLeanSysroot
    let search := s!"{dir}:{(← IO.getEnv "LEAN_PATH").getD ""}"
    let h : Harness := {
      dir, lean := (root / "bin/lean").toString, failed := ← IO.mkRef []
      env := #[("LEAN_PATH", some search), ("LEAN_NATIVE_RUNTIME_DIR", some "runtime"),
        ("LEAN_NATIVE_TELEMETRY", some "off"), ("LEAN_NATIVE_CACHE_DIR", some (dir / "cache").toString)] }
    IO.FS.writeFile (h.path "Cli.lean") "import LeanNative.Driver.Main\n"
    exercise h
    unless (← h.failed.get).isEmpty do
      throw <| IO.userError ("\n".intercalate (← h.failed.get).reverse)
  finally IO.FS.removeDirAll dir

end LeanNative.Tests.StockCodegen
