/-
Copyright (c) 2026 LFG Labs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LeanNative.Driver.Main

/-!
# `@[export]` names against mangled names of other local declarations

`EmitC` names a function by its `@[export]` name; lean-native names it by mangling and drops from
`stock.c` every body carrying a native name. When the two coincide across declarations, a `hybrid`
binary calls the wrong function. These checks drive the real CLI through `lean --run`:
colliding modules are refused by every ingesting route, `lake-llvm` and non-colliding modules
keep the answer of stock Lean. An export name that the toolchain library already defines is
refused on every backend: stock `leanc` rejects it as a duplicate symbol, while the dynamic link
of lean-native would let it replace the library function. Toolchain modules are told apart by
where their `.olean` lies, so a user module named `Lake.*` gets no exemption.
-/

namespace LeanNative.Tests.ExportSymbolCollision

open LeanNative.Driver.BuildExe

private def diag (sym : String) : String := s!"export symbol collision on '{sym}'"

private def fG (exportName : String) : String :=
  "def g (n : UInt64) : UInt64 := n + 1\n" ++
  s!"@[export {exportName}] def f (n : UInt64) : UInt64 := n * 100\n" ++
  "def main : IO Unit := IO.println s!\"f={f 5} g={g 5}\"\n"

private def fH (exportH : String) : String :=
  "@[export zz_f] def f (n : UInt64) : UInt64 := n * 100\n" ++
  s!"@[export {exportH}] def h (n : UInt64) : UInt64 := n + 7\n" ++
  "def main : IO Unit := IO.println s!\"f={f 5} h={h 5}\"\n"

private def externOf (exportAttr sym : String) : String :=
  s!"{exportAttr}def g (n : UInt64) : UInt64 := n + 1\n" ++
  s!"@[extern \"{sym}\"] opaque e : UInt64 → UInt64\n" ++
  "def main : IO Unit := IO.println s!\"e={e 5} g={g 5}\"\n"

private def exportImported (sym : String) : String :=
  s!"@[export {sym}] def mine (n : Nat) : List Nat := [n + 1000]\n" ++
  "def main : IO Unit := IO.println s!\"mine={mine 3} range={List.range 3}\"\n"

/-- `h` has a body, but its `@[extern]` name is the symbol of the native `p.g`: stock runs `p.g`. -/
private def externBody : String :=
  "@[noinline] def p.g (x : UInt64) : UInt64 := x * 100\n" ++
  "@[extern \"l_p_g\"] def h (x : UInt64) : UInt64 := x + 1\n" ++
  "def main : IO Unit := IO.println s!\"h={h 5}\"\n"

private def externRuntime : String :=
  "@[extern \"lean_nat_gcd\"] opaque mygcd : @& Nat → @& Nat → Nat\n" ++
  "def main : IO Unit := IO.println s!\"mine={mygcd 12 18} gcd={Nat.gcd 12 18}\"\n"

private def externShimName : String :=
  "@[export uint32_complement] def p (x : UInt32) : UInt32 := x * 100\n" ++
  "@[extern \"uint32_complement\"] opaque h : UInt32 → UInt32\n" ++
  "@[noinline] def useH (x : UInt32) : UInt32 := h x + 1\n" ++
  "def main : IO Unit := IO.println s!\"h={useH 5}\"\n"

private def check : IO Unit := do
  let lean := ((← resolveLeanSysroot) / "bin" / "lean").toString
  IO.FS.withTempDir fun dir => do
    let stub := (dir / "Cli.lean").toString
    IO.FS.writeFile stub "import LeanNative.Driver.Main\n"
    let p (f : String) : String := (dir / f).toString
    let cli (args : Array String) (env : Array (String × Option String) := #[]) : IO IO.Process.Output :=
      IO.Process.output { cmd := lean, args := #["--run", stub] ++ args,
                          env := env.push ("LEAN_NATIVE_TELEMETRY", some "off") }
    let source (name text : String) : IO String := do
      IO.FS.writeFile (p s!"{name}.lean") text
      return p s!"{name}.lean"
    let describe (o : IO.Process.Output) := s!"exit={o.exitCode} stdout={o.stdout} stderr={o.stderr}"
    let refused (what sym : String) (args : Array String)
        (env : Array (String × Option String) := #[]) : IO Unit := do
      let o ← cli args env
      unless o.exitCode != 0 && (o.stderr.splitOn (diag sym)).length > 1 do
        throw <| IO.userError s!"{what}: expected refusal `{diag sym}`: {describe o}"
    let refusedBuild (name sym text : String) (backend : String := "hybrid") : IO Unit := do
      let src ← source name text
      let bin := p s!"{name}.bin"
      let o ← cli #["build-exe", src, s!"--backend={backend}", "-o", bin]
      let ran ← if ← (System.FilePath.mk bin).pathExists then
          pure s!" and the binary printed {(← IO.Process.output { cmd := bin }).stdout}" else pure ""
      unless o.exitCode != 0 && ran.isEmpty && (o.stderr.splitOn (diag sym)).length > 1 do
        throw <| IO.userError s!"{name}: expected refusal `{diag sym}`{ran}: {describe o}"
    let runs (name text backend expected : String) : IO Unit := do
      let src ← source name text
      let bin := p s!"{name}.{backend}.bin"
      let o ← cli #["build-exe", src, s!"--backend={backend}", "-o", bin]
      unless o.exitCode == 0 do throw <| IO.userError s!"{name} {backend}: build failed: {describe o}"
      let r ← IO.Process.output { cmd := bin }
      unless r.exitCode == 0 && r.stdout == expected do
        throw <| IO.userError s!"{name} {backend}: expected {expected}: {describe r}"

    -- The export name of one declaration is the mangled name of another.
    refusedBuild "BodyTheft" "l_f" (fH "l_f")
    refusedBuild "Duplicate" "l_g" (fG "l_g")
    -- An exported declaration called through its mangled name, which stock Lean never defines.
    refusedBuild "ExternMangled" "l_g" (externOf "@[export zz_g] " "l_g")

    -- `lake-llvm` strips no stock body and keeps the stock answer.
    runs "BodyTheftStock" (fH "l_f") "lake-llvm" "f=500 h=12\n"
    -- Controls: no collision, a call through the export name, and through an unexported mangled name.
    runs "DistinctExports" (fH "zz_unrelated_h") "hybrid" "f=500 h=12\n"
    runs "OwnMangledName" (fG "l_f") "hybrid" "f=500 g=6\n"
    runs "ExternExported" (externOf "@[export zz_g] " "zz_g") "hybrid" "e=6 g=6\n"
    runs "ExternUnexported" (externOf "" "l_g") "hybrid" "e=6 g=6\n"

    -- An export name that the linked toolchain library defines: a Lean function, then a C one.
    for backend in ["hybrid", "lake-llvm"] do
      refusedBuild "ImportedDecl" "l_List_range" (exportImported "l_List_range") backend
      refusedBuild "ImportedFold" "l_Nat_foldRev" (exportImported "l_Nat_foldRev") backend
      refusedBuild "ImportedRuntime" "lean_apply_1" (exportImported "lean_apply_1") backend
      -- Controls: an `@[extern]` only calls its symbol, so these agree with stock Lean.
      runs "ExternBody" externBody backend "h=500\n"
      runs "ExternRuntime" externRuntime backend "mine=6 gcd=6\n"

    -- The other ingesting routes refuse as well, on source and on `--from-olean`.
    let src ← source "Routes" (fH "l_f")
    refused "emit-llvm" "l_f" #["emit-llvm", src, "-o", p "routes.ll"]
    refused "census" "l_f" #["census", src, "--module", "Main"]
    refused "ingest-check" "l_f" #["ingest-check", src]
    refused "backend-plan" "l_f" #["backend-plan", src, "--backend=hybrid"]
    let plan ← cli #["backend-plan", src, "--backend=lake-llvm"]
    unless plan.exitCode == 0 do throw <| IO.userError s!"backend-plan lake-llvm: {describe plan}"
    let compiled ← IO.Process.output
      { cmd := lean, args := #[s!"--root={dir}", "-o", p "Routes.olean", src] }
    unless compiled.exitCode == 0 do throw <| IO.userError s!"lean -o failed: {describe compiled}"
    let leanPath := s!"{dir}{System.SearchPath.separator}{(← IO.getEnv "LEAN_PATH").getD ""}"
    refused "build-exe --from-olean" "l_f"
      #["build-exe", "--from-olean", "Routes", "--backend=hybrid", "-o", p "olean.bin"]
      #[("LEAN_PATH", some leanPath)]

    -- A user module under a toolchain root name, loaded from its `.olean`.
    let user := dir / "user"
    IO.FS.createDirAll (user / "Lake")
    let userPath := s!"{user}{System.SearchPath.separator}{(← IO.getEnv "LEAN_PATH").getD ""}"
    for (name, text) in [("Mine", exportImported "l_List_range"), ("Ext", externShimName)] do
      let file := (user / "Lake" / s!"{name}.lean").toString
      IO.FS.writeFile file text
      let o ← IO.Process.output { cmd := lean, args :=
        #[s!"--root={user}", "-o", (user / "Lake" / s!"{name}.olean").toString, file] }
      unless o.exitCode == 0 do throw <| IO.userError s!"lean -o Lake.{name} failed: {describe o}"
    for backend in ["hybrid", "lake-llvm"] do
      refused s!"--from-olean Lake.Mine {backend}" "l_List_range"
        #["build-exe", "--from-olean", "Lake.Mine", s!"--backend={backend}", "-o", p "mine.bin"]
        #[("LEAN_PATH", some userPath)]
      let bin := p s!"ext.{backend}.bin"
      let o ← cli #["build-exe", "--from-olean", "Lake.Ext", s!"--backend={backend}", "-o", bin]
        #[("LEAN_PATH", some userPath)]
      unless o.exitCode == 0 do throw <| IO.userError s!"Lake.Ext {backend}: {describe o}"
      let r ← IO.Process.output { cmd := bin }
      unless r.stdout == "h=501\n" do
        throw <| IO.userError s!"Lake.Ext {backend}: expected h=501: {describe r}"

    -- A genuine toolchain module keeps its own export names.
    let own ← cli #["ingest-check", "--from-olean", "Init.Meta.Defs"]
    unless own.exitCode == 0 do throw <| IO.userError s!"Init.Meta.Defs refused: {describe own}"

run_cmd check

end LeanNative.Tests.ExportSymbolCollision
