import Lean
import Lean.Compiler.LCNF.EmitC
import Lean.Compiler.LCNF.PhaseExt
import Lean.Compiler.LCNF.Main
import Lean.Compiler.LCNF.Passes
import Lean.Compiler.LCNF.SplitSCC
import Lean.Compiler.LCNF.ToImpure
import Lean.Compiler.IR
import Lean.Compiler.NameMangling
import Lean.Compiler.ModPkgExt
import LeanNative.IR.Types
import LeanNative.IR.LNIR0
import LeanNative.IR.LCNFIngest
import LeanNative.IR.IngestValidate
import LeanNative.Transform.Pipeline
import LeanNative.Backend.LLVMLower
import LeanNative.Driver.RuleEngine
import LeanNative.Driver.TreeRule
import LeanNative.Driver.BackendMode
import LeanNative.Driver.ArtifactCache
import LeanNative.Dataflow.Extract
import LeanNative.Dataflow.Lower
import LeanNative.Driver.Algorithm
import LeanNative.Driver.LoopABI

/-!
# Native & Hybrid Object-Linking Executable Builder (`LeanNative.Driver.BuildExe`)

Implements `--backend=lnir|lake-llvm|hybrid` end-to-end compilation:
1. Elaborates `.lean` sources via `Lean.Elab.runFrontend`.
2. Ingests local impure LCNF declarations 1-to-1 into `LNIR0`, applies `Transform.optimizeModule`,
   runs `IngestValidate.validateDecl` on every ingested declaration (a rejected declaration is an
   `ingest_validate_rejected` fallback and fails `--backend=lnir` closed), computes the transitively closed native call-cone fixed point (any native declaration calling a
   `fallback` declaration that is not an extern runtime shim cascades cleanly to `fallback`),
   and lowers supported cones via `LLVMLower.lowerModuleChecked` (verified `LLVMAst` emission only).
3. In `--backend=hybrid`, strips overridden `LEAN_EXPORT` function definitions in `stock.c` down to
   `extern` forward declarations (`stripOverriddenCDefs`) before compiling `stock.o` (eliminating
   both intra-TU C inlining on ELF/Mach-O and duplicate strong definitions on macOS, with `0`
   `-Wl,--allow-multiple-definition`), compiles `LNIR0` `.ll` + `runtime/lean_native_rt.c` (with
   validated `--lto=off|thin`), verifies exact symbol sets on both `stock.o` and `lnir.o` via `nm`,
   and links against Lean's runtime.
4. In `--backend=lnir` (zero-`EmitC`), classification fails closed unless every declaration —
   including the stock entry `_lean_main` — lowers natively with no `initFallbacks`,
   `isInitOrClosedSym` decls, or `constReads`; no `stock.c`/`stock.o` is emitted or compiled at all,
   `driver_main.c` initializes the Lean runtime directly (`initialize_Init(1)`, no
   `initialize_Main`) and dispatches the native `_lean_main` in `lnir.o` through `lean_run_main`,
   returning the exact `UInt32` exit code, and only `driver_main.o` + `lnir.o` are linked.
-/

namespace LeanNative.Driver.BuildExe

open Lean
open LeanNative.IR
open LeanNative.IR.LNIR0
open LeanNative.IR.LCNFIngest
open LeanNative.Transform
open LeanNative.Backend.LLVMLower
open LeanNative.Dataflow

/-- Locate the active Lean 4.36 toolchain sysroot reliably across hosted and managed-VM environments. -/
def resolveLeanSysroot : IO System.FilePath := do
  if let some envRoot ← IO.getEnv "LEAN_SYSROOT" then
    if !envRoot.isEmpty then
      return System.FilePath.mk envRoot
  try
    let out ← IO.Process.output { cmd := "lean", args := #["--print-prefix"] }
    if out.exitCode == 0 && !out.stdout.trimAscii.isEmpty then
      return System.FilePath.mk out.stdout.trimAscii.toString
  catch _ => pure ()
  try
    Lean.findSysroot
  catch _ =>
    let home := (← IO.getEnv "HOME").getD ""
    for cand in [
      s!"{home}/.elan/toolchains/leanprover--lean4---v4.36.0",
      "/var/lib/sandboxed-node/.elan/toolchains/leanprover--lean4---v4.36.0",
      "/var/lib/orb-node/work/caches/elan/toolchains/leanprover--lean4---v4.36.0"
    ] do
      let p := System.FilePath.mk cand
      if ← p.pathExists then return p
    return System.FilePath.mk s!"{home}/.elan/toolchains/leanprover--lean4---v4.36.0"

/-- Resolved runtime shim artifact for `lean_native_rt` / `lean_native_par_rt`:
    pre-compiled LLVM bitcode (`.bc` for ThinLTO), pre-compiled object (`.o` for `--lto=off`),
    or fallback C source (`.c`). -/
inductive RuntimeArtifact where
  | prebuiltBitcode (path : System.FilePath)
  | prebuiltObject  (path : System.FilePath)
  | cSource         (path : System.FilePath)
  deriving Repr, DecidableEq, Inhabited, BEq

namespace RuntimeArtifact

def path : RuntimeArtifact → System.FilePath
  | .prebuiltBitcode p => p
  | .prebuiltObject p  => p
  | .cSource p         => p

def isPrebuilt : RuntimeArtifact → Bool
  | .prebuiltBitcode _ | .prebuiltObject _ => true
  | .cSource _ => false

end RuntimeArtifact

/-- Ordered runtime artifact search directories (`WIRE_CONTRACT.md` §1.1):
    `LEAN_NATIVE_RUNTIME_DIR` override (if set), `/opt/leanci-nix/share/lean-native/runtime`,
    `/opt/leanci-nix/runtime`, `<binDir>/../share/lean-native/runtime`, CWD `runtime/`, and
    `<binDir>`-relative development `runtime/` directories. -/
def defaultRuntimeSearchDirs (binDir? : Option System.FilePath) (envDir? : Option String := none) :
    List System.FilePath := Id.run do
  let mut dirs : List System.FilePath := []
  if let some raw := envDir? then
    let t := raw.trimAscii.toString
    if !t.isEmpty then
      dirs := dirs ++ [System.FilePath.mk t]
  dirs := dirs ++ [
    System.FilePath.mk "/opt/leanci-nix/share/lean-native/runtime",
    System.FilePath.mk "/opt/leanci-nix/runtime"
  ]
  if let some binDir := binDir? then
    dirs := dirs ++ [binDir / ".." / "share" / "lean-native" / "runtime"]
  dirs := dirs ++ [System.FilePath.mk "runtime"]
  if let some binDir := binDir? then
    dirs := dirs ++ [
      binDir / ".." / ".." / ".." / "runtime",
      binDir / ".." / "runtime",
      binDir / "runtime"
    ]
  return dirs

private def nonEmptyRegularFile (p : System.FilePath) : IO Bool := do
  try
    let md ← p.metadata
    return md.type == .file && md.byteSize > 0
  catch _ =>
    return false

/-- Discover pre-compiled `<stem>.bc` (when `ltoMode == "thin"`) or `<stem>.o` (when `ltoMode == "off"`)
    across `dirs`, falling back cleanly to `<stem>.c` when pre-compiled artifacts are absent. -/
def findRuntimeArtifact (dirs : List System.FilePath) (ltoMode : String := "off")
    (stem : String := "lean_native_rt") : IO RuntimeArtifact := do
  let preExt := if ltoMode == "thin" then "bc" else "o"
  for dir in dirs do
    let cand := dir / s!"{stem}.{preExt}"
    if ← nonEmptyRegularFile cand then
      return if ltoMode == "thin" then .prebuiltBitcode cand else .prebuiltObject cand
  for dir in dirs do
    let cCand := dir / s!"{stem}.c"
    if ← nonEmptyRegularFile cCand then
      return .cSource cCand
  throw <| IO.userError s!"[lean-native] {stem}.c (or prebuilt .{preExt}) not found in runtime search paths"

def activeRuntimeSearchDirs : IO (List System.FilePath) := do
  let envDir? ← IO.getEnv "LEAN_NATIVE_RUNTIME_DIR"
  let binDir? ← try
    let app ← IO.appPath
    pure app.parent
  catch _ => pure none
  return defaultRuntimeSearchDirs binDir? envDir?

/-- Resolve `lean_native_rt.{bc,o,c}` for `ltoMode` (`"thin"` prefers `.bc`, `"off"` prefers `.o`, fallback `.c`). -/
def resolveRuntimeArtifact (ltoMode : String := "off") : IO RuntimeArtifact := do
  findRuntimeArtifact (← activeRuntimeSearchDirs) ltoMode "lean_native_rt"

/-- Resolve parallel G10 runtime `lean_native_par_rt.{bc,o,c}` for `ltoMode`. -/
def resolveParRuntimeArtifact (ltoMode : String := "off") : IO RuntimeArtifact := do
  findRuntimeArtifact (← activeRuntimeSearchDirs) ltoMode "lean_native_par_rt"

/-- Locate `runtime/lean_native_rt.c` relative to runtime search directories, CWD, or binary path. -/
def resolveRuntimeCPath : IO System.FilePath := do
  for dir in (← activeRuntimeSearchDirs) do
    let cand := dir / "lean_native_rt.c"
    if ← nonEmptyRegularFile cand then
      return cand
  throw <| IO.userError "[lean-native] runtime/lean_native_rt.c not found relative to CWD or binary path"

def parseDottedModuleName (modStr : String) : Lean.Name :=
  (modStr.trimAscii.toString.splitOn ".").foldl
    (fun acc seg => if seg.isEmpty then acc else Lean.Name.mkStr acc seg)
    Lean.Name.anonymous

/-- Infer a Lean module name from a `.lean` source path (e.g. `"Foo/Bar.lean"` → `` `Foo.Bar ``,
    `"/tmp/work/Hello.lean"` → `` `Hello ``). -/
def moduleNameFromSourcePath? (filePath : String) : Option Lean.Name :=
  let t := filePath.trimAscii.toString
  let t := if t.startsWith "./" then (t.drop 2).toString else t
  if !t.endsWith ".lean" then none
  else if t.startsWith "/" then
    match (System.FilePath.mk t).fileStem with
    | some stem => if stem.isEmpty then none else some (Lean.Name.mkStr .anonymous stem)
    | none => none
  else
    let withoutExt := (t.take (t.length - 5)).toString
    let parts := (withoutExt.splitOn "/").filter (!·.isEmpty)
    if parts.isEmpty || parts.any (fun p => p == "." || p == "..") then none
    else some (parts.foldl Lean.Name.mkStr Lean.Name.anonymous)

def sourcePathOfModule (modName : Lean.Name) : String :=
  let comps := modName.components.map (·.toString (escape := false))
  if comps.isEmpty then "" else String.intercalate "/" comps ++ ".lean"

def oleanRelPathOfModule (modName : Lean.Name) : Option System.FilePath :=
  let comps := modName.components.map (·.toString (escape := false))
  if comps.isEmpty then none
  else some (System.FilePath.mk (String.intercalate "/" comps ++ ".olean"))

def oleanSearchDirs : IO Lean.SearchPath := do
  let mut dirs : Lean.SearchPath := []
  if let some lp ← IO.getEnv "LEAN_PATH" then
    for p in System.SearchPath.parse lp do
      if (← p.pathExists) && !dirs.contains p then
        dirs := dirs ++ [p]
  for d in [".lake/build/lib/lean", "build/olean"] do
    let p := System.FilePath.mk d
    if (← p.pathExists) && !dirs.contains p then
      dirs := dirs ++ [p]
  return dirs

private def isSystemTimeAtLeast (a b : IO.FS.SystemTime) : Bool :=
  a.sec > b.sec || (a.sec == b.sec && a.nsec ≥ b.nsec)

private def hasOleanMagic (p : System.FilePath) : IO Bool := do
  try
    let h ← IO.FS.Handle.mk p .read
    let hdr ← h.read 5
    return hdr.size == 5 && String.fromUTF8? hdr == some "olean"
  catch _ =>
    return false

/-- The `<Mod>.olean` path `Lean.importModules` reads under `withImportedOlean`'s search path
    (`Lean.initSearchPath sysroot (← oleanSearchDirs)`). Lean takes the first entry that holds the
    module's root package (a `<Pkg>` directory or `<Pkg>.olean`) and looks no further, whether or
    not the module file exists there (`Lean.SearchPath.findWithExt`, as `Lean.findOLean` does). -/
private def resolvedOleanPath? (modName : Lean.Name) : IO (Option System.FilePath) := do
  if modName.isAnonymous || modName.components.any (!·.isStr) then return none
  try
    let builtin ← Lean.getBuiltinSearchPath (← resolveLeanSysroot)
    let sp := (← oleanSearchDirs) ++ (← Lean.addSearchPathFromEnv builtin)
    Lean.SearchPath.findWithExt sp "olean" modName
  catch _ => return none

/-- The `<Mod>.olean` that `withImportedOlean` would import (`resolvedOleanPath?`), if it carries
    the `"olean"` magic header and is at least as fresh as `srcPath?` (when `srcPath?` exists on
    disk); returns `none` if that file is absent, truncated/non-olean, or stale. Only the resolved
    path is examined: a fresh copy in a later search path entry is never reported, since the import
    would not read it. -/
def findFreshOlean? (modName : Lean.Name) (srcPath? : Option String := none) :
    IO (Option System.FilePath) := do
  let some cand ← resolvedOleanPath? modName | return none
  let srcTime? : Option IO.FS.SystemTime ←
    match srcPath? with
    | none => pure none
    | some sp =>
      if sp.isEmpty then pure none
      else
        let fp := System.FilePath.mk sp
        try
          if ← fp.pathExists then some <$> (·.modified) <$> fp.metadata else pure none
        catch _ => pure none
  try
    let md ← cand.metadata
    if md.type == .file && md.byteSize ≥ 5 then
      let fresh := match srcTime? with
        | none => true
        | some st => isSystemTimeAtLeast md.modified st
      if fresh && (← hasOleanMagic cand) then
        return some cand
  catch _ => pure ()
  return none

/-- Rewrite `EmitC`'s self-initializer call when `env` was constructed via `Lean.importModules #[modName]`
    so `initialize_<Mod>` invokes each direct dependency's `initialize_<Dep>` instead of itself. -/
def rewriteSelfInitInEmitC (env : Lean.Environment) (modName : Lean.Name)
    (pkg? : Option Lean.PkgId) (directImports : Array Lean.Import) (cOut : String) : String := Id.run do
  let selfFn := Lean.mkModuleInitializationFunctionName modName pkg?
  let mut depFns : List String := []
  for imp in directImports do
    let impPkg? := (env.getModuleIdx? imp.module).bind (env.getModulePackageByIdx? ·)
    let fn := Lean.mkModuleInitializationFunctionName imp.module impPkg?
    if fn != selfFn && !depFns.contains fn then
      depFns := depFns ++ [fn]
  let selfDecl := s!"lean_object* {selfFn}(uint8_t builtin);"
  let depDecls := String.intercalate "\n" (depFns.map fun fn => s!"lean_object* {fn}(uint8_t builtin);")
  let selfCall :=
    s!"res = {selfFn}(builtin);\nif (lean_io_result_is_error(res)) return res;\nlean_dec_ref(res);"
  let depCalls := String.intercalate "\n" (depFns.map fun fn =>
    s!"res = {fn}(builtin);\nif (lean_io_result_is_error(res)) return res;\nlean_dec_ref(res);")
  let c1 := String.intercalate depDecls (cOut.splitOn selfDecl)
  return String.intercalate depCalls (c1.splitOn selfCall)

private def hydrateImpureFromMono (monoEntries : Array (Lean.Compiler.LCNF.Decl .pure)) :
    Lean.CoreM Unit := do
  Lean.Compiler.LCNF.CompilerM.run do
    let manager ← Lean.Compiler.LCNF.getPassManager
    let sccs ← Lean.Compiler.LCNF.splitScc monoEntries
    for scc in sccs do
      -- Stored declarations all number their variables from 1: renumber, or two of them get mixed up.
      let scc ← Lean.Compiler.LCNF.withPhase .mono (Lean.Compiler.LCNF.cleanup scc)
      let imp0 : Array (Lean.Compiler.LCNF.Decl .impure) ← Lean.Compiler.LCNF.withPhase .mono do
        Lean.Compiler.LCNF.toImpure.phase.toPurity.withAssertPurity .pure fun hIn =>
          Lean.Compiler.LCNF.toImpure.phaseOut.toPurity.withAssertPurity .impure fun hOut => do
            let r ← Lean.Compiler.LCNF.toImpure.run (hIn.symm ▸ scc)
            pure (hOut ▸ r)
      Lean.Compiler.LCNF.withPhase .impure do
        let cur ← manager.impurePasses.foldlM (init := imp0) fun acc pass =>
          pass.phase.toPurity.withAssertPurity .impure fun hIn =>
            pass.phaseOut.toPurity.withAssertPurity .impure fun hOut => do
              let r ← pass.run (hIn.symm ▸ acc)
              pure (hOut ▸ r)
        let irDecls ← Lean.IR.toIR cur
        discard <| Lean.IR.compile irDecls

/-- Load pre-elaborated `<modName>.olean` via `Lean.importModules`, hydrate impure LCNF directly
    from persisted `monoExt` / `postponedCompileDeclsExt` without re-running `Lean.Elab.runFrontend`,
    and run `act` with `(pkgSymbolPrefix, modulePackage?, directImports)`. -/
def withImportedOlean {α : Type} (modName : Lean.Name)
    (act : String → Option Lean.PkgId → Array Lean.Import → Lean.CoreM α) : IO α := do
  if modName == .anonymous then
    throw <| IO.userError "[lean-native] --from-olean requires a non-empty module name"
  let sysroot ← resolveLeanSysroot
  let extra ← oleanSearchDirs
  Lean.initSearchPath sysroot extra
  unsafe Lean.enableInitializersExecution
  let opts : Lean.Options := {}
  let env ← Lean.importModules #[{ module := modName, importAll := true }] opts
    (loadExts := true) (level := .private)
  let some modIdx := env.getModuleIdx? modName
    | throw <| IO.userError s!"[lean-native] imported module '{modName}' missing from environment index"
  let some modData := env.header.moduleData[modIdx.toNat]?
    | throw <| IO.userError s!"[lean-native] imported moduleData missing for '{modName}'"
  let pkg? := env.getModulePackageByIdx? modIdx
  let pkgPfx := if pkg?.isNone then "" else Lean.mkPackageSymbolPrefix pkg?
  let monoEntries : Array (Lean.Compiler.LCNF.Decl .pure) :=
    Lean.Compiler.LCNF.monoExt.getModuleEntries env modIdx
  let postponed : Array Lean.Compiler.LCNF.PostponedCompileDecls :=
    Lean.Compiler.LCNF.postponedCompileDeclsExt.getModuleEntries env modIdx
  let env := (env.setMainModule modName).setModulePackage pkg?
  let ctx : Lean.Core.Context := {
    fileName := sourcePathOfModule modName
    fileMap := "".toFileMap
    options := opts
  }
  Prod.fst <$> (do
    if !postponed.isEmpty then
      Lean.modifyEnv (Lean.Compiler.LCNF.postponedCompileDeclsExt.setState ·
        (postponed.foldl (fun s (e : Lean.Compiler.LCNF.PostponedCompileDecls) =>
          e.declNames.foldl (·.insert · e) s) {}))
      for (p : Lean.Compiler.LCNF.PostponedCompileDecls) in postponed do
        for d in p.declNames do
          Lean.Compiler.LCNF.resumeCompilation d opts
    else
      hydrateImpureFromMono monoEntries
    act pkgPfx pkg? modData.imports
  ).toIO ctx { env := env }

/-- Elaborate `filePath` and execute `act` inside `CoreM`. -/
def withElaboratedFile {α : Type} (filePath : String) (modName : Lean.Name := `Main)
    (act : Lean.CoreM α) (e2Base : Option Lean.Environment := none) : IO α := do
  let sysroot ← resolveLeanSysroot
  let extra ← oleanSearchDirs
  Lean.initSearchPath sysroot extra
  -- Re-enable initializers in case a preceding `importModules` attempt cleared the runtime flag.
  unsafe Lean.enableInitializersExecution
  let src ← IO.FS.readFile filePath
  let opts : Lean.Options := {}
  let some env ← (match e2Base with
    | some base => Algorithm.frontend base src filePath modName
    | none => Lean.Elab.runFrontend src opts filePath modName)
    | throw <| IO.userError s!"[lean-native] elaboration failed for {filePath}"
  let ctx : Lean.Core.Context := { fileName := filePath, fileMap := src.toFileMap, options := opts }
  Prod.fst <$> act.toIO ctx { env := env }

/-- Net `{` (`+1`) minus `}` (`-1`) count on one C source line, ignoring braces inside `"..."` or `'...'`. -/
def braceDeltaOfCLine (line : String) : Int :=
  let rec go : List Char → Bool → Bool → Int → Int
    | [], _, _, acc => acc
    | '\\' :: _ :: rest, inStr, inChr, acc =>
      if inStr || inChr then go rest inStr inChr acc else go rest inStr inChr acc
    | '"' :: rest, inStr, false, acc => go rest (!inStr) false acc
    | '\'' :: rest, false, inChr, acc => go rest false (!inChr) acc
    | '{' :: rest, false, false, acc => go rest false false (acc + 1)
    | '}' :: rest, false, false, acc => go rest false false (acc - 1)
    | _ :: rest, inStr, inChr, acc => go rest inStr inChr acc
  go line.toList false false 0

/-- Extract `<sym>` from a top-level `EmitC` function definition header `LEAN_EXPORT <retType> <sym>(...){`. -/
def extractExportedDefSym? (line : String) : Option String :=
  let trimmed := line.trimAscii.toString
  if !trimmed.startsWith "LEAN_EXPORT " || !trimmed.endsWith "{" then none
  else
    match trimmed.splitOn "(" with
    | [] | [_] => none
    | beforeParen :: _ =>
      let toks := (beforeParen.split Char.isWhitespace).toList.map (·.toString) |>.filter (· != "")
      match toks.reverse with
      | rawSym :: _ =>
        let sym := String.ofList (rawSym.toList.dropWhile (· == '*'))
        if sym.isEmpty then none else some sym
      | [] => none

/-- Strip function bodies of `overridden` declarations from `EmitC`-generated `stock.c`, replacing
    each `LEAN_EXPORT <ret> <sym>(<params>){ ... }` definition with `LEAN_EXPORT <ret> <sym>(<params>);`.
    This guarantees `clang -O2` or `-O3` cannot intra-TU inline stock C bodies into `_lean_main` or callers
    and works identically on Linux ELF and macOS Mach-O with zero duplicate strong definitions. -/
def stripOverriddenCDefs (stockC : String) (overridden : List String) : String :=
  if overridden.isEmpty then stockC
  else
    let rec loop : List String → Int → List String → List String
      | [], _, acc => acc.reverse
      | line :: rest, depth, acc =>
        if depth > 0 then
          let nextDepth := depth + braceDeltaOfCLine line
          loop rest (if nextDepth ≤ 0 then 0 else nextDepth) acc
        else
          match extractExportedDefSym? line with
          | some sym =>
            if overridden.contains sym then
              let trimmed := line.trimAscii.toString
              let proto := String.ofList trimmed.toList.dropLast ++ ";"
              let initDepth := braceDeltaOfCLine line
              loop rest (if initDepth ≤ 0 then 0 else initDepth) (proto :: acc)
            else
              loop rest 0 (line :: acc)
          | none =>
            loop rest 0 (line :: acc)
    String.intercalate "\n" (loop (stockC.splitOn "\n") 0 [])

/-- `stock.c` wrappers for the nullary constants the native declarations read:
    `LEAN_EXPORT <cType> __lnir_const_<sym>(void) { return <EmitC reference>; }`. Appended after the
    `EmitC` output, so `static` ground values and once-cells are in scope. -/
def constReadWrappers (m : LNIR0.Module) : String :=
  let used := m.decls.flatMap (·.body.callees)
  let lines := m.constReads.filterMap fun (wrapper, cTy, cExpr) =>
    if used.contains wrapper then some s!"LEAN_EXPORT {cTy} {wrapper}(void) \{ return {cExpr}; }"
    else none
  if lines.isEmpty then "" else "\n" ++ String.intercalate "\n" lines ++ "\n"

/-- Parse `nm` output lines into exact `(typeChar, normalizedSymbolName)` pairs (stripping Darwin leading `_`). -/
def parseNmSymbols (nmOut : String) (isDarwin : Bool := false) : List (String × String) :=
  (nmOut.splitOn "\n").filterMap fun line =>
    let toks := (line.trimAscii.toString.split Char.isWhitespace).toList.map (·.toString) |>.filter (· != "")
    let norm (s : String) : String :=
      if isDarwin && s.startsWith "_" then (s.drop 1).toString else s
    match toks with
    | [_, ty, sym] => some (ty, norm sym)
    | [ty, sym] => some (ty, norm sym)
    | _ => none

/-- Compute the closed native call-cone fixed point: any declaration that fails `LLVMLower.lowerModuleChecked`
    or calls an unresolved symbol cascades cleanly to `fallback` so zero `@llvm.trap` stubs are emitted.
    A callee resolves when it is a registered runtime shim, a native declaration, or an `externSigs` symbol
    (a sibling left in `stock.o` or an imported Lean function, both `LEAN_EXPORT` in `EmitC` output).
    `moduleOk` is the whole-module acceptance check, `lowerModuleChecked` unless a caller (the census)
    trades the parser-backed roundtrip for `assembleModule`. -/
def closeNativeCone (arch : TargetArch) (externSigs : List (String × List LNIRType × LNIRType) := [])
    (moduleOk : LNIR0.Module → Bool := fun m => (lowerModuleChecked m arch).isSome) :
    Nat → List LNIR0.Decl → List (String × String) → (List LNIR0.Decl × List (String × String))
  | 0, decls, fbs => (decls, fbs)
  | fuel + 1, decls, fbs =>
    let nativeNames := decls.map (·.name)
    let resolves (c : String) : Bool :=
      (c.startsWith "lean_native_rt_" && (LeanNative.Backend.RuntimeAbi.lookupRuntimeShim? c).isSome) ||
      nativeNames.contains c || externSigs.any (·.1 == c)
    let validHere (d : LNIR0.Decl) : Bool :=
      !isInitOrClosedSym d.name &&
      d.name != "_lean_main" &&
      d.body.callees.all resolves
    let (kept, dropped) := decls.partition validHere
    if dropped.isEmpty then
      -- Drop declarations `lowerDeclToFn` rejects before the whole-module check, so the
      -- parser-backed `lowerModuleChecked` runs once on the fixed point, not once per round.
      let keptSigs := kept.map fun d => (d.name, d.params.map (·.ty), d.retTy)
      let (declOk, declBad) := kept.partition fun d =>
        (lowerDeclToFn keptSigs d (externSigs := externSigs)).isSome
      if !declBad.isEmpty then
        closeNativeCone arch externSigs moduleOk fuel declOk
          (fbs ++ declBad.map (fun d => (d.name, "llvm_decl_lower_rejected")))
      else
      if moduleOk { moduleName := "cone", decls := kept, externSigs := externSigs } then (kept, fbs)
      else
        let allSigs := kept.map fun d => (d.name, d.params.map (·.ty), d.retTy)
        let (indivOk, indivBad) := kept.partition fun d =>
          (lowerDeclToFn allSigs d (externSigs := externSigs)).isSome
        if indivBad.isEmpty then ([], fbs ++ kept.map (fun d => (d.name, "llvm_module_lower_rejected")))
        else closeNativeCone arch externSigs moduleOk fuel indivOk
          (fbs ++ indivBad.map (fun d => (d.name, "llvm_decl_lower_rejected")))
    else
      let newFbs := fbs ++ dropped.map (fun d => (d.name, "calls_fallback_or_entry"))
      closeNativeCone arch externSigs moduleOk fuel kept newFbs

/-- Honest IR-01 counters. `rewritten` is a body `lowerCheckedSeq?` replaced.
`fallback` is a candidate the signature, recognizer, or lowering refused.
Neither count is a backend `proved` or `compiled` classification. -/
structure DataflowWireStats where
  rewritten : Nat
  fallback : Nat
  deriving Repr, DecidableEq, Inhabited

/-- One `UInt64 → UInt64` declaration: exactly one scalar `i64` parameter and an `i64` result. -/
def dataflowSig? (d : LNIR0.Decl) : Option VarId :=
  match d.params, d.retTy with
  | [p], .scalar .i64 => if p.ty == .scalar .i64 then some p.id else none
  | _, _ => none

/-- One checked attempt. Zeta runs once inside `extractNormalized`. The loop bound is
`p.id`, the declaration's own parameter. Any refusal returns `d` unchanged and never
emits the handwritten C `fold`. -/
def tryCheckedDataflow (d : LNIR0.Decl) (src : Lean.Expr) : LNIR0.Decl :=
  match dataflowSig? d with
  | none => d
  | some bound =>
    match LeanNative.Dataflow.extractNormalized src 0 with
    | none => d
    | some plan =>
      match lowerCheckedSeq? d.body plan bound {} with
      | none => d
      | some body => if body == d.body then d else { d with body := body }

/-- Local impure declarations paired with the elaborated definition `Expr`. -/
def dataflowCandidates (env : Lean.Environment) (pkgPfx : String) : List (String × Lean.Expr) :=
  let impure := (Lean.Compiler.LCNF.impureExt.getState env).toList.map (·.2.name)
  impure.filterMap fun n =>
    match env.find? n with
    | some (.defnInfo ci) => some (LCNFIngest.mangleDeclName pkgPfx n, ci.value)
    | _ => none

/-- `code` without binder names, every called constant passed through `f`. -/
private partial def mapCallees {m : Type → Type} [Monad m] (f : Lean.Name → m Lean.Name)
    (code : Lean.Compiler.LCNF.Code .impure) : m (Lean.Compiler.LCNF.Code .impure) := do
  let go := mapCallees f
  match code with
  | .let d k =>
    let value ← match d.value with
      | .fap g args _ => pure (.fap (← f g) args)
      | .pap g args _ => pure (.pap (← f g) args)
      | v => pure v
    return .let { d with binderName := .anonymous, value } (← go k)
  | .jp (.mk x _ ps ty body) k =>
    return .jp (.mk x .anonymous (ps.map ({ · with binderName := .anonymous })) ty (← go body)) (← go k)
  | .cases (.mk ty res x alts) =>
    return .cases (.mk ty res x (← alts.mapM fun
      | .ctorAlt info k _ => return .ctorAlt info (← go k)
      | .default k => return .default (← go k)))
  | .oset x i y k _ => return .oset x i y (← go k)
  | .uset x i y k _ => return .uset x i y (← go k)
  | .sset x i o y ty k _ => return .sset x i o y ty (← go k)
  | .setTag x i k _ => return .setTag x i (← go k)
  | .inc x n c p k _ => return .inc x n c p (← go k)
  | .dec x n c p objs k _ => return .dec x n c p objs (← go k)
  | .del x k _ => return .del x (← go k)
  | .jmp x args => return .jmp x args
  | .return x => return .return x
  | .unreach ty => return .unreach ty

/-- What `EmitC` reads from the environment besides the code when it prints a definition or a call. -/
private structure Printed where
  extern? : Option Lean.ExternAttrData
  exported? : Option Lean.Name
  /-- The C symbol of a toolchain function; a helper is known by its number. -/
  symbol? : Option String
  signature? : Option (Lean.Expr × Array (Lean.Expr × Bool))
  inits : List (Option Lean.Name)
  marks : List Bool
  deriving BEq

private def printedOf (root name : Lean.Name) (isLocal : Bool) : Lean.CoreM Printed := do
  let env ← Lean.getEnv
  -- The value of a simple ground constant is not compared.
  if Lean.Compiler.LCNF.isSimpleGroundDecl env name then throwError "{name} is a ground value"
  let sig? ← Lean.Compiler.LCNF.getImpureSignature? name
  return {
    extern? := Lean.getExternAttrData? env name
    -- The candidate may be exported: that names its symbol and leaves its code alone.
    exported? := if name == root then none else Lean.getExportNameFor? env name
    symbol? := if isLocal then none else some (Lean.getSymbolStem env name)
    signature? := sig?.map fun s => (s.type, s.params.map fun p => (p.type, p.borrow))
    inits := [Lean.getInitFnNameFor? env name, Lean.getBuiltinInitFnNameFor? env name]
    marks := [Lean.hasInitAttr env name, Lean.isIOUnitInitFn env name, Lean.isIOUnitBuiltinInitFn env name,
      Lean.isClosedTermName env name, Lean.isMarkedMeta env name] }

/-- What `EmitC` prints `root` and every declaration compiled with it that `root` reaches from: their
    code, and the attributes of each of them and of each toolchain function they call.
    Those declarations are numbered in the order of their first use, so two environments that compile
    the same code give equal answers. -/
private partial def reachedCode (root : Lean.Name) :
    Lean.CoreM (Array (Lean.Compiler.LCNF.Decl .impure) × Array Printed) :=
  go 0 #[root] #[] #[]
where
  go (i : Nat) (names : Array Lean.Name) (out : Array (Lean.Compiler.LCNF.Decl .impure))
      (printed : Array Printed) : Lean.CoreM (Array (Lean.Compiler.LCNF.Decl .impure) × Array Printed) := do
    let some name := names[i]? | return (out, printed)
    let some decl ← Lean.Compiler.LCNF.getLocalImpureDecl? name | throwError "no code for {name}"
    let decl ← Lean.Compiler.LCNF.normalizeFVarIds decl
    let env ← Lean.getEnv
    let number (g : Lean.Name) : StateM (Array Lean.Name × Array Lean.Name) Lean.Name := do
      if (Lean.Compiler.LCNF.impureExt.getState env).contains g then
        if !(← get).1.contains g then modify fun s => (s.1.push g, s.2)
        return .num .anonymous ((← get).1.idxOf g)
      modify fun s => (s.1, s.2.push g)
      return g
    let (value, names, called) := (decl.value.mapCodeM (mapCallees number)).run (names, #[])
    let printed := printed.push (← printedOf root name true) ++ (← called.mapM (printedOf root · false))
    go (i + 1) names (out.push { decl with
      name := .anonymous, levelParams := [], inlineAttr? := none, value
      params := decl.params.map ({ · with binderName := .anonymous }) }) printed

/-- The candidates for which stock's code follows the definition: compiled again in a fresh environment
    that imports the toolchain modules only, the definition gives the code stock C holds. A compiler pass,
    a constant folder or a `@[csimp]` theorem of the user's that changed that code is seen here, also when
    it is no longer registered, and so is an attribute that changes how `EmitC` prints it. A definition the recognizer refuses is not compiled again: it is kept as
    it is by `tryCheckedDataflow`, unless `also` holds for it. -/
def stockCandidates (pkgPfx : String) (also : String → Lean.Expr → Bool := fun _ _ => false) :
    Lean.CoreM (List (String × Lean.Expr)) := do
  let env ← Lean.getEnv
  let recognized (c : String × Lean.Expr) :=
    (LeanNative.Dataflow.extractNormalized c.2 0).isSome || also c.1 c.2
  let cands := dataflowCandidates env pkgPfx
  if !cands.any recognized then return cands
  let toolchain ← env.header.moduleNames.filterM (IR.isToolchainModule ·)
  unsafe Lean.enableInitializersExecution
  let fresh ← Lean.importModules (toolchain.map ({ module := · })) {} (loadExts := true) (level := .private)
  let mut follows := []
  for (name, _) in (Lean.Compiler.LCNF.impureExt.getState env).toList do
    let some (.defnInfo ci) := env.find? name | continue
    let symbol := LCNFIngest.mangleDeclName pkgPfx name
    if recognized (symbol, ci.value) then
      let compiled : Lean.CoreM _ := do
        Lean.addDecl (.defnDecl ci)
        Lean.Compiler.LCNF.main #[name] {}
        reachedCode name
      let same ← try
          let (want, _) ← compiled.toIO { fileName := "", fileMap := "".toFileMap } { env := fresh }
          pure (want == (← reachedCode name))
        catch _ => pure false
      if same then follows := symbol :: follows
  return cands.filter fun c => !recognized c || follows.contains c.1

/-- Apply the checked square/add lowering to every candidate. A miss keeps the ingested body. -/
def wireCheckedDataflowModule (m : LNIR0.Module) (candidates : List (String × Lean.Expr)) :
    LNIR0.Module × DataflowWireStats :=
  let rec go : List LNIR0.Decl → List LNIR0.Decl × DataflowWireStats
    | [] => ([], { rewritten := 0, fallback := 0 })
    | d :: ds =>
      let (tail, st) := go ds
      match candidates.find? (fun c => c.1 == d.name) with
      | none => (d :: tail, st)
      | some (_, src) =>
        let d' := tryCheckedDataflow d src
        if d'.body != d.body then
          (d' :: tail, { st with rewritten := st.rewritten + 1 })
        else
          (d :: tail, { st with fallback := st.fallback + 1 })
  let (decls, st) := go m.decls
  ({ m with decls := decls }, st)

/-- Classify an already-ingested `LNIR0.Module` under `mode`, returning `(closedModule, receipt)`.
`enableDataflow` is off by default, so the stock path is untouched. Counters are printed
before backend classification and are not `proved` / `compiled`. -/
def classifyFromIngested (filePath : String) (rawMod : LNIR0.Module)
    (initFallbacks : List (String × String)) (mode : BackendMode)
    (arch : TargetArch := .x86_64) (ltoMode : String := "off")
    (enableDataflow : Bool := false) (dataflowCands : List (String × Lean.Expr) := [])
    (unmark : LNIR0.Module → LNIR0.Module := id) (protectedSyms : List String := []) :
    IO (LNIR0.Module × BackendReceipt) := do
  let (rawMod, dfStats) :=
    if enableDataflow && mode != .lakeLlvm then wireCheckedDataflowModule rawMod dataflowCands
    else (rawMod, { rewritten := 0, fallback := 0 : DataflowWireStats })
  if enableDataflow && mode != .lakeLlvm then
    IO.eprintln s!"[lean-native] dataflow dataflow_rewritten={dfStats.rewritten} dataflow_fallback={dfStats.fallback}"
  match mode with
  | .lakeLlvm =>
    let allNames := rawMod.decls.map (·.name) ++ initFallbacks.map (·.1)
    let summaries := allNames.map fun n =>
      { name := n, proved := false, compiledNative := false, fallbackReason? := some "stock_lake_llvm" : BackendDeclSummary }
    let recp0 ← IO.ofExcept (planBackendDispatch .lakeLlvm filePath summaries ltoMode)
    let recp := { recp0 with enableDataflow := enableDataflow, dataflowRewritten := 0, dataflowFallback := 0 }
    return ({ moduleName := filePath, decls := [] }, recp)
  | .lnir =>
    let optMod := optimizeModuleCore rawMod
    let pureMod : LNIR0.Module := { optMod with externSigs := [], constReads := [] }
    let allSigs := pureMod.decls.map fun d => (d.name, d.params.map (·.ty), d.retTy)
    let localNames := pureMod.decls.map (·.name)
    let resolvesPure (c : String) : Bool :=
      (c.startsWith "lean_native_rt_" && (LeanNative.Backend.RuntimeAbi.lookupRuntimeShim? c).isSome) ||
      localNames.contains c
    let hasValidMain : Bool :=
      match pureMod.decls.find? (·.name == "_lean_main") with
      | some md => md.params.length ≤ 1
      | none => false
    let modOk := hasValidMain && rawMod.constReads.isEmpty && (lowerModuleChecked pureMod arch).isSome
    let mut summaries : List BackendDeclSummary := []
    for (fbName, fbWhy) in initFallbacks do
      summaries := summaries ++ [{ name := fbName, proved := false, compiledNative := false, fallbackReason? := some fbWhy }]
    if !hasValidMain then
      summaries := summaries ++ [{
        name := "_lean_main", proved := false, compiledNative := false,
        fallbackReason? := some "lnir_missing_or_unsupported_main_entry"
      }]
    for d in pureMod.decls do
      let ok := !isInitOrClosedSym d.name && modOk &&
        d.body.callees.all resolvesPure &&
        (lowerDeclToFn allSigs d (externSigs := [])).isSome
      summaries := summaries ++ [{
        name := d.name
        proved := ok
        compiledNative := ok
        fallbackReason? := if ok then none else some "lnir_unsupported_entry_or_construct"
      }]
    let recp0 ← IO.ofExcept (planBackendDispatch .lnir filePath summaries ltoMode)
    let recp := { recp0 with enableDataflow := enableDataflow, dataflowRewritten := dfStats.rewritten, dataflowFallback := dfStats.fallback }
    return (pureMod, recp)
  | .hybrid =>
    let (keep,rest) := rawMod.decls.partition fun d => protectedSyms.contains d.name
    let opt := optimizeModuleCore { rawMod with decls := rest }
    let optMod := unmark { opt with decls := keep ++ opt.decls }
    let (closedDecls, allFallbacks) :=
      closeNativeCone arch optMod.externSigs (fun m => (lowerModuleChecked m arch).isSome)
        (optMod.decls.length + 1) optMod.decls initFallbacks
    let closedMod : LNIR0.Module :=
      { moduleName := filePath, decls := closedDecls, externSigs := optMod.externSigs,
        constReads := rawMod.constReads }
    let nativeSummaries := closedDecls.map fun d =>
      { name := d.name, proved := true, compiledNative := true, fallbackReason? := none : BackendDeclSummary }
    let fbSummaries := allFallbacks.map fun (n, r) =>
      { name := n, proved := false, compiledNative := false, fallbackReason? := some r : BackendDeclSummary }
    let recp0 ← IO.ofExcept (planBackendDispatch .hybrid filePath (nativeSummaries ++ fbSummaries) ltoMode)
    let recp := { recp0 with enableDataflow := enableDataflow, dataflowRewritten := dfStats.rewritten, dataflowFallback := dfStats.fallback }
    return (closedMod, recp)

/-- Ingest the module in the current environment and run `IngestValidate.validateDecl` on every
    declaration. A rejected declaration leaves the module as an `ingest_validate_rejected` fallback,
    so it is never proved or compiled; under `--backend=lnir` (or `strict`) it throws. `mutate`
    corrupts the ingest output before validation (negative tests only). -/
def ingestValidatedForMode (filePath : String) (mode : BackendMode) (strict : Bool := false)
    (mutate : LNIR0.Module → LNIR0.Module := id) (pkgPfx : String := "") :
    CoreM (LNIR0.Module × List (String × String)) := do
  let (rawMod, fallbacks, rejected) ← IngestValidate.ingestValidatedModule filePath pkgPfx mutate (mode != .lakeLlvm)
  if (strict || mode == .lnir) && !rejected.isEmpty then
    throwError s!"[lean-native] fail-closed: ingest validation rejected {rejected}"
  return (rawMod, fallbacks)

private def autoPrebuiltOleanEnabled : IO Bool := do
  let v := ((← IO.getEnv "LEAN_NATIVE_USE_PREBUILT_OLEAN").getD "").trimAscii.toString.toLower
  return v == "1" || v == "true"

/-- Try pre-elaborated `.olean` ingestion (prior to `classifyFromIngested` so `.lnir` mode rejections
    still propagate fail-closed), returning `(rawMod, initFallbacks, directImportNames, cOut)`. The
    ingest output passes `ingestValidatedForMode` exactly as on the source route. -/
private def ingestFromOleanRaw (label : String) (modName : Lean.Name) (mode : BackendMode)
    (strict : Bool) (mutate : LNIR0.Module → LNIR0.Module) (validationStarted : IO.Ref Bool)
    (enableDataflow : Bool := false) :
    IO (LNIR0.Module × List (String × String) × List Lean.Name × String × List (String × Lean.Expr)) := do
  let emitStockC := mode != .lnir
  withImportedOlean modName fun pkgPfx pkg? directImports => do
    let env ← Lean.getEnv
    let rawC ← if emitStockC then Lean.Compiler.LCNF.emitC modName else pure ""
    let fixedC := if emitStockC then rewriteSelfInitInEmitC env modName pkg? directImports rawC else ""
    validationStarted.set true
    let (rawMod, initFallbacks) ← ingestValidatedForMode label mode strict mutate pkgPfx
    let cands ← if enableDataflow then stockCandidates pkgPfx else pure []
    return (rawMod, initFallbacks, (directImports.map (·.module)).toList, fixedC, cands)

/-- Resolve the `.olean` candidate and effective source path for `filePath` / `--from-olean <Mod>`:
    `(candidate module, effective source path, source exists)`. -/
def resolveIngestInput (filePath : String) (fromOlean? : Option Lean.Name) :
    IO (Option Lean.Name × String × Bool) := do
  let autoOlean ← autoPrebuiltOleanEnabled
  let candMod? : Option Lean.Name :=
    match fromOlean? with
    | some m => if m == .anonymous then none else some m
    | none => if autoOlean then moduleNameFromSourcePath? filePath else none
  let effectiveSrcPath : String :=
    if !filePath.isEmpty then filePath
    else match candMod? with
      | some m => sourcePathOfModule m
      | none => ""
  let srcExists ←
    if effectiveSrcPath.isEmpty then pure false
    else (System.FilePath.mk effectiveSrcPath).pathExists
  return (candMod?, effectiveSrcPath, srcExists)

/-- The one `.olean`-or-source input choice shared by `classifyAndEmitSource`, `ingestValidateInput`
    and `Main.withValidatedIngest`. A fresh `.olean` candidate runs
    `onOlean validationStarted label module`, which sets `validationStarted` immediately before
    ingest validation. The source route (`onSource effectiveSrcPath`) is taken after a fresh `.olean`
    only when `onOlean` failed before validation started and the source exists; any exception once
    validation has started propagates, so a validated input is never silently replaced by another. -/
def withIngestInput {α : Type} (filePath : String) (fromOlean? : Option Lean.Name)
    (onOlean : IO.Ref Bool → String → Lean.Name → IO α) (onSource : String → IO α) : IO α := do
  let (candMod?, effectiveSrcPath, srcExists) ← resolveIngestInput filePath fromOlean?
  if let some targetMod := candMod? then
    if (← findFreshOlean? targetMod (if srcExists then some effectiveSrcPath else none)).isSome then
      let label := if !effectiveSrcPath.isEmpty then effectiveSrcPath else targetMod.toString
      let validationStarted ← IO.mkRef false
      try
        return ← onOlean validationStarted label targetMod
      catch e =>
        if !srcExists || (← validationStarted.get) then throw e
    else if !srcExists then
      throw <| IO.userError s!"[lean-native] prebuilt .olean for '{targetMod}' not found (and source '{effectiveSrcPath}' is absent)"
  onSource effectiveSrcPath

/-- The words of a C text that can be names. -/
def cNames (c : String) : Std.HashSet String :=
  (c.split fun ch => !(ch.isAlphanum || ch == '_')).fold (init := {}) fun s w => if w.isEmpty then s else s.insert w.toString

private def unusedSym (used : Std.HashSet String) (base : String) : String := Id.run do
  if !used.contains base then return base
  for i in [0:used.size+1] do
    let s := s!"{base}_{i}"
    if !used.contains s then return s
  return base

/-- What `emitPlan` made: the module as text, what was done with each plan that has a proved wrapper, and the
functions that got one. `threads`: the functions that use threads, with stage and number. -/
structure Emitted where
  text : String
  notes : List String
  placed : List String
  threads : List (String × Loop.Threaded × Nat) := []

/-- The module with the kernels of `plans`, as text, and what was done with the plans that have a proved wrapper
(`Wrapped.lean`): `wrap d` if all checks pass, otherwise the original function. If the module as a whole fails a
check, it is emitted without these plans. -/
partial def emitPlan (m : LNIR0.Module) (arch : TargetArch) (plans : List Algorithm.Plan) (stockC : String)
    (trees : List TreeRule.Plan := []) :
    Option Emitted := do
  let ll ← lowerModuleChecked m arch
  -- every word of the C text, so also a name the program gives to `extern` and does not define
  let mut used := (cNames stockC).insertMany (ll.fns.map (·.name) ++ ll.externs.map (·.name) ++ ll.globals.map (·.name))
  let mut programs := []
  let mut wrappers := []
  let mut fns := ll.fns
  let mut placed := []
  let mut notes := []
  let mut threads := []
  -- for example a function with a C name of its own, or one that stayed in the C part
  let (plans, absent) := plans.partition fun p => m.decls.any (·.name == p.1) && ll.fns.any (·.name == p.1)
  notes := absent.map fun p => s!"{p.1}: original function kept, not a native function of the module"
  for (sym,k) in plans.filter (Wrapped.isProved ·.2) ++ plans.filter (!Wrapped.isProved ·.2) do
    if k.abi == .crc then guard (arch == .x86_64)
    let d ← m.decls.find? (·.name == sym)
    let fn ← ll.fns.find? (·.name == sym)
    let owned := fn.params.getLast!.ty == .ptr 0 && !d.params.getLast!.borrow
    if k.abi == .stream then guard ((d.params.take 2).all (·.borrow))
    let old := unusedSym used ("e2_fallback_" ++ sym)
    if let some q := Wrapped.proved? k then
      let shared := programs.any fun p : Loop.K => Loop.lower p == Loop.lower q.kernel
      let next := if shared then [] else q.kernels
      let others := { ll with fns := (next ++ programs).map Loop.lower ++ wrappers ++ fns.filter (·.name != sym) }
      -- the functions of a stage stand in the module once; a second function with the same kernel stays sequential
      let workers := if q.parallel.all fun p => (p.stage.fns k.workers).all fun f =>
        f.name == q.kernel.name || !used.contains f.name then k.workers else 1
      match if !shared && q.kernels.any (used.contains ·.name) then .error "kernel name taken"
          else Wrapped.wrapper? q fn old owned (d.params.map (·.borrow)) (unusedSym (used.insert old)) arch others workers with
      | .error why => notes := s!"{sym}: original function kept, {why}" :: notes
      | .ok w =>
        used := used.insertMany (old :: (next.map (·.name) ++ w.fns.map (·.name)))
        programs := next ++ programs
        wrappers := w.fns ++ wrappers
        placed := (sym, w, q.kernel) :: placed
        if let some (s, W) := w.threads? then threads := (sym, s, W) :: threads
        fns := fns.map fun f => if f.name == sym then { f with name := old } else f
        notes := s!"{sym}: wrap d around {q.kernel.name}, original {old}; passed Desc.fresh, ssaCheck, Desc.placed, printer round trip" :: notes
      continue
    -- walsh_machine specifies the exact function name as well as its body.
    let fixed := k.abi == .slots
    let shared := fixed && programs.any (fun p : Loop.K => Loop.lower p == Loop.lower k.kernel)
    -- A user export can own the theorem's symbol. Keep this root unchanged.
    if fixed && !shared && used.contains k.kernel.name then continue
    let kernel := if fixed then k.kernel else { k.kernel with name := unusedSym used k.kernel.name }
    let checkInput := k.checkInput.map fun p => { p with name := unusedSym used p.name }
    let next := if shared then [] else kernel :: checkInput.toList
    used := used.insertMany (old :: next.map (·.name))
    let fast ← LoopABI.wrap { k with kernel, checkInput } fn old owned
    programs := next ++ programs
    wrappers := fast :: wrappers
    fns := fns.map fun f => if f.name == sym then { f with name := old } else f
  guard (programs.all (·.check))
  let kernels := programs.map Loop.lower
  let added := ((if threads.isEmpty then [] else ThreadRules.threadExterns) ++ LoopABI.deps ++
      (if threads.isEmpty then Wrapped.externs else [])).filter fun e => !ll.externs.any (·.name == e.name) && (wrappers ++ kernels).any fun f => f.blocks.any fun b =>
    b.body.any fun ins => match ins with | .call _ _ name .. => name == e.name | _ => false
  let (all, walks, treeNotes) := TreeRule.place m trees used.toList { ll with
    externs := ll.externs ++ added
    fns := kernels ++ wrappers ++ fns }
  notes := treeNotes ++ notes
  let some out := (Backend.ExtAttrs.verifyAnnotatedExtAttrs? arch all).filter fun out =>
      placed.all (fun (_, w, k) => w.placed k out) && walks.all (·.placed out) &&
        (threads.isEmpty || Wrapped.soleThreads out (threads.map (·.2)))
    | do
      if !walks.isEmpty then
        let r ← emitPlan m arch plans stockC
        return { r with notes := "tree walks left out, Walk.placed or printer round trip" :: r.notes }
      guard (!placed.isEmpty)
      let r ← emitPlan m arch (plans.filter (!Wrapped.isProved ·.2)) stockC
      return { r with notes := ["all original functions kept, Desc.placed or printer round trip"] }
  guard (kernels.all fun f => out.fns.find? (·.name == f.name) == some f)
  guard (!out.fns.any fun f => f.name == "calloc" || f.name == "free")
  return { text := Backend.LLVMAst.PP.ppModule out, notes, placed := placed.map (·.1) ++ walks.map (·.top), threads }

/-- Pick an available C/LLVM compiler (`clang` preferred for `.ll` and ThinLTO; bundled toolchain `clang` checked first). -/
def resolveClangBin (sysroot : System.FilePath) : IO String := do
  let bundled := sysroot / "bin" / "clang"
  if ← bundled.pathExists then return bundled.toString
  for cand in ["clang", "clang-18", "clang-19"] do
    let probe ← IO.Process.output { cmd := "sh", args := #["-c", s!"command -v {cand}"] }
    if probe.exitCode == 0 && !probe.stdout.trimAscii.isEmpty then
      return probe.stdout.trimAscii.toString
  throw <| IO.userError "[lean-native] clang not found in Lean sysroot or PATH"

/-- Whether the processor this build compiles for has all `features`: clang answers, with the `-march` that `buildExe`
gives it. The build machine is asked only through `-march=native`. No answer means no. -/
def targetHas (features : List String) : IO Bool := do
  let cpu := match ← IO.getEnv "LEAN_NATIVE_MARCH" with
    | none | some "" => "native"
    | some cpu => cpu
  let answer ← (do
    let clang ← resolveClangBin (← resolveLeanSysroot)
    IO.Process.output { cmd := clang, args := #[s!"-march={cpu}", "-dM", "-E", "-x", "c", "/dev/null"] }).toBaseIO
  let .ok out := answer | return false
  let defined := out.stdout.splitOn "\n" |>.map (·.splitOn " ")
  return out.exitCode == 0 && features.all fun f => defined.any (·.take 2 == ["#define", s!"__{f}__"])

/-- Inspect and classify a `.lean` source file or pre-elaborated `--from-olean <Mod>` module under `mode`,
    falling back to `withElaboratedFile` when a candidate `.olean` is absent, stale, or fails before
    validation starts (`withIngestInput`). Both routes run `ingestValidatedForMode`; `strict` makes
    every rejection throw (the CLI default). -/
def classifyAndEmitSource (filePath : String) (mode : BackendMode) (arch : TargetArch := .x86_64)
    (ltoMode : String := "off") (fromOlean? : Option Lean.Name := none) (strict : Bool := false)
    (mutate : LNIR0.Module → LNIR0.Module := id) (enableDataflow : Bool := false)
    (onPlan : List Algorithm.Plan → List TreeRule.Plan → IO Unit := fun _ _ => pure ()) (useRules : Bool := false)
    (workers : Lean.Environment → IO Nat := fun _ => pure 1) :
    IO (LNIR0.Module × BackendReceipt × String) :=
  withIngestInput filePath fromOlean?
    (fun validationStarted label targetMod => do
      let (rawMod, initFallbacks, directImportMods, cOut, cands) ←
        ingestFromOleanRaw label targetMod mode strict mutate validationStarted enableDataflow
      if mode == .lnir && directImportMods.any (· != `Init) then
        throw <| IO.userError "[lean-native] --backend=lnir standalone driver supports only Init imports"
      let (closedMod, recp) ← classifyFromIngested label rawMod initFallbacks mode arch ltoMode
        enableDataflow cands
      return (closedMod, recp, cOut))
    fun effectiveSrcPath => do
      let base ← if mode == .hybrid && (← IO.getEnv "LEAN_NATIVE_E2") == some "1" then
        some <$> Algorithm.patternBase (← resolveLeanSysroot) else pure none
      withElaboratedFile effectiveSrcPath `Main (e2Base := base) do
        if mode == .lnir then
          let env ← Lean.getEnv
          if env.header.imports.any (fun imp => imp.module != `Init) then
            Lean.throwError "[lean-native] --backend=lnir standalone driver supports only Init imports"
        let user ← Lean.getEnv
        -- The kernels are matched and certified here, before a rule can change anything: the environment holds the
        -- user's functions and nothing else, so each theorem is about the user's function.
        let plans ← match base with
          | some init => Algorithm.plans init user (← workers user)
          | none => pure []
        -- The C part defines and calls an exported function under its chosen name; a wrapper would never run.
        let exported := (Lean.Compiler.LCNF.impureExt.getState user).toList.filterMap fun (n, _) =>
          if Lean.isExport user n then some (n.mangle "l_") else none
        for (s, _) in plans do
          if exported.contains s then IO.eprintln s!"[K1] {s}: original function kept, it has a C name of its own"
        let plans := plans.filter (!exported.contains ·.1)
        let plans ← if plans.any (fun p => p.2.abi == .crc) then do
          let ok ← if arch == .x86_64 then targetHas ["AVX512F", "VPCLMULQDQ"] else pure false
          pure (plans.filter fun p => ok || p.2.abi != .crc)
        else pure plans
        let trees ← if base.isSome then TreeRule.plans user (exported ++ plans.map (·.1)) else pure []
        -- Zero-EmitC `--backend=lnir`: no `EmitC` stock C is generated at all (`stockC = ""`).
        let emitC := if mode == .lnir then pure "" else Lean.Compiler.LCNF.emitC `Main
        let classify (plans : List Algorithm.Plan) (trees : List TreeRule.Plan) := do
          let cOut ← emitC
          let (rawMod, initFallbacks) ← ingestValidatedForMode effectiveSrcPath mode strict mutate
          let engine ← if useRules then RuleEngine.engineCode.get else pure {}
          let own := engine.toList.map (LCNFIngest.mangleDeclName "")
          let (ownDecls, decls) := rawMod.decls.partition (own.contains ·.name)
          -- The C part defines an exported function only under its chosen name, so nothing resolves to its other name.
          let env ← Lean.getEnv
          let exported := (Lean.Compiler.LCNF.impureExt.getState env).toList.filterMap fun (n, _) =>
            if Lean.isExport env n then some (LCNFIngest.mangleDeclName "" n) else none
          let rawMod := { rawMod with decls, externSigs := rawMod.externSigs.filter (!exported.contains ·.1) }
          let initFallbacks := initFallbacks ++ ownDecls.map fun d => (d.name, "rules_engine_code")
          -- A function that a rule changed does not follow its definition any more: it is refused here.
          let cands ← if enableDataflow then stockCandidates "" else pure []
          let (closedMod, recp) ← classifyFromIngested effectiveSrcPath rawMod initFallbacks mode arch ltoMode
            enableDataflow cands (protectedSyms := plans.map (·.1) ++ trees.map (·.sym))
          return (closedMod, recp, cOut)
        let (plans, trees) ← if !useRules then pure (plans, trees) else do
          -- A function belongs to a kernel only if its proved wrapper passes every check of `emitPlan`, so build the
          -- module once without rules. What the wrapper refuses is offered to the rules.
          RuleEngine.engineCode.set {}
          let proved := plans.filter (Wrapped.isProved ·.2)
          let taken ← if proved.isEmpty && trees.isEmpty then pure [] else do
            let (m, _, c) ← classify proved trees
            Lean.setEnv user
            pure ((emitPlan m arch (Algorithm.sequentialPlans proved) c trees).elim [] (·.placed))
          let names := (Lean.Compiler.LCNF.impureExt.getState user).toList.map (·.1)
          let own (n : Lean.Name) : Bool := taken.contains (n.mangle "l_")
          let mut takenNames : Lean.NameSet := {}
          for n in names do if own n then takenNames := takenNames.insert n
          let clean := Lean.Compiler.LCNF.passManagerExt.modifyState user fun (ns, m) =>
            (ns, { m with impurePasses := m.impurePasses.filter fun p => !Algorithm.passes.contains p.name })
          let ctx ← read
          let sysroot ← resolveLeanSysroot
          let rules (useFilters : Bool) := RuleEngine.run clean ctx.fileName ctx.fileMap sysroot takenNames useFilters
          -- The filter kernel uses `llvm.experimental.vector.compress`. Clang translates it wrongly for SVE, so filters
          -- are taken only where it is the AVX-512 instruction; elsewhere the user's own code stays.
          let compress ← if arch == .x86_64 then targetHas ["AVX512F"] else pure false
          let mut env ← rules (base.isSome && compress)
          let mut filters : List Algorithm.Plan := []
          -- The rules proved that the user's function calls a function they made for the filter; the kernel gets a theorem
          -- about that function.
          for (n, p) in ← RuleEngine.filterFns.get do
            let plan := Wrapped.filterPlan filters.length p
            let sym := n.mangle "l_"
            if let some q := Wrapped.proved? plan then
              if ← Wrapped.certified env q n sym then
                filters := filters ++ [(sym, plan)]
                IO.eprintln s!"[route] {n}: R, then K, proved kernel {plan.kernel.name}"
                continue
            IO.eprintln s!"[route] {n}: no kernel, the rules run again without filters"
            filters := []
            env ← rules false
            break
          let changed ← RuleEngine.replacedCode.get
          if let some n := takenNames.toList.find? changed.contains then
            Lean.throwError m!"[lean-native] the rules changed {n}, which a proved kernel replaces"
          Lean.setEnv env
          let find (e : Lean.Environment) (n : Lean.Name) := (Lean.Compiler.LCNF.impureExt.getState e).find? n
          let borrows (e : Lean.Environment) (n : Lean.Name) := (find e n).map (·.params.map (·.borrow))
          for n in names do
            if own n then IO.eprintln s!"[route] {n}: K, proved kernel"
            else if changed.contains n then IO.eprintln s!"[route] {n}: R, rules"
          let kept := (names.filter fun n => !own n && !changed.contains n && !n.isInternalDetail).map (·.toString)
          IO.eprintln s!"[route] neither: {" ".intercalate (kept.toArray.qsort (· < ·)).toList}"
          -- A plan without a theorem is used only for a function the rules left as it was.
          let rest := names.filter fun n => !changed.contains n && borrows user n == borrows env n
          let rest := rest.map (·.mangle "l_")
          pure (filters ++ plans.filter fun p => taken.contains p.1 || (!Wrapped.isProved p.2 && rest.contains p.1),
            trees.filter fun p => taken.contains p.sym)
        let syms := plans.map (·.1) ++ trees.map (·.sym)
        let (closedMod, recp, cOut) ← classify plans trees
        if !syms.isEmpty then
          onPlan plans trees
          return (closedMod, { recp with provedDecls := recp.provedDecls.filter (!syms.contains ·), fullyProvedClosure := false }, cOut)
        return (closedMod, recp, cOut)

/-- The `ingest-check` CLI gate: ingest `filePath` (or `--from-olean <modName>`, choosing the input
    through `withIngestInput` exactly as `classifyAndEmitSource` does) and run
    `IngestValidate.validateDecl` on every declaration, returning
    `(validated decl names, rejected decl names)`. -/
def ingestValidateInput (filePath : String) (fromOlean? : Option Lean.Name := none)
    (modName : Lean.Name := `Main) (mutate : LNIR0.Module → LNIR0.Module := id) :
    IO (List String × List String) := do
  let summarize (r : LNIR0.Module × List (String × String) × List String) : List String × List String :=
    (r.1.decls.map (·.name), r.2.2)
  withIngestInput filePath fromOlean?
    (fun validationStarted label targetMod => summarize <$> withImportedOlean targetMod fun pkgPfx _ _ => do
      validationStarted.set true
      IngestValidate.ingestValidatedModule label pkgPfx mutate)
    fun effectiveSrcPath => summarize <$> withElaboratedFile effectiveSrcPath modName
      (IngestValidate.ingestValidatedModule effectiveSrcPath "" mutate)

/-- Built-in rejected mutant: declaration `sym` with its last binder renamed to its first binder's name. -/
def dupBinderMutant (sym : String) (m : LNIR0.Module) : LNIR0.Module :=
  { m with decls := m.decls.map fun d =>
      match d.params with
      | p :: _ :: _ => if d.name == sym then { d with params := d.params.dropLast ++ [{ d.params.getLast! with name := p.name }] } else d
      | _ => d }

/-- Built-in rejected mutant fixture for CLI fail-closed checks: `LEAN_NATIVE_INGEST_MUTANT=<sym>`
    applies `dupBinderMutant sym` to the ingest output before validation. Validation still runs on
    the mutated module, so the variable can only add rejections, never admit a declaration. -/
def ingestMutantFromEnv : IO (LNIR0.Module → LNIR0.Module) := do
  match (← IO.getEnv "LEAN_NATIVE_INGEST_MUTANT").getD "" with
  | "" => return id
  | sym => return dupBinderMutant sym

def runCheckedCmd (cmd : String) (args : Array String) : IO String := do
  let out ← IO.Process.output { cmd := cmd, args := args }
  if out.exitCode != 0 then
    throw <| IO.userError s!"[lean-native] command failed ({cmd} {args.toList}): {out.stderr}"
  return out.stdout

/-- Zero-EmitC `--backend=lnir` process entry (`driver_main.c`). Initializes the Lean runtime
    directly (`lean_initialize_runtime_module` + `initialize_Init(1)` — no `initialize_Main` from a
    stock `EmitC` `main.c`), then hands control to `lean_run_main(&run_main, argc, argv)` where the
    `run_main` shim invokes the natively-lowered `_lean_main` in `lnir.o` (building its `List String`
    argument as `lean_alloc_ctor(1,2,0)` nodes of `lean_mk_string(argv[i])` when the ingested `main`
    takes 1 parameter). `main` returns `(int)lean_unbox_uint32(lean_io_result_get_value(res))`: the
    exact `UInt32` exit code for `IO UInt32`, and `0` for `IO Unit` (`Unit.unit` is `lean_box(0)`). -/
def lnirDriverMainC (arityOne : Bool) : String :=
  let mainDecl : String :=
    if arityOne then "extern lean_object * _lean_main(lean_object * args);\n"
    else "extern lean_object * _lean_main(void);\n"
  let runMain : String :=
    if arityOne then
      "static lean_object * run_main(int argc, char ** argv) {\n" ++
      "  lean_object * lst = lean_box(0);\n" ++
      "  int i = argc;\n" ++
      "  while (i > 1) {\n" ++
      "    lean_object * node;\n" ++
      "    i--;\n" ++
      "    node = lean_alloc_ctor(1, 2, 0);\n" ++
      "    lean_ctor_set(node, 0, lean_mk_string(argv[i]));\n" ++
      "    lean_ctor_set(node, 1, lst);\n" ++
      "    lst = node;\n" ++
      "  }\n" ++
      "  return _lean_main(lst);\n" ++
      "}\n"
    else
      "static lean_object * run_main(int argc, char ** argv) {\n" ++
      "  (void)argc;\n" ++
      "  (void)argv;\n" ++
      "  return _lean_main();\n" ++
      "}\n"
  let runRes : String :=
    "  lean_object * mres = lean_run_main(&run_main, argc, argv);\n" ++
    "  lean_finalize_task_manager();\n" ++
    "  if (lean_io_result_is_ok(mres)) {\n" ++
    "    int code = (int)lean_unbox_uint32(lean_io_result_get_value(mres));\n" ++
    "    lean_dec_ref(mres);\n" ++
    "    return code;\n" ++
    "  }\n" ++
    "  lean_io_result_show_error(mres);\n" ++
    "  lean_dec_ref(mres);\n" ++
    "  return 1;\n"
  "#include <lean/lean.h>\n" ++
  "extern void lean_initialize_runtime_module(void);\n" ++
  "extern void lean_io_mark_end_initialization(void);\n" ++
  "extern void lean_init_task_manager(void);\n" ++
  "extern void lean_finalize_task_manager(void);\n" ++
  "extern lean_object * initialize_Init(uint8_t builtin);\n" ++
  mainDecl ++
  "char ** lean_setup_args(int argc, char ** argv);\n" ++
  runMain ++
  "int main(int argc, char ** argv) {\n" ++
  "  argv = lean_setup_args(argc, argv);\n" ++
  "  lean_initialize_runtime_module();\n" ++
  "  lean_object * res = initialize_Init(1);\n" ++
  "  lean_io_mark_end_initialization();\n" ++
  "  if (!lean_io_result_is_ok(res)) {\n" ++
  "    lean_io_result_show_error(res);\n" ++
  "    lean_dec_ref(res);\n" ++
  "    lean_finalize_task_manager();\n" ++
  "    return 1;\n" ++
  "  }\n" ++
  "  lean_dec_ref(res);\n" ++
  "  lean_init_task_manager();\n" ++
  runRes ++
  "}\n"

/-- Extract the emitted module initializer `LEAN_EXPORT lean_object* initialize_<Mod>(uint8_t ...)`
    from `stock.c`, defaulting to `"initialize_Main"`. -/
def extractModuleInitSym (stockC : String) : String :=
  let hits := (stockC.splitOn "\n").filterMap fun line =>
    match extractExportedDefSym? line with
    | some sym => if sym.startsWith "initialize_" then some sym else none
    | none => none
  hits.getLastD "initialize_Main"

/-- Compile and link an already-classified `(nativeMod, receipt, stockC)` bundle to a native binary at `outBin`. -/
def buildExecutableFromClassified (nativeMod : LNIR0.Module) (receipt : BackendReceipt)
    (stockC outBin : String) (arch : TargetArch := TargetArch.hostDefault)
    (optFlag : String := "-O3") (ltoMode : String := "off")
    (preEmittedLLVM? : Option String := none)
    (seeLinkInputs : Array String → IO Unit := fun _ => pure ()) (irFlags : Array String := #[]) :
    IO (LNIR0.Module × String × BackendReceipt) := do
  if ltoMode != "off" && ltoMode != "thin" then
    throw <| IO.userError s!"[lean-native] invalid --lto value '{ltoMode}' (expected 'off' or 'thin')"
  let sysroot ← resolveLeanSysroot
  let clangBin ← resolveClangBin sysroot
  let includeDir := (sysroot / "include").toString
  let clangBuiltinInc := sysroot / "include" / "clang"
  let bundledIncFlags : Array String :=
    if clangBin == (sysroot / "bin" / "clang").toString && (← clangBuiltinInc.pathExists) then
      #["-isystem", clangBuiltinInc.toString]
    else #[]
  let cpuFlags : Array String := match ← IO.getEnv "LEAN_NATIVE_MARCH" with
    | some cpu => if cpu.isEmpty then #[] else #[s!"-march={cpu}"]
    | none => #[]
  -- the runtime header checks tags and bounds of every array access unless NDEBUG is set
  let cpuFlags := if (← IO.getEnv "LEAN_NATIVE_RULES") == some "1" then
      -- clang turns the selects of a search back into branches, which the data makes unpredictable
      cpuFlags ++ #["-DNDEBUG", "-mllvm", "-x86-cmov-converter=false", "-mllvm", "-disable-cgp-select2branch"]
    else cpuFlags
  let bundledIncFlags := bundledIncFlags ++ cpuFlags
  let libLeanDir := (sysroot / "lib" / "lean").toString
  let nonce ← IO.monoNanosNow
  let tmpBase := (← IO.getEnv "TMPDIR").getD "/tmp"
  let workDir := System.FilePath.mk s!"{tmpBase}/lean-native-build-{nonce}"
  IO.FS.createDirAll workDir
  try
    let overriddenNames := nativeMod.decls.map (·.name)
    let stockCPath := (workDir / "stock.c").toString
    let mainWrapperPath := (workDir / "driver_main.c").toString
    let stockObj := (workDir / "stock.o").toString
    let mainObj := (workDir / "driver_main.o").toString
    let llOutPath := s!"{outBin}.lnir.ll"
    let mut linkInputs : Array String := #[]
    let mut stockHasMain := false
    if receipt.mode == .lnir then
      -- Zero-EmitC `--backend=lnir`: neither `stock.c` nor `stock.o` is emitted or compiled. The
      -- stock entry `_lean_main` lowered natively (see `classifyFromIngested`), so `driver_main.c`
      -- initializes the Lean runtime directly (`initialize_Init(1)`, no `initialize_Main`) and
      -- dispatches `_lean_main` in `lnir.o` through `lean_run_main`.
      let arityOne ←
        match nativeMod.decls.find? (fun d => d.name == "_lean_main") with
        | some md =>
          if md.params.length == 1 then pure true
          else if md.params.length == 0 then pure false
          else throw <| IO.userError "[lean-native] --backend=lnir requires _lean_main with arity 0 or 1"
        | none => throw <| IO.userError "[lean-native] --backend=lnir requires compiled native _lean_main"
      IO.FS.writeFile mainWrapperPath (lnirDriverMainC arityOne)
      let _ ← runCheckedCmd clangBin (#["-c", optFlag, "-I", includeDir] ++ bundledIncFlags ++ #[mainWrapperPath, "-o", mainObj])
      linkInputs := #[mainObj]
    else
      let effectiveStockC := stripOverriddenCDefs stockC overriddenNames ++
        constReadWrappers nativeMod
      let initSym := extractModuleInitSym effectiveStockC
      IO.FS.writeFile stockCPath effectiveStockC
      IO.FS.writeFile mainWrapperPath (
        "#include <lean/lean.h>\n" ++
        "extern void lean_initialize_runtime_module(void);\n" ++
        "extern void lean_initialize(void);\n" ++
        "extern void lean_io_mark_end_initialization(void);\n" ++
        "extern void lean_init_task_manager(void);\n" ++
        "extern void lean_finalize_task_manager(void);\n" ++
        s!"extern lean_object * {initSym}(uint8_t builtin);\n" ++
        "extern lean_object * _lean_main(void);\n" ++
        "char ** lean_setup_args(int argc, char ** argv);\n" ++
        "int main(int argc, char ** argv) {\n" ++
        "  argv = lean_setup_args(argc, argv);\n" ++
        "  lean_initialize_runtime_module();\n" ++
        "  lean_set_panic_messages(false);\n" ++
        s!"  lean_object * res = {initSym}(1);\n" ++
        "  lean_io_mark_end_initialization();\n" ++
        "  if (lean_io_result_is_ok(res)) {\n" ++
        "    lean_dec_ref(res);\n" ++
        "    lean_init_task_manager();\n" ++
        "    res = _lean_main();\n" ++
        "  }\n" ++
        "  lean_finalize_task_manager();\n" ++
        "  if (lean_io_result_is_ok(res)) {\n" ++
        "    lean_dec_ref(res);\n" ++
        "    return 0;\n" ++
        "  } else {\n" ++
        "    lean_io_result_show_error(res);\n" ++
        "    lean_dec_ref(res);\n" ++
        "    return 1;\n" ++
        "  }\n" ++
        "}\n"
      )
      stockHasMain := (effectiveStockC.splitOn "\nint main(").length > 1 || effectiveStockC.startsWith "int main("
      if cpuFlags.contains "-disable-cgp-select2branch" then
        -- Rules on. clang joins four byte loads to a word load before it has merged equal addresses, and then never again:
        -- packed arrays would be read as vectors of bytes. The first half of the pipeline (`-flto=thin`), written out and
        -- followed by the whole one, joins them.
        let half := (workDir / "stock.bc").toString
        let _ ← runCheckedCmd clangBin (#["-c", optFlag, "-flto=thin", "-I", includeDir] ++ bundledIncFlags ++ #[stockCPath, "-o", half])
        let _ ← runCheckedCmd clangBin (#["-c", optFlag] ++ cpuFlags ++ #["-x", "ir", half, "-o", stockObj])
      else
        let _ ← runCheckedCmd clangBin (#["-c", optFlag, "-I", includeDir] ++ bundledIncFlags ++ #[stockCPath, "-o", stockObj])
      if !stockHasMain then
        let _ ← runCheckedCmd clangBin (#["-c", optFlag, "-I", includeDir] ++ bundledIncFlags ++ #[mainWrapperPath, "-o", mainObj])
      linkInputs := if stockHasMain then #[stockObj] else #[mainObj, stockObj]

    let ltoFlags : Array String := if ltoMode == "thin" then #["-flto=thin"] else #[]
    -- `LEAN_NATIVE_MARCH` wins
    let ltoFlags := if (← IO.getEnv "LEAN_NATIVE_E2") == some "1" && !cpuFlags.any (·.startsWith "-march=") then
      ltoFlags.push "-march=native" else ltoFlags

    if !nativeMod.decls.isEmpty then
      let llText ← match preEmittedLLVM? with
        | some txt => pure txt
        | none =>
          let some (txt, _) ← ArtifactCache.emitCachedModuleLLVMExtAttr? nativeMod arch ltoMode
            | throw <| IO.userError "[lean-native] verified LLVMLower failed on closed native cone"
          pure txt
      IO.FS.writeFile llOutPath llText
      let lnirObj := (workDir / "lnir.o").toString
      let rtArt ← resolveRuntimeArtifact ltoMode
      let mut rtExtraLinkObjs : Array String := #[]
      match rtArt with
      | .prebuiltBitcode bcPath =>
        let prebuiltOk ← try
          let _ ← runCheckedCmd clangBin (#["-c", optFlag, "-x", "ir", llOutPath,
            "-Xclang", "-mlink-builtin-bitcode", "-Xclang", bcPath.toString, "-o", lnirObj] ++ cpuFlags ++ ltoFlags ++ irFlags)
          pure true
        catch e =>
          let cFallback? ← try some <$> resolveRuntimeCPath catch _ => pure none
          match cFallback? with
          | some rtSrc =>
            let rtBc := (workDir / "lean_native_rt.bc").toString
            let _ ← runCheckedCmd clangBin (#["-c", "-emit-llvm", optFlag, "-I", includeDir] ++ bundledIncFlags ++ #[rtSrc.toString, "-o", rtBc])
            let _ ← runCheckedCmd clangBin (#["-c", optFlag, "-x", "ir", llOutPath,
              "-Xclang", "-mlink-builtin-bitcode", "-Xclang", rtBc, "-o", lnirObj] ++ cpuFlags ++ ltoFlags ++ irFlags)
            pure true
          | none => throw e
        if !prebuiltOk then
          throw <| IO.userError "[lean-native] bitcode runtime link failed"
      | .prebuiltObject objPath =>
        let _ ← runCheckedCmd clangBin (#["-c", optFlag, "-x", "ir", llOutPath, "-o", lnirObj] ++ cpuFlags ++ ltoFlags ++ irFlags)
        rtExtraLinkObjs := #[objPath.toString]
      | .cSource rtSrc =>
        -- Link the runtime as builtin bitcode into `lnir.o` when no prebuilt `.bc`/`.o` is present:
        -- shims are inlined and internalized (no `T` symbols), so no separate `lean_native_rt.o` is linked.
        let rtBc := (workDir / "lean_native_rt.bc").toString
        let _ ← runCheckedCmd clangBin (#["-c", "-emit-llvm", optFlag, "-I", includeDir] ++ bundledIncFlags ++ #[rtSrc.toString, "-o", rtBc])
        let _ ← runCheckedCmd clangBin (#["-c", optFlag, "-x", "ir", llOutPath,
          "-Xclang", "-mlink-builtin-bitcode", "-Xclang", rtBc, "-o", lnirObj] ++ cpuFlags ++ ltoFlags ++ irFlags)
      -- Verify exact token-level `nm` symbols: `stock.o` keeps 0 overridden definitions (hybrid
      -- only), and `lnir.o` (when not bitcode LTO) defines every native decl as `T` with 0
      -- init/closed symbols leaked.
      if receipt.mode != .lnir then
        let nmArgsStock := if arch.isDarwin then #["-g", stockObj] else #["--defined-only", stockObj]
        let stockSyms := parseNmSymbols (← runCheckedCmd "nm" nmArgsStock) arch.isDarwin
        for d in nativeMod.decls do
          if stockSyms.any (fun (ty, s) => ty != "U" && ty != "u" && s == d.name) then
            throw <| IO.userError s!"[lean-native] stock.o still defines overridden symbol {d.name}"
      if ltoMode == "off" then
        let nmArgsLnir := if arch.isDarwin then #["-g", lnirObj] else #["--defined-only", lnirObj]
        let lnirSyms := parseNmSymbols (← runCheckedCmd "nm" nmArgsLnir) arch.isDarwin
        for d in nativeMod.decls do
          if !lnirSyms.any (fun (ty, s) => ty == "T" && s == d.name) then
            throw <| IO.userError s!"[lean-native] nm verification failed: expected exact T symbol {d.name} in lnir.o"
        for (ty, s) in lnirSyms do
          if ty != "U" && ty != "u" && isInitOrClosedSym s then
            throw <| IO.userError s!"[lean-native] forbidden init/closed symbol {s} leaked into lnir.o"
        if receipt.mode == .lnir then
          let undefSyms := parseNmSymbols (← runCheckedCmd "nm" #["-u", lnirObj]) arch.isDarwin
          for (_, s) in undefSyms do
            if s.startsWith "l_" then
              throw <| IO.userError s!"[lean-native] --backend=lnir lnir.o references external stock-EmitC Lean symbol {s}"
      linkInputs :=
        if receipt.mode == .lnir then #[mainObj, lnirObj] ++ rtExtraLinkObjs
        else (if stockHasMain then #[] else #[mainObj]) ++ #[lnirObj] ++ rtExtraLinkObjs ++ #[stockObj]

    seeLinkInputs linkInputs
    -- with link-time optimisation the linker generates the code
    let selectFlags := if cpuFlags.contains "-disable-cgp-select2branch" && ltoMode == "thin" then
        #["-Wl,-mllvm,-x86-cmov-converter=false", "-Wl,-mllvm,-disable-cgp-select2branch"]
      else #[]
    let linkArgs : Array String :=
      #[optFlag] ++ cpuFlags ++ selectFlags ++ ltoFlags ++ linkInputs ++
      #[s!"-L{libLeanDir}", s!"-Wl,-rpath,{libLeanDir}", "-lleanshared", "-lm", "-lpthread", "-ldl", "-o", outBin]
    let _ ← runCheckedCmd clangBin linkArgs
    return (nativeMod, llOutPath, receipt)
  finally
    match ← IO.getEnv "LEAN_NATIVE_KEEP_WORK_DIR" with | some d => try IO.FS.rename workDir d catch _ => pure () | none => try IO.FS.removeDirAll workDir catch _ => pure ()

/-- Compile and link a `.lean` source file (or `--from-olean <Mod>`) to a native binary at `outBin` under `mode`. -/
def buildExecutable (filePath outBin : String) (mode : BackendMode)
    (arch : TargetArch := TargetArch.hostDefault) (optFlag : String := "-O3")
    (ltoMode : String := "off") (fromOlean? : Option Lean.Name := none) (strict : Bool := false)
    (enableDataflow : Bool := false) :
    IO (LNIR0.Module × String × BackendReceipt) := do
  let (nativeMod, receipt, stockC) ← classifyAndEmitSource filePath mode arch ltoMode fromOlean? strict
    (enableDataflow := enableDataflow)
  buildExecutableFromClassified nativeMod receipt stockC outBin arch optFlag ltoMode

end LeanNative.Driver.BuildExe
