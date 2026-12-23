import LeanNative.Driver.BuildExe
import LeanNative.Driver.ArtifactCache
import LeanNative.Par.Install

/-! # `--dataflow-workers`: parallel folds and maps in `build-exe`

recognise, mark, optimize, clear the mark, close the native cone, install, lower, check, link, publish.
Any refusal leaves nothing behind and the caller builds sequentially. -/
namespace LeanNative.Driver.Par
open LeanNative.Driver.BuildExe
open LeanNative.IR LeanNative.Backend.LLVMAst

abbrev flagName := "--dataflow-workers"

def parseWorkers (v : String) : Except String Nat :=
  match v.toNat? with
  | some n => if 1 ≤ n && n ≤ 16 && toString n == v then .ok n
    else .error s!"[lean-native] {flagName} expects 1..16, got '{v}'"
  | none => .error s!"[lean-native] {flagName} expects 1..16, got '{v}'"

/-- `some (W, fromEnv)` for `W ≥ 2`. The flag refuses unsupported forms; the variable is ignored there. -/
def workersOf (args : List String) (env? : Option String) (mode : BackendMode)
    (enableDataflow fromOlean : Bool) : Except String (Option (Nat × Bool)) := do
  let supported := mode == .hybrid && enableDataflow && !fromOlean
  match args.filter (·.startsWith flagName) with
  | [] =>
    match env? with
    | some v =>
      let W ← parseWorkers v
      return if supported && W > 1 then some (W, true) else none
    | none => return none
  | [a] =>
    if !a.startsWith (flagName ++ "=") then throw s!"[lean-native] use {flagName}=W"
    let W ← parseWorkers (a.drop (flagName.length + 1)).toString
    if !supported then
      throw s!"[lean-native] {flagName} needs --backend=hybrid --enable-dataflow and a source file"
    let opts := args.filter fun x => x == "--opt" || x.startsWith "--opt="
    if opts.length > 1 then throw s!"[lean-native] {flagName}: --opt given twice"
    if !["-O0", "-O1", "-O2", "-O3"].contains (findFlagValue args "--opt" "-O3") then
      throw s!"[lean-native] {flagName} supports --opt=-O0..-O3"
    if findFlagValue args "--lto" "off" != "off" then throw s!"[lean-native] {flagName} requires --lto=off"
    return if W > 1 then some (W, false) else none
  | _ => throw s!"[lean-native] {flagName} given more than once"
where
  findFlagValue (args : List String) (flag dflt : String) : String :=
    match args with
    | [] => dflt
    | a :: rest =>
      if a.startsWith (flag ++ "=") then (a.drop (flag.length + 1)).toString
      else if a == flag then rest.headD dflt
      else findFlagValue rest flag dflt

def sha256Of (path : String) : IO String := do
  let out ← IO.Process.output { cmd := "sha256sum", args := #[path] }
  return ((out.stdout.splitOn " ").headD "")

/-- Adds the parallel fields to a receipt's JSON object. -/
def withFields (json outBin : String) (specs : List (String × Nat × Nat)) (refused : Option String) :
    IO String := do
  let entry := fun (f, W, minN) =>
    s!"\{\"decl\":\"{f}\",\"worker\":\"{LeanNative.Par.workerName f}\",\"schedule\":\"static\",\"workers\":{W},\"min_n\":{minN}}"
  let fields := s!",\"dataflow_parallel\":[{",".intercalate (specs.map entry)}]" ++
    s!",\"executable_sha256\":\"{← sha256Of outBin}\"" ++
    (match refused with | some r => s!",\"dataflow_parallel_refused\":\"{r}\"" | none => "")
  return (json.dropEnd 1).toString ++ fields ++ "}"

def parallelPlans (env : Lean.Environment) : List (String × LeanNative.Par.Plan) :=
  let impure := (Lean.Compiler.LCNF.impureExt.getState env).toList.map (·.2.name)
  let found := impure.filterMap fun n =>
    (LeanNative.Par.recognise env n).map fun p => (sourcePos n, LCNFIngest.mangleDeclName "" n, p)
  (found.toArray.qsort fun a b => Prod.lexLt a.1 b.1).toList.map (·.2)
where
  /-- Line and column of the declaration; the compiler's declaration list is not in source order. -/
  sourcePos (n : Lean.Name) : Nat × Nat :=
    match Lean.declRangeExt.find? (level := .server) env n with
    | some r => (r.range.pos.line, r.range.pos.column)
    | none => (1000000000, 0)

/-- The module has `[init]`, `[builtin_init]` or `initialize` actions. -/
def hasStartup (env : Lean.Environment) : Bool :=
  env.constants.map₂.toList.any fun (n, _) =>
    Lean.isIOUnitInitFn env n || Lean.isIOUnitBuiltinInitFn env n ||
      (Lean.getInitFnNameFor? env n).isSome || (Lean.getBuiltinInitFnNameFor? env n).isSome

/-- Only the first loop in source order is compiled, unless `LEAN_NATIVE_DATAFLOW_ALL_LOOPS=1`. -/
def installLoops (closed : LNIR0.Module) (plans : List (String × LeanNative.Par.Plan)) (W minN : Nat)
    (all : Bool) : Except String (LNIR0.Module × List (String × LeanNative.Par.Plan)) := Id.run do
  let mut m := closed
  let mut specs : List (String × LeanNative.Par.Plan) := []
  let mut why : Option String := none
  for (f, p) in plans do
    match LeanNative.Par.installPar m f p W minN with
    | some m' =>
      m := m'
      specs := specs ++ [(f, p)]
      if !all then break
    | none =>
      let reason := match LeanNative.Par.candidate m f p W minN with
        | some c => if LeanNative.Par.parOk c f p W minN then "install" else "parOk"
        | none => "install"
      why := why <|> some reason
  return if specs.isEmpty then .error (why.getD "install") else .ok (m, specs)

/-- The linked file defines every parallel symbol and imports the thread functions. -/
def parLinkOk (exe : String) (specs : List String) : IO Bool := do
  let out ← IO.Process.output { cmd := "nm", args := #[exe] }
  if out.exitCode != 0 then return false
  let syms := (out.stdout.splitOn "\n").filterMap fun line =>
    match (line.splitOn " ").filter (!·.isEmpty) with
    | [_, t, s] => some (t, s)
    | [t, s] => some (t, s)
    | _ => none
  let defined (n : String) := syms.any fun (t, s) => (t == "T" || t == "t" || t == "W") && s == n
  let imported (n : String) := syms.any fun (t, s) => t == "U" && (s.splitOn "@").headD "" == n
  return specs.all (fun f =>
      [f, LeanNative.Par.seqName f, LeanNative.Par.workerName f, LeanNative.Par.startName f,
        LeanNative.Par.spawnName f, LeanNative.Par.joinName f].all defined) &&
    ["pthread_create", "pthread_join", "abort"].all imported

def withFlag (m : LNIR0.Module) (names : List String) (flag : String → Bool) : LNIR0.Module :=
  let set (d : LNIR0.Decl) : LNIR0.Decl :=
    bif names.contains d.name then { d with «recursive» := flag d.name } else d
  { m with decls := m.decls.map set }

abbrev Built := BackendReceipt × ArtifactCache.DeclCacheStats × String

def buildParallel (srcPath : String) (mode : BackendMode) (arch : TargetArch) (ltoMode optFlag outBin : String)
    (W : Nat) (mutate : LNIR0.Module → LNIR0.Module) : IO (Except String Built) := do
  let minN := LeanNative.Par.minItems W
  let (closed, recp, stockC, plans, startup) ← withElaboratedFile srcPath `Main do
    let cOut ← Lean.Compiler.LCNF.emitC `Main
    let (rawMod, fallbacks) ← ingestValidatedForMode srcPath mode true mutate
    let env ← Lean.getEnv
    let plans := parallelPlans env
    let marked := plans.map (·.1)
    let markedMod := withFlag rawMod marked fun _ => true
    let (closed, recp) ← classifyFromIngested srcPath markedMod fallbacks mode arch ltoMode true
      (dataflowCandidates env "")
    let cleared := withFlag closed marked fun n =>
      (rawMod.decls.find? (·.name == n)).any (·.recursive)
    return (cleared, recp, cOut, plans, hasStartup env)
  if plans.isEmpty then return .error "recognition"
  if startup then return .error "startup"
  let all := (← IO.getEnv "LEAN_NATIVE_DATAFLOW_ALL_LOOPS") == some "1"
  let (m, specs) ← match installLoops closed plans W minN all with
    | .ok r => pure r
    | .error why => return .error why
  if (LeanNative.Par.lowerPar m specs W minN arch).isNone then return .error "lowerPar"
  let ops := LeanNative.Par.withOps m specs
  let some (ll, stats) ← ArtifactCache.emitCachedModuleLLVM? ops arch ltoMode none false
    | return .error "lowerPar"
  let some ll := LeanNative.Par.finishPar m specs ll | return .error "lowerPar"
  if !LeanNative.Par.threadsOk m ll specs W minN then return .error "threadsOk"
  let some annotated := LeanNative.Backend.ExtAttrs.verifyAnnotatedExtAttrs? arch ll | return .error "lowerPar"
  let text := PP.ppModule annotated
  let out := System.FilePath.mk outBin
  let name := out.fileName.getD "a.out"
  let stage := System.FilePath.mk s!"{outBin}.stage-{← IO.monoNanosNow}"
  IO.FS.createDirAll stage
  -- GNU ld keeps the GLIBC version on imported names in the static symbol table; lld does not.
  let bfd : Array String ←
    if ← System.FilePath.pathExists "/usr/bin/ld.bfd" then pure #["--ld-path=/usr/bin/ld.bfd"] else pure #[]
  try
    let staged := (stage / name).toString
    try
      let _ ← buildExecutableFromClassified m recp stockC staged arch optFlag ltoMode (some text) bfd
    catch e =>
      IO.eprintln s!"{e}"
      return .error "link"
    if !(← parLinkOk staged (specs.map (·.1))) then return .error "link"
    let _ ← ArtifactCache.emitCachedModuleLLVM? ops arch ltoMode none true
    IO.FS.rename (stage / (name ++ ".lnir.ll")) (outBin ++ ".lnir.ll")
    IO.FS.rename staged outBin
    let json ← withFields recp.toJson outBin (specs.map fun (f, _) => (f, W, minN)) none
    return .ok (recp, stats, json)
  finally
    try IO.FS.removeDirAll stage catch _ => pure ()

end LeanNative.Driver.Par
