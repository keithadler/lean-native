import LeanNative.Driver.BuildExe
import LeanNative.Driver.ArtifactCache
import LeanNative.Driver.Telemetry
import LeanNative.Driver.ParRecognise
import LeanNative.Driver.ParStack
import LeanNative.Backend.ParLLVMCheck

/-! # `--dataflow-workers`: one parallel fold in `build-exe`

Rule 2 marks the function, optimize, clear the mark, close the native cone, `installPar`, `lowerPar`,
`threadsOk`, link check, stack check, publish. Any refusal leaves nothing behind and the caller builds sequentially. -/
namespace LeanNative.Driver.Par
open LeanNative.Driver.BuildExe
open LeanNative.IR LeanNative.Backend.LLVMAst

abbrev flagName := "--dataflow-workers"

def parseWorkers (v : String) : Except String Nat :=
  match v.toNat? with
  | some n => if 1 ≤ n && n ≤ 16 && toString n == v then .ok n
    else .error s!"[lean-native] {flagName} expects 1..16, got '{v}'"
  | none => .error s!"[lean-native] {flagName} expects 1..16, got '{v}'"

/-- A build-exe host this path accepts: x86-64 Linux with glibc. -/
def glibcHost : IO Bool := do
  let t := System.Platform.target
  unless t.startsWith "x86_64-" && t.endsWith "-linux-gnu" do return false
  try
    let out ← IO.Process.output { cmd := "getconf", args := #["GNU_LIBC_VERSION"] }
    return out.exitCode == 0 && out.stdout.startsWith "glibc "
  catch _ => return false

/-- `some W` for `W ≥ 2`; unsupported forms of the flag are errors. -/
def workersOf (args : List String) (mode : BackendMode) (enableDataflow fromOlean glibc : Bool) :
    Except String (Option Nat) := do
  match args.filter (·.startsWith flagName) with
  | [] => return none
  | [a] =>
    if !a.startsWith (flagName ++ "=") then throw s!"[lean-native] use {flagName}=W"
    let W ← parseWorkers (a.drop (flagName.length + 1)).toString
    if !(mode == .hybrid && enableDataflow && !fromOlean) then
      throw s!"[lean-native] {flagName} needs --backend=hybrid --enable-dataflow and a source file"
    if !glibc then throw s!"[lean-native] {flagName} needs an x86-64 Linux host with glibc"
    for opt in ["--opt", "--lto"] do
      if (args.filter fun x => x == opt || x.startsWith (opt ++ "=")).length > 1 then
        throw s!"[lean-native] {flagName}: {opt} given twice"
    if !["-O0", "-O1", "-O2", "-O3"].contains (findFlagValue args "--opt" "-O3") then
      throw s!"[lean-native] {flagName} supports --opt=-O0..-O3"
    if findFlagValue args "--lto" "off" != "off" then throw s!"[lean-native] {flagName} requires --lto=off"
    return if W > 1 then some W else none
  | _ => throw s!"[lean-native] {flagName} given more than once"
where
  findFlagValue (args : List String) (flag dflt : String) : String :=
    match args with
    | [] => dflt
    | a :: rest =>
      if a.startsWith (flag ++ "=") then (a.drop (flag.length + 1)).toString
      else if a == flag then rest.headD dflt
      else findFlagValue rest flag dflt

/-- Contract rule 13. -/
def minItems (W : Nat) : Nat := if W ≤ 4 then 65536 else 1048576

/-- The smallest number of bytes that a fold gives to threads: the least power of two at which every threaded round of
    Adler-32 was faster than every sequential one (`verification/par-bytes/bench.py --small`). -/
def minBytes (W : Nat) : Nat := if W ≤ 4 then 65536 else if W ≤ 8 then 131072 else 262144

def minOf (p : ThreadRules.Plan) (W : Nat) : Nat :=
  match p with | .sum _ => minItems W | .fold _ => minBytes W

/-- What a parallel build adds to its cache keys: declaration entries and the stage-4 receipt. -/
def cacheTag (W : Nat) : String :=
  s!"\npar={ThreadRules.interfaceVersion}\nworkers={W}\nmin_n={minItems W}\nmin_bytes={minBytes W}"

/-- `--zero` keeps coreutils from marking a path that contains a backslash or a newline. -/
def sha256Of (path : String) : IO String := do
  let out ← IO.Process.output { cmd := "sha256sum", args := #["--zero", "--", path] }
  let digest := (out.stdout.splitOn " ").headD ""
  unless out.exitCode == 0 && digest.length == 64 do
    throw <| IO.userError s!"[lean-native] sha256sum failed on {path}: {out.stderr}"
  return digest

/-- Adds the parallel fields and the digest of `outBin` to a receipt's JSON object. -/
def withFields (json outBin : String) (spec : Option (String × Nat × Nat)) (refused : Option String) :
    IO String := do
  let entry := fun (f, W, minN) =>
    s!"\{\"decl\":\"{escJson f}\",\"worker\":\"{escJson (ThreadRules.workerName f)}\",\"schedule\":\"static\",\"workers\":{W},\"min_n\":{minN}}"
  let fields := s!",\"dataflow_parallel\":[{",".intercalate (spec.toList.map entry)}]" ++
    s!",\"executable_sha256\":\"{← sha256Of outBin}\"" ++
    (match refused with | some r => s!",\"dataflow_parallel_refused\":\"{escJson r}\"" | none => "")
  return (json.dropEnd 1).toString ++ fields ++ "}"

/-- The function, its plan and the declaration that rule 2 writes in place of the ingested one. -/
abbrev Marked := String × ThreadRules.Plan × LNIR0.Decl

/-- How a function is picked: the module, and a condition on candidates, the test that their compiled code follows
    their definition. An error is the reason for the receipt. -/
abbrev Pick := LNIR0.Module → Lean.CoreM (Except String Marked × List (String × Lean.Expr))

/-- Line and column of a declaration. -/
def sourcePos (env : Lean.Environment) (n : Lean.Name) : Nat × Nat :=
  match Lean.declRangeExt.find? (level := .server) env n with
  | some r => (r.range.pos.line, r.range.pos.column)
  | none => (1000000000, 0)

/-- The plan of one definition and the declaration in place of its ingested one. -/
def planOf (d : LNIR0.Decl) (src : Lean.Expr) : Lean.CoreM (Except String (ThreadRules.Plan × LNIR0.Decl)) := do
  if let some (e, d') := ThreadRules.markPar d src then return .ok (.sum e, d')
  match ← try (ThreadRules.foldTerm? src).run' catch _ => pure (.error .shape) with
  | .ok F => return match ThreadRules.markFold d F with | some r => .ok r | none => .error "recognition"
  | .error .join => return .error "join"
  | .error .shape => return .error "recognition"

/-- The first recognised function in source order; the compiler's declaration list is not in that order.
    Also gives the candidates for which stock's code follows the definition. `join`: there is a fold over a byte
    array, but no joining law was derived for any. -/
def pickRecognised : Pick := fun m => do
  let env ← Lean.getEnv
  let impure := (Lean.Compiler.LCNF.impureExt.getState env).toList.map (·.2.name)
  let ordered := (impure.map fun n => (sourcePos env n, n)).toArray.qsort fun a b => Prod.lexLt a.1 b.1
  let mut found : List Marked := []
  let mut why := "recognition"
  for (_, n) in ordered do
    let some (.defnInfo ci) := env.find? n | continue
    let f := LCNFIngest.mangleDeclName "" n
    let some d := m.decls.find? (·.name == f) | continue
    match ← planOf d ci.value with
    | .ok (p, marked) =>
      if p matches .fold _ then
        unless (← try reachedCalls n catch _ => pure #[.anonymous]).all ThreadRules.quiet do continue
      found := (f, p, marked) :: found
    | .error e => if e == "join" then why := e
  let cands ← stockCandidates "" (fun f _ => found.any (·.1 == f)) (ThreadRules.addFresh env)
  match found.reverse.find? fun c => cands.any (·.1 == c.1) with
  | some c => return (.ok c, cands)
  | none => return (.error why, cands)

/-- The module has `[init]`, `[builtin_init]` or `initialize` actions. -/
def hasStartup (env : Lean.Environment) : Bool :=
  env.constants.map₂.toList.any fun (n, _) =>
    Lean.isIOUnitInitFn env n || Lean.isIOUnitBuiltinInitFn env n ||
      (Lean.getInitFnNameFor? env n).isSome || (Lean.getBuiltinInitFnNameFor? env n).isSome

/-- Why `installPar` answered `none`: `parOk` is asked about the module it checks, built here without it. -/
def installRefusal (m : LNIR0.Module) (f : String) (p : ThreadRules.Plan) (W minN : Nat) : String :=
  match LeanNative.Replace.splitAtName f m.decls with
  | none => "install"
  | some (pre, _, post) =>
    let c := { m with decls := pre ++ ThreadRules.parallelParts f p W minN ++ post
                      externSigs := ThreadRules.without f m.externSigs }
    if ThreadRules.parOk c f p W minN then "install" else "parOk"

/-- `(type, name)` of every symbol `nm` lists; `none` if `nm` cannot be run or refuses the file. -/
def nmSymbols (args : Array String) : IO (Option (List (String × String))) := do
  try
    let out ← IO.Process.output { cmd := "nm", args }
    if out.exitCode != 0 then return none
    return some <| (out.stdout.splitOn "\n").filterMap fun line =>
      match (line.splitOn " ").filter (!·.isEmpty) with
      | [_, t, s] => some (t, s)
      | [t, s] => some (t, s)
      | _ => none
  catch _ => return none

/-- The symbols of one object that is given to the linker. -/
abbrev Input := String × Option (List (String × String))

def inputSymbols (paths : Array String) : IO (Array Input) :=
  paths.mapM fun p => return (p, ← nmSymbols #[p])

def libcNames : List String := ["pthread_create", "pthread_join", "abort"]

/-- Our object `lnir.o` defines every parallel symbol once and leaves the thread functions undefined; no other
    object given to the linker defines any of them. -/
def objectsOk (inputs : Array Input) (f : String) : Bool :=
  let helpers := f :: ThreadRules.madeNames f
  let ours (i : Input) := (System.FilePath.mk i.1).fileName == some "lnir.o"
  let defines (t : String) := !["U", "w", "v"].contains t
  (inputs.filter ours).size == 1 && inputs.all fun i =>
    match i.2 with
    | none => false
    | some syms =>
      if ours i then
        helpers.all (fun n => (syms.filter fun (t, s) => defines t && s == n).length == 1) &&
          libcNames.all fun n => syms.any (·.2 == n) && syms.all fun (t, s) => s != n || t == "U"
      else syms.all fun (t, s) => !defines t || !(helpers ++ libcNames).contains s

/-- The objects pass `objectsOk`. The executable defines every parallel symbol once, the thread functions
    nowhere, and its dynamic symbol table, which the loader reads, imports each with a GLIBC version. -/
def parLinkOk (exe : String) (inputs : Array Input) (f : String) : IO Bool := do
  let some all ← nmSymbols #[exe] | return false
  let some dynamic ← nmSymbols #["-D", "--with-symbol-versions", exe] | return false
  let definedOnce (n : String) :=
    (all.filter fun (t, s) => (t == "T" || t == "t" || t == "W") && s == n).length == 1
  let fromGlibc (n : String) :=
    (all ++ dynamic).all (fun (t, s) => (s != n && !s.startsWith (n ++ "@")) || t == "U") &&
    dynamic.any fun (t, s) => t == "U" && s.startsWith (n ++ "@GLIBC_")
  return objectsOk inputs f && (f :: ThreadRules.madeNames f).all definedOnce && libcNames.all fromGlibc

/-- Clears the mark of rule 2 after the optimizer has run, and puts back the declaration that rule 2 wrote:
    `installPar` compares it exactly, and the optimizer may have written a division as a shift. -/
def unmarked (picked : Option Marked) (m : LNIR0.Module) : LNIR0.Module :=
  match picked with
  | some (f, _, d') => { m with decls := m.decls.map fun d => bif d.name == f then { d' with «recursive» := false } else d }
  | none => m

abbrev Built := BackendReceipt × ArtifactCache.DeclCacheStats × String

/-- What `classifyAndEmitSource` answers for the same source and `--enable-dataflow` when it elaborates the
    source, not when it reads a prebuilt `.olean`. -/
abbrev Sequential := IO (LNIR0.Module × BackendReceipt × String)

/-- Why the parallel build was refused, and the sequential one over what was already loaded. Elaborating again
    would load every import twice more, about 5 GB for `import Lean`: imported modules are never freed. -/
abbrev Refused := String × Sequential

/-- The candidates `stockCandidates pkgPfx` keeps, out of `kept`, those it keeps with `also` and `addFresh`: a
    candidate only `also` recognizes is not compared with stock there, and one that uses other definitions of the
    program is not kept, because there it is added to the fresh environment without them. -/
def sequentialCandidates (env : Lean.Environment) (kept : List (String × Lean.Expr)) : IO (List (String × Lean.Expr)) := do
  let toolchain ← env.header.moduleNames.mapM (IR.isToolchainModule ·)
  let known (n : Lean.Name) := (env.getModuleIdxFor? n).any fun i => toolchain[i.toNat]?.getD false
  return (dataflowCandidates env "").filter fun c =>
    (LeanNative.Dataflow.extractNormalized c.2 0).isNone ||
      (kept.any (·.1 == c.1) && ThreadRules.addedAlone env known c.2)

def buildParallel (srcPath : String) (mode : BackendMode) (arch : TargetArch) (ltoMode optFlag outBin : String)
    (W : Nat) (mutate : LNIR0.Module → LNIR0.Module) (pick : Pick := pickRecognised) :
    IO (Except Refused Built) := do
  let (closed, recp, stockC, picked, startup, sequential) ← withElaboratedFile srcPath `Main do
    let cOut ← Lean.Compiler.LCNF.emitC `Main
    let (rawMod, fallbacks) ← ingestValidatedForMode srcPath mode true mutate
    let env ← Lean.getEnv
    let (picked, all) ← pick rawMod
    let name? := picked.toOption.map (·.1)
    let markedMod := match picked with
      | .ok (f, p, d') => ThreadRules.withReadOps p
          { rawMod with decls := rawMod.decls.map fun d => if d.name == f then d' else d }
      | .error _ => rawMod
    -- the marked function is not offered to the sequential rewrite, which would replace the loop
    let cands := all.filter fun c => some c.1 != name?
    let (closed, recp) ← classifyFromIngested srcPath markedMod fallbacks mode arch ltoMode true cands (unmarked picked.toOption)
    let sequential : Sequential := do
      let (closed, recp) ← classifyFromIngested srcPath rawMod fallbacks mode arch ltoMode true
        (← sequentialCandidates env all)
      return (closed, recp, cOut)
    return (closed, recp, cOut, picked, hasStartup env, sequential)
  let refuse (reason : String) : Except Refused Built := .error (reason, sequential)
  let (f, e, _) ← match picked with | .ok c => pure c | .error why => return refuse why
  let minN := minOf e W
  if startup then return refuse "startup"
  -- `stockC` is the text `buildExecutableFromClassified` strips below
  if !ThreadRules.madeNamesFree stockC f then return refuse "install"
  let some m := ThreadRules.installPar closed f e W minN | return refuse (installRefusal closed f e W minN)
  -- Cached and fresh assembly must be the same module; entries are written only after the link check.
  -- A caller of a thread operation has no entry: its LLVM text does not parse before the calls are redirected.
  let withOps := ThreadRules.withThreadOps m f e
  let pending ← IO.mkRef (#[] : Array (System.FilePath × String))
  let some (base, stats) ← ArtifactCache.assembleCachedModule? withOps arch ltoMode none (cacheTag W)
    (fun p t => pending.modify (·.push (p, t))) (·.body.callees.any ThreadRules.reserved) | return refuse "lowerPar"
  if LeanNative.Backend.LLVMLower.assembleModule withOps arch != some base then return refuse "lowerPar"
  let some ll := ThreadRules.lowerParFrom base m f e W minN | return refuse "lowerPar"
  -- the pass production runs on every module; it changes nothing that uses only `i64`, `i32` and `ptr`
  let some ll := LeanNative.Backend.ExtAttrs.verifyAnnotatedExtAttrs? arch ll | return refuse "lowerPar"
  if !ThreadRules.threadsOk m ll f e W minN then return refuse "threadsOk"
  let text := PP.ppModule ll
  let out := System.FilePath.mk outBin
  let name := out.fileName.getD "a.out"
  let stage := System.FilePath.mk s!"{outBin}.stage-{← IO.monoNanosNow}"
  IO.FS.createDirAll stage
  let inputs ← IO.mkRef (#[] : Array Input)
  try
    let staged := (stage / name).toString
    try
      let _ ← buildExecutableFromClassified m recp stockC staged arch optFlag ltoMode (some text)
        fun paths => do inputs.set (← inputSymbols paths)
    catch ex =>
      IO.eprintln s!"{ex}"
      return refuse "link"
    if !(← parLinkOk staged (← inputs.get) f) then return refuse "link"
    if !(← stackOk staged (ThreadRules.startName f) (ThreadRules.workerName f)) then return refuse "stack"
    let json ← withFields recp.toJson staged (some (f, W, minN)) none
    IO.FS.rename (stage / (name ++ ".lnir.ll")) (outBin ++ ".lnir.ll")
    IO.FS.rename staged outBin
    for (p, t) in ← pending.get do ArtifactCache.writeCacheEntry p t
    return .ok (recp, stats, json)
  finally
    try IO.FS.removeDirAll stage catch _ => pure ()

/-- The receipt of a sequential build, with the refusal if a parallel one was asked for. -/
def sequentialJson (json outBin : String) : Option String → IO String
  | some reason => withFields json outBin none (some reason)
  | none => pure json

/-- The `build-exe` step for `--dataflow-workers`. `(true, _)`: the parallel build was published and reported.
    `(false, refused?)`: build sequentially. -/
def tryBuild (args : List String) (srcPath : String) (mode : BackendMode) (arch : TargetArch)
    (ltoMode optFlag outBin recPath : String) (enableDataflow fromOlean : Bool) (start : Nat)
    (targetDigest : IO String) (stage4Out : String) : IO (Bool × Option Refused) := do
  let some W ← IO.ofExcept (workersOf args mode enableDataflow fromOlean (← glibcHost)) | return (false, none)
  match ← buildParallel srcPath mode arch ltoMode optFlag outBin W (← ingestMutantFromEnv) with
  | .ok (recp, stats, json) =>
    let policy := ArtifactCache.computePolicyBlake3 mode arch ltoMode optFlag enableDataflow
    let policyDigest := ArtifactCache.blake3Str (policy ++ cacheTag W)
    let _ ← ArtifactCache.emitStage4Receipt (← targetDigest) policyDigest recp stats stage4Out
    if !recPath.isEmpty then ArtifactCache.writeFileAtomic recPath (json ++ "\n")
    IO.println json
    Telemetry.emit recp ((← IO.monoMsNow) - start)
    return (true, none)
  | .error (reason, sequential) =>
    IO.eprintln s!"[lean-native] --dataflow-workers: built sequentially ({reason})"
    return (false, some (reason, sequential))

end LeanNative.Driver.Par
