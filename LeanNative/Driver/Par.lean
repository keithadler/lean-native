import LeanNative.Driver.BuildExe
import LeanNative.Driver.ArtifactCache
import LeanNative.Driver.ParRecognise
import LeanNative.Backend.ParLLVMCheck

/-! # `--dataflow-workers`: one parallel fold in `build-exe`

Rule 2 marks the function, optimize, clear the mark, close the native cone, `installPar`, `lowerPar`,
`threadsOk`, link check, publish. Any refusal leaves nothing behind and the caller builds sequentially. -/
namespace LeanNative.Driver.Par
open LeanNative.Driver.BuildExe
open LeanNative.IR LeanNative.Backend.LLVMAst
open ThreadRules (seqName workerName startName spawnName joinName)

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

/-- Contract rule 13. -/
def minItems (W : Nat) : Nat := if W ≤ 4 then 65536 else 262144

def sha256Of (path : String) : IO String := do
  let out ← IO.Process.output { cmd := "sha256sum", args := #[path] }
  return ((out.stdout.splitOn " ").headD "")

/-- Adds the parallel fields to a receipt's JSON object. -/
def withFields (json outBin : String) (spec : Option (String × Nat × Nat)) (refused : Option String) :
    IO String := do
  let entry := fun (f, W, minN) =>
    s!"\{\"decl\":\"{f}\",\"worker\":\"{workerName f}\",\"schedule\":\"static\",\"workers\":{W},\"min_n\":{minN}}"
  let fields := s!",\"dataflow_parallel\":[{",".intercalate (spec.toList.map entry)}]" ++
    s!",\"executable_sha256\":\"{← sha256Of outBin}\"" ++
    (match refused with | some r => s!",\"dataflow_parallel_refused\":\"{r}\"" | none => "")
  return (json.dropEnd 1).toString ++ fields ++ "}"

/-- The function, its loop term and the declaration that rule 2 writes in place of the ingested one. -/
abbrev Marked := String × LeanNative.Replace.Exp × LNIR0.Decl

/-- How rule 2 picks a function. -/
abbrev Pick := Lean.Environment → LNIR0.Module → Option Marked

/-- Line and column of a declaration. -/
def sourcePos (env : Lean.Environment) (n : Lean.Name) : Nat × Nat :=
  match Lean.declRangeExt.find? (level := .server) env n with
  | some r => (r.range.pos.line, r.range.pos.column)
  | none => (1000000000, 0)

/-- The first recognised function in source order; the compiler's declaration list is not in that order. -/
def pickRecognised : Pick := fun env m =>
  let impure := (Lean.Compiler.LCNF.impureExt.getState env).toList.map (·.2.name)
  let ordered := (impure.map fun n => (sourcePos env n, n)).toArray.qsort fun a b => Prod.lexLt a.1 b.1
  ordered.toList.findSome? fun (_, n) => do
    let some (.defnInfo ci) := env.find? n | none
    let f := LCNFIngest.mangleDeclName "" n
    let d ← m.decls.find? (·.name == f)
    let (e, marked) ← ThreadRules.markPar d ci.value
    some (f, e, marked)

/-- The module has `[init]`, `[builtin_init]` or `initialize` actions. -/
def hasStartup (env : Lean.Environment) : Bool :=
  env.constants.map₂.toList.any fun (n, _) =>
    Lean.isIOUnitInitFn env n || Lean.isIOUnitBuiltinInitFn env n ||
      (Lean.getInitFnNameFor? env n).isSome || (Lean.getBuiltinInitFnNameFor? env n).isSome

/-- Why `installPar` answered `none`: `parOk` is asked about the module it checks, built here without it. -/
def installRefusal (m : LNIR0.Module) (f : String) (e : LeanNative.Replace.Exp) (W minN : Nat) : String :=
  match LeanNative.Replace.splitAtName f m.decls with
  | none => "install"
  | some (pre, _, post) =>
    let c := { m with decls := pre ++ ThreadRules.parallelParts f e W minN ++ post
                      externSigs := ThreadRules.without f m.externSigs }
    if ThreadRules.parOk c f e W minN then "install" else "parOk"

/-- The executable defines every parallel symbol once and imports the thread functions from glibc. -/
def parLinkOk (exe : String) (f : String) : IO Bool := do
  let out ← IO.Process.output { cmd := "nm", args := #[exe] }
  if out.exitCode != 0 then return false
  let syms := (out.stdout.splitOn "\n").filterMap fun line =>
    match (line.splitOn " ").filter (!·.isEmpty) with
    | [_, t, s] => some (t, s)
    | [t, s] => some (t, s)
    | _ => none
  let definedOnce (n : String) :=
    (syms.filter fun (t, s) => (t == "T" || t == "t" || t == "W") && s == n).length == 1
  let fromGlibc (n : String) := syms.any fun (t, s) => t == "U" && s.startsWith (n ++ "@GLIBC_")
  return [f, seqName f, workerName f, startName f, spawnName f, joinName f].all definedOnce &&
    ["pthread_create", "pthread_join", "abort"].all fromGlibc

/-- Clears the mark of rule 2 after the optimizer has run. -/
def unmarked (name? : Option String) (m : LNIR0.Module) : LNIR0.Module :=
  let clear (d : LNIR0.Decl) : LNIR0.Decl :=
    bif name? == some d.name then { d with «recursive» := false } else d
  { m with decls := m.decls.map clear }

abbrev Built := BackendReceipt × ArtifactCache.DeclCacheStats × String

def buildParallel (srcPath : String) (mode : BackendMode) (arch : TargetArch) (ltoMode optFlag outBin : String)
    (W : Nat) (mutate : LNIR0.Module → LNIR0.Module) (pick : Pick := pickRecognised) :
    IO (Except String Built) := do
  let minN := minItems W
  let (closed, recp, stockC, marked?, startup) ← withElaboratedFile srcPath `Main do
    let cOut ← Lean.Compiler.LCNF.emitC `Main
    let (rawMod, fallbacks) ← ingestValidatedForMode srcPath mode true mutate
    let env ← Lean.getEnv
    let marked? := pick env rawMod
    let name? := marked?.map (·.1)
    let markedMod := { rawMod with decls := rawMod.decls.map fun d =>
      match marked? with
      | some (f, _, d') => if d.name == f then d' else d
      | none => d }
    -- the marked function is not offered to the sequential rewrite, which would replace the loop
    let cands := (dataflowCandidates env "").filter fun c => some c.1 != name?
    let (closed, recp) ← classifyFromIngested srcPath markedMod fallbacks mode arch ltoMode true cands (unmarked name?)
    return (closed, recp, cOut, marked?, hasStartup env)
  let some (f, e, _) := marked? | return .error "recognition"
  if startup then return .error "startup"
  let some m := ThreadRules.installPar closed f e W minN | return .error (installRefusal closed f e W minN)
  let some ll := ThreadRules.lowerPar m f e W minN arch | return .error "lowerPar"
  -- the pass production runs on every module; it changes nothing that uses only `i64`, `i32` and `ptr`
  let some ll := LeanNative.Backend.ExtAttrs.verifyAnnotatedExtAttrs? arch ll | return .error "lowerPar"
  if !ThreadRules.threadsOk m ll f e W minN then return .error "threadsOk"
  let text := PP.ppModule ll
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
    catch ex =>
      IO.eprintln s!"{ex}"
      return .error "link"
    if !(← parLinkOk staged f) then return .error "link"
    IO.FS.rename (stage / (name ++ ".lnir.ll")) (outBin ++ ".lnir.ll")
    IO.FS.rename staged outBin
    let json ← withFields recp.toJson outBin (some (f, W, minN)) none
    return .ok (recp, {}, json)
  finally
    try IO.FS.removeDirAll stage catch _ => pure ()

end LeanNative.Driver.Par
