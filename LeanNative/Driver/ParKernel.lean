import LeanNative.Driver.Par

/-! # `--dataflow-workers` together with `LEAN_NATIVE_E2=1`

A proved kernel with a version for threads (`Wrapped.Parallel`) is built with it if the kernel of Lean has accepted
the theorem about threads for the user's function (`Algorithm.plans`). The module passes `Shape.placed`, the
premise of this theorem, and `Wrapped.soleThreads`; the executable passes the link check and the stack check. Any
refusal leaves nothing behind, and the caller builds the proved sequential version. -/
namespace LeanNative.Driver.Par
open LeanNative.Driver.BuildExe
open LeanNative.IR LeanNative.Backend.LLVMAst

/-- The number of workers for proved kernels; `none` without `LEAN_NATIVE_E2=1` or below 2. -/
def kernelWorkers (args : List String) (mode : BackendMode) (enableDataflow fromOlean : Bool) : IO (Option Nat) := do
  if (← IO.getEnv "LEAN_NATIVE_E2") != some "1" then return none
  IO.ofExcept (workersOf args mode enableDataflow fromOlean (← glibcHost))

/-- For each loop the functions that run on a thread, from the outside to the inside. -/
def kernelChains (s : Loop.Threaded) : List (List String) :=
  s.pars.map fun P => [ThreadRules.startName P.name, ThreadRules.workerName P.name, P.chunk.name]

/-- The entry of the receipt. -/
def kernelEntry (f : String) (s : Loop.Threaded) (W : Nat) : String :=
  let pays := (Wrapped.table.findSome? fun q => q.parallel.bind fun p =>
    if p.stage.name == s.name then some (p.pays W) else none).getD ""
  s!"\{\"decl\":\"{escJson f}\",\"kernel\":\"{escJson s.name}\",\"worker\":\"{escJson (",".intercalate (s.pars.map (·.chunk.name)))}\",\"schedule\":\"static\",\"workers\":{W},\"threads_if\":\"{escJson pays}\"}"

/-- The parallel executable, or the reason why there is none. With `useRules` every proved plan and every tree walk
has to be placed: the rules left these functions to them. -/
def buildKernels (m : LNIR0.Module) (recp : BackendReceipt) (stockC : String)
    (plans : List Algorithm.Plan) (trees : List TreeRule.Plan) (useRules : Bool) (arch : TargetArch) (optFlag outBin : String) : IO (Except String String) := do
  if plans.all (·.2.workers < 2) then return .error "no kernel with an accepted theorem about threads"
  let some r := emitPlan m arch plans stockC trees | return .error "module"
  let { text, notes, placed, threads } := r
  let needed := plans.filter fun p => Wrapped.isProved p.2 && (useRules || p.2.workers > 1)
  let walksOk := !useRules || trees.all (placed.contains ·.sym)
  if threads.isEmpty || !walksOk || !needed.all (placed.contains ·.1) then return .error s!"module: {"; ".intercalate notes}"
  let out := System.FilePath.mk outBin
  let name := out.fileName.getD "a.out"
  let stage := System.FilePath.mk s!"{outBin}.stage-{← IO.monoNanosNow}"
  IO.FS.createDirAll stage
  let inputs ← IO.mkRef (#[] : Array Input)
  try
    let staged := (stage / name).toString
    let csv := (stage / "attributes.csv").toString
    IO.FS.writeFile csv (noMemset (threads.flatMap fun (_, s, _) => (kernelChains s).flatten))
    try
      let _ ← buildExecutableFromClassified m recp stockC staged arch optFlag "off" (some text)
        (fun paths => do inputs.set (← inputSymbols paths)) (noMemsetFlags csv)
    catch ex =>
      IO.eprintln s!"{ex}"
      return .error "link"
    let names := threads.flatMap fun (f, s, W) => f :: (s.fns W).map (·.name)
    if !(← parLinkOk staged (← inputs.get) names) then return .error "link"
    for (_, s, _) in threads do
      for chain in kernelChains s do
        if !(← stackOk staged chain) then return .error "stack"
    IO.FS.rename (stage / (name ++ ".lnir.ll")) (outBin ++ ".lnir.ll")
    IO.FS.rename staged outBin
    for n in notes do IO.eprintln s!"[K1] {n}"
    return .ok (← withFields recp.toJson outBin none none (threads.map fun (f, s, W) => kernelEntry f s W))
  finally
    try IO.FS.removeDirAll stage catch _ => pure ()

/-- The stage-4 receipt of a parallel build, with its own policy digest. -/
def kernelReceipts (mode : BackendMode) (arch : TargetArch) (ltoMode optFlag : String) (enableDataflow : Bool)
    (W : Nat) (targetDigest : IO String) (stage4Out : String) (recp : BackendReceipt) : IO Unit := do
  let policy := ArtifactCache.computePolicyBlake3 mode arch ltoMode optFlag enableDataflow
  let digest := ArtifactCache.blake3Str s!"{policy}\nkernel-par={ThreadRules.interfaceVersion}\nworkers={W}"
  let _ ← ArtifactCache.emitStage4Receipt (← targetDigest) digest recp {} stage4Out

/-- As `tryBuild`, for a program with plans of proved kernels. -/
def tryKernels (m : LNIR0.Module) (recp : BackendReceipt) (stockC : String)
    (plans : List Algorithm.Plan) (trees : List TreeRule.Plan) (useRules : Bool) (arch : TargetArch) (optFlag outBin recPath : String) (start : Nat)
    (receipts : BackendReceipt → IO Unit) : IO (Bool × Option String) := do
  match ← buildKernels m recp stockC plans trees useRules arch optFlag outBin with
  | .ok json =>
    receipts recp
    if !recPath.isEmpty then ArtifactCache.writeFileAtomic recPath (json ++ "\n")
    IO.println json
    Telemetry.emit recp ((← IO.monoMsNow) - start)
    return (true, none)
  | .error reason =>
    IO.eprintln s!"[lean-native] --dataflow-workers: proved kernels built sequentially ({reason})"
    return (false, some reason)

end LeanNative.Driver.Par
