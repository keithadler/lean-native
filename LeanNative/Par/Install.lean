import LeanNative.Backend.LLVMLower
import LeanNative.Par.Emit

/-! # Installing parallel declarations and the thread code

`pthread_create`, `pthread_join` and `abort` occur only in the fixed functions below. -/
namespace LeanNative.Par
open LeanNative.IR LeanNative.IR.LNIR0
open LeanNative.Backend.LLVMAst LeanNative.Backend.LLVMLower

def helperNames (f : String) : List String :=
  [seqName f, workerName f, origName f, startName f, spawnName f, joinName f, storeName f]

def minItems (W : Nat) : Nat := if W ≤ 4 then 65536 else 262144

/-- Names that only the fixed functions or no declaration at all may mention. -/
def reserved : List String :=
  ["thread_start", "thread_join", "array_store", "pthread_create", "pthread_join", "abort"]

def mentions (d : Decl) (n : String) : Bool := ((reprStr d).splitOn ("\"" ++ n ++ "\"")).length > 1

/-- The declarations that must stand in the module for `f`. -/
def expected (m : Module) (f : String) (p : Plan) (W minN : Nat) : Option (List Decl) := do
  let d ← m.decls.find? (·.name == f)
  guard (d.params.map (·.ty) == p.params.map Plan.paramTy && d.retTy == p.retTy)
  let ns ← p.outer.needs
  let refs := arrayRefs p ns
  some [parentDecl p ns refs f W minN d.params, seqDecl p refs f, workerDecl p refs f]

/-- The whole gate on a module: bounds, exact declarations, free names. -/
def parOk (m : Module) (f : String) (p : Plan) (W minN : Nat) : Bool :=
  decide (1 < W) && decide (W ≤ 16) && decide (minN < 2 ^ 32) &&
  (match expected m f p W minN, p.outer.needs with
  | some ds, some ns =>
    let names := m.decls.map (·.name)
    ds.all (fun d => (m.decls.find? (·.name == d.name)).any (Decl.exactEq d)) &&
    m.decls.all (fun d => ds.any (·.name == d.name) ||
      (helperNames f ++ reserved).all (fun n => n == origName f && d.name == n || !mentions d n)) &&
    ds.all (fun d => reserved.all (!mentions d ·)) &&
    hasNoDupStr names &&
    (!needsOrig p ns || names.contains (origName f)) &&
    (helperNames f).all (fun n => !m.externSigs.any (·.1 == n))
  | _, _ => false)

/-- The module `installPar` checks. Apart from it, so a refusal can be named without calling `installPar`. -/
def candidate (m : Module) (f : String) (p : Plan) (W minN : Nat) : Option Module := do
  let d ← m.decls.find? (·.name == f)
  let ns ← p.outer.needs
  let taken := m.decls.map (·.name) ++ m.externSigs.map (·.1) ++ m.constReads.map (·.1)
  guard ((helperNames f).all (!taken.contains ·))
  let new ← expected m f p W minN
  let orig := if needsOrig p ns then [{ d with name := origName f }] else []
  some { m with decls := (m.decls.flatMap fun x => if x.name == f then new ++ orig else [x]) }

def installPar (m : Module) (f : String) (p : Plan) (W minN : Nat) : Option Module := do
  let m' ← candidate m f p W minN
  guard (parOk m' f p W minN)
  some m'

/-! ## Thread functions -/

abbrev ptrTy : LLVMType := .ptr 0
abbrev w64 : LLVMType := .int .i64
abbrev w32 : LLVMType := .int .i32

def at_ (r obj : String) (n : Nat) : LLVMInstr :=
  .getelementptr r true (.int .i8) (.reg obj) [(.i64, .constInt .i64 (BitVec.ofNat 64 n))]

def startFn (f : String) : LLVMFn :=
  { name := startName f, retTy := ptrTy, params := [{ name := "a", ty := ptrTy }], blocks := [
    { label := "entry", term := .ret (some (ptrTy, .reg "p")), body := [
      .call (some "r") w64 (workerName f) [(ptrTy, .reg "a")],
      .inttoptr "p" .i64 (.reg "r") 0] }] }

def spawnFn (f : String) : LLVMFn :=
  { name := spawnName f, retTy := w32, params := [{ name := "c", ty := ptrTy }, { name := "a", ty := ptrTy }], blocks := [
    { label := "entry", term := .ret (some (w32, .reg "s")), body := [
      at_ "t" "c" 8,
      .call (some "s") w32 "pthread_create"
        [(ptrTy, .reg "t"), (ptrTy, .constNull), (ptrTy, .global (startName f)), (ptrTy, .reg "a")]] }] }

def joinFn (f : String) : LLVMFn :=
  { name := joinName f, retTy := w32, params := [{ name := "c", ty := ptrTy }], blocks := [
    { label := "entry", term := .condBr (.reg "z") "ok" "bad", body := [
      at_ "t" "c" 8, .load "i" false w64 (.reg "t") 8, at_ "q" "c" 16,
      .call (some "s") w32 "pthread_join" [(w64, .reg "i"), (ptrTy, .reg "q")],
      .icmp "z" .eq w32 (.reg "s") (.constInt .i32 0)] },
    { label := "ok", term := .ret (some (w32, .reg "s")) },
    { label := "bad", term := .unreachable, body := [.call none .void "abort" []] }] }

/-- Slot `i` of an array object: the elements start at byte 24. -/
def storeFn (f : String) : LLVMFn :=
  { name := storeName f, retTy := w32
    params := [{ name := "a", ty := ptrTy }, { name := "i", ty := w64 }, { name := "v", ty := ptrTy }]
    blocks := [{ label := "entry", term := .ret (some (w32, .constInt .i32 0)), body := [
      at_ "d" "a" 24,
      .getelementptr "s" true ptrTy (.reg "d") [(.i64, .reg "i")],
      .store false ptrTy (.reg "v") (.reg "s") 8] }] }

def fixedFns (f : String) (p : Plan) : List LLVMFn :=
  [startFn f, spawnFn f, joinFn f] ++ (if isBuild p then [storeFn f] else [])

def threadExterns : List LLVMExtern :=
  [{ name := "pthread_create", retTy := w32, paramTys := [ptrTy, ptrTy, ptrTy, ptrTy] },
   { name := "pthread_join", retTy := w32, paramTys := [w64, ptrTy] },
   { name := "abort", retTy := .void, paramTys := [] }]

/-- The thread operations as external signatures, for code generation. -/
def withOps (m : Module) (specs : List (String × Plan)) : Module :=
  { m with externSigs :=
      (specs.flatMap fun (f, p) =>
        [(spawnName f, [.obj, .obj], .scalar .i32), (joinName f, [.obj], .scalar .i32)] ++
        (if isBuild p then [(storeName f, [.obj, .scalar .i64, .obj], .scalar .i32)] else [])) ++ m.externSigs }

/-- Adds the fixed functions in place of the declarations of the operations. -/
def finishPar (m : Module) (specs : List (String × Plan)) (ll : LLVMModule) : Option LLVMModule := do
  let new := specs.flatMap fun (f, p) => fixedFns f p
  let ours := new.map (·.name)
  let names := ours ++ threadExterns.map (·.name)
  let taken := ll.fns.map (·.name) ++ ll.globals.map (·.name) ++ m.externSigs.map (·.1) ++
    m.constReads.map (·.1)
  guard (names.all (!taken.contains ·) && threadExterns.all fun e => !ll.externs.any (·.name == e.name))
  verifyModuleRoundtrip { ll with
    externs := ll.externs.filter (!ours.contains ·.name) ++ threadExterns
    fns := ll.fns ++ new }

def lowerPar (m : Module) (specs : List (String × Plan)) (W minN : Nat) (arch : TargetArch := .x86_64) :
    Option LLVMModule := do
  guard (specs.all fun (f, p) => parOk m f p W minN)
  let ll ← assembleModule (withOps m specs) arch
  finishPar m specs ll

/-- Code of a function without the attributes added by the attribute pass. -/
def bare (fn : LLVMFn) : LLVMFn :=
  let one : LLVMInstr → LLVMInstr
    | .call r ty g args cc _ _ => .call r ty g args cc
    | i => i
  { fn with retExtAttr := none, params := fn.params.map ({ · with attrs := [] })
            blocks := fn.blocks.map fun b => { b with body := b.body.map one } }

def calls (fn : LLVMFn) : List (String × String) :=
  fn.blocks.flatMap fun b => b.body.filterMap fun
    | .call _ _ g _ _ _ _ => some (fn.name, g)
    | _ => none

/-- The last check on the LLVM module that is compiled. -/
def threadsOk (m : Module) (ll : LLVMModule) (specs : List (String × Plan)) (W minN : Nat) : Bool :=
  match lowerPar m specs W minN with
  | none => false
  | some ref =>
    hasNoDupStr (ll.fns.map (·.name)) &&
    ll.triple == ref.triple && ll.dataLayout == ref.dataLayout && ll.globals == ref.globals &&
    ref.fns.length == ll.fns.length &&
    ref.fns.all (fun r => (ll.fns.find? (·.name == r.name)).any fun x => bare x == bare r) &&
    threadExterns.all (ll.externs.contains ·) &&
    (ll.fns.flatMap calls).all fun (caller, g) => specs.all fun (f, p) =>
      (g != spawnName f || caller == f) && (g != joinName f || caller == f) &&
      (g != workerName f || caller == f || caller == startName f) &&
      (g != storeName f || (isBuild p && (caller == seqName f || caller == workerName f)))

end LeanNative.Par
