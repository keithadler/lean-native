import LeanNative.Transform.ParCheck
import LeanNative.Backend.LLVMLower
/-! # P1: LLVM code for the two thread operations

The parent is lowered by the existing code generator, with the two operations as external calls. Then
those calls are redirected to three small functions, which are fixed text except for their names. Only
here do `pthread_create`, `pthread_join` and `abort` occur. `LLVMLower` is not changed.
The three operations on a borrowed byte array are written in place, as loads and address arithmetic.
-/
namespace ThreadRules
open LeanNative.IR LeanNative.IR.LNIR0
open LeanNative.Backend.LLVMAst LeanNative.Backend.LLVMLower

abbrev ptrTy : LLVMType := .ptr 0
abbrev w64 : LLVMType := .int .i64
abbrev w32 : LLVMType := .int .i32
/-- Byte `n` of the object: the header of a constructor object without pointer fields has 8 bytes. -/
def at_ (r : String) (obj : String) (n : Nat) : LLVMInstr :=
  .getelementptr r false (.int .i8) (.reg obj) [(.i64, .constInt .i64 (BitVec.ofNat 64 n))]

/-- What a thread runs: the worker, its word returned as a pointer. -/
def startFn (f : String) : LLVMFn :=
  { name := startName f, retTy := ptrTy, params := [{ name := "a", ty := ptrTy }], blocks := [
    { label := "entry", term := .ret (some (ptrTy, .reg "p")), body := [
      .call (some "r") w64 (workerName f) [(ptrTy, .reg "a")],
      .inttoptr "p" .i64 (.reg "r") 0] }] }

/-- `thread_start`: the thread id goes to the first word of the cell; the status is returned. -/
def spawnFn (f : String) : LLVMFn :=
  { name := spawnName f, retTy := w32, params := [{ name := "c", ty := ptrTy }, { name := "a", ty := ptrTy }], blocks := [
    { label := "entry", term := .ret (some (w32, .reg "s")), body := [
      at_ "t" "c" 8,
      .call (some "s") w32 "pthread_create"
        [(ptrTy, .reg "t"), (ptrTy, .constNull), (ptrTy, .global (startName f)), (ptrTy, .reg "a")]] }] }

/-- `thread_join`: the result goes to the second word of the cell; a failed join ends the process. -/
def joinFn (f : String) : LLVMFn :=
  { name := joinName f, retTy := w32, params := [{ name := "c", ty := ptrTy }], blocks := [
    { label := "entry", term := .condBr (.reg "z") "ok" "bad", body := [
      at_ "t" "c" 8, .load "i" false w64 (.reg "t") 8, at_ "q" "c" 16,
      .call (some "s") w32 "pthread_join" [(w64, .reg "i"), (ptrTy, .reg "q")],
      .icmp "z" .eq w32 (.reg "s") (.constInt .i32 0)] },
    { label := "ok", term := .ret (some (w32, .reg "s")) },
    { label := "bad", term := .unreachable, body := [.call none .void "abort" []] }] }

def threadExterns : List LLVMExtern :=
  [{ name := "pthread_create", retTy := w32, paramTys := [ptrTy, ptrTy, ptrTy, ptrTy] },
   { name := "pthread_join", retTy := w32, paramTys := [w64, ptrTy] },
   { name := "abort", retTy := .void, paramTys := [] }]

def redirect (f : String) : LLVMInstr → LLVMInstr
  | .call r ty g args cc x y =>
    .call r ty (if g = "thread_start:" ++ workerName f then spawnName f else if g = "thread_join" then joinName f else g) args cc x y
  | i => i

/-- A read of an argument word in the worker: an aligned load instead of a call of the runtime's reader.
    `args` has no pointer fields, so its scalar byte `n` is byte `8 + n` of the object. -/
def loadArg : LLVMInstr → List LLVMInstr
  | .call (some r) (.int .i64) "lean_native_rt_ctor_get_uint64" [(.ptr 0, .reg x), (.int .i32, .constInt .i32 n)] _ _ _ =>
    if n.toNat % 8 = 0 ∧ n.toNat < 32 then
      [at_ (r ++ "_p") x (8 + n.toNat), .load r false w64 (.reg (r ++ "_p")) 8]
    else []
  | i => [i]

/-- The operations on a byte array (`lean_sarray_object`: the size at byte 8, the elements from byte 24 on):
    the size, the address of the first byte as a word, and the byte at an index. -/
def readOp : LLVMInstr → List LLVMInstr
  | i@(.call (some r) (.int .i64) g args _ _ _) =>
    match args with
    | [(.ptr 0, .reg x)] =>
      if g = sizeOp then [at_ (r ++ "_p") x 8, .load r false w64 (.reg (r ++ "_p")) 8]
      else if g = viewOp then [at_ (r ++ "_p") x 24, .ptrtoint r 0 (.reg (r ++ "_p")) .i64]
      else [i]
    | [(.int .i64, b), (.int .i64, j)] =>
      if g = LeanNative.Replace.readByte then
        [.inttoptr (r ++ "_b") .i64 b 0, .getelementptr (r ++ "_p") false (.int .i8) (.reg (r ++ "_b")) [(.i64, j)],
         .load (r ++ "_c") false (.int .i8) (.reg (r ++ "_p")) 1, .zext r .i8 (.reg (r ++ "_c")) .i64]
      else [i]
    | _ => [i]
  | i => [i]

def onBlocks (g : LLVMInstr → List LLVMInstr) (fn : LLVMFn) : LLVMFn :=
  { fn with blocks := fn.blocks.map fun b => { b with body := b.body.flatMap g } }

def isCall : LLVMInstr → Bool | .call .. => true | _ => false

/-- The worker as a thread runs it: no call is left, neither of the runtime nor of anything else. -/
def pureWorker (fn : LLVMFn) : Option LLVMFn := do
  let fn := onBlocks loadArg fn
  guard (fn.blocks.all fun b => b.body.all (!isCall ·))
  return fn

/-- Version of the thread operations and of the code `lowerParFrom` adds; part of the parallel cache key. -/
def interfaceVersion : String := "3"

/-- Types of the operations that the plan's code uses. -/
def opSigs (f : String) (p : Plan) : List (String × List LNIRType × LNIRType) :=
  ("thread_start:" ++ workerName f, [.obj, .obj], .scalar .i32) :: ("thread_join", [.obj], .scalar .i32) ::
    match p with | .sum _ => [] | .fold _ => readOps

/-- `m` with these operations declared, as the code generator is given it. -/
def withThreadOps (m : Module) (f : String) (p : Plan) : Module :=
  { m with externSigs := opSigs f p ++ m.externSigs }

/-- LLVM code for a module in which `parOk` holds, from the assembly `base` of `withThreadOps m f p`.
    Refused: a taken name. -/
def lowerParFrom (base : LLVMModule) (m : Module) (f : String) (p : Plan) (W minN : Nat) :
    Option LLVMModule := do
  guard (parOk m f p W minN)
  let ops : List String := (opSigs f p).map (·.1)
  let base : LLVMModule := { base with fns := base.fns.map fun fn =>
    if [f, seqName f, workerName f].contains fn.name then onBlocks readOp fn else fn }
  let new := [startFn f, spawnFn f, joinFn f]
  let names := new.map (·.name) ++ threadExterns.map (·.name)
  let taken := base.fns.map (·.name) ++ base.externs.map (·.name) ++ base.globals.map (·.name) ++ outsideNames m
  guard (names.all (!taken.contains ·))
  let fns ← base.fns.mapM fun fn => if fn.name = workerName f then pureWorker fn else some fn
  verifyModuleRoundtrip { base with
    externs := base.externs.filter (!ops.contains ·.name) ++ threadExterns
    fns := fns.map (fun fn => { fn with blocks := fn.blocks.map fun b => { b with body := b.body.map (redirect f) } }) ++ new }

def lowerPar (m : Module) (f : String) (p : Plan) (W minN : Nat) (arch : TargetArch := .x86_64) :
    Option LLVMModule := do
  lowerParFrom (← assembleModule (withThreadOps m f p) arch) m f p W minN

end ThreadRules
