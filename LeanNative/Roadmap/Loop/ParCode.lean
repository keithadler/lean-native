import LeanNative.Roadmap.Loop.Par
import LeanNative.Roadmap.Loop.Lower
import LeanNative.Backend.ParLower

/-!
# Code for `Par` with threads

`parModule P W` has the function `P.name` with the signature of `lower P.seq`, and below it:

* `lower P.chunk`, the code of every chunk (and `lower (P.combine W)` for a reduction);
* the worker, which reads the arguments of one chunk from memory and calls that code;
* `startFn`, `spawnFn`, `joinFn` of the P1 pack, unchanged: the only users of pthread and `abort`;
* `finishFn`, which joins a chunk, or runs it if it has no thread: chunk 0, and each one whose thread was refused.

The parent has one block. It takes one control area from `calloc`: `W` cells of 24 bytes as in P1
(8 unused, thread id, result), then `W` argument blocks with 64 bytes (the widest word) for each argument, then
`W` summaries.
-/

namespace LeanNative.Loop

open LeanNative.Backend.TargetIR LeanNative.Backend.LLVMAst
open ThreadRules (startFn spawnFn joinFn startName spawnName joinName workerName threadExterns)

def k64 (n : Nat) : Operand := .constInt .i64 (BitVec.ofNat 64 n)

/-- The LLVM types of the arguments for `ps`. -/
def argTys : List PTy → List LLVMType
  | [] => []
  | .word w :: ps => .int w :: argTys ps
  | .bytes :: ps => ptrTy :: .int .i64 :: argTys ps

/-- The registers of the parameters `ps` from position `j` on. -/
def argOps : Nat → List PTy → List Operand
  | _, [] => []
  | j, .word _ :: ps => reg (2 * j) :: argOps (j + 1) ps
  | j, .bytes :: ps => reg (2 * j) :: reg (2 * j + 1) :: argOps (j + 1) ps

/-- Bytes for one argument: the size of `i512`. -/
def slot64 : Nat := 64

/-- Store `os` at byte `at_`, `at_ + 64`, ... of the block at `p`. -/
def putArgs (p : Operand) : (at_ n : Nat) → List (LLVMType × Operand) → List LLVMInstr
  | _, _, [] => []
  | a, n, (t, o) :: r => gep n p (k64 a) :: .store false t o (reg n) 1 :: putArgs p (a + slot64) (n + 1) r

/-- Load arguments of types `ts` from there into registers `n + 1, n + 3, ...`. -/
def getArgs (p : Operand) : (at_ n : Nat) → List LLVMType → List LLVMInstr
  | _, _, [] => []
  | a, n, t :: r => gep n p (k64 a) :: .load (rn (n + 1)) false t (reg n) 1 :: getArgs p (a + slot64) (n + 2) r

def getOps : Nat → List LLVMType → List (LLVMType × Operand)
  | _, [] => []
  | n, t :: r => (t, reg (n + 1)) :: getOps (n + 2) r

/-- `call void finish(ptr cell, ptr args, i32 status)` -/
def finishName (f : String) : String := f ++ "__par_finish"

def finishFn (f : String) : LLVMFn :=
  { name := finishName f, retTy := .void
    params := [⟨"c", ptrTy, []⟩, ⟨"a", ptrTy, []⟩, ⟨"s", .int .i32, []⟩]
    blocks := [
      { label := "entry", body := [.icmp "z" .eq (.int .i32) (.reg "s") (.constInt .i32 0)]
        term := .condBr (.reg "z") "join" "self" },
      { label := "join", body := [.call none (.int .i32) (joinName f) [(ptrTy, .reg "c")]]
        term := .ret none },
      { label := "self", body := [.call none (.int .i64) (workerName f) [(ptrTy, .reg "a")]]
        term := .ret none }] }

namespace Par

/-- Types of the arguments of a chunk. -/
def slotTys (P : Par) : List LLVMType :=
  argTys P.chunk.params ++ [ptrTy, .int .i64]

/-- `call i64 worker(ptr args)`: run the chunk whose arguments lie at `args`. -/
def workerFn (P : Par) : LLVMFn :=
  { name := workerName P.name, retTy := .int .i64, params := [⟨rn 0, ptrTy, []⟩]
    blocks := [⟨bn 0, [], getArgs (reg 0) 0 1 P.slotTys ++
      [.call (some "x") ptrTy P.chunk.name (getOps 1 P.slotTys)],
      .ret (some (.int .i64, .constInt .i64 0))⟩] }

/-- `cut n W k` for variable `P.lo` = `n`. -/
def cutE (P : Par) (W k : Nat) : Exp .i64 :=
  let r : Exp .i64 := .bin .urem (.var P.lo) (lit64 W)
  .bin .add (.bin .mul (lit64 k) (.bin .udiv (.var P.lo) (lit64 W)))
    (.sel (.cmp .ult (lit64 k) r) (lit64 k) r)

/-! Offsets in the control area. -/
def argBytes (P : Par) : Nat := slot64 * P.slotTys.length
def cellAt (k : Nat) : Nat := 24 * k
def argsAt (P : Par) (W k : Nat) : Nat := 24 * W + P.argBytes * k
def sumAt (P : Par) (W k : Nat) : Nat := P.argsAt W W + 8 * P.width * k
def ctlSize (P : Par) (W : Nat) : Nat := P.sumAt W W

/-- The slice of chunk `k`, given its bounds: pointer and size. -/
def sliceCode (P : Par) (vm : VMap) (ctl : Operand) (W k n : Nat) :
    List LLVMInstr × Operand × Nat :=
  match P.kind with
  | .slices s =>
    let o := lowerE vm (.bin .mul (P.cutE W k) (lit64 s)) n
    let z := lowerE vm (.bin .mul (.bin .sub (P.cutE W (k + 1)) (P.cutE W k)) (lit64 s)) o.n
    (o.is ++ z.is ++ [gep z.n (reg (2 * P.params.length)) o.op], z.op, z.n)
  | .reduce _ _ _ => ([gep n ctl (k64 (P.sumAt W k))], k64 (8 * P.width), n)

/-- Compute and store the arguments of chunk `k`. -/
def argCode (P : Par) (vm : VMap) (ctl : Operand) (W k n : Nat) : List LLVMInstr × Nat :=
  let a := lowerE vm (P.cutE W k) n
  let b := lowerE vm (P.cutE W (k + 1)) a.n
  let s := P.sliceCode vm ctl W k b.n
  let os := argOps 0 P.params ++ [a.op, b.op, reg s.2.2, s.2.1]
  (a.is ++ b.is ++ s.1 ++ gep (s.2.2 + 1) ctl (k64 (P.argsAt W k)) ::
    putArgs (reg (s.2.2 + 1)) 0 (s.2.2 + 2) (P.slotTys.zip os), s.2.2 + 2 + P.slotTys.length)

/-- The arguments of chunks `k, k+1, ...`, `j` of them. -/
def allArgs (P : Par) (vm : VMap) (ctl : Operand) (W : Nat) : (j k n : Nat) → List LLVMInstr × Nat
  | 0, _, n => ([], n)
  | j + 1, k, n =>
    let a := P.argCode vm ctl W k n
    let r := P.allArgs vm ctl W j (k + 1) a.2
    (a.1 ++ r.1, r.2)

/-- The status of a chunk that gets no thread: 1, as if its thread had been refused. -/
def ownI (dst : Nat) : LLVMInstr := .add (rn dst) .none .i32 (.constInt .i32 1#32) (.constInt .i32 0#32)

/-- Registers `n + 3 * k` (cell), `+ 1` (arguments) and `+ 2` (status) for chunk `k`. Chunk 0 gets no thread:
`finishFn` runs it in the parent, after all the others were started and before the first join. -/
def spawnCode (P : Par) (ctl : Operand) (W n : Nat) (k : Nat) : List LLVMInstr :=
  [gep (n + 3 * k) ctl (k64 (cellAt k)), gep (n + 3 * k + 1) ctl (k64 (P.argsAt W k)),
   if k = 0 then ownI (n + 3 * k + 2) else
    .call (some (rn (n + 3 * k + 2))) (.int .i32) (spawnName P.name)
      [(ptrTy, reg (n + 3 * k)), (ptrTy, reg (n + 3 * k + 1))]]

def finishCode (P : Par) (n k : Nat) : List LLVMInstr :=
  [.call none .void (finishName P.name)
    [(ptrTy, reg (n + 3 * k)), (ptrTy, reg (n + 3 * k + 1)), (.int .i32, reg (n + 3 * k + 2))]]

/-- Fold the summaries. -/
def foldCode (P : Par) (ctl out : Operand) (W n : Nat) : List LLVMInstr :=
  match P.kind with
  | .slices _ => []
  | .reduce _ _ _ => [gep n ctl (k64 (P.sumAt W 0)),
      .call (some (rn (n + 1))) ptrTy (P.combine W).name
        [(ptrTy, reg n), (.int .i64, k64 (W * (8 * P.width))), (ptrTy, out),
         (.int .i64, k64 (8 * P.width))]]

def parentCode (P : Par) (W : Nat) : List LLVMInstr :=
  let p := P.params.length
  let vm0 := paramVars 0 P.params fun v => v.1.zeroOp
  let c := lowerE vm0 P.count (2 * p + 2)
  let vm := vm0.set (.i64, P.lo) c.op
  let ctl := reg c.n
  let a := P.allArgs vm ctl W W 0 (c.n + 1)
  c.is ++ callocI c.n (k64 (P.ctlSize W)) :: (a.1 ++
    ((List.range W).flatMap (P.spawnCode ctl W a.2) ++
    ((List.range W).flatMap (P.finishCode a.2) ++
    (P.foldCode ctl (reg (2 * p)) W (a.2 + 3 * W) ++ [freeI ctl]))))

/-- The parent: the signature of `lower P.seq`. -/
def parentFn (P : Par) (W : Nat) : LLVMFn :=
  { name := P.name, retTy := ptrTy
    params := lowerParams 0 P.params ++ (Out.into (lit64 0)).params P.params.length
    blocks := [⟨bn 0, [], P.parentCode W, .ret (some (ptrTy, reg (2 * P.params.length)))⟩] }

def isReduce (P : Par) : Bool := match P.kind with | .slices _ => false | .reduce _ _ _ => true

def parFns (P : Par) (W : Nat) : List LLVMFn :=
  [P.parentFn W, P.workerFn, startFn P.name, spawnFn P.name, joinFn P.name, finishFn P.name,
    lower P.chunk] ++ if P.isReduce then [lower (P.combine W)] else []

def parModule (P : Par) (W : Nat) : LLVMModule :=
  { externs := [⟨"calloc", ptrTy, [.int .i64, .int .i64], none, []⟩,
      ⟨"free", .void, [ptrTy], none, []⟩] ++ threadExterns
    fns := P.parFns W }

end Par

end LeanNative.Loop
