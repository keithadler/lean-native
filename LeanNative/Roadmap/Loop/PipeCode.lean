import LeanNative.Roadmap.Loop.FillCode

/-!
# Several parallel loops, one after the other

As `FillCode.lean`, for a kernel whose parallel form has several phases. Every phase but the last, a `Par` in
`lets`, fills a private block; the phases behind it get that block as one more input. The last one fills the
caller's block. The size of a private block is that of the output of its `Par`, so it may depend on the arguments.

1. `name` has the signature of `lower whole`: `go` decides if threads pay; if not, `whole` does the work.
2. For each phase of `lets` there is a function `letFn`: it allocates the block, calls the threads for the
   phase, calls the next function with the block as one more argument, and gives the block back.
-/

namespace LeanNative.Loop

open LeanNative.Backend.TargetIR LeanNative.Backend.LLVMAst

/-- The number of bytes that a `Par` fills. -/
def Par.bytes (P : Par) : Exp .i64 := match P.seq.out with | .into e => e | _ => lit64 0

/-- The lent block: its place and its size, behind `p` parameters. -/
def outArgsAt (p : Nat) : List (LLVMType × Operand) := [(ptrTy, reg (2 * p)), (.int .i64, reg (2 * p + 1))]

namespace Par

variable (P : Par)

def letName : String := P.name ++ "__let"

def bytesCode : ECode :=
  lowerE (paramVars 0 P.params fun v => v.1.zeroOp) P.bytes (2 * P.params.length + 2)

/-- The code of a phase, with the private block in register `n` and its size in `z`. -/
def letBody (next : String) (n : Nat) (z : Operand) : List LLVMInstr :=
  [callocI n z,
   .call (some (rn (n + 1))) ptrTy P.name (callArgs 0 P.params ++ [(ptrTy, reg n), (.int .i64, z)]),
   .call (some (rn (n + 2))) ptrTy next
     ((callArgs 0 P.params ++ [(ptrTy, reg n), (.int .i64, z)]) ++ outArgsAt P.params.length),
   freeI (reg n)]

/-- A phase, and then all that comes behind it. -/
def letFn (next : String) : LLVMFn :=
  { name := P.letName, retTy := ptrTy
    params := lowerParams 0 P.params ++ (Out.into (lit64 0)).params P.params.length
    blocks := [⟨bn 0, [], P.bytesCode.is ++ P.letBody next P.bytesCode.n P.bytesCode.op,
      .ret (some (ptrTy, reg (2 * P.params.length)))⟩] }

end Par

/-- The function that does the phases `ps` and then `last`. -/
def headName : List Par → Par → String
  | [], last => last.name
  | P :: _, _ => P.letName

def letFns : List Par → Par → List LLVMFn
  | [], _ => []
  | P :: ps, last => P.letFn (headName ps last) :: letFns ps last

/-- Every phase takes the arguments of the one in front of it and its block. -/
def chained (params : List PTy) : List Par → Par → Bool
  | [], last => decide (last.params = params)
  | P :: ps, last => decide (P.params = params) && chained (params ++ [.bytes]) ps last

structure PipeStage where
  name : String
  whole : K
  go : Nat → Exp .i1
  lets : List Par
  last : Par

namespace PipeStage

variable (s : PipeStage)

def pars : List Par := s.lets ++ [s.last]

def outAt : Nat := 2 * s.whole.params.length

def goCode (W : Nat) : ECode :=
  lowerE (paramVars 0 s.whole.params fun v => v.1.zeroOp) (s.go W) (s.outAt + 2)

def callTo (n : Nat) (g : String) : LLVMInstr :=
  .call (some (rn n)) ptrTy g (callArgs 0 s.whole.params ++ outArgsAt s.whole.params.length)

/-- **The code** for `W` chunks, with the signature of `lower s.whole`. -/
def fn (W : Nat) : LLVMFn :=
  let c := s.goCode W
  { name := s.name, retTy := ptrTy
    params := lowerParams 0 s.whole.params ++ (Out.into (lit64 0)).params s.whole.params.length
    blocks := [
      ⟨bn 0, [], c.is, .condBr c.op (bn 1) (bn 2)⟩,
      ⟨bn 1, [], [s.callTo c.n (headName s.lets s.last)], .ret (some (ptrTy, reg s.outAt))⟩,
      ⟨bn 2, [], [s.callTo (c.n + 1) s.whole.name], .ret (some (ptrTy, reg s.outAt))⟩] }

def fns (W : Nat) : List LLVMFn :=
  s.fn W :: lower s.whole :: (letFns s.lets s.last ++ s.pars.flatMap (·.parFns W))

def module (W : Nat) : LLVMModule := { s.last.parModule W with fns := s.fns W }

end PipeStage

/-- What is asked of one phase, and of the number of chunks. -/
def Par.phaseOk (P : Par) (W : Nat) : Bool :=
  P.indep && Par.quietB P.chunk && (!P.isReduce || Par.quietB (P.combine W)) && decide (P.ctlSize W < 2 ^ 63)

namespace PipeStage

variable (s : PipeStage)

def ok (W : Nat) : Bool :=
  decide (0 < W) && s.pars.all (·.phaseOk W) && s.whole.check && s.whole.out.isInto &&
  chained s.whole.params s.lets s.last

/-- What the theorem asks of the module that is printed; as `Stage.placed`. -/
def placed (W : Nat) (M : LLVMModule) : Bool :=
  s.ok W && (s.fns W).all (fun f => fnOf M f.name == some f && !reserved.contains f.name) &&
  ["calloc", "free", "pthread_create", "pthread_join"].all (fun g => (fnOf M g).isNone) &&
  ThreadRules.LL.onlyJoins M

end PipeStage

end LeanNative.Loop
