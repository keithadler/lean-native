import LeanNative.Roadmap.Loop.StageCode

/-!
# A function that fills a buffer, on several threads

As `StageCode.lean`, for a kernel that writes its result into the block of the caller. The rounds of `par` fill
an area of a fixed size, `post` makes the result from it:

1. `go`, a condition on the arguments, decides if threads pay;
2. if so, `par` fills a private block of `area` bytes, `post` reads it and fills the caller's block, and the
   private block goes back;
3. if not, `whole` fills the caller's block.
-/

namespace LeanNative.Loop

open LeanNative.Backend.TargetIR LeanNative.Backend.LLVMAst

structure FillStage where
  name : String
  whole : K
  par : Par
  area : Nat
  go : Nat → Exp .i1
  post : K

namespace FillStage

variable (s : FillStage)

/-- The register of the caller's block; the next one holds its size. -/
def outAt : Nat := 2 * s.whole.params.length

def goCode (W : Nat) : ECode :=
  lowerE (paramVars 0 s.whole.params fun v => v.1.zeroOp) (s.go W) (s.outAt + 2)

def outArgs : List (LLVMType × Operand) := [(ptrTy, reg s.outAt), (.int .i64, reg (s.outAt + 1))]

def lentArgs (n : Nat) : List (LLVMType × Operand) := [(ptrTy, reg n), (.int .i64, k64 s.area)]

def threadsBody (n : Nat) : List LLVMInstr :=
  [callocI n (k64 s.area),
   .call (some (rn (n + 1))) ptrTy s.par.name (callArgs 0 s.whole.params ++ s.lentArgs n),
   .call (some (rn (n + 2))) ptrTy s.post.name ((callArgs 0 s.whole.params ++ s.lentArgs n) ++ s.outArgs),
   freeI (reg n)]

/-- **The code** for `W` chunks, with the signature of `lower s.whole`. -/
def fn (W : Nat) : LLVMFn :=
  let c := s.goCode W
  { name := s.name, retTy := ptrTy
    params := lowerParams 0 s.whole.params ++ (Out.into (lit64 0)).params s.whole.params.length
    blocks := [
      ⟨bn 0, [], c.is, .condBr c.op (bn 1) (bn 2)⟩,
      ⟨bn 1, [], s.threadsBody c.n, .ret (some (ptrTy, reg s.outAt))⟩,
      ⟨bn 2, [], [.call (some (rn (c.n + 3))) ptrTy s.whole.name (callArgs 0 s.whole.params ++ s.outArgs)],
        .ret (some (ptrTy, reg s.outAt))⟩] }

def fns (W : Nat) : List LLVMFn := s.fn W :: lower s.whole :: lower s.post :: s.par.parFns W

def module (W : Nat) : LLVMModule := { s.par.parModule W with fns := s.fns W }

/-- All that is asked of the stage itself, and of the number of chunks. -/
def ok (W : Nat) : Bool :=
  s.par.indep && Par.quietB s.par.chunk && (!s.par.isReduce || Par.quietB (s.par.combine W)) &&
  decide (0 < W) && decide (s.par.ctlSize W < 2 ^ 63) && s.whole.check && s.whole.out.isInto &&
  Par.quietB s.post && decide (0 < s.area ∧ s.area < 2 ^ 63) &&
  decide (s.par.params = s.whole.params) && decide (s.post.params = s.whole.params ++ [.bytes])

/-- What the theorem asks of the module that is printed; as `Stage.placed`. -/
def placed (W : Nat) (M : LLVMModule) : Bool :=
  s.ok W && (s.fns W).all (fun f => fnOf M f.name == some f && !reserved.contains f.name) &&
  ["calloc", "free", "pthread_create", "pthread_join"].all (fun g => (fnOf M g).isNone) &&
  ThreadRules.LL.onlyJoins M

end FillStage

end LeanNative.Loop
