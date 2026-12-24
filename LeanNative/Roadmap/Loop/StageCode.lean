import LeanNative.Roadmap.Loop.ParCorrect
import LeanNative.Roadmap.Loop.WrapPar

/-!
# A function that returns a word, on several threads

A `Par` fills a buffer, a wrapper of a function `UInt64 → UInt64` wants a word. A `Stage` stands between
the two. It has the signature of the sequential kernel `whole` and one more function in the module:

1. `pre` computes one word from the arguments, for example the number of candidates;
2. `go`, a condition on arguments and word, decides if threads pay;
3. if so, `par` folds its rounds into a private block, `post` makes the answer from arguments, word and
   summary, and the block goes back;
4. if not, `whole` computes the answer.
-/

set_option linter.unusedSimpArgs false

namespace LeanNative.Loop

open LeanNative.Backend.TargetIR LeanNative.Backend.LLVMAst
open ThreadRules (startName)

structure Stage where
  name : String
  whole : K
  pre : K
  par : Par
  go : Nat → Exp .i1
  post : K

/-- The arguments of a call that passes on the parameters `ps` from position `j` on. -/
def callArgs : Nat → List PTy → List (LLVMType × Operand)
  | _, [] => []
  | j, .word w :: ps => (.int w, reg (2 * j)) :: callArgs (j + 1) ps
  | j, .bytes :: ps => (ptrTy, reg (2 * j)) :: (.int .i64, reg (2 * j + 1)) :: callArgs (j + 1) ps

namespace Stage

variable (s : Stage)

/-- The register of the word of `pre`. -/
def wordAt : Nat := 2 * s.whole.params.length

/-- The condition: its code and its place. -/
def goCode (W : Nat) : ECode :=
  lowerE (paramVars 0 s.par.params fun v => v.1.zeroOp) (s.go W) (2 * s.par.params.length)

/-- The summary: place and size. -/
def lentArgs (n : Nat) : List (LLVMType × Operand) := [(ptrTy, reg n), (.int .i64, k64 (8 * s.par.width))]

def threadsBody (n : Nat) : List LLVMInstr :=
  [callocI n (k64 (8 * s.par.width)),
   .call (some (rn (n + 1))) ptrTy s.par.name (callArgs 0 s.par.params ++ s.lentArgs n),
   .call (some (rn (n + 2))) (.int .i64) s.post.name (callArgs 0 s.par.params ++ s.lentArgs n),
   freeI (reg n)]

/-- **The code of a stage** for `W` chunks. -/
def fn (W : Nat) : LLVMFn :=
  let c := s.goCode W
  { name := s.name, retTy := .int .i64, params := lowerParams 0 s.whole.params
    blocks := [
      ⟨bn 0, [], .call (some (rn s.wordAt)) (.int .i64) s.pre.name (callArgs 0 s.whole.params) :: c.is,
        .condBr c.op (bn 1) (bn 2)⟩,
      ⟨bn 1, [], s.threadsBody c.n, .ret (some (.int .i64, reg (c.n + 2)))⟩,
      ⟨bn 2, [], [.call (some (rn (c.n + 3))) (.int .i64) s.whole.name (callArgs 0 s.whole.params)],
        .ret (some (.int .i64, reg (c.n + 3)))⟩] }

/-- Every function of a stage. -/
def fns (W : Nat) : List LLVMFn :=
  s.fn W :: lower s.whole :: lower s.pre :: lower s.post :: s.par.parFns W

def module (W : Nat) : LLVMModule := { s.par.parModule W with fns := s.fns W }

end Stage

/-- A kernel that returns a word and calls nothing. -/
def quietWord (k : K) : Bool :=
  k.check && !k.allocs && quietFn (lower k) && match k.out with | .word .i64 _ => true | _ => false

/-- All that is asked of a stage itself, and of the number of chunks. -/
def Stage.ok (s : Stage) (W : Nat) : Bool :=
  s.par.indep && Par.quietB s.par.chunk && s.par.isReduce && Par.quietB (s.par.combine W) &&
  decide (0 < W) && decide (s.par.ctlSize W < 2 ^ 63) && quietWord s.whole && quietWord s.pre &&
  quietWord s.post && decide (s.pre.params = s.whole.params) &&
  decide (s.par.params = s.whole.params ++ [.word .i64]) &&
  decide (s.post.params = s.par.params ++ [.bytes])

/-- **What the theorem asks of the module that is printed**: every function of the stage stands in it as
generated, no name is a reserved one, the allocator and the thread functions are not defined in it, and no
other thread function is declared. -/
def Stage.placed (s : Stage) (W : Nat) (M : LLVMModule) : Bool :=
  s.ok W && (s.fns W).all (fun f => fnOf M f.name == some f && !reserved.contains f.name) &&
  ["calloc", "free", "pthread_create", "pthread_join"].all (fun g => (fnOf M g).isNone) &&
  ThreadRules.LL.onlyJoins M

end LeanNative.Loop
