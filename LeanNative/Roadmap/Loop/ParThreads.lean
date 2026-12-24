import LeanNative.Roadmap.Loop.ParCalls
import LeanNative.Roadmap.Loop.ParCode

/-!
# What is assumed about threads

The interpreter runs one instruction after the other; it cannot express that two chunks run at the
same time. As in P1 the two thread operations are therefore external calls, and what they do is a
premise: `Threads`. The rules of P1 (`experiments/p1/CONTRACT.md`,
draft 23, not approved; used here only as a description of the intended calls) speak about `LNIR0` objects that
hold argument words, and about a worker without memory; here chunks share borrowed bytes and write
their results. **QUESTION FOR REVIEWERS**: `Threads` is the proposed rule for that case. In words:

* `Job`: what one thread is given: the pointer to its arguments, the bytes it `reads`, which nobody
  may write while it runs, the bytes it `own`s, which nobody else may touch, and what is in them
  at the end.
* `Does`: run alone by the interpreter, from *any* memory that agrees on the bytes it reads, the
  start function ends, has filled the own bytes, and has changed no other live byte. This is proved for our
  chunks, not assumed.
* `create`: `pthread_create` on such a job, whose own bytes are apart from all that the running jobs
  read or own, and whose shared bytes are apart from what they own, returns some status. If it is
  not 0, nothing was started. If it is 0, the job is running, and its id is in the given cell.
* While jobs run, their own bytes have unknown content, and may change at every thread operation.
* `join`: `pthread_join` on the id of a running job returns 0; the own bytes of the job then have
  their final content, and the job is over.

So the assumptions are: every started job ends and can be joined; a chunk that runs beside others
which it does not overlap gives what it gives alone (threads without data races are sequentially
consistent); the thread operations touch no other memory of the program; and `calloc`, `free` can
still be used after them. Nothing is assumed about how many threads start.
-/

namespace LeanNative.Loop

open LeanNative.Backend.TargetIR LeanNative.Backend.LLVMAst
open ThreadRules (ptrTy)

structure Job where
  arg : BitVec 64
  reads : Nat → Prop
  own : Nat → Prop
  fin : Nat → MemByte

namespace Job

def touches (J : Job) (a : Nat) : Prop := J.reads a ∨ J.own a

/-- Neither writes what the other touches. -/
def Apart (J J' : Job) : Prop := ∀ a, (J.own a → ¬ J'.touches a) ∧ (J'.own a → ¬ J.touches a)

/-- The job alone leads from `m` to `m'`. -/
structure Step (J : Job) (m m' : ByteMem) : Prop where
  allocs : m'.allocs = m.allocs
  next : m'.nextAlloc = m.nextAlloc
  own : ∀ a, J.own a → m'.readByte a = J.fin a
  other : ∀ k ∈ m.allocs, ∀ a, In a k → ¬ J.own a → m'.readByte a = m.readByte a

/-- All it touches lies in live blocks, and what it writes in writable ones. -/
structure Inside (J : Job) (m : ByteMem) : Prop where
  reads : ∀ a, J.reads a → ∃ k ∈ m.allocs, In a k
  own : ∀ a, J.own a → ∃ k ∈ m.allocs, In a k ∧ k.writable = true

/-- Function `g` of `M` does the job: from every memory that agrees
with `m` on what the job reads, for all external functions and all large fuels. -/
def Does (M : LLVMModule) (gl : List (GlobalSym × BitVec 64)) (g : GlobalSym) (J : Job)
    (m : ByteMem) : Prop :=
  ∀ m1 : ByteMem, m1.allocs = m.allocs → (∀ a, J.reads a → m1.readByte a = m.readByte a) →
    ∃ m' v, J.Step m1 m' ∧ ∀ (O : Oracle) (st : ExecState) (dst : Option RegName), st.mem = m1 →
      st.globals = gl → Calls M O st dst ptrTy g [.ptr J.arg] (back st dst ptrTy (some v) m')

end Job

/-- The eight bytes at `p`. -/
def Word8 (p : BitVec 64) (a : Nat) : Prop := p.toNat ≤ a ∧ a < p.toNat + 8

/-- An aligned word that may be written. -/
def Cell (m : ByteMem) (p : BitVec 64) : Prop :=
  p.toNat % 8 = 0 ∧ ∃ k ∈ m.allocs, k.writable = true ∧ k.base ≤ p.toNat ∧ p.toNat + 8 ≤ k.base + k.size

/-- Same blocks, and the same bytes in them but for those in `X`. -/
def SameBut (X : Nat → Prop) (m m' : ByteMem) : Prop :=
  m'.allocs = m.allocs ∧ ∀ k ∈ m.allocs, ∀ a, In a k → ¬ X a → m'.readByte a = m.readByte a

/-- **The assumption about threads**, for the start function `g` of `M`, whose address is `e`.
`Live m L`: in memory `m` the jobs `L` run, each with its thread id. -/
structure Threads (A : Allocator) (M : LLVMModule) (gl : List (GlobalSym × BitVec 64))
    (g : GlobalSym) (e : BitVec 64) where
  Live : ByteMem → List (BitVec 64 × Job) → Prop
  none : ∀ m, Live m []
  /-- Other code may run meanwhile, if it changes nothing that a running job touches. -/
  keep : ∀ {m m' L}, Live m L → m'.allocs = m.allocs →
    (∀ x ∈ L, ∀ a, x.2.touches a → m'.readByte a = m.readByte a) → Live m' L
  /-- Start the job `J`, the thread id goes to `t`. -/
  create : ∀ {m : ByteMem} {L : List (BitVec 64 × Job)} {J : Job} {t : BitVec 64}, WF m → Live m L →
    J.Does M gl g m → J.Inside m → (∀ x ∈ L, J.Apart x.2) → Cell m t →
    (∀ a, Word8 t a → ¬ J.touches a ∧ ∀ x ∈ L, ¬ x.2.touches a) →
    ∃ (s : BitVec 32) (m' : ByteMem),
      A.oracle "pthread_create" [.ptr t, .ptr 0, .ptr e, .ptr J.arg] m = some ⟨some (.bits .i32 s), m'⟩ ∧
      (∀ r, A.Room r m → A.Room r m') ∧
      SameBut (fun a => Word8 t a ∨ J.own a ∨ ∃ x ∈ L, x.2.own a) m m' ∧
      ((s ≠ 0 ∧ Live m' L) ∨
       (s = 0 ∧ ∃ id : BitVec 64, loadVal m' t (.int .i64) = .bits .i64 id ∧ Live m' (L ++ [(id, J)])))
  /-- Wait for a running job; the word at `q` gets what the start function returned. -/
  join : ∀ {m : ByteMem} {L L' : List (BitVec 64 × Job)} {J : Job} {id q : BitVec 64}, WF m →
    Live m (L ++ (id, J) :: L') → Cell m q →
    (∀ a, Word8 q a → ∀ x ∈ L ++ (id, J) :: L', ¬ x.2.touches a) →
    ∃ m' : ByteMem,
      A.oracle "pthread_join" [.bits .i64 id, .ptr q] m = some ⟨some (.bits .i32 0), m'⟩ ∧
      (∀ r, A.Room r m → A.Room r m') ∧ Live m' (L ++ L') ∧ (∀ a, J.own a → m'.readByte a = J.fin a) ∧
      SameBut (fun a => Word8 q a ∨ J.own a ∨ ∃ x ∈ L ++ L', x.2.own a) m m'

end LeanNative.Loop
