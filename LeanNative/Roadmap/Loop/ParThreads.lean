import LeanNative.Roadmap.Loop.ParCalls
import LeanNative.Roadmap.Loop.ParCode
import LeanNative.Proofs.Par.LL.Threads

/-!
# What is assumed about threads

The interpreter runs one instruction after the other; it cannot express that two chunks run at the
same time. The two thread operations are therefore external calls, and what they do is a premise:
`ThreadRules.LL.Threads`, the same one that the parent of `threadsOk` uses. It is stated, with a
sentence for each clause, in `LeanNative/Proofs/Par/LL/Threads.lean`. Here it is only applied to the
oracle and the room of an `Allocator`.

A chunk is a `Job`: it reads its arguments and the borrowed arrays, and owns its part of the result.
-/

namespace LeanNative.Loop

open LeanNative.Backend.TargetIR LeanNative.Backend.LLVMAst

export ThreadRules.LL (Job Word8 Cell SameBut)

/-- The assumption about threads, for the system `A`. -/
abbrev Threads (A : Allocator) (M : LLVMModule) (gl : List (GlobalSym × BitVec 64))
    (g : GlobalSym) (e : BitVec 64) := ThreadRules.LL.Threads A.oracle A.Room [] M gl g e

/-- The two notions of a sane heap are the same. -/
theorem WF.heap {m : ByteMem} (h : WF m) : ThreadRules.LL.Heap m := ⟨h.sane, h.apart⟩

theorem _root_.ThreadRules.LL.Heap.wf {m : ByteMem} (h : ThreadRules.LL.Heap m) : WF m :=
  ⟨h.sane, h.disj⟩

end LeanNative.Loop
