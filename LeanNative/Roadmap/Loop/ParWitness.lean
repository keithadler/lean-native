import LeanNative.Proofs.Par.LL.Schedule
import LeanNative.Roadmap.Loop.ParCorrect
import LeanNative.Roadmap.Loop.ParExamples
import LeanNative.Roadmap.Loop.Examples

/-!
# The assumption about threads can be met

`sched` answers the allocator's calls like `bump`, and the two thread operations like
`ThreadRules.LL.Schedule.sched`: `refuse` says which threads do not start, `mix` what each
of the others has written when `pthread_create` returns. Both are arbitrary, so the theorems about the parallel code apply to each such schedule.
This shows that the premises are consistent, not that a system with real threads meets them.
-/

set_option linter.unusedSimpArgs false

namespace LeanNative.Loop

open LeanNative.Backend.TargetIR LeanNative.Backend.LLVMAst
open ThreadRules (ptrTy startName)

/-! ## The allocator with aligned blocks -/

theorem alignUp_mod (x : Nat) : ByteMem.alignUp x 16 % 16 = 0 := by
  unfold ByteMem.alignUp
  simp only [show ¬ (16 : Nat) ≤ 1 from by omega, ite_false]
  split
  · rename_i h; simpa using h
  · omega

theorem bump_base {n : BitVec 64} {m m' : ByteMem} {b : Nat} (hb : b < 2 ^ 64)
    (h : bumpOracle "calloc" [.bits .i64 n, .bits .i64 1#64] m =
      some ⟨some (.ptr (BitVec.ofNat 64 b)), m'⟩) : b % 16 = 0 := by
  have e16 : ByteMem.effectiveAlign 16 = 16 := by decide
  simp only [bumpOracle, ite_true, ByteMem.allocAligned, e16] at h
  split at h
  · simp only [Option.map_some, Option.some.injEq, ExtResult.mk.injEq, LLVMVal.ptr.injEq] at h
    have := congrArg BitVec.toNat h.1
    rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hb, Nat.mod_eq_of_lt (by omega)] at this
    rw [← this]; exact alignUp_mod _
  · cases h

/-! ## The allocator with threads -/

section

variable (M : LLVMModule) (gl : List (GlobalSym × BitVec 64)) (g : GlobalSym) (e : BitVec 64)
  (refuse : BitVec 64 → ByteMem → Bool) (mix : BitVec 64 → ByteMem → Nat → MemByte → MemByte)

open ThreadRules.LL.Schedule (sched_other) in
/-- The bump allocator together with the thread operations of `ThreadRules.LL.Schedule`. -/
noncomputable def sched : Allocator where
  oracle := ThreadRules.LL.Schedule.sched bumpOracle M gl g e refuse mix
  Room := BumpRoom
  Heap := fun k => k.base % 16 = 0
  room_mono := bump.room_mono
  room_cells := bump.room_cells
  calloc := by
    intro m n r hw hn hr
    obtain ⟨k, m', h1, _, h3, h4⟩ := bump_calloc m n r hw hn hr
    refine ⟨k, m', (sched_other _ _ _ _ _ _ _ (by decide) (by decide) _ _).trans h1, bump_base ?_ h1, h3, ?_⟩
    · have := h3.1; have := h3.2.2; omega
    · obtain ⟨a1, a2, a3, a4, a5, a6, a7⟩ := h4
      exact ⟨a1, a2, a3, a4, a5, fun k' hk _ => a6 k' hk trivial, a7⟩
  free := by
    intro m k r hw hk _ hr
    rw [sched_other _ _ _ _ _ _ _ (by decide) (by decide)]
    exact bump.free m k r hw hk trivial hr

end

variable {M : LLVMModule} {gl : List (GlobalSym × BitVec 64)} {g : GlobalSym} {e : BitVec 64}
  {refuse : BitVec 64 → ByteMem → Bool} {mix : BitVec 64 → ByteMem → Nat → MemByte → MemByte}

/-- **Every such schedule meets the assumption about threads.** -/
noncomputable def schedThreads : Threads (sched M gl g e refuse mix) M gl g e :=
  ThreadRules.LL.Schedule.threads bump.room_cells

/-! ## Concrete calls -/

namespace Demo

/-- All demos pass the check of the module. -/
theorem demos_ok : parDemos.all (fun P => P.ok 1 && P.ok 3 && P.ok 8) = true := by decide +kernel

/-- No address computation in the printed module says `inbounds`. The proofs need none, and the memory premises
would have to be stronger with it: `Eval` can call a correct address poison when two blocks touch. -/
theorem demos_no_inbounds : parDemos.all (fun P => (P.parModule 4).fns.all fun fn => fn.blocks.all fun b =>
    b.body.all fun | .getelementptr _ inb .. => !inb | _ => true) = true := by decide +kernel

theorem refused_not_ok : refused.any (·.ok 3) = false := by decide +kernel

theorem lentMem_wf : WF lentMem :=
  ⟨fun k h => by
    rcases List.mem_cons.mp h with rfl | h
    · exact ⟨by decide, by decide, by decide⟩
    · exact threeMem_wf.sane k h,
    List.pairwise_cons.mpr ⟨fun k h => by
      obtain rfl := List.mem_singleton.mp h
      exact Or.inr (by decide), threeMem_wf.apart⟩⟩

theorem lentMem_borrowed : Borrowed lentMem 4096 threeWords :=
  ⟨by decide, fun _ => ⟨_, List.mem_cons_of_mem _ (List.mem_singleton.mpr rfl), by decide, by decide⟩,
    threeMem_borrowed.bytes⟩

theorem lentMem_room {r : Nat} (h : r < 2 ^ 63) : BumpRoom r lentMem :=
  ⟨fun k h => by
    rcases List.mem_cons.mp h with rfl | h
    · decide
    · obtain rfl := List.mem_singleton.mp h
      decide, by show max 8232 4096 + r < _; omega⟩

/-- The start function of `P` lies at 1048576. -/
def startAt (P : Par) : List (GlobalSym × BitVec 64) := [(startName P.name, 1048576)]

/-- The system for `P` with `W` chunks, for given refused threads and interleaving. -/
noncomputable abbrev sys (P : Par) (W : Nat) (refuse : BitVec 64 → ByteMem → Bool)
    (mix : BitVec 64 → ByteMem → Nat → MemByte → MemByte) : Allocator :=
  sched (P.parModule W) (startAt P) (startName P.name) 1048576 refuse mix

theorem sys_heap {P : Par} {W : Nat} (k : AllocBlock) (h : (sys P W refuse mix).Heap k) :
    k.base % 8 = 0 := by
  have : k.base % 16 = 0 := h
  omega

/-- (a) `max_subarray` of 5, -7, 3 with three threads: every premise is met, whichever
threads are refused and however the others interleave. -/
theorem maxSubarray_threads (refuse : BitVec 64 → ByteMem → Bool) (mix : BitVec 64 → ByteMem → Nat → MemByte → MemByte) :
    Par.RunsAsSeq (maxSubarrayP.parModule 3) maxSubarrayP (sys maxSubarrayP 3 refuse mix).oracle
      { mem := lentMem, globals := startAt maxSubarrayP } [.bytes threeWords]
      [.ptr 4096, .bits .i64 24] 8200 := by
  obtain ⟨S, hS⟩ := maxSubarray_splits threeWords (B := 7) (by decide +kernel) (by decide +kernel)
  exact Par.correct_reduce (P := maxSubarrayP) (join := maxJoin) rfl
    (Par.ok_linked (by decide +kernel)) _ schedThreads (by simp [startAt]) sys_heap lentMem_wf
    (.bytes threeWords 4096 lentMem_borrowed .nil) (by decide +kernel) hS
    (fun _ => ⟨_, List.mem_cons_self .., rfl, by decide, by decide +kernel, fun q h => by
      obtain rfl := List.mem_singleton.mp h
      unfold In; decide⟩) (lentMem_room (by show _ * 0 + _ < _; decide +kernel))

/-- (b) `out[i] = 2 * a[i] + a[2 - i]` with two threads that both read all of `a`. -/
theorem scale_threads (refuse : BitVec 64 → ByteMem → Bool) (mix : BitVec 64 → ByteMem → Nat → MemByte → MemByte) :
    Par.RunsAsSeq (scaleP.parModule 2) scaleP (sys scaleP 2 refuse mix).oracle
      { mem := lentMem, globals := startAt scaleP }
      [.bytes threeWords, .bytes threeWords, .word .i64 2]
      [.ptr 4096, .bits .i64 24, .ptr 4096, .bits .i64 24, .bits .i64 2] 8200 :=
  Par.correct_slices (P := scaleP) (s := 8) rfl
    (Par.ok_linked (by decide +kernel)) _ schedThreads (by simp [startAt]) sys_heap lentMem_wf
    (.bytes threeWords 4096 lentMem_borrowed (.bytes threeWords 4096 lentMem_borrowed
      (.word .i64 2 .nil))) (by decide +kernel) (by decide +kernel)
    (fun _ => ⟨_, List.mem_cons_self .., rfl, by decide, by decide +kernel, fun q h => by
      have h : q ∈ [4096#64, 4096#64] := h
      have : q = 4096#64 := by simpa using h
      subst this
      unfold In; decide⟩) (lentMem_room (by show _ * 0 + _ < _; decide +kernel))

/-- (c) Two threads started, both half done when the parent goes on. -/
theorem scale_halves : Par.RunsAsSeq (scaleP.parModule 2) scaleP
    (sys scaleP 2 (fun _ _ => false) ThreadRules.LL.Schedule.halves).oracle
    { mem := lentMem, globals := startAt scaleP } [.bytes threeWords, .bytes threeWords, .word .i64 2]
    [.ptr 4096, .bits .i64 24, .ptr 4096, .bits .i64 24, .bits .i64 2] 8200 := scale_threads (fun _ _ => false) ThreadRules.LL.Schedule.halves

/-- (d) Three threads: those with an argument block below `a` do nothing before their join, the others are
done at once, so the last started is done first. -/
theorem maxSubarray_reversed (a : BitVec 64) : Par.RunsAsSeq (maxSubarrayP.parModule 3) maxSubarrayP
    (sys maxSubarrayP 3 (fun _ _ => false) (ThreadRules.LL.Schedule.reversed a)).oracle
    { mem := lentMem, globals := startAt maxSubarrayP } [.bytes threeWords]
    [.ptr 4096, .bits .i64 24] 8200 :=
  maxSubarray_threads (fun _ _ => false) (ThreadRules.LL.Schedule.reversed a)

/-- What the two calls leave in the caller's buffer. -/
theorem threads_values :
    maxSubarrayP.seq.denote [.bytes threeWords] = .buf (ofWords [1, 5, 3, 5]) ∧
    scaleP.seq.denote [.bytes threeWords, .bytes threeWords, .word .i64 2] =
      .buf (ofWords [13, -21, 11]) := by decide +kernel

end Demo

end LeanNative.Loop
