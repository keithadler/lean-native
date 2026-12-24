import LeanNative.Roadmap.Loop.WrapSearch
import LeanNative.Roadmap.Loop.WrapRecordWitness
import LeanNative.Roadmap.Loop.WrapExamples

/-!
# A concrete call for a record with two arrays

Every premise of `user_lowerBounds` is met by this call, for the model `recordModel`, `recordDrops` of the
runtime. The record may be exclusive (count 1), shared (3) or persistent (0).
-/

set_option linter.unusedSimpArgs false

namespace LeanNative.Loop.Demo

open LeanNative.Backend.TargetIR LeanNative.Backend.LLVMAst
open LeanNative.LoopABI (Ptr offset Object)
open LeanNative.Loop.Walsh (slots)
open _root_.LowerBound (Input lowerBounds)

abbrev searchV : View := searchView "search" "search_original" "search_inner"

def searchModule : LLVMModule :=
  let M := wrapInto searchV.inner (lowerModule lowerBoundInto)
  { M with fns := M.fns ++ [wrapView searchV] }

theorem searchModule_placed : searchV.placed lowerBoundInto searchModule = true := by decide +kernel

def someKeys : Array UInt32 := #[1, 3, 3, 7]
def someQueries : Array UInt32 := #[3, 8, 0]

theorem someKeys_sorted : ∀ i, (h : i + 1 < someKeys.size) → someKeys[i] ≤ someKeys[i + 1] := by
  intro i h
  have : i = 0 ∨ i = 1 ∨ i = 2 := by
    have : someKeys.size = 4 := rfl
    omega
  rcases this with rfl | rfl | rfl <;> (revert h; decide)

def someInput : Input := ⟨someKeys, someQueries, someKeys_sorted⟩

/-- An array object with count 1. -/
def putArray (m : ByteMem) (p : Nat) (a : Array UInt32) : ByteMem :=
  ((putHead m p 246 0 a.size).writeBytesAt (p + 8) (word8 a.size)).writeBytesAt (p + 24)
    ((slots a).data.toList.map fun x => .init x.toBitVec)

/-- The record at 4096 with count `rc`, the keys at 8192, the queries at 12288. -/
def trioMem (rc : Nat) : ByteMem :=
  let m : ByteMem := { allocs := [⟨4096, 24, 16, true⟩, ⟨8192, 56, 16, true⟩, ⟨12288, 48, 16, true⟩], nextAlloc := 16384 }
  let m := (putArray (putArray m 8192 someKeys) 12288 someQueries).writeBytesAt 4096 (firstWord 0 2)
  ((m.writeBytesAt 4096 (word4 rc)).writeBytesAt 4104 (word8 8192)).writeBytesAt 4112 (word8 12288)

theorem trioMem_allocs (rc : Nat) :
    (trioMem rc).allocs = [⟨4096, 24, 16, true⟩, ⟨8192, 56, 16, true⟩, ⟨12288, 48, 16, true⟩] ∧
      (trioMem rc).nextAlloc = 16384 := by
  simp only [trioMem, putArray, (writeBytes_allocs _ _ _).1, (writeBytes_allocs _ _ _).2,
    (putHead_cells _ _ _ _ _).1, (putHead_cells _ _ _ _ _).2, and_self]

theorem trioMem_wf (rc : Nat) : WF (trioMem rc) := by
  have e := (trioMem_allocs rc).1
  refine ⟨fun k hk => ?_, ?_⟩
  · rw [e] at hk
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
    rcases hk with rfl | rfl | rfl <;> (unfold Sane; decide)
  · rw [e]
    simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
      Apart, false_implies, implies_true, List.Pairwise.nil, and_true]
    decide

theorem trioMem_room (rc : Nat) {r : Nat} (h : 16384 + r < 2 ^ 64) : BumpRoom r (trioMem rc) := by
  obtain ⟨e1, e2⟩ := trioMem_allocs rc
  refine ⟨fun k hk => ?_, by rw [e2]; exact h⟩
  rw [e1] at hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rw [e2]
  rcases hk with rfl | rfl | rfl <;> decide

theorem trio_live (rc : Nat) :
    (∃ b ∈ (trioMem rc).allocs, b.base = (4096 : Ptr).toNat ∧ 24 ≤ b.size ∧ b.base + b.size < 2 ^ 64) ∧
    (∃ b ∈ (trioMem rc).allocs, b.base = (8192 : Ptr).toNat ∧ 56 ≤ b.size) ∧
    (∃ b ∈ (trioMem rc).allocs, b.base = (12288 : Ptr).toNat ∧ 48 ≤ b.size) := by
  rw [(trioMem_allocs rc).1]
  exact ⟨⟨_, .head _, rfl, by decide⟩, ⟨_, .tail _ (.head _), rfl, by decide⟩,
    ⟨_, .tail _ (.tail _ (.head _)), rfl, by decide⟩⟩

theorem trio_keys (rc : Nat) (h : rc = 0 ∨ rc = 1 ∨ rc = 3) :
    Object (trioMem rc) 8192 8 someKeys.size (slots someKeys) := by
  refine ⟨(trio_live rc).2.1, by decide, ?_, by decide, by decide +kernel, ?_⟩
  · rcases h with rfl | rfl | rfl <;> decide +kernel
  · rcases h with rfl | rfl | rfl <;> (unfold Holds; decide +kernel)

theorem trio_queries (rc : Nat) (h : rc = 0 ∨ rc = 1 ∨ rc = 3) :
    Object (trioMem rc) 12288 8 someQueries.size (slots someQueries) := by
  refine ⟨(trio_live rc).2.2, by decide, ?_, by decide, by decide +kernel, ?_⟩
  · rcases h with rfl | rfl | rfl <;> decide +kernel
  · rcases h with rfl | rfl | rfl <;> (unfold Holds; decide +kernel)

theorem trio_pair (rc : Nat) (h : rc = 0 ∨ rc = 1 ∨ rc = 3) : Pair (trioMem rc) 4096 8192 12288 := by
  obtain ⟨b, b1, b2, b3, _⟩ := (trio_live rc).1
  refine ⟨⟨b, b1, b2, b3⟩, ?_, ?_⟩ <;> rcases h with rfl | rfl | rfl <;> decide +kernel

/-- The runtime used below. -/
def recRt : Runtime (withRec bump) := recordModel bump rfl
def recD : DropsRecord (withRec bump) recRt.refs := recordDrops bump rfl

theorem trio_refs (rc : Nat) (h : rc = 0 ∨ rc = 1 ∨ rc = 3) :
    recD.Refs (trioMem rc) 4096 [8192, 12288] 0 [] := by
  obtain ⟨l1, ⟨b, b1, b2, b3⟩, ⟨c, c1, c2, c3⟩⟩ := trio_live rc
  have hp := trio_pair rc h
  refine ⟨⟨_, _, rfl, hp.fst, hp.snd⟩, ⟨fun p hp => ?_, fun p hp => ?_⟩, l1, ?_, rc, ?_⟩
  · simp only [List.append_nil, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · exact ⟨⟨b, b1, b2, by omega⟩, 1, by rcases h with rfl | rfl | rfl <;> decide +kernel⟩
    · exact ⟨⟨c, c1, c2, by omega⟩, 1, by rcases h with rfl | rfl | rfl <;> decide +kernel⟩
  · simp only [List.append_nil, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl <;> rcases h with rfl | rfl | rfl <;> decide +kernel
  · rcases h with rfl | rfl | rfl <;> decide +kernel
  · rcases h with rfl | rfl | rfl <;> decide +kernel

theorem some_answers : lowerBounds someInput = #[1, 4, 0] := by decide +kernel

/-- **A call with an owned record**: keys 1, 3, 3, 7 and queries 3, 8, 0. -/
theorem search_call (rc : Nat) (h : rc = 0 ∨ rc = 1 ∨ rc = 3) :
    ReturnsNew (withRec bump) recRt recD searchModule { mem := trioMem rc } "search" 4096 [8192, 12288] 0 []
      #[1, 4, 0] := by
  have := (user_lowerBounds Input.keys Input.queries Input.sorted (f := lowerBounds) rfl "search" recRt recD
    "search_original" "search_inner" searchModule searchModule_placed { mem := trioMem rc } (trioMem_wf rc)
    4096 8192 12288 someInput (trio_pair rc h) (trio_keys rc h) (trio_queries rc h) 0 [] (trio_refs rc h)
    (trioMem_room rc (by decide +kernel))).1 (by decide)
  rw [some_answers] at this
  exact this

end LeanNative.Loop.Demo
