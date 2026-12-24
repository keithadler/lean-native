import LeanNative.Roadmap.Loop.WrapUser
import LeanNative.Roadmap.Loop.WrapExamples

/-!
# Concrete calls of the wrappers that return a word

The premises of `user_ints`, `user_sum` and `user_sieve` are met by these calls, for the model `runtimeModel` of the
runtime.
-/

namespace LeanNative.Loop.Demo

open LeanNative.Backend.TargetIR LeanNative.Backend.LLVMAst
open LeanNative.LoopABI (Ptr Object)
open LeanNative.Loop.MaxSub (maxlanesK)
open LeanNative.Loop.Divisor (divisorK sieveK)

abbrev intsD : Desc := intsDesc "best" "best_original" false

def intsModule : LLVMModule := wrapInto intsD (lowerModule maxlanesK)

theorem intsModule_placed : intsD.placed maxlanesK intsModule = true :=
  Desc.placed_wrapInto (by decide +kernel) (by decide +kernel)

/-- 5, `Int32.minValue`, 3, `Int32.maxValue`, -1, with room for 6. -/
def fiveMem (rc : Nat) : ByteMem := objMem rc 246 0 8 5 6 (slots32 fiveInts)

theorem five_object (rc : Nat) (h : rc = 0 ∨ rc = 1 ∨ rc = 3) :
    Object (fiveMem rc) 4096 8 fiveInts.size (slots32 fiveInts) := by
  refine ⟨⟨_, by rw [fiveMem, (objMem_allocs ..).1]; exact List.mem_singleton.mpr rfl, rfl, by decide +kernel⟩,
    by decide, ?_, by decide, by decide +kernel, ?_⟩
  · rcases h with rfl | rfl | rfl <;> decide +kernel
  · rcases h with rfl | rfl | rfl <;> (unfold Holds; decide +kernel)

theorem five_value : _root_.MaxSub.maxSubarray fiveInts = 2147483650 := by decide +kernel

/-- A call with a borrowed array: the best run is `3 + Int32.maxValue`. -/
theorem ints_call (rc : Nat) (h : rc = 0 ∨ rc = 1 ∨ rc = 3) :
    ReturnsWord (withRt bump) rt intsModule { mem := fiveMem rc } "best" [.ptr 4096] [] []
      (2147483650 : Int64).toBitVec := by
  have := (user_ints rfl "best" rt "best_original" false intsModule intsModule_placed { mem := fiveMem rc }
    (objMem_wf _ _ _ _ _ _ _ (by decide)) 4096 fiveInts (five_object rc h) []
    (fun _ h => (List.not_mem_nil h).elim) (objMem_room _ _ _ _ _ _ _ (by decide))).1 (by decide)
  rw [five_value] at this
  exact this

abbrev divisorD : Desc := sumDesc "sum" "sum_original"

def divisorModule : LLVMModule := wrapInto divisorD (lowerModule divisorK)

theorem sumModule_placed : divisorD.placed divisorK divisorModule = true :=
  Desc.placed_wrapInto (by decide +kernel) (by decide +kernel)

/-- 1 + 2 + 3 + 6, in empty memory. -/
theorem divisor_call : ReturnsWord (withRt bump) rt divisorModule { mem := {} } "sum" [.bits .i64 6#64] [] [] 12#64 := by
  have := user_sum rfl "sum" rt "sum_original" divisorModule sumModule_placed { mem := {} }
    ⟨fun _ h => (List.not_mem_nil h).elim, .nil⟩ 6 [] (fun _ h => (List.not_mem_nil h).elim)
    (bump_room (by decide))
  have e : (_root_.DivisorSum.divisorSum 6).toBitVec = 12#64 := by decide +kernel
  rw [e] at this
  exact this

def sieveModule : LLVMModule := wrapInto divisorD (lowerModule sieveK)

theorem sieveModule_placed : divisorD.placed sieveK sieveModule = true :=
  Desc.placed_wrapInto (by decide +kernel) (by decide +kernel)

/-- 1 + 2 + 3 + 6 by the kernel with the sieve, in empty memory. -/
theorem sieve_call : ReturnsWord (withRt bump) rt sieveModule { mem := {} } "sum" [.bits .i64 6#64] [] [] 12#64 := by
  have := user_sieve rfl "sum" rt "sum_original" sieveModule sieveModule_placed { mem := {} }
    ⟨fun _ h => (List.not_mem_nil h).elim, .nil⟩ 6 [] (fun _ h => (List.not_mem_nil h).elim)
    (bump_room (by decide))
  have e : (_root_.DivisorSum.divisorSum 6).toBitVec = 12#64 := by decide +kernel
  rw [e] at this
  exact this

end LeanNative.Loop.Demo
