import LeanNative.Roadmap.Loop.WrapUser
import LeanNative.Roadmap.Loop.WrapExamples

/-! # A concrete call of the histogram wrapper: every premise of `user_histogram` is met -/

namespace LeanNative.Loop.Demo.Bytes

open LeanNative.Backend.TargetIR LeanNative.Backend.LLVMAst
open LeanNative.LoopABI (Ptr Object)
open LeanNative.Loop.Walsh (slots)
open LeanNative.Loop.Hist (hist)

abbrev histD : Desc := histDesc "histogram" "histogram_original" true

def histModule : LLVMModule := wrapInto histD (lowerModule hist)

theorem histModule_placed : histD.placed hist histModule = true :=
  Desc.placed_wrapInto (by decide +kernel) (by decide +kernel)

def threeBytes : ByteArray := ⟨#[7, 0, 7]⟩

/-- 7, 0, 7 as a Lean byte array of capacity 5. -/
def threeMem (rc : Nat) : ByteMem := objMem rc 248 1 1 3 5 threeBytes

theorem three_object (rc : Nat) (h : rc = 0 ∨ rc = 1 ∨ rc = 3) :
    Object (threeMem rc) 4096 1 threeBytes.size threeBytes := by
  refine ⟨⟨_, by rw [threeMem, (objMem_allocs ..).1]; exact List.mem_singleton.mpr rfl, rfl, by decide +kernel⟩,
    by decide, ?_, by decide, by decide +kernel, ?_⟩
  · rcases h with rfl | rfl | rfl <;> decide +kernel
  · rcases h with rfl | rfl | rfl <;> (unfold Holds; decide +kernel)

theorem three_refs (rc : Nat) (h : rc = 0 ∨ rc = 1 ∨ rc = 3) : rt.refs.Refs (threeMem rc) ([4096] ++ []) := by
  intro p hp
  obtain rfl := List.mem_singleton.mp hp
  refine ⟨⟨_, by rw [threeMem, (objMem_allocs ..).1]; exact List.mem_singleton.mpr rfl, rfl, by decide⟩, rc, ?_⟩
  rcases h with rfl | rfl | rfl <;> decide +kernel

/-- An owned array that nobody else holds, or that is shared, or persistent. In the result 7 has the count 2. -/
theorem histogram_call (rc : Nat) (h : rc = 0 ∨ rc = 1 ∨ rc = 3) : ∃ out : Array UInt32,
    out = Histogram.histogram threeBytes ∧ out.size = 256 ∧ out[7]? = some 2 ∧ ∃ q m',
    New (threeMem rc) m' q 8 246 0 out.size (slots out) ∧ WF m' ∧
    ∃ F, ∀ f, F ≤ f → ∀ dst, runCallWith histModule f { mem := threeMem rc }
      (some dst) .ccc ptrTy "histogram" [.ptr 4096] (rtOracle bumpOracle) =
        .inr (bindReg { mem := m' } dst (.ptr q)) := by
  obtain ⟨q, m', h1, _, _, h2, h3⟩ := (user_histogram rfl "histogram" rt "histogram_original" true histModule
    histModule_placed { mem := threeMem rc } (objMem_wf _ _ _ _ _ _ _ (by decide)) 4096 threeBytes
    (three_object rc h) [] (three_refs rc h) (objMem_room _ _ _ _ _ _ _ (by decide +kernel))).1 (by decide)
  exact ⟨_, rfl, by decide +kernel, by decide +kernel, q, m', h1, h2, h3⟩

end LeanNative.Loop.Demo.Bytes
