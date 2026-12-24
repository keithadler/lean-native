import LeanNative.Roadmap.Loop.WrapUser
import LeanNative.Roadmap.Loop.WrapExamples
import LeanNative.Roadmap.Loop.WrapStreamExample

/-!
# Concrete calls of the grid wrapper

`grid_call`: every premise of `user_grid` is met by a call with a grid of side 64 and three live cells.
`grid_call_old`: the same array with the side 63 leads to the original function.
-/

namespace LeanNative.Loop.Demo.Cells

open LeanNative.Backend.TargetIR LeanNative.Backend.LLVMAst
open LeanNative.LoopABI (Ptr Object)
open LeanNative.KRules (grid binary)
open LeanNative.Life (Accepts scratch accepts_iff)
open E3 (tagged)

abbrev gridV : Checked := gridChecked "cells" "cells_original" "cells_inner" true

def gridModule : LLVMModule :=
  let M := wrapInto gridV.inner (lowerModule (grid 8 3 2))
  { M with fns := M.fns ++ [lower binary, Checked.oneOut gridV.inner.old gridV.old, gridV.front] }

theorem gridModule_placed : gridV.placed (grid 8 3 2) binary gridModule = true := by decide +kernel

/-- Three live cells in a row. -/
@[irreducible] def cells : ByteArray := ⟨(Array.range 4096).map fun i => if i / 3 = 700 then 1 else 0⟩

theorem cells_size : cells.size = 4096 := by
  unfold cells; exact (Array.size_map ..).trans Array.size_range

theorem cells_binary (i : Nat) (h : i < cells.size) : getB cells i = 0 ∨ getB cells i = 1 := by
  have e : ∀ i (h : i < cells.size), cells[i] = 0 ∨ cells[i] = 1 := by
    unfold cells
    intro i h
    have e := Array.getElem_map (f := fun i => if i / 3 = 700 then (1 : UInt8) else 0) (xs := Array.range 4096) (i := i) h
    by_cases c : (Array.range 4096)[i]'(by rw [Array.size_range]; exact Nat.lt_of_lt_of_eq h ((Array.size_map ..).trans Array.size_range)) / 3 = 700
    · exact .inr (e.trans (ite_eq_left c))
    · exact .inl (e.trans (ite_eq_right c))
  unfold getB; rw [dite_eq_left h]; exact e i h

theorem cells_accepted : Accepts 64 cells :=
  (accepts_iff 64 cells).mpr ⟨by decide, by decide, by decide, cells_size, cells_binary⟩

def cellsMem (rc : Nat) : ByteMem := objMem rc 248 1 1 4096 4096 cells

/-- The head of the object does not depend on the cells. -/
theorem cells_head (rc : Nat) {p n : Nat} (h : p + n ≤ 4120) :
    (cellsMem rc).readBytesAt p n = (objMem rc 248 1 1 4096 4096 ⟨#[]⟩).readBytesAt p n :=
  readBytes_congr fun a h1 h2 => by
    unfold cellsMem objMem
    exact readByte_writeBytes_outside _ _ _ _ (.inl (by omega))

theorem cells_object (rc : Nat) (h : rc = 0 ∨ rc = 1 ∨ rc = 3) : Object (cellsMem rc) 4096 1 cells.size cells := by
  refine ⟨⟨_, by rw [cellsMem, (objMem_allocs ..).1]; exact List.mem_singleton.mpr rfl, rfl, ?_⟩,
    by decide, ?_, by decide, (Nat.mul_one _).symm, fun i hi => ?_⟩
  · rw [cells_size]; decide
  · rw [cells_size]
    refine (congrArg _ (cells_head rc (p := 4096 + 8) (n := 8) (by decide))).trans ?_
    rcases h with rfl | rfl | rfl <;> decide +kernel
  · have l : (cells.data.toList.map fun x => MemByte.init x.toBitVec).length = cells.size :=
      (List.length_map ..).trans Array.length_toList
    exact (readByte_written _ _ _ _ (by rw [l]; exact hi)).trans (byte_of cells hi _)

theorem cells_refs (rc : Nat) (h : rc = 0 ∨ rc = 1 ∨ rc = 3) : rt.refs.Refs (cellsMem rc) ([4096] ++ []) := by
  intro p hp
  obtain rfl := List.mem_singleton.mp hp
  refine ⟨⟨_, by rw [cellsMem, (objMem_allocs ..).1]; exact List.mem_singleton.mpr rfl, rfl, by decide⟩, rc, ?_⟩
  have e : refCount (cellsMem rc) 4096 = refCount (objMem rc 248 1 1 4096 4096 ⟨#[]⟩) 4096 := by
    unfold refCount; rw [cells_head rc (by decide)]
  show refCount (cellsMem rc) 4096 = _ ∧ _
  rw [e]
  rcases h with rfl | rfl | rfl <;> decide +kernel

/-- An owned grid that nobody else holds, or that is shared, or persistent: the call returns the value of
`Grid.life`. -/
theorem grid_call (rc : Nat) (h : rc = 0 ∨ rc = 1 ∨ rc = 3) : ∃ q m',
    New (cellsMem rc) m' q 1 248 1 (Grid.life 64 cells).size (Grid.life 64 cells) ∧ WF m' ∧
    ∃ F, ∀ f, F ≤ f → ∀ dst, runCallWith gridModule f { mem := cellsMem rc }
      (some dst) .ccc ptrTy "cells" [.ptr (tagged 64), .ptr 4096] (rtOracle bumpOracle) =
        .inr (bindReg { mem := m' } dst (.ptr q)) := by
  obtain ⟨q, m', h1, _, _, h2, h3⟩ := ((user_grid (f := Grid.life) rfl "cells" rt "cells_original" "cells_inner" true gridModule
    gridModule_placed { mem := cellsMem rc } (objMem_wf _ _ _ _ _ _ _ (by decide)) 4096 cells (cells_object rc h)).1
    64 (by decide) [] (cells_refs rc h) (fun _ => objMem_room _ _ _ _ _ _ _ (by decide +kernel))).1 cells_accepted
  exact ⟨q, m', h1, h2, h3⟩

theorem grid_call_old (rc : Nat) (h : rc = 0 ∨ rc = 1 ∨ rc = 3) :
    Leads gridModule (rtOracle bumpOracle) { mem := cellsMem rc } "cells" [.ptr (tagged 63), .ptr 4096]
      "cells_original" [.ptr (tagged 63), .ptr 4096] := by
  have no : ¬ Accepts 63 cells := fun a => absurd a.2.2.1 (by decide)
  exact ((user_grid (f := Grid.life) rfl "cells" rt "cells_original" "cells_inner" true gridModule
    gridModule_placed { mem := cellsMem rc } (objMem_wf _ _ _ _ _ _ _ (by decide)) 4096 cells (cells_object rc h)).1
    63 (by decide) [] (cells_refs rc h) (fun a => absurd a no)).2 no

end LeanNative.Loop.Demo.Cells
