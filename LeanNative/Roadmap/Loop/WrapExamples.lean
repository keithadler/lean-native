import LeanNative.Roadmap.Loop.WrapWitness
import LeanNative.Roadmap.Loop.WrapQueens

/-!
# Concrete calls of the wrappers

Every premise of `walsh_correct` and `queens_correct` is met by the calls below, for the model
`runtimeModel` of the runtime. The array may be exclusive (count 1), shared (3) or persistent (0), and its
capacity is larger than its size.
-/

set_option linter.unusedSimpArgs false

namespace LeanNative.Loop.Demo

open LeanNative.Backend.TargetIR LeanNative.Backend.LLVMAst
open LeanNative.LoopABI (Ptr offset Object plain)
open LeanNative.Loop.Walsh (slots)

/-- One object at 4096 with count `rc`, `n` elements in `b` and capacity `cap`. -/
def objMem (rc tag elem stride n cap : Nat) (b : ByteArray) : ByteMem :=
  let m : ByteMem := { allocs := [⟨4096, 24 + stride * cap, 16, true⟩], nextAlloc := 4120 + stride * cap }
  let m := (putHead m 4096 tag elem cap).writeBytesAt 4096 (word4 rc)
  (m.writeBytesAt 4104 (word8 n)).writeBytesAt 4120 (b.data.toList.map fun x => .init x.toBitVec)

theorem objMem_allocs (rc tag elem stride n cap : Nat) (b : ByteArray) :
    (objMem rc tag elem stride n cap b).allocs = [⟨4096, 24 + stride * cap, 16, true⟩] ∧
      (objMem rc tag elem stride n cap b).nextAlloc = 4120 + stride * cap := by
  simp only [objMem, (writeBytes_allocs _ _ _).1, (writeBytes_allocs _ _ _).2,
    (putHead_cells _ _ _ _ _).1, (putHead_cells _ _ _ _ _).2, and_self]

theorem objMem_wf (rc tag elem stride n cap : Nat) (b : ByteArray) (h : stride * cap < 2 ^ 63) :
    WF (objMem rc tag elem stride n cap b) := by
  have e := (objMem_allocs rc tag elem stride n cap b).1
  refine ⟨fun k hk => ?_, by rw [e]; exact List.pairwise_singleton _ _⟩
  rw [e] at hk
  obtain rfl := List.mem_singleton.mp hk
  exact ⟨by show 0 < 24 + _; omega, by show 0 < 4096; omega, by show 4096 + (24 + _) ≤ _; omega⟩

theorem objMem_room (rc tag elem stride n cap : Nat) (b : ByteArray) {r : Nat}
    (h : 4120 + stride * cap + r < 2 ^ 64) : BumpRoom r (objMem rc tag elem stride n cap b) := by
  obtain ⟨e1, e2⟩ := objMem_allocs rc tag elem stride n cap b
  refine ⟨fun k hk => ?_, by rw [e2]; omega⟩
  rw [e1] at hk
  obtain rfl := List.mem_singleton.mp hk
  rw [e2]; show 4096 + (24 + _) ≤ _; omega

/-- The runtime used below. -/
def rt : Runtime (withRt bump) := runtimeModel bump rfl

/-! ## The Walsh transform -/

def four : Array UInt32 := #[1, 2, 3, 4]

abbrev walshD : Desc := walshDesc "walsh" "walsh_original" true

theorem walshD_fresh : walshD.fresh (lowerModule plain) = true := by decide +kernel

/-- `[1, 2, 3, 4]` as a Lean array of capacity 6. -/
def fourMem (rc : Nat) : ByteMem := objMem rc 246 0 8 4 6 (slots four)

theorem four_object (rc : Nat) (h : rc = 0 ∨ rc = 1 ∨ rc = 3) :
    Object (fourMem rc) 4096 8 four.size (slots four) := by
  refine ⟨⟨_, by rw [fourMem, (objMem_allocs ..).1]; exact List.mem_singleton.mpr rfl, rfl, by decide +kernel⟩,
    by decide, ?_, by decide, by decide +kernel, ?_⟩
  · rcases h with rfl | rfl | rfl <;> decide +kernel
  · rcases h with rfl | rfl | rfl <;> (unfold Holds; decide +kernel)

theorem four_refs (rc : Nat) (h : rc = 0 ∨ rc = 1 ∨ rc = 3) : rt.refs.Refs (fourMem rc) ([4096] ++ []) := by
  intro p hp
  obtain rfl := List.mem_singleton.mp hp
  refine ⟨⟨_, by rw [fourMem, (objMem_allocs ..).1]; exact List.mem_singleton.mpr rfl, rfl, by decide⟩, rc, ?_⟩
  rcases h with rfl | rfl | rfl <;> decide +kernel

/-- A call with an owned array that nobody else holds, or that is shared, or persistent. -/
theorem walsh_call (rc : Nat) (h : rc = 0 ∨ rc = 1 ∨ rc = 3) : ∃ q m',
    New (fourMem rc) m' q 8 246 0 4 (slots #[10, 4294967294, 4294967292, 0]) ∧ WF m' ∧
    ∃ F, ∀ f, F ≤ f → ∀ dst, runCallWith (wrapInto walshD (lowerModule plain)) f { mem := fourMem rc }
      (some dst) .ccc ptrTy "walsh" [.ptr 4096] (rtOracle bumpOracle) =
        .inr (bindReg { mem := m' } dst (.ptr q)) := by
  obtain ⟨q, m', h1, _, _, h2, h3⟩ := (walsh_correct rt walshD_fresh { mem := fourMem rc }
    (objMem_wf _ _ _ _ _ _ _ (by decide)) (four_object rc h) (four_refs rc h)
    (fun _ => objMem_room _ _ _ _ _ _ _ (by decide +kernel))).1 ⟨by decide, 2, rfl⟩
  have e : _root_.Walsh.walshHadamard four = #[10, 4294967294, 4294967292, 0] := by decide +kernel
  rw [e] at h1
  exact ⟨q, m', h1, h2, h3⟩

/-! ## Queens -/

abbrev queensD : Desc := queensDesc "queens" "queens_original"

theorem queensD_fresh : queensD.fresh (lowerModule (KRules.placements 1 1)) = true := by decide +kernel

/-- A call for 6 rows, in empty memory. -/
theorem queens_call : ∃ m', WF m' ∧ ∃ F, ∀ f, F ≤ f → ∀ dst,
    runCallWith (wrapInto queensD (lowerModule (KRules.placements 1 1))) f { mem := {} }
      (some dst) .ccc (.int .i64) "queens" [.bits .i32 6] (rtOracle bumpOracle) =
        .inr (bindReg { mem := m' } dst (.bits .i64 4)) := by
  obtain ⟨m', _, _, h2, h3⟩ := (queens_correct rt queensD_fresh { mem := {} }
    ⟨fun _ h => (List.not_mem_nil h).elim, .nil⟩ 6 (rest := []) (fun _ h => (List.not_mem_nil h).elim)
    (bump_room (by decide))).1 (by decide)
  have e : (Queens.place 6 (6 : UInt32).toNat []).toBitVec = 4 := by decide +kernel
  rw [e] at h3
  exact ⟨m', h2, h3⟩

/-- A call for 33 rows is the call of the original function. -/
theorem queens_large (f : Nat) (dst : RegName) :
    runCallWith (wrapInto queensD (lowerModule (KRules.placements 1 1))) (f + 2) { mem := {} }
      (some dst) .ccc (.int .i64) "queens" [.bits .i32 33] (rtOracle bumpOracle) =
    runCallWith (wrapInto queensD (lowerModule (KRules.placements 1 1))) (f + 1) { mem := {} }
      (some dst) .ccc (.int .i64) "queens_original" [.bits .i32 33] (rtOracle bumpOracle) :=
  (queens_correct rt queensD_fresh { mem := {} }
    ⟨fun _ h => (List.not_mem_nil h).elim, .nil⟩ 33 (rest := []) (fun _ h => (List.not_mem_nil h).elim)
    (bump_room (by decide))).2 (by decide) f dst

end LeanNative.Loop.Demo
