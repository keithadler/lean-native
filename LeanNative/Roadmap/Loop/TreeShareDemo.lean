import LeanNative.Roadmap.Loop.TreeOnce
import LeanNative.Roadmap.Loop.DropScalars

/-!
# The hypotheses about shared trees can hold

A memory with two objects: a node with the count 2, held twice from outside, whose two children are the same leaf,
also with the count 2. `runs`: the emitted functions on it, with the model of the runtime from `DropScalars.lean`.
-/

namespace LeanNative.Loop.Tree.Two.Checked.ShareDemo

open LeanNative.Backend.TargetIR LeanNative.Backend.LLVMAst
open LeanNative.LoopABI (Ptr)

def wr (m : ByteMem) (o : Nat) (t : LLVMType) (v : LLVMVal) : ByteMem := storeTypedVal m (BitVec.ofNat 64 o) t v
def blocks : List AllocBlock := [⟨4096, 24, 8, true⟩, ⟨4128, 16, 8, true⟩]
def leafAt (m : ByteMem) : ByteMem :=
  wr (wr (wr (wr m 4128 (.int .i32) (.bits .i32 2#32)) 4134 (.int .i8) (.bits .i8 0#8)) 4135 (.int .i8) (.bits .i8 0#8)) 4136 (.int .i32) (.bits .i32 5#32)
def nodeAt (m : ByteMem) : ByteMem :=
  wr (wr (wr (wr (wr m 4096 (.int .i32) (.bits .i32 2#32)) 4102 (.int .i8) (.bits .i8 2#8)) 4103 (.int .i8) (.bits .i8 1#8)) 4104 ptrTy (.ptr 4128#64)) 4112 ptrTy (.ptr 4128#64)
@[irreducible] def mem : ByteMem := nodeAt (leafAt { allocs := blocks, nextAlloc := 4144 })

theorem mem_allocs : mem.allocs = blocks := by simp [mem, nodeAt, leafAt, wr, (store_allocs ..).1]

def objects : List Slot := [⟨4096#64, 2#32, .node 1#8 4128#64 4128#64⟩, ⟨4128#64, 2#32, .leaf 5#32⟩]
def tree : Tree := .node 1#8 (.leaf 5#32) (.leaf 5#32)

set_option maxRecDepth 8000 in
unseal mem in
theorem heap : Heap mem objects [4096#64, 4096#64] where
  wf := {
    sane := by
      rw [mem_allocs]; intro k hk
      simp only [blocks, List.mem_cons, List.not_mem_nil, or_false] at hk
      rcases hk with rfl | rfl <;> simp [Sane]
    apart := by rw [mem_allocs]; simp [blocks, Apart] }
  dist := by decide
  is := by
    intro e he
    simp only [objects, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl
    · exact ⟨⟨⟨4096, 24, 8, true⟩, by rw [mem_allocs]; simp [blocks], rfl, by decide, rfl⟩, by decide⟩
    · exact ⟨⟨⟨4128, 16, 8, true⟩, by rw [mem_allocs]; simp [blocks], rfl, by decide, rfl⟩, by decide⟩
  count := by decide
  live := by
    intro p hp
    have : p = 4096#64 ∨ p = 4128#64 := by simpa [objects, kids, Cont.kids] using hp
    rcases this with rfl | rfl
    · exact ⟨⟨4096, 24, 8, true⟩, by rw [mem_allocs]; simp [blocks], rfl⟩
    · exact ⟨⟨4128, 16, 8, true⟩, by rw [mem_allocs]; simp [blocks], rfl⟩

theorem den (n : Bool) : Den n objects tree 4096#64 :=
  .node (c := 2#32) (a := 4128#64) (b := 4128#64) (by simp [objects]) (fun _ => by decide) (by decide)
    (.leaf (c := 2#32) (by simp [objects]) fun _ => by decide) (.leaf (c := 2#32) (by simp [objects]) fun _ => by decide)

def walk : Walk := ⟨"walk", "check", "own", "copy", "share", "stock", [.bin .add (.var 0) (.lit 1#32)]⟩

theorem room (A : Allocator) (hR : A.Room = BumpRoom) : (withRt A).Room (0 + 56 * size tree) mem := by
    show A.Room _ _
    rw [hR]
    have hn : mem.nextAlloc = 4144 := by simp [mem, nodeAt, leafAt, wr, (store_allocs ..).2]
    refine ⟨?_, ?_⟩
    · show ∀ k ∈ mem.allocs, k.base + k.size ≤ mem.nextAlloc
      rw [mem_allocs, hn]; decide
    · show max mem.nextAlloc 4096 + _ < _
      rw [hn]; decide

theorem runs (A : Allocator) (hR : A.Room = BumpRoom) (M : LLVMModule) (hM : walk.placed M = true) : ∃ r m' L',
    (∀ dst, Calls M (withRt A).oracle { mem := mem } (some dst) ptrTy walk.top [.ptr 4096#64] (bindReg { mem := m' } dst (.ptr r))) ∧
      Done (withRt A) mem objects [4096#64] 4096#64 (.node 1#8 (.leaf 6#32) (.leaf 6#32)) 0 m' L' r :=
  (walk_ok (sizedModel A hR).bytes (Walk.placed_links hM) (R := 0) { mem := mem } heap (den false) (room A hR)).1 (den true)

/-- The walk with a way back, on the same memory. -/
def front : Front := ⟨"top", "try", "undo", walk, [.bin .sub (.var 0) (.lit 1#32)]⟩

theorem runs_once (A : Allocator) (hR : A.Room = BumpRoom) (M : LLVMModule) (hM : front.placed M = true) : ∃ r m' L',
    (∀ dst, Calls M (withRt A).oracle { mem := mem } (some dst) ptrTy front.top [.ptr 4096#64] (bindReg { mem := m' } dst (.ptr r))) ∧
      Done (withRt A) mem objects [4096#64] 4096#64 (.node 1#8 (.leaf 6#32) (.leaf 6#32)) 0 m' L' r :=
  (once_ok (sizedModel A hR).bytes (Front.placed_links hM) (invert_ok (by decide)) (R := 0) { mem := mem } heap (den false) (room A hR)).1 (den true)

end LeanNative.Loop.Tree.Two.Checked.ShareDemo
