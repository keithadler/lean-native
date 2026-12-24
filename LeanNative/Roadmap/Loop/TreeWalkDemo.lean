import LeanNative.Roadmap.Loop.TreeWalkProof
import LeanNative.Roadmap.Loop.Demos
import LeanNative.Backend.LLVMAst.PP

/-! # The walk for an ordinary Lean definition

`Links` and `step` are plain Lean. `step_ok` goes from the emitted LLVMAst to `step x`.
`runs` shows that the hypotheses can hold: a memory with a tree of two cells, and the walk run on it. -/

namespace LeanNative.Loop.Tree.Demo

open LeanNative.Backend.TargetIR LeanNative.Backend.LLVMAst
open LeanNative.LoopABI (Ptr)

inductive Links where
  | nil
  | cons (v : UInt64) (next : Links)

def step : Links → Links
  | .nil => .nil
  | .cons v t => .cons (v * 6364136223846793005 + 1442695040888963407) (step t)

/-- The tree with its data as machine words. -/
def Links.chain : Links → Chain
  | .nil => .leaf
  | .cons v t => .node v.toBitVec t.chain

def walk : Walk where
  name := "links_walk"
  stock := "links_stock"
  data := .bin .add (.bin .mul (.var 0) (.lit 6364136223846793005#64)) (.lit 1442695040888963407#64)

theorem step_g (v : UInt64) : walk.g v.toBitVec = (v * 6364136223846793005 + 1442695040888963407).toBitVec := by
  simp [Walk.g, walk, Exp.eval, Env.set]
  rfl

theorem step_chain (x : Links) : x.chain.map walk.g = (step x).chain := by
  induction x with
  | nil => rfl
  | cons v t ih => rw [Links.chain, Chain.map, ih, step_g]; rfl

def walkModule : LLVMModule where
  dataLayout := "e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128"
  triple := "x86_64-unknown-linux-gnu"
  externs := [{ name := "links_stock", retTy := ptrTy, paramTys := [ptrTy] }]
  fns := [walk.fn]

theorem linked : walk.Linked walkModule := ⟨by simp [walkModule, Walk.fn], by decide⟩

/-- **From the emitted module to `step x`**, for every `x` whose objects have one owner each. -/
theorem step_ok {O : Oracle} (st : ExecState) {x : Links} {p : Ptr} {ps : List Ptr}
    (h : Own st.mem x.chain p ps none) (hm : WF st.mem) (dst : RegName) :
    ∃ m', Calls walkModule O st (some dst) ptrTy "links_walk" [.ptr p] (bindReg { st with mem := m' } dst (.ptr p)) ∧
      Rep m' (step x).chain p ps ∧ (∀ q ∈ ps, ∃ v c, Cell m' q 1 v c) ∧ Touch ps st.mem m' ∧
      m'.allocs = st.mem.allocs ∧ WF m' :=
  step_chain x ▸ walk_ok walk linked st h hm dst

/-! ## The hypotheses can hold -/

/-- A cell with one owner at `p`. -/
def put (m : ByteMem) (p : Nat) (v c : BitVec 64) : ByteMem :=
  let w (m : ByteMem) (o : Nat) (t : LLVMType) (v : LLVMVal) := storeTypedVal m (BitVec.ofNat 64 (p + o)) t v
  w (w (w (w (w m 0 (.int .i32) (.bits .i32 1#32)) 6 (.int .i8) (.bits .i8 1#8)) 7 (.int .i8) (.bits .i8 1#8)) 8 ptrTy (.ptr c))
    16 (.int .i64) (.bits .i64 v)

def x2 : Links := .cons 10 (.cons 20 .nil)

def m2 : ByteMem :=
  put (put { allocs := [⟨4096, 24, 8, true⟩, ⟨4128, 24, 8, true⟩], nextAlloc := 4152 } 4128 20#64 1#64) 4096 10#64 4128#64

theorem m2_wf : WF m2 where
  sane := by
    intro k hk
    have : k = ⟨4096, 24, 8, true⟩ ∨ k = ⟨4128, 24, 8, true⟩ := by simpa [m2, put, (store_allocs ..).1] using hk
    rcases this with rfl | rfl <;> simp [Sane]
  apart := by
    have : m2.allocs = [⟨4096, 24, 8, true⟩, ⟨4128, 24, 8, true⟩] := by simp [m2, put, (store_allocs ..).1]
    rw [this]; simp [Apart]

theorem m2_own : Own m2 x2.chain 4096#64 [4096#64, 4128#64] none := by
  refine .step (c := 4128#64) ⟨⟨⟨4096, 24, 8, true⟩, ?_, rfl, by decide, rfl⟩, by decide, by decide, by decide, by decide, by decide, by decide⟩
    (.last ⟨⟨⟨4128, 24, 8, true⟩, ?_, rfl, by decide, rfl⟩, by decide, by decide, by decide, by decide, by decide, by decide⟩)
    (by decide) (by decide) <;> simp [m2, put, (store_allocs ..).1]

/-- The emitted module on this memory. -/
theorem runs {O : Oracle} (dst : RegName) : ∃ m',
    Calls walkModule O { mem := m2 } (some dst) ptrTy "links_walk" [.ptr 4096#64] (bindReg { mem := m' } dst (.ptr 4096#64)) ∧
      Rep m' (step x2).chain 4096#64 [4096#64, 4128#64] := by
  obtain ⟨m', h, r, _⟩ := step_ok (O := O) { mem := m2 } m2_own m2_wf dst
  exact ⟨m', h, r⟩

end LeanNative.Loop.Tree.Demo
