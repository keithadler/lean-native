import LeanNative.Roadmap.Loop.TreeWalkTwo
import LeanNative.Backend.LLVMAst.PP

/-! # The walk with two children for an ordinary Lean definition

`Expr`, `pass` and `run` are plain Lean: eight passes, each of which mirrors the tree. `run_ok` goes from the emitted
LLVMAst to `run x`. `runs` shows that the hypotheses can hold: a memory with a tree of three objects. -/

namespace LeanNative.Loop.Tree.Two.Demo

open LeanNative.Backend.TargetIR LeanNative.Backend.LLVMAst
open LeanNative.LoopABI (Ptr)

inductive Expr where
  | lit (v : UInt32)
  | add (l r : Expr)
  | mul (l r : Expr)

def pass : Expr → Expr
  | .lit v => .lit (v * 3 + 1)
  | .add l r => .add (pass r) (pass l)
  | .mul l r => .mul (pass r) (pass l)

def run (t : Expr) : Expr := Nat.fold 8 (fun _ _ t => pass t) t

/-- The tree with its data as machine words and the constructors as the indices Lean gives them. -/
def Expr.tree : Expr → Tree
  | .lit v => .leaf v.toBitVec
  | .add l r => .node 1 l.tree r.tree
  | .mul l r => .node 2 l.tree r.tree

def walk : Walk where
  top := "expr_walk"
  name := "expr_walk_rec"
  stock := "expr_stock"
  data := .bin .add (.bin .mul (.var 0) (.lit 6561#32)) (.lit 3280#32)

/-- Rewrite the data and keep the shape. -/
def Expr.lits (f : UInt32 → UInt32) : Expr → Expr
  | .lit v => .lit (f v)
  | .add l r => .add (l.lits f) (r.lits f)
  | .mul l r => .mul (l.lits f) (r.lits f)

theorem pass_pass (x : Expr) : pass (pass x) = x.lits fun v => (v * 3 + 1) * 3 + 1 := by
  induction x with
  | lit v => rfl
  | add l r hl hr => rw [pass, pass, hl, hr, Expr.lits]
  | mul l r hl hr => rw [pass, pass, hl, hr, Expr.lits]

theorem lits_lits (f g : UInt32 → UInt32) (x : Expr) : (x.lits f).lits g = x.lits fun v => g (f v) := by
  induction x with
  | lit v => rfl
  | add l r hl hr => rw [Expr.lits, Expr.lits, hl, hr, Expr.lits]
  | mul l r hl hr => rw [Expr.lits, Expr.lits, hl, hr, Expr.lits]

theorem run_eq (x : Expr) : run x = x.lits fun v => v * 6561 + 3280 := by
  have e : run x = pass (pass (pass (pass (pass (pass (pass (pass x))))))) := by simp only [run, Nat.fold]
  rw [e, pass_pass, pass_pass, pass_pass, pass_pass, lits_lits, lits_lits, lits_lits]
  have e : (fun v : UInt32 => ((((v * 3 + 1) * 3 + 1) * 3 + 1) * 3 + 1)) = fun v => v * 81 + 40 := by funext v; grind
  refine congrArg x.lits (funext fun v => ?_)
  have e' := fun v => congrFun e v
  rw [e', e']; grind

theorem walk_g (v : BitVec 32) : walk.g v = v * 6561#32 + 3280#32 := by
  simp [Walk.g, walk, Exp.eval, Env.set]
  rfl

theorem run_tree (x : Expr) : x.tree.map walk.g = (run x).tree := by
  rw [run_eq]
  induction x with
  | lit v => rw [Expr.tree, Tree.map, walk_g]; rfl
  | add l r hl hr => rw [Expr.tree, Tree.map, hl, hr]; rfl
  | mul l r hl hr => rw [Expr.tree, Tree.map, hl, hr]; rfl

def walkModule : LLVMModule where
  dataLayout := "e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128"
  triple := "x86_64-unknown-linux-gnu"
  externs := [{ name := "expr_stock", retTy := ptrTy, paramTys := [ptrTy] }]
  fns := [walk.topFn, walk.fn]

theorem linked : walk.Linked walkModule where
  self := by
    have : (walk.topFn.name == walk.name) = false := by decide
    simp [walkModule, this, Walk.fn]
  name := by decide
  top := by simp [walkModule, Walk.topFn]
  topName := by decide

/-- **From the emitted module to `run x`**, for every `x` whose objects have one owner each. -/
theorem run_ok {O : Oracle} (st : ExecState) {x : Expr} {p : Ptr} {ps : List Ptr} (h : Own st.mem x.tree p ps)
    (hm : WF st.mem) (dst : RegName) :
    ∃ m', Calls walkModule O st (some dst) ptrTy "expr_walk" [.ptr p] (bindReg { st with mem := m' } dst (.ptr p)) ∧
      Post st.mem m' (run x).tree p ps :=
  run_tree x ▸ two_ok walk linked st h hm dst

/-! ## The hypotheses can hold -/

def wr (m : ByteMem) (p o : Nat) (t : LLVMType) (v : LLVMVal) : ByteMem := storeTypedVal m (BitVec.ofNat 64 (p + o)) t v
def putLeaf (m : ByteMem) (p : Nat) (v : BitVec 32) : ByteMem :=
  wr (wr (wr (wr m p 0 (.int .i32) (.bits .i32 1#32)) p 6 (.int .i8) (.bits .i8 0#8)) p 7 (.int .i8) (.bits .i8 0#8)) p 8 (.int .i32) (.bits .i32 v)
def putNode (m : ByteMem) (p : Nat) (k : BitVec 8) (a b : Ptr) : ByteMem :=
  wr (wr (wr (wr (wr m p 0 (.int .i32) (.bits .i32 1#32)) p 6 (.int .i8) (.bits .i8 2#8)) p 7 (.int .i8) (.bits .i8 k)) p 8 ptrTy (.ptr a)) p 16 ptrTy (.ptr b)

def x3 : Expr := .mul (.lit 10) (.lit 20)
def blocks : List AllocBlock := [⟨4096, 24, 8, true⟩, ⟨4128, 16, 8, true⟩, ⟨4160, 16, 8, true⟩]
@[irreducible] def m3 : ByteMem := putNode (putLeaf (putLeaf { allocs := blocks, nextAlloc := 4176 } 4128 10#32) 4160 20#32) 4096 2#8 4128#64 4160#64

theorem m3_allocs : m3.allocs = blocks := by simp [m3, putNode, putLeaf, wr, (store_allocs ..).1]

theorem m3_wf : WF m3 where
  sane := by
    rw [m3_allocs]; intro k hk
    simp only [blocks, List.mem_cons, List.not_mem_nil, or_false] at hk
    rcases hk with rfl | rfl | rfl <;> simp [Sane]
  apart := by rw [m3_allocs]; simp [blocks, Apart]

set_option maxRecDepth 8000 in
unseal m3 in
theorem m3_own : Own m3 x3.tree 4096#64 [4096#64, 4128#64, 4160#64] := by
  refine .node (as := [4128#64]) (bs := [4160#64]) (a := 4128#64) (b := 4160#64)
    ⟨⟨⟨4096, 24, 8, true⟩, by rw [m3_allocs]; simp [blocks], rfl, by decide, rfl⟩, by decide⟩ (by decide)
    (.leaf ⟨⟨⟨4128, 16, 8, true⟩, by rw [m3_allocs]; simp [blocks], rfl, by decide, rfl⟩, by decide⟩)
    (.leaf ⟨⟨⟨4160, 16, 8, true⟩, by rw [m3_allocs]; simp [blocks], rfl, by decide, rfl⟩, by decide⟩)
    (by decide) (by decide) (by simp)

/-- The emitted module on this memory. -/
theorem runs {O : Oracle} (dst : RegName) : ∃ m',
    Calls walkModule O { mem := m3 } (some dst) ptrTy "expr_walk" [.ptr 4096#64] (bindReg { mem := m' } dst (.ptr 4096#64)) ∧
      Post m3 m' (run x3).tree 4096#64 [4096#64, 4128#64, 4160#64] := by
  have h := run_ok (O := O) (x := x3) { mem := m3 } m3_own m3_wf dst
  generalize run x3 = y at h ⊢
  obtain ⟨m', c, po⟩ := h
  exact ⟨m', c, po⟩

end LeanNative.Loop.Tree.Two.Demo
