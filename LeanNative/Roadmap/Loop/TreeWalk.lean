import LeanNative.Roadmap.Loop.Wrap

/-!
# The walk that overwrites a tree in place: emitted code

One constructor with one child: `node v t ↦ node (e v) (walk t)`, for any expression `e` of the kernel
language. `walk` is the LLVMAst that is printed. It is entered with any argument:

* a leaf is returned;
* an object with more than one owner goes to `stock`, the function as Lean compiled it;
* else the data of the cell is overwritten, and the child is looked at once: a leaf ends the walk, a cell with
  one owner is the next round of the loop, and a shared one is replaced by the result of `stock`.

There is no recursion, so the stack is bounded.
-/

namespace LeanNative.Loop.Tree

open LeanNative.Backend.TargetIR LeanNative.Backend.LLVMAst

/-- Is the object in register `j` a boxed scalar? The answer is in register `n + 2`. -/
def tagTest (n j : Nat) : List LLVMInstr :=
  [.ptrtoint (rn n) 0 (reg j) .i64, .and_ (rn (n + 1)) .i64 (reg n) (c64 1),
    .icmp (rn (n + 2)) .eq (.int .i64) (reg (n + 1)) (c64 1)]

/-- Has the object in register `j` one owner? The answer is in register `n + 1`. -/
def oneTest (n j : Nat) : List LLVMInstr :=
  [.load (rn n) false (.int .i32) (reg j) 1, .icmp (rn (n + 1)) .eq (.int .i32) (reg n) (.constInt .i32 1)]

def walkVars : VMap := VMap.set (fun v => v.1.zeroOp) (.i64, 0) (reg 9)

def walkCode (e : Exp .i64) : ECode := lowerE walkVars e 10

structure Walk where
  name : GlobalSym
  stock : GlobalSym
  data : Exp .i64

/-- The first free register after the expression. -/
def Walk.n (w : Walk) : Nat := (walkCode w.data).n

def Walk.phis (w : Walk) : List PhiNode := [⟨rn 1, ptrTy, [(reg 0, "root"), (reg (w.n + 1), "test")]⟩]

def Walk.loopBody (w : Walk) : List LLVMInstr :=
  [gep 8 (reg 1) (c64 16), .load (rn 9) false (.int .i64) (reg 8) 1] ++ ((walkCode w.data).is ++
    ([.store false (.int .i64) (walkCode w.data).op (reg 8) 1] ++
      ([gep w.n (reg 1) (c64 8), .load (rn (w.n + 1)) false ptrTy (reg w.n) 1] ++ tagTest (w.n + 2) (w.n + 1))))

def Walk.entry : LLVMBlock := ⟨"entry", [], tagTest 2 0, .condBr (reg 4) "done" "root"⟩
def Walk.root : LLVMBlock := ⟨"root", [], oneTest 5 0, .condBr (reg 6) "loop" "old"⟩
def Walk.old (w : Walk) : LLVMBlock :=
  ⟨"old", [], [.call (some (rn 7)) ptrTy w.stock [(ptrTy, reg 0)]], .ret (some (ptrTy, reg 7))⟩
def Walk.loop (w : Walk) (ph : List PhiNode) : LLVMBlock :=
  ⟨"loop", ph, w.loopBody, .condBr (reg (w.n + 4)) "done" "test"⟩
def Walk.test (w : Walk) : LLVMBlock :=
  ⟨"test", [], oneTest (w.n + 5) (w.n + 1), .condBr (reg (w.n + 6)) "loop" "shared"⟩
def Walk.shared (w : Walk) : LLVMBlock :=
  ⟨"shared", [], [.call (some (rn (w.n + 7))) ptrTy w.stock [(ptrTy, reg (w.n + 1))],
    .store false ptrTy (reg (w.n + 7)) (reg w.n) 1], .br "done"⟩
def Walk.done : LLVMBlock := ⟨"done", [], [], .ret (some (ptrTy, reg 0))⟩

/-- **The emitted function.** -/
def Walk.fn (w : Walk) : LLVMFn :=
  { name := w.name, retTy := ptrTy, params := [⟨rn 0, ptrTy, []⟩]
    blocks := [entry, root, w.old, w.loop w.phis, w.test, w.shared, done] }

end LeanNative.Loop.Tree
