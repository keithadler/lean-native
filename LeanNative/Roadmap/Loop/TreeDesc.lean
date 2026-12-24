import LeanNative.Roadmap.Loop.WrapDesc
import LeanNative.Roadmap.Loop.TreeWalk

/-!
# A walk with two children that looks for shared objects first

Definitions only, for the driver; the proofs are in `TreeChecked.lean`, the theorem about a user's function in
`TreeUser.lean`.

`top` reads the whole tree with `check`. If every object has the count 1, `own` rewrites the leaves in place and
`top` returns its argument. Else nothing has been written, and the call is the call of `old`, the function as Lean
compiled it. `check` and `own` are called for nodes only: a leaf is read by its parent, so it costs no call.
Both call themselves for the first child and loop on the last one.

The data of a leaf go through a list of expressions, one after the other: a composition of passes is one walk.
-/

namespace LeanNative.Loop.Tree.Two.Checked

open LeanNative.Backend.TargetIR LeanNative.Backend.LLVMAst

def one1 (o : Operand) : VMap := VMap.set (fun v => v.1.zeroOp) (.int .i32, 0) o

/-- The expressions one after the other; each has the result of the one before as variable 0. -/
def chain : List (Exp .i32) → Operand → Nat → ECode
  | [], o, n => ⟨[], o, n⟩
  | e :: es, o, n =>
    let c := lowerE (one1 o) e n
    let d := chain es c.op c.n
    ⟨c.is ++ d.is, d.op, d.n⟩

structure Walk where
  /-- The function the program calls. -/
  top : GlobalSym
  /-- Has everything below a node the count 1? -/
  check : GlobalSym
  /-- Rewrite the leaves below a node. -/
  own : GlobalSym
  /-- The original function. -/
  old : GlobalSym
  data : List (Exp .i32)

def leafTest (n j : Nat) : List LLVMInstr :=
  [gep n (reg j) (c64 7), .load (rn (n + 1)) false (.int .i8) (reg n) 1,
    .icmp (rn (n + 2)) .eq (.int .i8) (reg (n + 1)) (.constInt .i8 0)]

/-- The pointer at offset `i` of the object in register 1. -/
def child (n i : Nat) : List LLVMInstr := [gep n (reg 1) (c64 i), .load (rn (n + 1)) false ptrTy (reg n) 1]

variable (w : Walk)

namespace Walk

def code (n : Nat) : ECode := chain w.data (reg (n + 1)) (n + 2)

/-- Rewrite the leaf in register `j`. -/
def rewrite (n j : Nat) : List LLVMInstr :=
  [gep n (reg j) (c64 8), .load (rn (n + 1)) false (.int .i32) (reg n) 1] ++ ((w.code n).is ++
    [.store false (.int .i32) (w.code n).op (reg n) 1])

def entry : LLVMBlock := ⟨"entry", [], [], .br "loop"⟩

/-- The first register after the code for a first child that is a leaf. -/
def a : Nat := (w.code 7).n

def ownPhis : List PhiNode := [⟨rn 1, ptrTy, [(reg 0, "entry"), (reg (w.a + 1), "right")]⟩]
def ownLoop (ph : List PhiNode) : LLVMBlock := ⟨"loop", ph, child 2 8 ++ leafTest 4 3, .condBr (reg 6) "leaf" "node"⟩
def ownLeaf : LLVMBlock := ⟨"leaf", [], w.rewrite 7 3, .br "right"⟩
def ownNode : LLVMBlock := ⟨"node", [], [.call none .void w.own [(ptrTy, reg 3)]], .br "right"⟩
def ownRight : LLVMBlock :=
  ⟨"right", [], child w.a 16 ++ leafTest (w.a + 2) (w.a + 1), .condBr (reg (w.a + 4)) "last" "loop"⟩
def ownLast : LLVMBlock := ⟨"last", [], w.rewrite (w.a + 5) (w.a + 1), .ret none⟩

def ownFn : LLVMFn :=
  { name := w.own, retTy := .void, params := [⟨rn 0, ptrTy, []⟩]
    blocks := [entry, ownLoop w.ownPhis, w.ownLeaf, w.ownNode, w.ownRight, w.ownLast] }

def checkPhis : List PhiNode := [⟨rn 1, ptrTy, [(reg 0, "entry"), (reg 7, "right")]⟩]
def checkLoop (ph : List PhiNode) : LLVMBlock :=
  ⟨"loop", ph, child 2 8 ++ (oneTest 4 3 ++ (child 6 16 ++ (oneTest 8 7 ++ [.and_ (rn 10) .i1 (reg 5) (reg 9)]))),
    .condBr (reg 10) "kind" "no"⟩
def checkKind : LLVMBlock := ⟨"kind", [], leafTest 11 3, .condBr (reg 13) "right" "left"⟩
def checkLeft : LLVMBlock :=
  ⟨"left", [], [.call (some (rn 14)) (.int .i1) w.check [(ptrTy, reg 3)] .ccc (some .zeroext)], .condBr (reg 14) "right" "no"⟩
def checkRight : LLVMBlock := ⟨"right", [], leafTest 15 7, .condBr (reg 17) "yes" "loop"⟩
def checkYes : LLVMBlock := ⟨"yes", [], [], .ret (some (.int .i1, .constInt .i1 1))⟩
def checkNo : LLVMBlock := ⟨"no", [], [], .ret (some (.int .i1, .constInt .i1 0))⟩

def checkFn : LLVMFn :=
  { name := w.check, retTy := .int .i1, params := [⟨rn 0, ptrTy, []⟩], retExtAttr := some .zeroext
    blocks := [entry, checkLoop checkPhis, checkKind, w.checkLeft, checkRight, checkYes, checkNo] }

def topEntry : LLVMBlock := ⟨"entry", [], oneTest 1 0, .condBr (reg 2) "kind" "old"⟩
def topKind : LLVMBlock := ⟨"kind", [], leafTest 3 0, .condBr (reg 5) "leaf" "node"⟩
def topLeaf : LLVMBlock := ⟨"leaf", [], w.rewrite 8 0, .ret (some (ptrTy, reg 0))⟩
def topNode : LLVMBlock :=
  ⟨"node", [], [.call (some (rn 6)) (.int .i1) w.check [(ptrTy, reg 0)] .ccc (some .zeroext)], .condBr (reg 6) "own" "old"⟩
def topOwn : LLVMBlock := ⟨"own", [], [.call none .void w.own [(ptrTy, reg 0)]], .ret (some (ptrTy, reg 0))⟩
def topOld : LLVMBlock :=
  ⟨"old", [], [] ++ [.call (some (rn 7)) ptrTy w.old [(ptrTy, reg 0)]], .ret (some (ptrTy, reg 7))⟩

def topFn : LLVMFn :=
  { name := w.top, retTy := ptrTy, params := [⟨rn 0, ptrTy, []⟩]
    blocks := [topEntry, topKind, w.topLeaf, w.topNode, w.topOwn, w.topOld] }

def fns : List LLVMFn := [w.checkFn, w.ownFn, w.topFn]

/-- The names of the new functions differ and do not meet those of `M`. -/
def fresh (M : LLVMModule) : Bool :=
  [w.top, w.check, w.own, w.old].Nodup && ![w.top, w.check, w.own, w.old].any wrapTaken.contains &&
  M.fns.all fun f => ![w.top, w.check, w.own].contains f.name

/-- **What the theorem asks of the module that is printed**: the three names stand for these functions. -/
def placed (M : LLVMModule) : Bool :=
  fnOf M w.top == some w.topFn && fnOf M w.check == some w.checkFn && fnOf M w.own == some w.ownFn &&
  !reserved.contains w.top && !reserved.contains w.check && !reserved.contains w.own

end Walk

end LeanNative.Loop.Tree.Two.Checked
