import LeanNative.Roadmap.Loop.WrapDesc
import LeanNative.Roadmap.Loop.TreeWalk

/-!
# A walk with two children for trees with any owners

Definitions only, for the driver; the proofs are in `TreeWalkAll.lean`, the theorem about a user's function in
`TreeUser.lean`.

* `own` is for a node with the count 1. It rewrites what has one owner in place and asks `share` for the rest.
* `share` gives back one reference to an object with more owners and returns a rewritten copy; a persistent object
  (count 0) is copied and stays as it is.
* `copy` makes the copy. A new object is an empty byte array of the runtime (`mkBytes`), whose block has the 24 bytes
  of a constructor object with two fields; `copy` writes the rest of the header (the size of the object, the number of
  fields, the constructor) and the fields.
* `check` looks for negative counts, that is, for objects that other threads may use. Their counts need atomic
  instructions, so if there is one, `top` calls `old`, the function as Lean compiled it, and nothing has been written.

`own` and `check` are called for nodes only: a leaf is read by its parent, so it costs no call. Both call themselves for
the first child and loop on the last one.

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
  /-- Is no count below a node negative? -/
  check : GlobalSym
  /-- Rewrite the leaves below a node with the count 1. -/
  own : GlobalSym
  /-- A rewritten copy. -/
  copy : GlobalSym
  /-- A rewritten copy, for one reference to an object that has more owners. -/
  share : GlobalSym
  /-- The original function. -/
  old : GlobalSym
  data : List (Exp .i32)

/-- Load the field at offset `i` of the object in register `j`. -/
def get (n j i : Nat) (t : LLVMType) : List LLVMInstr := [gep n (reg j) (c64 i), .load (rn (n + 1)) false t (reg n) 1]

/-- Write the field at offset `i` of the object in register `j`. -/
def put (n j i : Nat) (t : LLVMType) (o : Operand) : List LLVMInstr := [gep n (reg j) (c64 i), .store false t o (reg n) 1]

def leafTest (n j : Nat) : List LLVMInstr :=
  get n j 7 (.int .i8) ++ [.icmp (rn (n + 2)) .eq (.int .i8) (reg (n + 1)) (.constInt .i8 0)]

/-- Is the count of the object in register `j` not negative? The answer is in register `n + 1`. -/
def signTest (n j : Nat) : List LLVMInstr :=
  [.load (rn n) false (.int .i32) (reg j) 1, .icmp (rn (n + 1)) .ult (.int .i32) (reg n) (.constInt .i32 0x80000000)]

/-- The pointer at offset `i` of the object in register 1. -/
def child (n i : Nat) : List LLVMInstr := get n 1 i ptrTy

/-- A new object in register `n + 1`: an empty byte array, for the capacity 0 as a boxed number. -/
def make (n : Nat) : List LLVMInstr :=
  [.inttoptr (rn n) .i64 (c64 1) 0] ++ [.call (some (rn (n + 1))) ptrTy mkBytes [(ptrTy, reg n)]]

variable (w : Walk)

namespace Walk

def code (n : Nat) : ECode := chain w.data (reg (n + 1)) (n + 2)

/-- Rewrite the leaf in register `j`. -/
def rewrite (n j : Nat) : List LLVMInstr :=
  get n j 8 (.int .i32) ++ ((w.code n).is ++ [.store false (.int .i32) (w.code n).op (reg n) 1])

def entry : LLVMBlock := ⟨"entry", [], [], .br "loop"⟩

/-! ### The copy -/

def copyEntry : LLVMBlock := ⟨"entry", [], leafTest 1 0, .condBr (reg 3) "leaf" "node"⟩
/-- The first register after the data of a leaf. -/
def q : Nat := (w.code 16).n
def copyLeaf : LLVMBlock :=
  ⟨"leaf", [], get 16 0 8 (.int .i32) ++ ((w.code 16).is ++ (make w.q ++ (put (w.q + 2) (w.q + 1) 6 (.int .i8) (.constInt .i8 0) ++
    (put (w.q + 3) (w.q + 1) 7 (.int .i8) (.constInt .i8 0) ++ (put (w.q + 4) (w.q + 1) 8 (.int .i32) (w.code 16).op ++
    put (w.q + 5) (w.q + 1) 4 (.int .i16) (.constInt .i16 16)))))),
    .ret (some (ptrTy, reg (w.q + 1)))⟩
def copyNode : LLVMBlock :=
  ⟨"node", [], get 4 0 8 ptrTy ++ ([.call (some (rn 6)) ptrTy w.copy [(ptrTy, reg 5)]] ++ (get 7 0 16 ptrTy ++
    ([.call (some (rn 9)) ptrTy w.copy [(ptrTy, reg 8)]] ++ (make 10 ++ (put 12 11 6 (.int .i8) (.constInt .i8 2) ++
    (put 13 11 7 (.int .i8) (reg 2) ++ (put 14 11 8 ptrTy (reg 6) ++ (put 15 11 16 ptrTy (reg 9) ++
    put (w.q + 6) 11 4 (.int .i16) (.constInt .i16 24))))))))),
    .ret (some (ptrTy, reg 11))⟩

def copyFn : LLVMFn :=
  { name := w.copy, retTy := ptrTy, params := [⟨rn 0, ptrTy, []⟩], blocks := [copyEntry, w.copyLeaf, w.copyNode] }

/-- The count less one. -/
def lessCode : ECode := chain [.bin .sub (.var 0) (.lit 1)] (reg 3) 5

def shareEntry : LLVMBlock :=
  ⟨"entry", [], [.call (some (rn 1)) ptrTy w.copy [(ptrTy, reg 0)]] ++ (get 2 0 0 (.int .i32) ++
    [.icmp (rn 4) .eq (.int .i32) (reg 3) (.constInt .i32 0)]), .condBr (reg 4) "done" "less"⟩
def shareLess : LLVMBlock :=
  ⟨"less", [], lessCode.is ++ put lessCode.n 0 0 (.int .i32) lessCode.op, .br "done"⟩
def shareDone : LLVMBlock := ⟨"done", [], [], .ret (some (ptrTy, reg 1))⟩

def shareFn : LLVMFn :=
  { name := w.share, retTy := ptrTy, params := [⟨rn 0, ptrTy, []⟩], blocks := [w.shareEntry, shareLess, shareDone] }

/-! ### In place -/

/-- The first register after the code for a first child that is a leaf. -/
def a : Nat := (w.code 9).n

/-- The object in register `j` has more owners: put the copy into the field at register `s`. -/
def other (n j s : Nat) : List LLVMInstr :=
  [.call (some (rn n)) ptrTy w.share [(ptrTy, reg j)]] ++ [.store false ptrTy (reg n) (reg s) 1]

def ownPhis : List PhiNode := [⟨rn 1, ptrTy, [(reg 0, "entry"), (reg (w.a + 2), "right1")]⟩]
def ownLoop (ph : List PhiNode) : LLVMBlock := ⟨"loop", ph, child 2 8 ++ oneTest 4 3, .condBr (reg 5) "left1" "left2"⟩
def ownLeft1 : LLVMBlock := ⟨"left1", [], leafTest 6 3, .condBr (reg 8) "leaf" "node"⟩
def ownLeaf : LLVMBlock := ⟨"leaf", [], w.rewrite 9 3, .br "right"⟩
def ownNode : LLVMBlock := ⟨"node", [], [.call none .void w.own [(ptrTy, reg 3)]], .br "right"⟩
def ownLeft2 : LLVMBlock := ⟨"left2", [], w.other w.a 3 2, .br "right"⟩
def ownRight : LLVMBlock :=
  ⟨"right", [], child (w.a + 1) 16 ++ oneTest (w.a + 3) (w.a + 2), .condBr (reg (w.a + 4)) "right1" "right2"⟩
def ownRight1 : LLVMBlock := ⟨"right1", [], leafTest (w.a + 5) (w.a + 2), .condBr (reg (w.a + 7)) "last" "loop"⟩
def ownLast : LLVMBlock := ⟨"last", [], w.rewrite (w.a + 8) (w.a + 2), .ret none⟩
def ownRight2 : LLVMBlock := ⟨"right2", [], w.other (w.code (w.a + 8)).n (w.a + 2) (w.a + 1), .ret none⟩

def ownFn : LLVMFn :=
  { name := w.own, retTy := .void, params := [⟨rn 0, ptrTy, []⟩]
    blocks := [entry, ownLoop w.ownPhis, ownLeft1, w.ownLeaf, w.ownNode, w.ownLeft2, w.ownRight, w.ownRight1, w.ownLast,
      w.ownRight2] }

/-! ### The check for negative counts -/

def checkPhis : List PhiNode := [⟨rn 1, ptrTy, [(reg 0, "entry"), (reg 7, "right")]⟩]
def checkLoop (ph : List PhiNode) : LLVMBlock :=
  ⟨"loop", ph, child 2 8 ++ (signTest 4 3 ++ (child 6 16 ++ (signTest 8 7 ++ [.and_ (rn 10) .i1 (reg 5) (reg 9)]))),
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

/-! ### The function in front -/

def topEntry : LLVMBlock := ⟨"entry", [], signTest 1 0, .condBr (reg 2) "kind" "old"⟩
def topKind : LLVMBlock := ⟨"kind", [], leafTest 3 0, .condBr (reg 5) "test" "node"⟩
def topNode : LLVMBlock :=
  ⟨"node", [], [.call (some (rn 6)) (.int .i1) w.check [(ptrTy, reg 0)] .ccc (some .zeroext)], .condBr (reg 6) "test" "old"⟩
def topTest : LLVMBlock := ⟨"test", [], oneTest 7 0, .condBr (reg 8) "one" "two"⟩
def topOne : LLVMBlock := ⟨"one", [], leafTest 9 0, .condBr (reg 11) "leaf" "own"⟩
def topLeaf : LLVMBlock := ⟨"leaf", [], w.rewrite 12 0, .ret (some (ptrTy, reg 0))⟩
def topOwn : LLVMBlock := ⟨"own", [], [.call none .void w.own [(ptrTy, reg 0)]], .ret (some (ptrTy, reg 0))⟩
def z : Nat := (w.code 12).n
def topTwo : LLVMBlock :=
  ⟨"two", [], [.call (some (rn w.z)) ptrTy w.share [(ptrTy, reg 0)]], .ret (some (ptrTy, reg w.z))⟩
def topOld : LLVMBlock :=
  ⟨"old", [], [] ++ [.call (some (rn (w.z + 1))) ptrTy w.old [(ptrTy, reg 0)]], .ret (some (ptrTy, reg (w.z + 1)))⟩

def topFn : LLVMFn :=
  { name := w.top, retTy := ptrTy, params := [⟨rn 0, ptrTy, []⟩]
    blocks := [topEntry, topKind, w.topNode, topTest, topOne, w.topLeaf, w.topOwn, w.topTwo, w.topOld] }

def fns : List LLVMFn := [w.checkFn, w.copyFn, w.shareFn, w.ownFn, w.topFn]

/-- The names of the new functions. -/
def names : List GlobalSym := [w.top, w.check, w.own, w.copy, w.share]

/-- The names of the new functions differ and do not meet those of `M`, and `mkBytes` is not a function of `M`. -/
def fresh (M : LLVMModule) : Bool :=
  (w.old :: w.names).Nodup && !(w.old :: w.names).any wrapTaken.contains &&
  M.fns.all fun f => !(mkBytes :: w.names).contains f.name

/-- **What the theorem asks of the module that is printed**: the names stand for these functions, and `mkBytes` for a
function of the runtime. -/
def placed (M : LLVMModule) : Bool :=
  fnOf M w.top == some w.topFn && fnOf M w.check == some w.checkFn && fnOf M w.own == some w.ownFn &&
  fnOf M w.copy == some w.copyFn && fnOf M w.share == some w.shareFn && (fnOf M mkBytes).isNone &&
  w.names.all fun g => !reserved.contains g

end Walk

end LeanNative.Loop.Tree.Two.Checked
