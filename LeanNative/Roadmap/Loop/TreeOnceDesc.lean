import LeanNative.Roadmap.Loop.TreeDesc

/-!
# One walk that checks and rewrites, with a way back

Definitions only, for the driver; the proofs are in `TreeOnce.lean`.

The walk of `TreeDesc.lean` first looks at all counts, then rewrites: two passes over the tree. If the function on the
data has an inverse, one pass is enough:

* `try_` is for a node with the count 1. While both children have the count 1, it rewrites the leaves in place and goes on.
  At any other count it stops and returns 0.
* `undo` is the same function with the inverse. It takes the same way, stops at the same place, and so gives back the
  data that were there before.
* `top` calls `try_`; if the answer is 0, it calls `undo` and then `walk`, the walk with any owners.

`invert` finds the inverse from the form of the expressions.
-/

namespace LeanNative.Loop.Tree.Two.Checked

open LeanNative.Backend.TargetIR LeanNative.Backend.LLVMAst

/-! ## The inverse -/

/-- The inverse of an odd number modulo `2 ^ n`, for `n ≤ 96`: each step doubles the number of right bits. -/
def oddInv {n : Nat} (c : BitVec n) : BitVec n :=
  let f := fun x : BitVec n => x * (2 - c * x)
  f (f (f (f (f c))))

/-- An expression for the value `v` of the variable at which `e` has the value `y`, if the steps of `e` are additions and
subtractions of a number, `xor` with a number, and products with an odd number. -/
def solve : {w : IntWidth} → Exp w → Exp w → Option (Exp w)
  | _, .var 0, y => some y
  | _, .bin .add (.lit c) e, y => solve e (.bin .sub y (.lit c))
  | _, .bin .add e (.lit c), y => solve e (.bin .sub y (.lit c))
  | _, .bin .sub (.lit c) e, y => solve e (.bin .sub (.lit c) y)
  | _, .bin .sub e (.lit c), y => solve e (.bin .add y (.lit c))
  | _, .bin .xor (.lit c) e, y => solve e (.bin .xor y (.lit c))
  | _, .bin .xor e (.lit c), y => solve e (.bin .xor y (.lit c))
  | _, .bin .mul (.lit c) e, y => if c * oddInv c == 1 then solve e (.bin .mul y (.lit (oddInv c))) else none
  | _, .bin .mul e (.lit c), y => if c * oddInv c == 1 then solve e (.bin .mul y (.lit (oddInv c))) else none
  | _, _, _ => none

/-- The inverses, last one first, in front of `acc`. -/
def invertOnto : List (Exp .i32) → List (Exp .i32) → Option (List (Exp .i32))
  | [], acc => some acc
  | e :: es, acc => match solve e (.var 0) with
    | some i => invertOnto es (i :: acc)
    | none => none

def invert (es : List (Exp .i32)) : Option (List (Exp .i32)) := invertOnto es []

/-! ## The functions -/

structure Front where
  /-- The function the program calls. -/
  top : GlobalSym
  /-- Rewrite the leaves below a node while all counts are 1. -/
  try_ : GlobalSym
  /-- The way back. -/
  undo : GlobalSym
  /-- The walk for trees with any owners. -/
  walk : Walk
  /-- The inverse of `walk.data`. -/
  inv : List (Exp .i32)

namespace Walk

variable (w : Walk) (f : GlobalSym)

/-- The first register after the code for a first child that is a leaf. -/
def b1 : Nat := (w.code 14).n
/-- The first register after the code for a last child that is a leaf. -/
def b2 : Nat := (w.code (w.b1 + 3)).n

/-- Have both children the count 1? -/
def tryLoop (ph : List PhiNode) : LLVMBlock :=
  ⟨"loop", ph, child 2 8 ++ (oneTest 4 3 ++ (child 6 16 ++ (oneTest 8 7 ++ [.and_ (rn 10) .i1 (reg 5) (reg 9)]))),
    .condBr (reg 10) "kind" "no"⟩
def tryKind : LLVMBlock := ⟨"kind", [], leafTest 11 3, .condBr (reg 13) "leaf" "node"⟩
def tryLeaf : LLVMBlock := ⟨"leaf", [], w.rewrite 14 3, .br "right"⟩
def tryNode : LLVMBlock :=
  ⟨"node", [], [.call (some (rn w.b2)) (.int .i1) f [(ptrTy, reg 3)] .ccc (some .zeroext)], .condBr (reg w.b2) "right" "no"⟩
def tryRight : LLVMBlock := ⟨"right", [], leafTest w.b1 7, .condBr (reg (w.b1 + 2)) "last" "loop"⟩
def tryLast : LLVMBlock := ⟨"last", [], w.rewrite (w.b1 + 3) 7, .ret (some (.int .i1, .constInt .i1 1))⟩

/-- Rewrite the leaves below a node with `w.data`, under the name `f`. -/
def tryFn : LLVMFn :=
  { name := f, retTy := .int .i1, params := [⟨rn 0, ptrTy, []⟩], retExtAttr := some .zeroext
    blocks := [entry, tryLoop checkPhis, tryKind, w.tryLeaf, w.tryNode f, w.tryRight, w.tryLast, checkNo] }

end Walk

namespace Front

variable (d : Front)

/-- The walk with the inverse; only its data are used. -/
def back : Walk := { d.walk with data := d.inv }

def z : Nat := (d.walk.code 6).n

def topEntry : LLVMBlock := ⟨"entry", [], oneTest 1 0, .condBr (reg 2) "one" "slow"⟩
def topOne : LLVMBlock := ⟨"one", [], leafTest 3 0, .condBr (reg 5) "leaf" "node"⟩
def topLeaf : LLVMBlock := ⟨"leaf", [], d.walk.rewrite 6 0, .ret (some (ptrTy, reg 0))⟩
def topNode : LLVMBlock :=
  ⟨"node", [], [.call (some (rn d.z)) (.int .i1) d.try_ [(ptrTy, reg 0)] .ccc (some .zeroext)], .condBr (reg d.z) "done" "undo"⟩
def topDone : LLVMBlock := ⟨"done", [], [], .ret (some (ptrTy, reg 0))⟩
/-- The answer of `undo` is 0 again, so nobody looks at it. -/
def topUndo : LLVMBlock :=
  ⟨"undo", [], [.call (some (rn (d.z + 1))) (.int .i1) d.undo [(ptrTy, reg 0)] .ccc (some .zeroext)], .br "slow"⟩
def topSlow : LLVMBlock :=
  ⟨"slow", [], [] ++ [.call (some (rn (d.z + 2))) ptrTy d.walk.top [(ptrTy, reg 0)]], .ret (some (ptrTy, reg (d.z + 2)))⟩

def topFn : LLVMFn :=
  { name := d.top, retTy := ptrTy, params := [⟨rn 0, ptrTy, []⟩]
    blocks := [topEntry, topOne, d.topLeaf, d.topNode, topDone, d.topUndo, d.topSlow] }

def fns : List LLVMFn := [d.walk.tryFn d.try_, d.back.tryFn d.undo] ++ (d.walk.fns ++ [d.topFn])

def names : List GlobalSym := d.top :: d.try_ :: d.undo :: d.walk.names

/-- As `Walk.fresh`. -/
def fresh (M : LLVMModule) : Bool :=
  (d.walk.old :: d.names).Nodup && !(d.walk.old :: d.names).any wrapTaken.contains &&
  M.fns.all fun f => !(mkBytes :: d.names).contains f.name

/-- **What the theorem asks of the module that is printed.** -/
def placed (M : LLVMModule) : Bool :=
  d.walk.placed M && fnOf M d.top == some d.topFn && fnOf M d.try_ == some (d.walk.tryFn d.try_) &&
  fnOf M d.undo == some (d.back.tryFn d.undo) && [d.top, d.try_, d.undo].all fun g => !reserved.contains g

/-! ### Without the copying walk

`top` calls the function that Lean compiled for every tree that has a shared object: no allocation in the new code. -/

def alone (top try_ undo old : GlobalSym) (data inv : List (Exp .i32)) : Front :=
  ⟨top, try_, undo, ⟨old, old, old, old, old, old, data⟩, inv⟩

def fnsAlone : List LLVMFn := [d.walk.tryFn d.try_, d.back.tryFn d.undo, d.topFn]

def namesAlone : List GlobalSym := [d.top, d.try_, d.undo]

def freshAlone (M : LLVMModule) : Bool :=
  (d.walk.old :: d.namesAlone).Nodup && !(d.walk.old :: d.namesAlone).any wrapTaken.contains &&
  M.fns.all fun f => !d.namesAlone.contains f.name

/-- What `ComputesTreeAlone` asks of the module that is printed. -/
def placedAlone (M : LLVMModule) : Bool :=
  fnOf M d.top == some d.topFn && fnOf M d.try_ == some (d.walk.tryFn d.try_) &&
  fnOf M d.undo == some (d.back.tryFn d.undo) && [d.top, d.try_, d.undo].all fun g => !reserved.contains g

end Front

end LeanNative.Loop.Tree.Two.Checked
