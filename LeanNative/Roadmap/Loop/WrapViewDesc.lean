import LeanNative.Roadmap.Loop.WrapDesc
import LeanNative.Roadmap.Loop.LowerBoundK

/-!
# The function for a record with two arrays

Definitions only, for the driver; the theorems are in `WrapView.lean`.

Lean passes a structure with two arrays as an object with two pointers. `wrapView` makes the function
for it from the wrapper `wrap d` of a kernel that takes the two arrays:

* `entry` reads the two pointers and the two sizes, and asks for less than `2^60` elements each;
* `fast` calls `wrap d`, which only borrows the arrays, and then gives back the record;
* `fallback` calls the original function with the record.

The fallback of `wrap d` cannot run, because the sizes are tested before. It still needs the name of an
external function; the driver uses `abort`.
-/

namespace LeanNative.Loop

open LeanNative.Backend.TargetIR LeanNative.Backend.LLVMAst

structure View where
  /-- The symbol that Lean code calls. -/
  name : String
  /-- The symbol of the function as Lean compiled it. -/
  old : String
  /-- The wrapper for the two arrays. -/
  inner : Desc
  deriving Repr

/-- Both arrays have less than `2^60` elements, so their slots have less than `2^63` bytes. -/
def viewTest : Exp .i1 :=
  .bin .and_ (.cmp .ult (.var (w := .i64) 0) (.lit (BitVec.ofNat 64 (2 ^ 60))))
    (.cmp .ult (.var (w := .i64) 1) (.lit (BitVec.ofNat 64 (2 ^ 60))))

/-- Register 0 is the record; 2 and 4 are its arrays, 6 and 8 their sizes. -/
def viewLoads : List LLVMInstr :=
  [gep 1 (reg 0) (c64 8), .load (rn 2) false ptrTy (reg 1) 1,
   gep 3 (reg 0) (c64 16), .load (rn 4) false ptrTy (reg 3) 1,
   gep 5 (reg 2) (c64 8), .load (rn 6) false (.int .i64) (reg 5) 1,
   gep 7 (reg 4) (c64 8), .load (rn 8) false (.int .i64) (reg 7) 1]

def viewVars : VMap :=
  VMap.set (VMap.set (fun v => v.1.zeroOp) (.i64, 0) (reg 6)) (.i64, 1) (reg 8)

def viewCode : ECode := lowerE viewVars viewTest 9

def View.entry : LLVMBlock :=
  ⟨"entry", [], viewLoads ++ viewCode.is, .condBr viewCode.op "fast" "fallback"⟩

def View.fast (v : View) : LLVMBlock :=
  ⟨"fast", [], [.call (some (rn viewCode.n)) ptrTy v.inner.name [(ptrTy, reg 2), (ptrTy, reg 4)],
    .call none .void decRef [(ptrTy, reg 0)]], .ret (some (ptrTy, reg viewCode.n))⟩

def View.fallback (v : View) : LLVMBlock :=
  ⟨"fallback", [], [.call (some "old") ptrTy v.old [(ptrTy, reg 0)]], .ret (some (ptrTy, .reg "old"))⟩

/-- **The generator for records.** -/
def wrapView (v : View) : LLVMFn :=
  { name := v.name, retTy := ptrTy, params := [⟨rn 0, ptrTy, []⟩]
    blocks := [View.entry, v.fast, v.fallback] }

/-- The check of the finished module, as `Desc.placed`. -/
def View.placed (v : View) (k : K) (M : LLVMModule) : Bool :=
  v.inner.placed k M && fnOf M v.name == some (wrapView v) &&
  !reserved.contains v.name && !reserved.contains v.old

/-- The names of the two new functions do not meet those of `M`. -/
def View.fresh (v : View) (M : LLVMModule) : Bool :=
  v.inner.fresh M && !wrapTaken.contains v.name && !reserved.contains v.old && v.old != v.name &&
  v.inner.name != v.name && v.inner.name != v.old && v.name != v.inner.old &&
  M.fns.all fun f => ![v.name, v.old].contains f.name

/-! ## Binary search -/

/-- `lowerBoundK` with the buffer of the caller for the answers. -/
def lowerBoundInto : K :=
  { LowerBound.lowerBoundK with name := "k1_lower_bounds", out := .into (.var 1) }

/-- The wrapper for two borrowed arrays `keys` and `queries`; the result has the size of `queries`. -/
def searchDesc (name : String) : Desc where
  name := name
  old := "abort"
  kernel := lowerBoundInto.name
  params := [.words false, .words false]
  guard := .lit 1#1
  ret := .words (.var 1)

/-- The wrapper for a function of a record with sorted keys and queries. -/
def searchView (name old inner : String) : View := ⟨name, old, searchDesc inner⟩

end LeanNative.Loop
