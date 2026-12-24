import LeanNative.Roadmap.Loop.WrapDesc

/-!
# A function of a `Nat` and a `ByteArray` whose input is read once before the kernel runs

Definitions only, for the driver; the theorems are in `CheckCall.lean` and `WrapGrid.lean`. Three functions:

* `front` has the name that Lean code calls. A `Nat` that is an object, or an array of `2^63` bytes or more, goes
  to the original function. Otherwise the kernel `check` reads the array. If it answers 0 or 1, `inner` is called
  with the number as a word, else the original function;
* `inner` is `wrap` of a description: it tests the sizes and calls the kernel;
* `oneOut` stands for the original function behind `inner`: it makes the `Nat` again.
-/

namespace LeanNative.Loop

open LeanNative.Backend.TargetIR LeanNative.Backend.LLVMAst

structure Checked where
  /-- The symbol that Lean code calls. -/
  name : String
  /-- The kernel that reads the array. -/
  check : String
  /-- The wrapper around the main kernel. Its `old` is the name of `oneOut`. -/
  inner : Desc
  /-- The function as Lean compiled it. -/
  old : String
  deriving Repr

namespace Checked
variable (v : Checked)

def entry : LLVMBlock :=
  ⟨"entry", [], [.ptrtoint (rn 2) 0 (reg 0) .i64, .and_ (rn 3) .i64 (reg 2) (c64 1),
    .icmp (rn 4) .eq (.int .i64) (reg 3) (c64 1)], .condBr (reg 4) "size" "old"⟩

def size : LLVMBlock :=
  ⟨"size", [], [gep 5 (reg 1) (c64 8), .load (rn 6) false (.int .i64) (reg 5) 1,
    .icmp (rn 7) .ult (.int .i64) (reg 6) (c64 (2 ^ 63))], .condBr (reg 7) "scan" "old"⟩

def scan : LLVMBlock :=
  ⟨"scan", [], [gep 8 (reg 1) (c64 24),
    .call (some (rn 9)) (.int .i64) v.check [(ptrTy, reg 8), (.int .i64, reg 6)],
    .icmp (rn 10) .ule (.int .i64) (reg 9) (c64 1)], .condBr (reg 10) "fast" "old"⟩

def fast : LLVMBlock :=
  ⟨"fast", [], [.lshr (rn 11) false .i64 (reg 2) (c64 1)] ++
    [.call (some (rn 12)) ptrTy v.inner.name [(.int .i64, reg 11), (ptrTy, reg 1)]], .ret (some (ptrTy, reg 12))⟩

def back : LLVMBlock :=
  ⟨"old", [], [] ++ [.call (some (rn 13)) ptrTy v.old [(ptrTy, reg 0), (ptrTy, reg 1)]], .ret (some (ptrTy, reg 13))⟩

def front : LLVMFn :=
  { name := v.name, retTy := ptrTy, params := [⟨rn 0, ptrTy, []⟩, ⟨rn 1, ptrTy, []⟩]
    blocks := [entry, size, v.scan, v.fast, v.back] }

/-- `name v a`: calls `old` with the `Nat` for the word `v`. -/
def oneOut (name old : String) : LLVMFn :=
  { name, retTy := ptrTy, params := [⟨rn 0, .int .i64, []⟩, ⟨rn 1, ptrTy, []⟩]
    blocks := [⟨"entry", [], [.shl (rn 2) .none .i64 (reg 0) (c64 1), .or_ (rn 3) .i64 (reg 2) (c64 1),
      .inttoptr (rn 4) .i64 (reg 3) 0] ++ [.call (some (rn 5)) ptrTy old [(ptrTy, reg 4), (ptrTy, reg 1)]],
      .ret (some (ptrTy, reg 5))⟩] }

/-- The new functions, the one that Lean code calls last. -/
def fns : List LLVMFn := [oneOut v.inner.old v.old, wrap v.inner, v.front]

/-- The check of the finished module, as `Desc.placed`: `k` is the main kernel, `c` reads the array. -/
def placed (k c : K) (M : LLVMModule) : Bool :=
  v.inner.placed k M && fnOf M v.name == some v.front && fnOf M v.inner.old == some (oneOut v.inner.old v.old) &&
  fnOf M c.name == some (lower c) && v.check == c.name && !reserved.contains v.name

/-- The names of the new functions differ, and do not meet those of `M`. -/
def fresh (M : LLVMModule) : Bool :=
  v.inner.fresh M && !wrapTaken.contains v.name && !wrapTaken.contains v.inner.old &&
  ![v.inner.name, v.inner.old, v.old].contains v.name && ![v.inner.name, v.inner.old].contains v.old &&
  M.fns.all fun f => ![v.name, v.inner.old].contains f.name

end Checked

/-- `n` is a multiple of 64, not 0 and less than `2^31`, and the array has `n * n` bytes. -/
def gridE : Exp .i1 :=
  .bin .and_ (.cmp .ult (.var (w := .i64) 0) (.lit (BitVec.ofNat 64 (2 ^ 31))))
    (.bin .and_ (.cmp .ne (.var (w := .i64) 0) (.lit 0#64))
      (.bin .and_ (.cmp .eq (.bin .and_ (.var (w := .i64) 0) (.lit 63#64)) (.lit 0#64))
        (.cmp .eq (.var (w := .i64) 1) (.bin .mul (.var (w := .i64) 0) (.var 0)))))

/-- The wrapper for a function `Nat → ByteArray → ByteArray` on square grids. -/
def gridDesc (name old : String) (owned : Bool) : Desc where
  name := name
  old := old
  kernel := "e2_loop"
  params := [.word .i64 .i64, .bytes owned]
  guard := gridE
  ret := .bytes (.var 1)

def gridChecked (name old inner : String) (owned : Bool) : Checked :=
  ⟨name, "e2_check", gridDesc inner (inner ++ "_old") owned, old⟩

end LeanNative.Loop
