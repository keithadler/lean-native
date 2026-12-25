import LeanNative.Roadmap.Loop.MatmulK
import LeanNative.Roadmap.Loop.WrapDesc

/-!
# The functions around `matmulK`: definitions

Definitions only: the driver runs what is here, the theorems are in `WrapMatmul.lean`, `NatShim.lean` and
`WrapMatmulNat.lean`.

A Lean `Nat` below `2 ^ 63` is the pointer `2 * n + 1`; a larger one is an object, whose address is even.
`natIn` takes the number apart: a small one goes, as a word, to the function `word`, a large one to the
function `old`. `natOut` takes a word, makes the `Nat` again and calls `old`. Both take two more arguments,
which are pointers, and pass them on.
-/

namespace LeanNative.Loop.E3
open LeanNative.Backend.TargetIR LeanNative.Backend.LLVMAst LeanNative.Loop

/-- The wrapper around the kernel, for an untagged `n`. The lower limit is a measured one: below 4 the compiled
function is as fast or faster. The upper one is what the proof of the kernel needs. -/
def matmulDesc (name old : String) : Desc where
  name := name
  old := old
  kernel := "lean_native_matmul"
  params := [.word .i64 .i64, .words false, .words false]
  guard := .bin .and_ (.bin .and_ (.cmp .ule (c 4) (q 0)) (.cmp .ult (q 0) (c (2 ^ 20))))
    (.bin .and_ (.cmp .eq (q 1) (q 0 * q 0 * c 8)) (.cmp .eq (q 2) (q 0 * q 0 * c 8)))
  ret := .words (q 0 * q 0 * c 8)

/-- `name n a b`: a small `n` is untagged for `word`; a large one goes to `old`. -/
def natIn (name word old : String) : LLVMFn :=
  { name, retTy := ptrTy, params := [⟨"n", ptrTy, []⟩, ⟨"a", ptrTy, []⟩, ⟨"b", ptrTy, []⟩]
    blocks := [⟨"entry", [], [.ptrtoint "t" 0 (.reg "n") .i64, .and_ "bit" .i64 (.reg "t") (c64 1),
        .icmp "tagged" .eq (.int .i64) (.reg "bit") (c64 1)], .condBr (.reg "tagged") "small" "big"⟩,
      ⟨"small", [], [.lshr "v" false .i64 (.reg "t") (c64 1),
        .call (some "r") ptrTy word [(.int .i64, .reg "v"), (ptrTy, .reg "a"), (ptrTy, .reg "b")]],
        .ret (some (ptrTy, .reg "r"))⟩,
      ⟨"big", [], [.call (some "s") ptrTy old [(ptrTy, .reg "n"), (ptrTy, .reg "a"), (ptrTy, .reg "b")]],
        .ret (some (ptrTy, .reg "s"))⟩] }

/-- `name v a b`: calls `old` with the `Nat` for the word `v`. -/
def natOut (name old : String) : LLVMFn :=
  { name, retTy := ptrTy, params := [⟨"v", .int .i64, []⟩, ⟨"a", ptrTy, []⟩, ⟨"b", ptrTy, []⟩]
    blocks := [⟨"entry", [], [.shl "d" .none .i64 (.reg "v") (c64 1), .or_ "t" .i64 (.reg "d") (c64 1),
      .inttoptr "n" .i64 (.reg "t") 0,
      .call (some "s") ptrTy old [(ptrTy, .reg "n"), (ptrTy, .reg "a"), (ptrTy, .reg "b")]],
      .ret (some (ptrTy, .reg "s"))⟩] }

/-- The functions that stand for the compiled `matmul`: `name` has its signature, `old` is the compiled
function, `word` and `back` are two new names. -/
def matmulFns (name word back old : String) : List LLVMFn :=
  [natOut back old, wrap (matmulDesc word back), natIn name word old]

/-- **What the theorem asks of the module that is printed**: the names stand for these functions and for the
kernel, and the allocator and the runtime are not defined in it. -/
def matmulPlaced (name word back old : String) (M : LLVMModule) : Bool :=
  !reserved.contains name && fnOf M name == some (natIn name word old) && fnOf M back == some (natOut back old) &&
  (matmulDesc word back).placed matmulK M

end LeanNative.Loop.E3
