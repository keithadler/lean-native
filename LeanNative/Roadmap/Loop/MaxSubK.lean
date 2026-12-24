import LeanNative.Roadmap.Loop.Demos

/-!
# `maxsubK`: the largest sum of a contiguous part, as a value of `K`

One pass over the payload of an `Array Int32` (one little-endian 64-bit word `2 * v + 1` per element,
with `v` the unsigned 32-bit pattern). Variables: 0 payload size in bytes, 1 number of elements,
2 counter, 3 best sum so far, 4 best sum that ends here (0 for the empty one), 5 element, 9 slot.
-/

namespace LeanNative.Loop.MaxSub

open LeanNative.Backend.TargetIR LeanNative.Loop.Demo

def set (x : Nat) (e : Exp .i64) : Stmt := .set .i64 x e

/-- The larger one, signed. -/
def smax (a b : Exp .i64) : Exp .i64 := .sel (.cmp .slt a b) b a

/-- What happens to the slot in variable 9: unbox, sign-extend, and one step of the scan. -/
def scan : Stmt :=
  block [set 5 (.conv true .i64 (.conv false .i32 (.bin .lshr (v64 9) (c64 1)))),
    set 4 (smax (c64 0) (v64 4 + v64 5)), set 3 (smax (v64 3) (v64 4))]

def step : Stmt := .seq (.load .i64 9 (.inp 0) (.bin .shl (v64 2) (c64 3))) scan

def maxsubK : K where
  name := "k1_max_subarray"
  params := [.bytes]
  body := .seq (set 1 (.bin .lshr (v64 0) (c64 3))) (.for_ 2 (c64 0) (v64 1) (c64 1) step)
  out := .word .i64 (v64 3)

end LeanNative.Loop.MaxSub
