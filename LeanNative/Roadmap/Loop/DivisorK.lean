import LeanNative.Roadmap.Loop.Demos

/-!
# `divisorK`: the sum of the divisors of a 64-bit word, as a value of `K`

`n = p * m` with `p` a power of two and `m` odd, so the answer is `(2 * p - 1) * σ m`. The divisors
of `m` come in pairs `(d, m / d)` with `d ≤ √m`, and only odd `d` count.

The loop has no division and no branch, so LLVM can vectorise it. For odd `d` let `x` be the inverse
of `d` modulo `2 ^ 64` and `q = m * x`. Then `d` divides `m` exactly when the full product `q * d` is
below `2 ^ 64`, and in that case `q = m / d`.

64-bit variables: 0 `n`, 1 `m`, 2 `p`, 3 root, 4 bit, 5 sum, 6 `d`, 7 `x`, 8 `q`, 9 counter of the
root loop, 10 scratch, 11 counter of the main loop.
-/

namespace LeanNative.Loop.Divisor

open LeanNative.Backend.TargetIR LeanNative.Loop.Demo

def lshr (a : Exp .i64) (k : Nat) : Exp .i64 := .bin .lshr a (c64 k)
def low (a : Exp .i64) : Exp .i64 := .bin .and_ a (c64 (2 ^ 32 - 1))
def set (x : Nat) (e : Exp .i64) : Stmt := .set .i64 x e

/-- One bit of the integer square root of variable 1. -/
def rootStep : Stmt :=
  block [set 10 (v64 3 + v64 4),
    set 3 (.sel (.cmp .ule (v64 10 * v64 10) (v64 1)) (v64 10) (v64 3)),
    set 4 (lshr (v64 4) 1)]

/-- Variable 7 becomes the inverse of the odd `d`: five bits are right at the start, and each round
doubles their number. Variable 10 is the error `1 - d * x`. -/
def inverse : List Stmt :=
  [set 7 (.bin .xor (c64 3 * v64 6) (c64 2)), set 10 (c64 1 - v64 6 * v64 7),
    set 7 (v64 7 * (c64 1 + v64 10)), set 10 (v64 10 * v64 10),
    set 7 (v64 7 * (c64 1 + v64 10)), set 10 (v64 10 * v64 10),
    set 7 (v64 7 * (c64 1 + v64 10)), set 10 (v64 10 * v64 10),
    set 7 (v64 7 * (c64 1 + v64 10))]

/-- The high half of the full product `q * d` is 0, for `d < 2 ^ 32`. -/
def exact : Exp .i1 :=
  .cmp .eq (lshr (lshr (v64 8) 32 * low (v64 6) + lshr (low (v64 8) * low (v64 6)) 32) 32) (c64 0)

/-- The pair `d + m / d`, or `d` alone if they are equal. -/
def pair : Exp .i64 := v64 6 + .sel (.cmp .eq (v64 8) (v64 6)) (c64 0) (v64 8)

def pairStep : Stmt :=
  block (set 6 (v64 11 + v64 11 + c64 1) :: (inverse ++
    [set 8 (v64 1 * v64 7), set 5 (v64 5 + .sel exact pair (c64 0))]))

def divisorK : K where
  name := "k1_divisor_sum"
  params := [.word .i64]
  body := block [
    set 2 (.bin .and_ (v64 0) (c64 0 - v64 0)),
    set 1 (.bin .udiv (v64 0) (v64 2)),
    set 3 (c64 0), set 4 (c64 (2 ^ 31)),
    .for_ 9 (c64 0) (c64 32) (c64 1) rootStep,
    .for_ 11 (c64 0) (lshr (v64 3 + c64 1) 1) (c64 1) pairStep]
  out := .word .i64 (v64 5 * (v64 2 + v64 2 - c64 1))

end LeanNative.Loop.Divisor
