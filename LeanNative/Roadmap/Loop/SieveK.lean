import LeanNative.Roadmap.Loop.DivisorK

/-!
# `sieveK`: `divisorK` with a sieve in 32-bit lanes

The method of `divisorK`: `n = p * m`, and the odd divisors of `m` in pairs `(d, m / d)` with `d ≤ √m`.
The candidates come in blocks of 64. Let `d₀` be the first candidate of a block and `l = m / d₀`. If
`l < 2 ^ 32` then every divisor `d` of the block satisfies

  `m * d⁻¹ mod 2 ^ 32 ≤ l`,

because the left side is `m / d ≤ m / d₀`. So a block without such a candidate has no divisor. The other
blocks take the exact 64-bit steps of `divisorK`.

Other candidates pass with a probability of about `l / 2 ^ 32`. If `l` is large most blocks have one, and the sieve
would only add to the exact steps. So a block is sieved only if `m / 2 ^ sieveShift < d₀ - 1`, which gives
`l < 2 ^ sieveShift`. For `m ≥ 2 ^ 52` this is no block at all, and a little below it are too few to pay for the blocks.
So from `2 ^ blockLimit` on the loop runs without blocks, as in `divisorK`. The proof needs `sieveShift ≤ 32` and
`blockLimit < 64`; the values are a matter of speed (`experiments/sieve`).

The name of the program is that of `divisorK`: the two never stand in one module.

Variables of 64 bits: 0 to 11 as in `divisorK`, 12 the number of candidates, 13 the first candidate of the
block, 14 the candidate in the block, 15 `l`. Variables of 32 bits: 20 `d`, 21 its inverse, 22 the error,
23 `m`, 24 `l`, 25 not 0 if the block needs the exact steps, 26 `d₀`.
-/

namespace LeanNative.Loop.Divisor

open LeanNative.Backend.TargetIR LeanNative.Loop.Demo

def set32 (x : Nat) (e : Exp .i32) : Stmt := .set .i32 x e
def c32 (n : Nat) : Exp .i32 := .lit (BitVec.ofNat 32 n)
def trunc (a : Exp .i64) : Exp .i32 := .conv false .i32 a

/-- Variable 21 becomes the inverse of the odd 32-bit `d`: five bits at the start, three rounds. -/
def inverse32 : List Stmt :=
  [set32 21 (.bin .xor (c32 3 * v32 20) (c32 2)), set32 22 (c32 1 - v32 20 * v32 21),
   set32 21 (v32 21 * (c32 1 + v32 22)), set32 22 (v32 22 * v32 22),
   set32 21 (v32 21 * (c32 1 + v32 22)), set32 22 (v32 22 * v32 22),
   set32 21 (v32 21 * (c32 1 + v32 22))]

/-- One candidate of a block. -/
def sieveStep : Stmt :=
  block (set32 20 (v32 26 + trunc (v64 14) + trunc (v64 14)) :: (inverse32 ++
    [set32 25 (.bin .or_ (v32 25) (.sel (.cmp .ule (v32 23 * v32 21) (v32 24)) (c32 1) (c32 0)))]))

def sieveShift : Nat := 26
def blockLimit : Nat := 48

/-- The first candidate of the block. -/
def first : Exp .i64 := v64 13 + v64 13 + c64 1

/-- The limit of the block. -/
def limit : Stmt :=
  block [set 15 (.bin .udiv (v64 1) first),
    set32 24 (trunc (v64 15)), set32 25 (c32 0), set32 26 (trunc first)]

def sieveLoop : Stmt := .for_ 14 (c64 0) (c64 64) (c64 1) sieveStep

/-- Without the sieve the block needs the exact steps. The first block, with `d = 1`, always does: its bound is 0. -/
def sieve : Stmt :=
  .ite (.cmp .ult (lshr (v64 1) sieveShift) (v64 13 + v64 13)) (block [limit, sieveLoop]) (set32 25 (c32 1))

/-- The end of the block. -/
def blockEnd : Exp .i64 := .sel (.cmp .ult (v64 13 + c64 64) (v64 12)) (v64 13 + c64 64) (v64 12)

def exactSteps : Stmt := .for_ 11 (v64 13) blockEnd (c64 1) pairStep

def blockStep : Stmt := block [sieve, .ite (.cmp .eq (v32 25) (c32 0)) .skip exactSteps]

def blocks : Stmt := .for_ 13 (c64 0) (v64 12) (c64 64) blockStep

/-- All candidates. -/
def candidates : Stmt :=
  .ite (.cmp .ult (v64 1) (c64 (2 ^ blockLimit))) blocks (.for_ 11 (c64 0) (v64 12) (c64 1) pairStep)

/-- `a`, `b` or `c` for a root below `2 ^ 8`, `2 ^ 16` or `2 ^ 32`. -/
def bySize (a b c : Nat) : Exp .i64 :=
  .sel (.cmp .ult (v64 1) (c64 (2 ^ 16))) (c64 a) (.sel (.cmp .ult (v64 1) (c64 (2 ^ 32))) (c64 b) (c64 c))

/-- The start of the root search, without the high bits that are 0 for a small `m`. -/
def headS : Stmt :=
  block [set 2 (.bin .and_ (v64 0) (c64 0 - v64 0)), set 1 (.bin .udiv (v64 0) (v64 2)),
    set 3 (c64 0), set 4 (bySize (2 ^ 7) (2 ^ 15) (2 ^ 31))]

def rootS : Stmt := .for_ 9 (bySize 24 16 0) (c64 32) (c64 1) rootStep

/-- Between the root and the candidates. -/
def middle : Stmt := block [set 12 (lshr (v64 3 + c64 1) 1), set32 23 (trunc (v64 1))]

def sieveK : K where
  name := "k1_divisor_sum"
  params := [.word .i64]
  body := .seq headS (.seq rootS (.seq middle candidates))
  out := .word .i64 (v64 5 * (v64 2 + v64 2 - c64 1))

end LeanNative.Loop.Divisor
