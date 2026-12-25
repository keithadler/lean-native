import LeanNative.Roadmap.Loop.SieveProof
import LeanNative.Roadmap.Loop.ParExamples
import LeanNative.Roadmap.Loop.ParCorrect

/-!
# `sieveK` on several threads

The main loop of `sieveK` as a reduction. The cost of a block falls with its first candidate: below
`m / 2 ^ sieveShift` every block takes the exact steps, above it fewer and fewer do. A thread gets a run of
consecutive rounds, so round `i` is not block `i`: there are `stripes` stripes of `R` blocks each, and round `i`
takes the blocks `i, i + R, i + 2 * R, ...`, one of each stripe. So every thread gets the same share of each stripe.
From `2 ^ blockLimit` on, where the sieve does not pay, a round is a run of `64 * stripes` candidates.

Parameters: 0 `n`, 1 the root of its odd part, which `rootK` computes before. Variables of a round, 64 bits: 4 the
index, 20 the odd part `m` of `n`, 21 `d`, 22 its inverse, 23 scratch, 24 `q`, 25 the sum, 11 to 15 as in `sieveK`, 36
the stripe, 37 `R`, 38 the end of the block. Variables of 32 bits as in `sieveK`. The odd part is computed in the
round, from the parameter: a round reads nothing that another round wrote.
-/

namespace LeanNative.Loop.Divisor

open LeanNative.Backend.TargetIR LeanNative.Loop.Demo

/-- The root of the odd part of `n`. -/
def rootK : K where
  name := "k1_divisor_root"
  params := [.word .i64]
  body := .seq headS rootS
  out := .word .i64 (v64 3)

def inverseP : List Stmt :=
  [set 22 (.bin .xor (c64 3 * v64 21) (c64 2)), set 23 (c64 1 - v64 21 * v64 22),
    set 22 (v64 22 * (c64 1 + v64 23)), set 23 (v64 23 * v64 23),
    set 22 (v64 22 * (c64 1 + v64 23)), set 23 (v64 23 * v64 23),
    set 22 (v64 22 * (c64 1 + v64 23)), set 23 (v64 23 * v64 23),
    set 22 (v64 22 * (c64 1 + v64 23))]

def exactP : Exp .i1 :=
  .cmp .eq (lshr (lshr (v64 24) 32 * low (v64 21) + lshr (low (v64 24) * low (v64 21)) 32) 32) (c64 0)

def pairP : Exp .i64 := v64 21 + .sel (.cmp .eq (v64 24) (v64 21)) (c64 0) (v64 24)

def pairStepP : Stmt :=
  block (set 21 (v64 11 + v64 11 + c64 1) :: (inverseP ++
    [set 24 (v64 20 * v64 22), set 25 (v64 25 + .sel exactP pairP (c64 0))]))

def stepsP : Stmt := .for_ 11 (v64 13) (v64 38) (c64 1) pairStepP

/-- `limit` and `sieve` with `m` in variable 20. -/
def limitP : Stmt :=
  block [set 15 (.bin .udiv (v64 20) first),
    set32 24 (trunc (v64 15)), set32 25 (c32 0), set32 26 (trunc first)]

def sieveP : Stmt :=
  .ite (.cmp .ult (lshr (v64 20) sieveShift) (v64 13 + v64 13)) (block [limitP, sieveLoop]) (set32 25 (c32 1))

def stripes : Nat := 16

/-- The number of blocks in a stripe. -/
def stripeP : Exp .i64 := lshr (lshr (v64 1 + c64 1) 1 + c64 (64 * stripes - 1)) 10

/-- At most the number of candidates. -/
def upTo (a : Exp .i64) : Exp .i64 := .sel (.cmp .ult a (v64 12)) a (v64 12)

/-- The `n` candidates from `a` on. -/
def range (a : Exp .i64) (n : Nat) : Stmt := .seq (set 13 (upTo a)) (set 38 (upTo (v64 13 + c64 n)))

def blockP : Stmt := .seq sieveP (.ite (.cmp .eq (v32 25) (c32 0)) .skip stepsP)

/-- The block of this round in stripe 36. -/
def stripeStep : Stmt := .seq (range ((v64 4 + v64 36 * v64 37) * c64 64) 64) blockP

def sieved : Stmt := .for_ 36 (c64 0) (c64 stripes) (c64 1) stripeStep

def exactRun : Stmt := .seq (range (v64 4 * c64 (64 * stripes)) (64 * stripes)) stepsP

def openP : Stmt :=
  block [set 20 (.bin .udiv (v64 0) (.bin .and_ (v64 0) (c64 0 - v64 0))), set32 23 (trunc (v64 20)),
    set 12 (lshr (v64 1 + c64 1) 1), set 37 stripeP, set 25 (c64 0)]

def sievesP : Par where
  name := "k1p_divisor_sieve"
  params := [.word .i64, .word .i64]
  count := stripeP
  elem := .seq openP (.ite (.cmp .ult (v64 20) (c64 (2 ^ blockLimit))) sieved exactRun)
  kind := .reduce [0] [v64 25] [v64 5 + v64 6]

/-- The answer from the sum over the odd part. -/
def scaleK : K where
  name := "k1_divisor_scale"
  params := [.word .i64, .word .i64, .bytes]
  body := .seq (set 4 (.bin .and_ (v64 0) (c64 0 - v64 0))) (.load .i64 5 (.inp 2) (c64 0))
  out := .word .i64 (v64 5 * (v64 4 + v64 4 - c64 1))

#guard rootK.check && scaleK.check && sievesP.indep && sievesP.ok 1 && sievesP.ok 8 && sievesP.ok 64

end LeanNative.Loop.Divisor
