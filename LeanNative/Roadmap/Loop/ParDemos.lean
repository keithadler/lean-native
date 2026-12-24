import LeanNative.Roadmap.Loop.Par
import LeanNative.Roadmap.Loop.Demos

/-! # Demo programs for `Par`. They are values; the lowering knows none of them. -/

namespace LeanNative.Loop.Demo

open LeanNative.Backend.TargetIR

/-- (a) Sum of `i * i` for `i < n`. -/
def sumSquaresP : Par where
  name := "k1p_sum_squares"
  params := [.word .i64]
  count := v64 0
  elem := .skip
  kind := .reduce [0] [v64 3 * v64 3] [v64 4 + v64 5]

/-- (a) Sum of the 64-bit words of a borrowed array. -/
def sumWordsP : Par where
  name := "k1p_sum_words"
  params := [.bytes]
  count := .bin .lshr (v64 0) (c64 3)
  elem := .load .i64 20 (.inp 0) (.bin .shl (v64 3) (c64 3))
  kind := .reduce [0] [v64 20] [v64 4 + v64 5]

def maxE (a b : Exp .i64) : Exp .i64 := .sel (.cmp .slt a b) b a

/-- "No run": a word far below every sum and far above the least word. -/
def low : BitVec 64 := -(2 ^ 62)

/-- (a) The summary of a run of signed words: sum, best prefix, best suffix, best run, all not
empty. The last word is the largest sum of a run. -/
def maxSubarrayP : Par where
  name := "k1p_max_subarray"
  params := [.bytes]
  count := .bin .lshr (v64 0) (c64 3)
  elem := .load .i64 20 (.inp 0) (.bin .shl (v64 3) (c64 3))
  kind := .reduce [0, low, low, low] [v64 20, v64 20, v64 20, v64 20]
    [v64 4 + v64 8, maxE (v64 5) (v64 4 + v64 9), maxE (v64 10) (v64 6 + v64 8),
     maxE (maxE (v64 7) (v64 11)) (v64 6 + v64 9)]

/-- (b) `out[i] = c * a[i] + b[n - 1 - i]`, two shared arrays, one read backwards. -/
def scaleP : Par where
  name := "k1p_scale"
  params := [.bytes, .bytes, .word .i64]
  count := .bin .lshr (v64 0) (c64 3)
  elem := block [
    .load .i64 20 (.inp 0) (.bin .shl (v64 5) (c64 3)),
    .load .i64 21 (.inp 1) (.bin .shl (.bin .lshr (v64 0) (c64 3) - c64 1 - v64 5) (c64 3)),
    .store .i64 0 (.bin .shl (v64 5) (c64 3)) (v64 2 * v64 20 + v64 21)]
  kind := .slices 8

/-- (b) Rows of four words, by an inner loop: the row `i` of a product of a matrix with 4 columns
and a 4 by 4 matrix, 32-bit words. The row is read again after it is written. -/
def rowsP : Par where
  name := "k1p_rows"
  params := [.bytes, .bytes]
  count := .bin .lshr (v64 0) (c64 4)
  elem := .seq
    (.for_ 20 (c64 0) (c64 4) (c64 1) (block [
      .set .i32 21 (.lit 0),
      .for_ 22 (c64 0) (c64 4) (c64 1) (block [
        .load .i32 23 (.inp 0) (.bin .shl (v64 4) (c64 4) + .bin .shl (v64 22) (c64 2)),
        .load .i32 24 (.inp 1) (.bin .shl (v64 22) (c64 4) + .bin .shl (v64 20) (c64 2)),
        .set .i32 21 (v32 21 + v32 23 * v32 24)]),
      .store .i32 0 (v64 4 * c64 16 + v64 20 * c64 4) (v32 21)]))
    (block [.load .i32 25 (.priv 0) (.bin .shl (v64 4) (c64 4)),
      .store .i32 0 (.bin .shl (v64 4) (c64 4) + c64 12) (v32 25 * v32 25)])
  kind := .slices 16

/-- (b) 64 bytes a round with one vector of 16 words, the rest of the input is not used. -/
def mixP : Par where
  name := "k1p_mix"
  params := [.bytes, .word .i32]
  count := .bin .lshr (v64 0) (c64 6)
  elem := .seq (.vload 16 .i32 0 (.inp 0) (.bin .shl (v64 4) (c64 6)))
    (.vstore 16 .i32 0 (.bin .shl (v64 4) (c64 6)) (.sel .ult (w32 0) (.splat (v32 1)) (.splat (v32 1))
      (.bin .add (.bin .xor (.bin .shl (w32 0) (.splat (.lit 3))) (w32 0)) (.splat (v32 1)))))
  kind := .slices 64

/-- (b) The primality of `i` as one byte, by trial division: `while_`, uneven work. -/
def primesP : Par where
  name := "k1p_primes"
  params := [.word .i64]
  count := v64 0
  elem := block [
    .set .i64 20 (c64 2),
    .while_ (v64 3) (.bin .and_ (.cmp .ule (v64 20 * v64 20) (v64 3))
        (.cmp .ne (.bin .urem (v64 3) (v64 20)) (c64 0)))
      (.set .i64 20 (v64 20 + c64 1)),
    .store .i8 0 (v64 3) (.conv false .i8 (.bin .and_ (.cmp .ule (c64 2) (v64 3))
      (.cmp .ult (v64 3) (v64 20 * v64 20))))]
  kind := .slices 1

def parDemos : List Par :=
  [sumSquaresP, sumWordsP, maxSubarrayP, scaleP, rowsP, mixP, primesP]

/-! Refused. -/

/-- Round `i` writes a word at byte `4 * i`: the slices overlap. -/
def overlapP : Par where
  name := "k1p_overlap"
  params := [.word .i64]
  count := v64 0
  elem := .store .i64 0 (.bin .shl (v64 3) (c64 2)) (v64 3)
  kind := .slices 4

/-- Round `i` reads the word that round `i - 1` wrote. -/
def neighbourP : Par where
  name := "k1p_neighbour"
  params := [.word .i64]
  count := v64 0
  elem := .seq (.load .i64 20 (.priv 0) (.bin .shl (v64 3) (c64 3) - c64 8))
    (.store .i64 0 (.bin .shl (v64 3) (c64 3)) (v64 20 + c64 1))
  kind := .slices 8

/-- Prefix sums: the running sum is a variable carried from round to round. -/
def carriedP : Par where
  name := "k1p_carried"
  params := [.bytes]
  count := .bin .lshr (v64 0) (c64 3)
  elem := block [.load .i64 20 (.inp 0) (.bin .shl (v64 3) (c64 3)),
    .set .i64 21 (v64 21 + v64 20), .store .i64 0 (.bin .shl (v64 3) (c64 3)) (v64 21)]
  kind := .slices 8

/-- Every round writes the same place. -/
def samePlaceP : Par where
  name := "k1p_same_place"
  params := [.word .i64]
  count := v64 0
  elem := .store .i64 0 (c64 0) (v64 3)
  kind := .slices 8

/-- A round that asks for the bounds of its chunk. -/
def boundsP : Par where
  name := "k1p_bounds"
  params := [.word .i64]
  count := v64 0
  elem := .store .i64 0 (.bin .shl (v64 3) (c64 3)) (v64 1)
  kind := .slices 8

def refused : List Par := [overlapP, neighbourP, carriedP, samePlaceP, boundsP]

example : parDemos.all Par.indep = true := by decide +kernel
example : refused.any Par.indep = false := by decide +kernel

end LeanNative.Loop.Demo
