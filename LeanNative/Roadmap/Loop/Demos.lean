import LeanNative.Roadmap.Loop.Lower

/-! # Demo programs. They are values of `K`; the lowering knows none of them. -/

namespace LeanNative.Loop.Demo

open LeanNative.Backend.TargetIR

abbrev E (w : IntWidth) := Exp w

instance {w : IntWidth} : Add (Exp w) := ⟨.bin .add⟩
instance {w : IntWidth} : Sub (Exp w) := ⟨.bin .sub⟩
instance {w : IntWidth} : Mul (Exp w) := ⟨.bin .mul⟩

def c64 (n : Nat) : Exp .i64 := .lit (BitVec.ofNat 64 n)
def v64 (i : Nat) : Exp .i64 := .var i
def v32 (i : Nat) : Exp .i32 := .var i

/-- Statements one after the other. -/
def block : List Stmt → Stmt
  | [] => .skip
  | [s] => s
  | s :: r => .seq s (block r)

/-- Sum of `i * i` for `i < n`, modulo `2^64`. -/
def sumSquares : K where
  name := "k1_sum_squares"
  params := [.word .i64]
  body := .for_ 1 (c64 0) (v64 0) (c64 1) (.set .i64 2 (v64 2 + v64 1 * v64 1))
  out := .word .i64 (v64 2)

/-- Collatz steps from `x`, at most `fuel`: `if` below `for`. -/
def collatz : K where
  name := "k1_collatz"
  params := [.word .i64, .word .i64]
  body := .for_ 2 (c64 0) (v64 1) (c64 1)
    (.ite (.cmp .ule (v64 0) (c64 1)) .skip (.seq (.set .i64 3 (v64 3 + c64 1))
      (.ite (.cmp .eq (.bin .and_ (v64 0) (c64 1)) (c64 0))
        (.set .i64 0 (.bin .lshr (v64 0) (c64 1)))
        (.set .i64 0 (c64 3 * v64 0 + c64 1)))))
  out := .word .i64 (v64 3)

/-- In-place butterflies over the `2^m` words of 32 bits of private buffer 0: `m` is variable 0,
variables from 10 on are used. The half width `h` (11) is carried and doubles. -/
def butterflies : Stmt :=
  block [.set .i64 16 (.bin .shl (c64 1) (v64 0)), .set .i64 11 (c64 1),
    .for_ 10 (c64 0) (v64 0) (c64 1) (block [
      .for_ 12 (c64 0) (v64 16) (v64 11 + v64 11)
        (.for_ 13 (c64 0) (v64 11) (c64 1) (block [
          .set .i64 14 (.bin .shl (v64 12 + v64 13) (c64 2)),
          .set .i64 15 (v64 14 + .bin .shl (v64 11) (c64 2)),
          .load .i32 0 (.priv 0) (v64 14),
          .load .i32 1 (.priv 0) (v64 15),
          .store .i32 0 (v64 14) (v32 0 + v32 1),
          .store .i32 0 (v64 15) (v32 0 - v32 1)])),
      .set .i64 11 (v64 11 + v64 11)])]

/-- `2^m` words from a linear congruence with seed `s`, then the Walsh transform in place. -/
def walshSeed : K where
  name := "k1_walsh_seed"
  params := [.word .i64, .word .i32]
  body := .seq
    (.for_ 2 (c64 0) (.bin .shl (c64 4) (v64 0)) (c64 4) (block [
      .store .i32 0 (v64 2) (v32 1),
      .set .i32 1 (v32 1 * .lit 1664525 + .lit 1013904223)]))
    butterflies
  out := .buf (.bin .shl (c64 4) (v64 0))

/-- Largest sum of a non-empty run of the signed 64-bit words of a borrowed array (the least word if
there is none), modulo `2^64`. Variable 0 is the size in bytes. -/
def maxSubarray : K where
  name := "k1_max_subarray"
  params := [.bytes]
  body := block [
    .set .i64 3 (.lit (BitVec.intMin 64)),
    .for_ 1 (c64 0) (.bin .lshr (v64 0) (c64 3)) (c64 1) (block [
      .load .i64 2 (.inp 0) (.bin .shl (v64 1) (c64 3)),
      .set .i64 4 (.sel (.cmp .slt (v64 4) (c64 0)) (c64 0) (v64 4) + v64 2),
      .set .i64 3 (.sel (.cmp .slt (v64 3) (v64 4)) (v64 4) (v64 3))])]
  out := .word .i64 (v64 3)

/-- Sums of all windows of `w` consecutive 64-bit words of a borrowed array of `n` words, for
`w ≤ n`. The prefix sums live in private buffer 1, the result in buffer 0; both sizes are computed. -/
def windowSums : K where
  name := "k1_window_sums"
  params := [.bytes, .word .i64]
  body := .alloc 1 (v64 0 + c64 8) (block [
    .for_ 2 (c64 0) (.bin .lshr (v64 0) (c64 3)) (c64 1) (block [
      .load .i64 3 (.inp 0) (.bin .shl (v64 2) (c64 3)),
      .set .i64 4 (v64 4 + v64 3),
      .store .i64 1 (.bin .shl (v64 2) (c64 3) + c64 8) (v64 4)]),
    .for_ 2 (c64 0) (.bin .lshr (v64 0) (c64 3) - v64 1 + c64 1) (c64 1) (block [
      .load .i64 3 (.priv 1) (.bin .shl (v64 2 + v64 1) (c64 3)),
      .load .i64 5 (.priv 1) (.bin .shl (v64 2) (c64 3)),
      .store .i64 0 (.bin .shl (v64 2) (c64 3)) (v64 3 - v64 5)])])
  out := .buf (.bin .shl (.bin .lshr (v64 0) (c64 3) - v64 1 + c64 1) (c64 3))

/-- Prefix sums of the 64-bit words of a borrowed array, written into a buffer of the caller. The
words after the last full one are never written, so they are zero. -/
def prefixInto : K where
  name := "k1_prefix_into"
  params := [.bytes]
  body := .for_ 1 (c64 0) (.bin .lshr (v64 0) (c64 3)) (c64 1) (block [
    .load .i64 2 (.inp 0) (.bin .shl (v64 1) (c64 3)),
    .set .i64 3 (v64 3 + v64 2),
    .store .i64 0 (.bin .shl (v64 1) (c64 3)) (v64 3)])
  out := .into (v64 0 + c64 8)

/-- Set bits of the greatest common divisor, by Euclid's algorithm. The second number falls in every
round, so it is itself fuel enough. -/
def gcdBits : K where
  name := "k1_gcd_bits"
  params := [.word .i64, .word .i64]
  body := .while_ (v64 1) (.cmp .ne (v64 1) (c64 0)) (block [
    .set .i64 2 (.bin .urem (v64 0) (v64 1)), .set .i64 0 (v64 1), .set .i64 1 (v64 2)])
  out := .word .i64 (.popcount (v64 0))

/-! ## Lanes: 16 words of 32 bits, 512 bits -/

def w32 (i : Nat) : VExp 16 .i32 := .var i

/-- Rotate the lanes by `k`. -/
def rot (k : Nat) (a : VExp 16 .i32) : VExp 16 .i32 :=
  .shuffle ((List.range 16).map (· + k)) a a

/-- The largest 32-bit word of a borrowed array: 16 lanes, then their maximum by three shuffles and
a fourth, then the words that are left. -/
def maxWord : K where
  name := "k1_max_word"
  params := [.bytes]
  body := block [
    .set .i64 1 (.bin .and_ (v64 0) (.lit (~~~ 63#64))),
    .for_ 2 (c64 0) (v64 1) (c64 64) (block [
      .vload 16 .i32 1 (.inp 0) (v64 2),
      .vset 16 .i32 0 (.bin .umax (w32 0) (w32 1))]),
    .vset 16 .i32 0 (.bin .umax (w32 0) (rot 8 (w32 0))),
    .vset 16 .i32 0 (.bin .umax (w32 0) (rot 4 (w32 0))),
    .vset 16 .i32 0 (.bin .umax (w32 0) (rot 2 (w32 0))),
    .lane 16 .i32 0 (.bin .umax (w32 0) (rot 1 (w32 0))) 0,
    .for_ 2 (v64 1) (.bin .and_ (v64 0) (.lit (~~~ 3#64))) (c64 4) (block [
      .load .i32 1 (.inp 0) (v64 2),
      .set .i32 0 (.sel (.cmp .ult (v32 0) (v32 1)) (v32 1) (v32 0))])]
  out := .word .i32 (v32 0)

/-- The 32-bit words `x` of a borrowed array, each changed to `(x << 3 ^ x) + c`, or `c` if
`x < c`; 64 bytes a round, the rest stays zero. -/
def mixWords : K where
  name := "k1_mix_words"
  params := [.bytes, .word .i32]
  body := .for_ 2 (c64 0) (.bin .and_ (v64 0) (.lit (~~~ 63#64))) (c64 64) (block [
    .vload 16 .i32 0 (.inp 0) (v64 2),
    .vstore 16 .i32 0 (v64 2) (.sel .ult (w32 0) (.splat (v32 1)) (.splat (v32 1))
      (.bin .add (.bin .xor (.bin .shl (w32 0) (.splat (.lit 3))) (w32 0)) (.splat (v32 1))))])
  out := .into (v64 0)

end LeanNative.Loop.Demo
