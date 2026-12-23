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

end LeanNative.Loop.Demo
