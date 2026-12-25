import LeanNative.Roadmap.Loop.Lang

/-! # Example programs of the loop language -/

namespace ArmLower

open LeanNative.Loop LeanNative.Backend.TargetIR

namespace Programs

def v64 (i : Nat) : Exp .i64 := .var i
def c64 (n : Nat) : Exp .i64 := .lit (BitVec.ofNat 64 n)
def block : List Stmt → Stmt
  | [] => .skip
  | [s] => s
  | s :: ss => .seq s (block ss)
def set (x : Nat) (e : Exp .i64) : Stmt := .set .i64 x e

instance : Add (Exp .i64) := ⟨.bin .add⟩
instance : Sub (Exp .i64) := ⟨.bin .sub⟩
instance : Mul (Exp .i64) := ⟨.bin .mul⟩
def lshr (a : Exp .i64) (k : Nat) : Exp .i64 := .bin .lshr a (c64 k)
def low (a : Exp .i64) : Exp .i64 := .bin .and_ a (c64 (2 ^ 32 - 1))

/-- The sum of the u64 words of an array, modulo `2 ^ 64`. -/
def sumK : K where
  name := "sum_u64"
  params := [.bytes]
  body := .for_ 1 (c64 0) (lshr (v64 0) 3) (c64 1)
    (.seq (.load .i64 2 (.inp 0) (.bin .shl (v64 1) (c64 3))) (set 3 (v64 3 + v64 2)))
  out := .word .i64 (v64 3)

/-- The sum of the divisors of a word, by trial division. -/
def trialK : K where
  name := "divisor_sum_trial"
  params := [.word .i64]
  body := .seq (.for_ 1 (c64 1) (v64 0) (c64 1)
    (.ite (.cmp .eq (.bin .urem (v64 0) (v64 1)) (c64 0)) (set 2 (v64 2 + v64 1)) .skip))
    (set 2 (v64 2 + v64 0))
  out := .word .i64 (v64 2)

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
  name := "divisor_sum"
  params := [.word .i64]
  body := block [
    set 2 (.bin .and_ (v64 0) (c64 0 - v64 0)),
    set 1 (.bin .udiv (v64 0) (v64 2)),
    set 3 (c64 0), set 4 (c64 (2 ^ 31)),
    .for_ 9 (c64 0) (c64 32) (c64 1) rootStep,
    .for_ 11 (c64 0) (lshr (v64 3 + c64 1) 1) (c64 1) pairStep]
  out := .word .i64 (v64 5 * (v64 2 + v64 2 - c64 1))

/-! ## Loops with stores, `while_`, narrow words -/

/-- Greatest common divisor. -/
def gcdK : K where
  name := "gcd"
  params := [.word .i64, .word .i64]
  body := .while_ (c64 200) (.cmp .ne (v64 1) (c64 0))
    (block [set 2 (.bin .urem (v64 0) (v64 1)), set 0 (v64 1), set 1 (v64 2)])
  out := .word .i64 (v64 0)

/-- `3 * x + y` for each u32 `x` of an array and a byte `y`, into the buffer of the caller. -/
def scaleK : K where
  name := "scale_u32"
  params := [.bytes, .word .i8]
  body := .for_ 2 (c64 0) (lshr (v64 0) 2) (c64 1)
    (.seq (.load .i32 0 (.inp 0) (.bin .shl (v64 2) (c64 2)))
      (.store .i32 0 (.bin .shl (v64 2) (c64 2))
        (.bin .add (.bin .mul (.lit 3#32) (.var 0)) (.conv false .i32 (.var (w := .i8) 1)))))
  out := .into (.bin .and_ (v64 0) (.lit (BitVec.ofInt 64 (-4))))

/-- The words of a u64 array above a limit, packed, by a test for each word; the number of words
kept is put at the end of the buffer. -/
def filterK : K where
  name := "filter_u64"
  params := [.bytes, .word .i64]
  body := .seq
    (.for_ 2 (c64 0) (lshr (v64 0) 3) (c64 1)
      (.seq (.load .i64 3 (.inp 0) (.bin .shl (v64 2) (c64 3)))
        (.ite (.cmp .ult (v64 1) (v64 3))
          (.seq (.store .i64 0 (.bin .shl (v64 4) (c64 3)) (v64 3)) (set 4 (v64 4 + c64 1))) .skip)))
    (.store .i64 0 (.bin .shl (lshr (v64 0) 3) (c64 3)) (v64 4))
  out := .into (.bin .shl (lshr (v64 0) 3) (c64 3) + c64 8)

/-! ## Vectors -/

/-- The words of width `w` above a limit, packed, by blocks of 16 bytes with `n` lanes; a loop takes the
rest. The buffer has room for all words, and the number of words kept is put at its end.

A block is packed without a table and without a branch: a kept lane goes left by the number of dropped lanes
before it, first by 1 if that number is odd, then by 2 if its next bit is set. No two lanes meet on the way.

64-bit variables: 0 size in bytes, 10 end of the whole blocks, 11 end of the words, 12 position, 13 next free
byte of the buffer. Variable 20 of width `w` is a word, or the number of dropped words of a block. Vectors:
0 words, 1 the limit, 2 number of dropped lanes before this one, 3 is 1 for a dropped lane. -/
def compactK (name : String) (n : Nat) (w : IntWidth) (log : Nat) : K where
  name := name
  params := [.bytes, .word w]
  body := block [
    set 10 (.bin .and_ (v64 0) (c64 (2 ^ 64 - 16))),
    set 11 (.bin .shl (lshr (v64 0) log) (c64 log)),
    .vset n w 1 (.splat (.var 1)),
    .for_ 12 (c64 0) (v64 10) (c64 16) (block ([
      .vload n w 0 (.inp 0) (v64 12),
      vec 3 (.sel .ult (.var 1 : VExp n w) (.var 0) (all 0) (all 1)),
      vec 2 (after (n - 1) (all 0) (.var 3))] ++ (if n = 4 then [add 1, add 2] else []) ++ [
      .lane n w 20 (.bin .add (.var 2) (.var 3)) (n - 1),
      clear 0, clear 2] ++ (if n = 4 then [move 1 0, move 1 2, move 2 0] else [move 1 0]) ++ [
      .vstore n w 0 (v64 13) (.var 0),
      next (c64 n - .conv false .i64 (.var (w := w) 20))])),
    .for_ 12 (v64 10) (v64 11) (c64 (2 ^ log)) (.seq (.load w 20 (.inp 0) (v64 12))
      (.ite (.cmp .ult (.var (w := w) 1) (.var 20))
        (.seq (.store w 0 (v64 13) (.var 20)) (next (c64 1))) .skip)),
    .store .i64 0 (v64 11) (lshr (v64 13) log)]
  out := .into (.bin .shl (lshr (v64 0) log) (c64 log) + c64 8)
where
  next (e : Exp .i64) : Stmt := set 13 (v64 13 + .bin .shl e (c64 log))
  vec (i : Nat) (e : VExp n w) : Stmt := .vset n w i e
  all (v : Nat) : VExp n w := .splat (.lit (BitVec.ofNat _ v))
  /-- The lanes from lane `d` of `a` on, then those of `b`. -/
  after (d : Nat) (a b : VExp n w) : VExp n w := .shuffle ((List.range n).map (· + d)) a b
  /-- Add the numbers `d` lanes before. -/
  add (d : Nat) : Stmt := vec 2 (.bin .add (.var 2) (after (n - d) (all 0) (.var 2)))
  /-- Set the dropped lanes to 0. -/
  clear (i : Nat) : Stmt := vec i (.sel .eq (.var 3 : VExp n w) (all 0) (.var i) (all 0))
  /-- Move the lanes of variable `i` left by `d` where the number has the bit `d`. -/
  move (d i : Nat) : Stmt :=
    let part (op : LeanNative.Loop.CmpOp) : VExp n w := .sel op (.bin .and_ (.var 2) (all d) : VExp n w) (all 0) (.var i) (all 0)
    vec i (.bin .or_ (part .eq) (after d (part .ne) (all 0)))

def compact32K : K := compactK "compact_u32" 4 .i32 2
def compact64K : K := compactK "compact_u64" 2 .i64 3

/-- The number of one bits of an array of u64 words. -/
def popK : K where
  name := "popcount_u64"
  params := [.bytes]
  body := .for_ 1 (c64 0) (lshr (v64 0) 3) (c64 1)
    (.seq (.load .i64 2 (.inp 0) (.bin .shl (v64 1) (c64 3))) (set 3 (v64 3 + .popcount (v64 2))))
  out := .word .i64 (v64 3)

end Programs

end ArmLower
