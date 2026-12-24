import LeanNative.Roadmap.Loop.Demos

/-!
# `walshK`: the Walsh transform of a borrowed `Array UInt32` payload, as a value of `K`

The parts of the source definition are data: `elt` is the element map, an expression in the 32-bit
variable 0, and `bias` is the start value of the inner sum.

Input: the payload, one 64-bit slot `2 * v + 1` for each word `v`. The words are unpacked into
private buffer 1 (32 bits each), transformed there in place, and written to buffer 0 as slots.
Passes: radix 4 at distance 1 (straight line), radix 4 at distance `h = 4, 16, ...` while
`4 * h ≤ n`, then radix 2 if `h < n`.

64-bit variables: 0 size in bytes, 1 number `n` of words, 2 element, 10 round, 11 `h`, 12 start of
the group, 13 offset in the group, 40 slot.
-/

namespace LeanNative.Loop.Walsh

open LeanNative.Backend.TargetIR LeanNative.Loop.Demo

def shl (a : Exp .i64) (k : Nat) : Exp .i64 := .bin .shl a (c64 k)
def lshr (a : Exp .i64) (k : Nat) : Exp .i64 := .bin .lshr a (c64 k)

def ld (x : Nat) (i : Exp .i64) : Stmt := .load .i32 x (.priv 1) (shl i 2)
def st (i : Exp .i64) (e : Exp .i32) : Stmt := .store .i32 1 (shl i 2) e

def unpack (elt : Exp .i32) : Stmt :=
  .for_ 2 (c64 0) (v64 1) (c64 1) (block [
    .load .i64 40 (.inp 0) (shl (v64 2) 3),
    .set .i32 0 (.conv false .i32 (lshr (v64 40) 1)),
    st (v64 2) elt])

def repack (bias : Exp .i32) : Stmt :=
  .for_ 2 (c64 0) (v64 1) (c64 1) (block [
    ld 0 (v64 2),
    .store .i64 0 (shl (v64 2) 3) (shl (.conv false .i64 (v32 0 + bias)) 1 + c64 1)])

/-- Radix-4 butterfly on the words `a, b, c, d`. -/
def but4 (a b c d : Exp .i64) : Stmt :=
  block [ld 0 a, ld 1 b, ld 2 c, ld 3 d,
    .set .i32 4 (v32 0 + v32 1), .set .i32 5 (v32 0 - v32 1),
    .set .i32 6 (v32 2 + v32 3), .set .i32 7 (v32 2 - v32 3),
    st a (v32 4 + v32 6), st b (v32 5 + v32 7), st c (v32 4 - v32 6), st d (v32 5 - v32 7)]

def but2 (a b : Exp .i64) : Stmt :=
  block [ld 0 a, ld 1 b, st a (v32 0 + v32 1), st b (v32 0 - v32 1)]

def pass4one : Stmt :=
  .for_ 12 (c64 0) (v64 1) (c64 4)
    (but4 (v64 12) (v64 12 + c64 1) (v64 12 + c64 2) (v64 12 + c64 3))

def pass4 : Stmt :=
  .for_ 12 (c64 0) (v64 1) (shl (v64 11) 2) (.for_ 13 (c64 0) (v64 11) (c64 1)
    (but4 (v64 12 + v64 13) (v64 12 + v64 11 + v64 13) (v64 12 + shl (v64 11) 1 + v64 13)
      (v64 12 + v64 11 + shl (v64 11) 1 + v64 13)))

def pass2 : Stmt :=
  .for_ 12 (c64 0) (v64 1) (shl (v64 11) 1) (.for_ 13 (c64 0) (v64 11) (c64 1)
    (but2 (v64 12 + v64 13) (v64 12 + v64 11 + v64 13)))

def fits4 : Exp .i1 := .cmp .ule (shl (v64 11) 2) (v64 1)

def transform : List Stmt :=
  [.set .i64 11 (c64 1),
   .ite fits4 (.seq pass4one (.set .i64 11 (c64 4))) .skip,
   .for_ 10 (c64 0) (c64 16) (c64 1)
     (.ite fits4 (.seq pass4 (.set .i64 11 (shl (v64 11) 2))) .skip),
   .ite (.cmp .ult (v64 11) (v64 1)) pass2 .skip]

/-- The program with element map `elt` and start value `bias`. -/
def walshK (elt bias : Exp .i32) : K where
  name := "k1_walsh_hadamard"
  params := [.bytes]
  body := .alloc 1 (lshr (v64 0) 1)
    (block (.set .i64 1 (lshr (v64 0) 3) :: unpack elt :: (transform ++ [repack bias])))
  out := .buf (v64 0)

/-- The benchmark: element map `x`, start value `0`. -/
def walsh : K := walshK (v32 0) (.lit 0)

def callerK (elt bias : Exp .i32) : K :=
  { walshK elt bias with out := .into (v64 0) }

end LeanNative.Loop.Walsh
