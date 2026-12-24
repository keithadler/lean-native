import LeanNative.Roadmap.Loop.DivisorK
import LeanNative.Backend.LLVMAst.PP
/-! Measurement only, no proof: `divisorK` with route R's 32-bit sieve, in the kernel language.
`a`: blocks of 64 candidates, one 32-bit test each, exact 64-bit steps only for blocks with a hit.
`b`: without blocks or branch, exact 32-bit test of every candidate if `m < 2^32`. -/
open LeanNative.Backend.TargetIR LeanNative.Loop LeanNative.Loop.Demo LeanNative.Loop.Divisor
def s32 (x : Nat) (e : Exp .i32) : Stmt := .set .i32 x e
def c3 (n : Nat) : Exp .i32 := .lit (BitVec.ofNat 32 n)
def t32 (a : Exp .i64) : Exp .i32 := .conv false .i32 a
def u64 (a : Exp .i32) : Exp .i64 := .conv false .i64 a
/-- 20 `d`, 21 `x`, 22 error, 23 `m`; three rounds from five bits. -/
def inv32 : List Stmt :=
  [s32 21 (.bin .xor (c3 3 * v32 20) (c3 2)), s32 22 (c3 1 - v32 20 * v32 21),
   s32 21 (v32 21 * (c3 1 + v32 22)), s32 22 (v32 22 * v32 22),
   s32 21 (v32 21 * (c3 1 + v32 22)), s32 22 (v32 22 * v32 22),
   s32 21 (v32 21 * (c3 1 + v32 22))]
def head : List Stmt := [
    set 2 (.bin .and_ (v64 0) (c64 0 - v64 0)), set 1 (.bin .udiv (v64 0) (v64 2)),
    set 3 (c64 0), set 4 (c64 (2 ^ 31)), .for_ 9 (c64 0) (c64 32) (c64 1) rootStep,
    set 12 (lshr (v64 3 + c64 1) 1), s32 23 (t32 (v64 1))]
def out : Out := .word .i64 (v64 5 * (v64 2 + v64 2 - c64 1))
def sieve : Stmt := block (s32 20 (v32 26 + t32 (v64 14) + t32 (v64 14)) :: (inv32 ++
  [s32 25 (.bin .or_ (v32 25) (.sel (.cmp .ule (v32 23 * v32 21) (v32 24)) (c3 1) (c3 0)))]))
def rescan (lo hi : Exp .i64) : Stmt := .for_ 11 lo hi (c64 1) pairStep
def least (a b : Exp .i64) : Exp .i64 := .sel (.cmp .ult a b) a b
def a : K := { name := "k1_divisor_sum", params := [.word .i64], out := out
               body := block (head ++ [.for_ 13 (c64 0) (v64 12) (c64 64) (block [
    set 15 (.bin .udiv (v64 1) (v64 13 + v64 13 + c64 1)),
    s32 24 (t32 (v64 15)), s32 25 (c3 1), s32 26 (t32 (v64 13 + v64 13 + c64 1)),
    .ite (.cmp .ult (v64 15) (c64 (2 ^ 32))) (block [s32 25 (c3 0), .for_ 14 (c64 0) (c64 64) (c64 1) sieve]) .skip,
    .ite (.cmp .eq (v32 25) (c3 0)) .skip (rescan (v64 13) (least (v64 13 + c64 64) (v64 12)))])]) }
def step32 : Stmt := block (s32 20 (t32 (v64 11 + v64 11 + c64 1)) :: (inv32 ++
  [s32 27 (v32 23 * v32 21),
   set 5 (v64 5 + .sel (.cmp .ult (u64 (v32 27) * u64 (v32 20)) (c64 (2 ^ 32)))
     (u64 (v32 20) + .sel (.cmp .eq (v32 27) (v32 20)) (c64 0) (u64 (v32 27))) (c64 0))]))
def b : K := { name := "k1_divisor_sum", params := [.word .i64], out := out
               body := block (head ++ [.ite (.cmp .ult (v64 1) (c64 (2 ^ 32)))
                 (.for_ 11 (c64 0) (v64 12) (c64 1) step32) (rescan (c64 0) (v64 12))]) }
def main (o : List String) : IO Unit := do
  for (n, k) in [("k", divisorK), ("a", a), ("b", b)] do
    IO.FS.writeFile s!"{o.head!}/{n}.ll" (LeanNative.Backend.LLVMAst.PP.ppModule (lowerModule k))
