import LeanNative.Roadmap.Loop.CompactPred

/-!
# `compactK name p`: the numbers that pass a test, as an `Array UInt32`

The input is the payload of a `ByteArray`, 4 bytes for each number. The caller's buffer is a Lean array object
without its first 8 bytes: word 0 is its size, word 1 its capacity, then the slots. With `n` numbers the
capacity is `n`, so the numbers are not counted in advance; the slots behind the last kept number are never
written on purpose, but a block of 16 may leave words there.

64-bit variables: 0 size in bytes, 1 end of the whole blocks, 2 position, 3 next free byte of the buffer,
5 end of the numbers. 32-bit variable 0 a number, or the count of a block.
Vectors: `i32` 0 numbers, 1 kept numbers, 2 and 3 the low and high halves of the slots, 4 count; `i1` 0 mask.
-/

namespace LeanNative.Loop.Compact

open LeanNative.Backend.TargetIR LeanNative.Loop LeanNative.Loop.E3
open Pred (M16 V16)

def d32 (n : Nat) : V16 := .splat (.lit (BitVec.ofNat 32 n))
def u (i : Nat) : V16 := .var i
def mk0 : M16 := .var 0

/-- Lanes `0, 1, …` (or `8, 9, …`) of both operands in turn. -/
def zipMask (h : Nat) : List Nat := (List.range 8).flatMap fun i => [h + i, 16 + h + i]
/-- Lanes from `k` on. -/
def from_ (k : Nat) : List Nat := (List.range 16).map fun i => (i + k) % 16

/-- The number of kept lanes, in 32-bit variable 0. -/
def count16 : List Stmt :=
  [.vset 16 .i32 4 (.sel (w' := .i1) .ne mk0 (.splat (.lit 0#1)) (d32 1) (d32 0)),
   .vset 16 .i32 4 (.bin .add (u 4) (.shuffle (from_ 8) (u 4) (u 4))),
   .vset 16 .i32 4 (.bin .add (u 4) (.shuffle (from_ 4) (u 4) (u 4))),
   .vset 16 .i32 4 (.bin .add (u 4) (.shuffle (from_ 2) (u 4) (u 4))),
   .vset 16 .i32 4 (.bin .add (u 4) (.shuffle (from_ 1) (u 4) (u 4))),
   .lane 16 .i32 0 (u 4) 0]

def pack16 (p : Pred) : List Stmt :=
  [.vload 16 .i32 0 (.inp 0) (q 2),
   .vset 16 .i1 0 (p.vec (u 0)),
   .vset 16 .i32 1 (.compress mk0 (u 0)),
   .vset 16 .i32 2 (.bin .or_ (.bin .shl (u 1) (d32 1)) (d32 1)),
   .vset 16 .i32 3 (.bin .lshr (u 1) (d32 31)),
   .vstore 16 .i32 0 (q 3) (.shuffle (zipMask 0) (u 2) (u 3)),
   .vstore 16 .i32 0 (q 3 + c 64) (.shuffle (zipMask 8) (u 2) (u 3))]

def next (e : Exp .i64) : Stmt := .set .i64 3 (q 3 + .bin .mul e (c 8))

def sixteen (p : Pred) : Stmt :=
  .seq (block (pack16 p)) (.seq (block count16) (next (.conv false .i64 (.var 0 : Exp .i32))))

def one (p : Pred) : Stmt :=
  .seq (.load .i32 0 (.inp 0) (q 2))
    (.seq (.store .i64 0 (q 3) (.bin .add (.bin .shl (.conv false .i64 (.var 0 : Exp .i32)) (c 1)) (c 1)))
      (next (.conv false .i64 (p.scalar (.var 0)))))

def compactBody (p : Pred) : Stmt :=
  .seq (.set .i64 1 (.bin .mul (.bin .udiv (q 0) (c 64)) (c 64)))
  (.seq (.set .i64 5 (.bin .mul (.bin .udiv (q 0) (c 4)) (c 4)))
  (.seq (.store .i64 0 (c 8) (.bin .udiv (q 0) (c 4)))
  (.seq (.set .i64 3 (c 16))
  (.seq (.for_ 2 (c 0) (q 1) (c 64) (sixteen p))
  (.seq (.for_ 2 (q 1) (q 5) (c 4) (one p))
    (.store .i64 0 (c 0) (.bin .udiv (q 3 - c 16) (c 8))))))))

/-- The program, for a buffer of `16 + 8 * (size / 4)` bytes. Its name is a parameter: a module may filter with
several tests. -/
def compactK (name : String) (p : Pred) : K where
  name := name
  params := [.bytes]
  body := compactBody p
  out := .into (c 16 + c 8 * .bin .udiv (q 0) (c 4))

end LeanNative.Loop.Compact
