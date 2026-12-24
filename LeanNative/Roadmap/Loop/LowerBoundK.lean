import LeanNative.Roadmap.Loop.Demos

/-!
# Binary search in sorted keys, as values of `K`

The arguments are payloads of `Array UInt32`: one little-endian 64-bit word `2 * v + 1` per element.
Slots compare like the elements, so nothing is unboxed.

A search keeps a base `b` and a length `n` with `b ≤ answer ≤ b + n`. One round halves `n` and moves
`b` up by the half or not at all. The lengths do not depend on the query, so the number of rounds is
counted once (`levels`), and many searches can run side by side.

* `firstGEK`: one query (a 32-bit word), the index as a 64-bit word.
* `lowerBoundK`: all queries, in batches of 64. Every round is one loop over the batch, without a
  branch and with step 1: LLVM turns it into gathers, and cache misses overlap.

64-bit variables: 0 key bytes, 1 query bytes, 2 number of keys, 3 number of queries, 4 number of
rounds, 5 `n`, 6 half, 7 first query of the batch, 8 round, 9 lane, 10 key slot, 11 lanes in this
batch, 12 query slot, 13 base. Private buffers: 0 output, 1 bases of the batch.
-/

namespace LeanNative.Loop.LowerBound

open LeanNative.Backend.TargetIR LeanNative.Loop.Demo

def set (x : Nat) (e : Exp .i64) : Stmt := .set .i64 x e
def shr (a : Exp .i64) (k : Nat) : Exp .i64 := .bin .lshr a (c64 k)
/-- Byte offset of slot `e`. -/
def at8 (e : Exp .i64) : Exp .i64 := .bin .shl e (c64 3)

/-- One halving; variable 4 counts those that start above 1. -/
def levelStep : Stmt :=
  block [set 4 (v64 4 + .sel (.cmp .ult (c64 1) (v64 5)) (c64 1) (c64 0)), set 5 (v64 5 - shr (v64 5) 1)]

/-- `ceil (log2 n)` for `n` keys, in variable 4. -/
def levels : List Stmt :=
  [set 4 (c64 0), set 5 (v64 2), .for_ 8 (c64 0) (c64 64) (c64 1) levelStep]

/-- The base after a look at the key in variable 10: up by `d` if that key is below the query. -/
def move (d : Exp .i64) : Exp .i64 := v64 13 + .sel (.cmp .ult (v64 10) (v64 12)) d (c64 0)

def probe : Stmt := .load .i64 10 (.inp 0) (at8 (v64 13 + v64 6 - c64 1))
def halve : List Stmt := [set 6 (shr (v64 5) 1), set 5 (v64 5 - v64 6)]

def firstGEK : K where
  name := "k1_first_ge"
  params := [.bytes, .word .i32]
  body := block ([set 2 (shr (v64 0) 3),
    set 12 (.bin .shl (.conv false .i64 (.var (w := .i32) 1)) (c64 1) + c64 1)] ++ levels ++
    [set 5 (v64 2), set 13 (c64 0),
      .for_ 8 (c64 0) (v64 4) (c64 1) (block (halve ++ [probe, set 13 (move (v64 6))])),
      .ite (.cmp .eq (v64 2) (c64 0)) .skip
        (block [.load .i64 10 (.inp 0) (at8 (v64 13)), set 13 (move (c64 1))])])
  out := .word .i64 (v64 13)

/-- Query and base of lane 9. -/
def lane : List Stmt := [.load .i64 12 (.inp 1) (at8 (v64 7 + v64 9)), .load .i64 13 (.priv 1) (at8 (v64 9))]

/-- One round for one lane. -/
def laneStep : Stmt := block (lane ++ [probe, .store .i64 1 (at8 (v64 9)) (move (v64 6))])

/-- The last comparison, and the slot of the answer (as a `UInt32`). -/
def finish : Stmt :=
  block (lane ++ [.load .i64 10 (.inp 0) (at8 (v64 13)),
    .store .i64 0 (at8 (v64 7 + v64 9))
      (.bin .shl (.conv false .i64 (.conv false .i32 (move (c64 1)))) (c64 1) + c64 1)])

def lanes (body : Stmt) : Stmt := .for_ 9 (c64 0) (v64 11) (c64 1) body

def round : Stmt := block (halve ++ [lanes laneStep])

def batch : Stmt :=
  block [set 11 (.sel (.cmp .ult (c64 64) (v64 3 - v64 7)) (c64 64) (v64 3 - v64 7)), set 5 (v64 2),
    lanes (.store .i64 1 (at8 (v64 9)) (c64 0)),
    .for_ 8 (c64 0) (v64 4) (c64 1) round,
    lanes finish]

def lowerBoundK : K where
  name := "k1_lower_bound"
  params := [.bytes, .bytes]
  body := block ([set 2 (shr (v64 0) 3), set 3 (shr (v64 1) 3)] ++ levels ++
    [.alloc 1 (c64 512) (.ite (.cmp .eq (v64 2) (c64 0))
      (.for_ 9 (c64 0) (v64 3) (c64 1) (.store .i64 0 (at8 (v64 9)) (c64 1)))
      (.for_ 7 (c64 0) (v64 3) (c64 64) batch))])
  out := .buf (v64 1)

end LeanNative.Loop.LowerBound
