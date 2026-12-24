import LeanNative.Roadmap.Loop.MaxSubLanes
import LeanNative.Roadmap.Loop.StageCode

/-!
# `maxlanesK` on several threads

A round is one chunk of 130048 elements. It runs the lanes of `maxlanesK`, but from an empty state, and its
result is the summary of the chunk: sum, best prefix, best suffix, best part. Summaries of neighbours join.

Parameters: 0 size in bytes, 1 elements. 64-bit variables of a round, besides those of the lanes (26-28, 30, 31):
4 the index, 20-23 the summary, 24 a slot, 25 its element, 29 counter of the scalar loop. The lane loop keeps
its variables; only the scalar parts differ from `maxlanesK`.
-/

namespace LeanNative.Loop.MaxSub

open LeanNative.Backend.TargetIR LeanNative.Loop.Demo
local notation "c64" => LeanNative.Loop.Demo.c64

/-- Append segment `g` to the summary. -/
def joinP (g : Nat) : Stmt :=
  block [.lane 16 .i32 1 (w32 0) (laneOf g), .lane 16 .i32 2 (w32 1) (laneOf g),
    .lane 16 .i32 3 (w32 2) (laneOf g), .lane 16 .i32 4 (w32 3) (laneOf g),
    set 23 (smax (smax (v64 23) (wide 4)) (v64 22 + wide 2)), set 22 (smax (wide 3) (v64 22 + wide 1)),
    set 21 (smax (v64 21) (v64 20 + wide 2)), set 20 (v64 20 + wide 1)]

/-- Append the element in slot 24. -/
def scanP : Stmt :=
  block [set 25 (.conv true .i64 (.conv false .i32 (.bin .lshr (v64 24) (c64 1)))),
    set 20 (v64 20 + v64 25), set 21 (smax (v64 21) (v64 20)), set 22 (smax (c64 0) (v64 22 + v64 25)),
    set 23 (smax (v64 23) (v64 22))]

def stepP : Stmt := .seq (.load .i64 24 (.inp 0) (.bin .shl (v64 29) (c64 3))) scanP

def joinsP : Stmt :=
  .seq (block ((List.range 16).map joinP)) (set 28 (v64 31 + .bin .shl (v64 26) (c64 4)))

def freshP : Stmt :=
  block [set 31 (v64 4 * c64 130048), set 20 (c64 0), set 21 (c64 0), set 22 (c64 0), set 23 (c64 0)]

def chunkP : Stmt :=
  .seq freshP (.seq (.seq bounds (.seq clear (.seq lanes bits))) (.seq
    (.ite (.cmp .ult (v32 0) (.lit (BitVec.ofNat 32 (2 ^ 18)))) joinsP .skip)
    (.for_ 29 (v64 28) (v64 30) (c64 1) stepP)))

def smJoin : List (Exp .i64) :=
  [v64 5 + v64 9, smax (v64 6) (v64 5 + v64 10), smax (v64 11) (v64 7 + v64 9),
    smax (smax (v64 8) (v64 12)) (v64 7 + v64 10)]

def chunksP : Par where
  name := "k1p_max_subarray_chunks"
  params := [.bytes, .word .i64]
  count := .bin .udiv (v64 1 + c64 130047) (c64 130048)
  elem := chunkP
  kind := .reduce [0, 0, 0, 0] [v64 20, v64 21, v64 22, v64 23] smJoin

/-- The number of elements. -/
def sizeK : K where
  name := "k1_max_subarray_size"
  params := [.bytes]
  body := set 1 (.bin .lshr (v64 0) (c64 3))
  out := .word .i64 (v64 1)

/-- The answer from the summary of all elements: the best part. -/
def bestK : K where
  name := "k1_max_subarray_best"
  params := [.bytes, .word .i64, .bytes]
  body := .load .i64 5 (.inp 2) (c64 24)
  out := .word .i64 (v64 5)

/-- The number of elements from which `W` threads are used, measured on one machine: memory limits this kernel, and
two threads were not faster up to `2 ^ 23` elements. No theorem depends on it. -/
def payFrom (W : Nat) : Nat := if W < 4 then 16777216 else 8388608

def maxsubS : Stage where
  name := "k1s_max_subarray"
  whole := maxlanesK
  pre := sizeK
  par := chunksP
  go W := .cmp .ule (c64 (payFrom W)) (v64 1)
  post := bestK

#guard sizeK.check && bestK.check && chunksP.indep && chunksP.ok 1 && chunksP.ok 8 && chunksP.ok 64
#guard [2, 4, 8, 16].all fun W => maxsubS.placed W (maxsubS.module W)

end LeanNative.Loop.MaxSub
