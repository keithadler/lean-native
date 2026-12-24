import LeanNative.Roadmap.Loop.MaxSubK
import LeanNative.Roadmap.Loop.Ahead

/-!
# `maxlanesK`: the largest contiguous sum with 16 lanes

The payload is cut into chunks of at most 130048 elements. In a chunk, 16 contiguous segments of
equal length advance together, one in each 32-bit lane. A lane keeps the sum of its segment, its best
prefix, its best suffix and its best part, and the bits of all `x + 2 ^ 17`. If those bits show that
every element is in `[-2 ^ 17, 2 ^ 17)`, no lane wrapped around, and the 16 summaries are joined to
the state of the scan. If not, the state stays as it is. In both cases the loop of `maxsubK` does the
elements of the chunk that are left (after a failed test: all of them).

64-bit variables: 0 size in bytes, 1 elements, 2 counter of the scalar loop, 3 best sum, 4 best sum
that ends here, 5 and 9 as in `maxsubK`, 26 length of a segment, 27 position in the segments, 28 first
element for the scalar loop, 30 end of the chunk, 31 start of the chunk. Lane variables: 0 sums,
1 prefixes, 2 suffixes, 3 best parts, 4 bits, 10 and 11 loads, 30-37 elements by segment, 40-47 and
50-57 the transposition, 60-67 elements by position.
-/

namespace LeanNative.Loop.MaxSub

open LeanNative.Backend.TargetIR LeanNative.Loop.Demo

abbrev L16 := VExp 16 .i32

def vs (x : Nat) (e : L16) : Stmt := .vset 16 .i32 x e
def lit16 (n : Nat) : L16 := .splat (.lit (BitVec.ofNat 32 n))

/-- The larger of `x` and 0. `smax` is lowered lane by lane, and clang 23 does not put the lanes together
again; these operations stay vector operations. -/
def relu (x : L16) : L16 :=
  .bin .and_ x (.bin .xor (.bin .ashr x (lit16 31)) (lit16 (2 ^ 32 - 1)))

/-- The larger of `a` and `b`, if `a - b` does not wrap around. -/
def vmax (a b : L16) : L16 := .bin .add b (relu (.bin .sub a b))

/-- Lanes `2 t` and `2 t + 1`: element `t` of `a` and of `b`, for a half `h` of the slots. -/
def halves (h : Nat) : List Nat := (List.range 16).map fun l => l / 2 * 2 + h + l % 2 * 16

/-- The byte offset of the current element of segment `j`. -/
def segOff (j : Nat) : Exp .i64 := .bin .shl (v64 31 + v64 27 + c64 j * v64 26) (c64 3)

/-- Eight elements of segments `j` and `j + 8`, unboxed. -/
def pair (j : Nat) : Stmt :=
  block [.vload 16 .i32 10 (.inp 0) (segOff j), .vload 16 .i32 11 (.inp 0) (segOff (j + 8)),
    vs (30 + j) (.bin .or_ (.bin .lshr (.shuffle (halves 0) (w32 10) (w32 11)) (lit16 1))
      (.bin .shl (.shuffle (halves 1) (w32 10) (w32 11)) (lit16 31)))]

/-- Groups of `g` lanes: the even ones (`o = 0`) or the odd ones (`o = g`) of `a` and `b` in turn. -/
def zipMask (g o : Nat) : List Nat :=
  (List.range 16).map fun l => l / (2 * g) * (2 * g) + o + l % g + l / g % 2 * 16

/-- The first or the second half of `a`, then the same half of `b`. -/
def halfMask (o : Nat) : List Nat := (List.range 16).map fun l => o + l % 8 + l / 8 * 16

/-- `(d, m, a, b)`: lanes `m` of `a` and `b` into `d`. -/
abbrev Shuf := Nat × List Nat × Nat × Nat

def shuf (c : Shuf) : Stmt := vs c.1 (.shuffle c.2.1 (w32 c.2.2.1) (w32 c.2.2.2))

def zip (m : Nat → List Nat) (o src dst i j : Nat) : List Shuf :=
  [(dst + i, m 0, src + i, src + j), (dst + j, m o, src + i, src + j)]

/-- Eight by eight pairs of lanes, transposed. -/
def crossing : List Shuf :=
  zip (zipMask 2) 2 30 40 0 1 ++ zip (zipMask 2) 2 30 40 2 3 ++ zip (zipMask 2) 2 30 40 4 5 ++
  zip (zipMask 2) 2 30 40 6 7 ++ zip (zipMask 4) 4 40 50 0 2 ++ zip (zipMask 4) 4 40 50 1 3 ++
  zip (zipMask 4) 4 40 50 4 6 ++ zip (zipMask 4) 4 40 50 5 7 ++ zip halfMask 8 50 60 0 4 ++
  zip halfMask 8 50 60 1 5 ++ zip halfMask 8 50 60 2 6 ++ zip halfMask 8 50 60 3 7

def transpose : Stmt := block (crossing.map shuf)

/-- One step of the scan in every lane, with the elements in `x`. -/
def laneStep (x : Nat) : Stmt :=
  block [vs 4 (.bin .or_ (w32 4) (.bin .add (w32 x) (lit16 (2 ^ 17)))),
    vs 0 (.bin .add (w32 0) (w32 x)), vs 1 (vmax (w32 1) (w32 0)),
    vs 2 (relu (.bin .add (w32 2) (w32 x))), vs 3 (vmax (w32 3) (w32 2))]

/-- The last `k` of the eight positions from the one in variable 27 on. -/
def roundOf (k : Nat) : Stmt :=
  .seq (block ((List.range 8).map pair)) (.seq transpose
    (block ((List.range k).map fun t => laneStep (60 + (8 - k + t)))))

def clear : Stmt := block ((List.range 5).map fun x => vs x (lit16 0))

def orRot (k : Nat) : Stmt := vs 4 (.bin .or_ (w32 4) (rot k (w32 4)))

/-- The bits of all lanes, in the 32-bit variable 0. -/
def bits : Stmt := block [orRot 8, orRot 4, orRot 2, orRot 1, .lane 16 .i32 0 (w32 4) 0]

/-- The lane of segment `g`. -/
def laneOf (g : Nat) : Nat := 2 * (g % 8) + g / 8

def wide (x : Nat) : Exp .i64 := .conv true .i64 (v32 x)

/-- Append segment `g` to the state of the scan. -/
def join (g : Nat) : Stmt :=
  block [.lane 16 .i32 1 (w32 0) (laneOf g), .lane 16 .i32 2 (w32 1) (laneOf g),
    .lane 16 .i32 3 (w32 2) (laneOf g), .lane 16 .i32 4 (w32 3) (laneOf g),
    set 3 (smax (v64 3) (smax (wide 4) (v64 4 + wide 2))), set 4 (smax (wide 3) (v64 4 + wide 1))]

def joins : Stmt :=
  .seq (block ((List.range 16).map join)) (set 28 (v64 31 + .bin .shl (v64 26) (c64 4)))

/-- The length of a segment, rounded down to a multiple of `2 ^ j`. -/
def down (j : Nat) : Exp .i64 := .bin .shl (.bin .lshr (v64 26) (c64 j)) (c64 j)

/-- `2 ^ j` more positions, if that bit of the length is set. The loads start before them, at positions that are
done, so that they end with the segment. -/
def more (j : Nat) : Stmt :=
  .ite (.cmp .ult (down (j + 1)) (down j)) (.seq (set 27 (down j - c64 8)) (roundOf (2 ^ j))) .skip

def lanes : Stmt := .seq (.for_ 27 (c64 0) (down 3) (c64 8) (roundOf 8)) (.seq (more 2) (.seq (more 1) (more 0)))

/-- The length of a segment, from the length of the chunk: 0 or at least 8. The segments are a little shorter than
possible: at a distance of 2 ^ k elements all 16 would use the same lines of the first cache. -/
def segLen (n : Exp .i64) : Exp .i64 :=
  .sel (.cmp .ult n (c64 128)) (c64 0) (.bin .lshr n (c64 4) - .bin .shl (.bin .lshr n (c64 14)) (c64 3))

/-- The end of the chunk and the length of its segments. -/
def bounds : Stmt :=
  block [set 30 (.sel (.cmp .ult (v64 1) (v64 31 + c64 130048)) (v64 1) (v64 31 + c64 130048)),
    set 26 (segLen (v64 30 - v64 31)),
    set 28 (v64 31)]

def chunk : Stmt :=
  .seq bounds (.seq clear (.seq lanes (.seq bits (.seq
    (.ite (.cmp .ult (v32 0) (.lit (BitVec.ofNat 32 (2 ^ 18)))) joins .skip)
    (.for_ 2 (v64 28) (v64 30) (c64 1) step)))))

def maxlanesPlain : K where
  name := "k1_max_subarray_lanes"
  params := [.bytes]
  body := .seq (set 1 (.bin .lshr (v64 0) (c64 3))) (.for_ 31 (c64 0) (v64 1) (c64 130048) chunk)
  out := .word .i64 (v64 3)

/-- `maxlanesPlain` with prefetches (`K.ahead`). -/
def maxlanesK : K := maxlanesPlain.ahead eightSteps

end LeanNative.Loop.MaxSub
