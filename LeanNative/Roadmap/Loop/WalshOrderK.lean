import LeanNative.Roadmap.Loop.WalshLaneK

/-!
# The Walsh transform in an order that is kind to the caches

The input is `m = n / 16` vectors of 16 words, `m = B * r` with `B = 2 ^ lb`. A transform of size `m` is two passes.

1. `passA`: the columns `v, v + B, v + 2 * B, …` of `r` vectors, for `g = 2 ^ lg` adjacent `v` at a time. They are
   gathered from the slots into a small buffer, transformed there, and stored as 4-byte words in the lower half of the
   output.
2. `passB`: the blocks of `B` adjacent vectors, from the last to the first. A block is transformed in place; then the
   16 lanes of each vector are transformed and written as slots, from the last vector to the first. The slots of a
   vector are at twice its place, so nothing that is still needed is overwritten.

Variables: 1 `r`, 11 distance `h`, 12 start of a group, 13 offset in it, 14 number of vectors to transform, 17 first
column, 18 row, 19 column or vector, 20 block, 21 first vector of the area.
-/

namespace LeanNative.Loop.WalshO
open LeanNative.Backend.TargetIR LeanNative.Loop LeanNative.Loop.E3
open LeanNative.Loop.WalshP (addv subv laneStep)

/-- The place of vector `i` of the area that starts at vector `q 21`. -/
def at_ (i : Q) : Q := (q 21 + i) * c 64
def ldv (b v : Nat) (i : Q) : Stmt := .vload 16 .i32 v (.priv b) (at_ i)
def stv (b : Nat) (i : Q) (e : W16) : Stmt := .vstore 16 .i32 b (at_ i) e

/-- Radix-4 butterfly on the vectors `x, y, z, t` of buffer `b`. -/
def but4 (b : Nat) (x y z t : Q) : List Stmt :=
  [ldv b 0 x, ldv b 1 y, ldv b 2 z, ldv b 3 t,
   .vset 16 .i32 4 (addv 0 1), .vset 16 .i32 5 (subv 0 1), .vset 16 .i32 6 (addv 2 3), .vset 16 .i32 7 (subv 2 3),
   stv b x (addv 4 6), stv b y (addv 5 7), stv b z (subv 4 6), stv b t (subv 5 7)]
def but2 (b : Nat) (x y : Q) : List Stmt :=
  [ldv b 0 x, ldv b 1 y, stv b x (addv 0 1), stv b y (subv 0 1)]

/-- `d := a + b`, or `a - b`: the target, whether it is a difference, and the two registers. -/
abbrev Op := Nat × Bool × Nat × Nat
def Op.exp (o : Op) : W16 := if o.2.1 then subv o.2.2.1 o.2.2.2 else addv o.2.2.1 o.2.2.2
/-- Radix 8 on registers `0, …, 7`: a level of radix 2 and a level of radix 2 to registers `8, …, 23`. -/
def ops8 : List Op :=
  [(8, false, 0, 1), (9, true, 0, 1), (10, false, 2, 3), (11, true, 2, 3), (12, false, 4, 5), (13, true, 4, 5),
   (14, false, 6, 7), (15, true, 6, 7), (16, false, 8, 10), (17, false, 9, 11), (18, true, 8, 10), (19, true, 9, 11),
   (20, false, 12, 14), (21, false, 13, 15), (22, true, 12, 14), (23, true, 13, 15)]
/-- The third level: the first number is the vector of the group that is written. -/
def outs8 : List Op :=
  [(0, false, 16, 20), (1, false, 17, 21), (2, false, 18, 22), (3, false, 19, 23),
   (4, true, 16, 20), (5, true, 17, 21), (6, true, 18, 22), (7, true, 19, 23)]
/-- Radix-8 butterfly on the vectors `p 0, …, p 7`. -/
def but8 (b : Nat) (p : Nat → Q) : List Stmt :=
  (List.range 8).map (fun i => ldv b i (p i)) ++ (ops8.map (fun o => .vset 16 .i32 o.1 o.exp) ++
    outs8.map fun o => stv b (p o.1) o.exp)

/-- One pass at distance `h`. -/
def pass8 (b : Nat) (h : Q) : Stmt := .for_ 12 (c 0) (q 14) (h * c 8) (.for_ 13 (c 0) h (c 1)
  (block (but8 b fun i => q 12 + h * c i + q 13)))
def pass4 (b : Nat) (h : Q) : Stmt := .for_ 12 (c 0) (q 14) (h * c 4) (.for_ 13 (c 0) h (c 1)
  (block (but4 b (q 12 + q 13) (q 12 + h + q 13) (q 12 + h * c 2 + q 13) (q 12 + h * c 3 + q 13))))
def pass2 (b : Nat) (h : Q) : Stmt := .for_ 12 (c 0) (q 14) (h * c 2) (.for_ 13 (c 0) h (c 1)
  (block (but2 b (q 12 + q 13) (q 12 + h + q 13))))

def round8 (b : Nat) : Stmt :=
  .ite (.cmp .ule (q 11 * c 8) (q 14)) (.seq (pass8 b (q 11)) (.set .i64 11 (q 11 * c 8))) .skip
def round4 (b : Nat) : Stmt :=
  .ite (.cmp .ule (q 11 * c 4) (q 14)) (.seq (pass4 b (q 11)) (.set .i64 11 (q 11 * c 4))) .skip

/-- Transform the `g` columns of the `q 14` vectors. The distance of the first pass is a constant. -/
def groups (b g : Nat) : List Stmt :=
  [.set .i64 11 (c g),
   .ite (.cmp .ule (c (g * 8)) (q 14)) (.seq (pass8 b (c g)) (.set .i64 11 (c (g * 8)))) .skip,
   .for_ 10 (c 0) (c 11) (c 1) (round8 b),
   round4 b,
   .ite (.cmp .ult (q 11) (q 14)) (pass2 b (q 11)) .skip]

/-- `body` for each row `q 18` and each of `g` columns `q 19`. -/
def each (g : Nat) (body : List Stmt) : Stmt :=
  .for_ 18 (c 0) (q 1) (c 1) (.for_ 19 (c 0) (c g) (c 1) (block body))
/-- The vector in the input, and in the small buffer. -/
def far (B : Nat) : Q := q 17 + q 19 + q 18 * c B
def near (g : Nat) : Q := q 18 * c g + q 19

def gather (B g : Nat) : Stmt :=
  each g (slots16 0 (far B * c 128) 50 ++ [.vstore 16 .i32 1 (near g * c 64) (unbox16 50)])
def scatter (B g : Nat) : Stmt :=
  each g [.vload 16 .i32 50 (.priv 1) (near g * c 64), .vstore 16 .i32 0 (far B * c 64) (w 50)]

def passA (B g : Nat) : Stmt :=
  .for_ 17 (c 0) (c B) (c g) (.seq (gather B g) (.seq (block (groups 1 g)) (scatter B g)))

/-- Vector `B - 1 - q 19` of the block: its lanes, and its slots. -/
def finish (B : Nat) : Stmt := .for_ 19 (c 0) (c B) (c 1) (block ([ldv 0 0 (c (B - 1) - q 19)] ++
  ([1, 2, 4, 8].flatMap laneStep ++
  [.vstore 16 .i32 0 ((q 21 + (c (B - 1) - q 19)) * c 128) (box8 0 0),
   .vstore 16 .i32 0 ((q 21 + (c (B - 1) - q 19)) * c 128 + c 64) (box8 0 8)])))

def passB (B : Nat) : Stmt := .for_ 20 (c 0) (q 1) (c 1)
  (.seq (.set .i64 21 ((q 1 - c 1 - q 20) * c B)) (.seq (block (groups 0 1)) (finish B)))

/-- The two passes; the small buffer has `r * g` vectors. -/
def twoPass (lb lg : Nat) : Stmt :=
  .seq (.set .i64 1 (q 0 >>> c (7 + lb))) (.alloc 1 (q 1 * c (2 ^ lg * 64)) (block [
    .set .i64 21 (c 0), .set .i64 14 (q 1 * c (2 ^ lg)), passA (2 ^ lb) (2 ^ lg),
    .set .i64 14 (c (2 ^ lb)), passB (2 ^ lb)]))

/-- From this number of bytes on (2^12 elements) the kernel uses the two passes: measured. `orderK_correct` needs only
that a whole block of 2^8 vectors fits. -/
def switchBytes : Nat := 2 ^ 15
/-- From this number of bytes on (2^20 elements) a block has 2^10 vectors: measured, and at least 2^17 for the proof. -/
def bigBytes : Nat := 2 ^ 23

/-- The sequential kernel of the benchmark: blocks of 2^8 or 2^10 vectors, 16 columns at a time; the old order for
small sizes. -/
def orderK : K :=
  { Walsh.callerK (.var 0) (.lit 0) with
    body := .ite (.cmp .ule (c switchBytes) (q 0))
      (.ite (.cmp .ule (c bigBytes) (q 0)) (twoPass 10 4) (twoPass 8 4)) (Walsh.callerK (.var 0) (.lit 0)).body }

end LeanNative.Loop.WalshO
