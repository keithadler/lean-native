import LeanNative.Roadmap.Loop.KNotation

/-!
# Matrix product of `Array UInt32`, as a `K`

`matmulK n a b`: the product of two row-major `n × n` matrices, by the usual blocked algorithm: `b` is
packed into panels of 48 columns (private buffer 1), a block of at most 96 × 256 words of `a` is copied
(buffer 2), and a tile of 6 × 48 sums is held in 18 vectors. Buffer 3 is the result in 4-byte words, with
rows and columns rounded up to whole tiles; at the end it is written as slots into the caller's buffer.

Variables: 0 `n`, 10 columns and 11 rows after rounding, 12 first `k` of the block, 13 its length,
14 `j`, 15 `k`, 16 first row of the block, 17 `i`, 18 column, 20 last row, 22 stride of the packed data.
-/

namespace LeanNative.Loop.E3
open LeanNative.Backend.TargetIR LeanNative.Loop

abbrev W16 := VExp 16 .i32
def w (i : Nat) : W16 := .var i
def wc (n : Nat) : W16 := .splat (.lit (BitVec.ofNat 32 n))
def minQ (a b : Q) : Q := .sel (.cmp .ult a b) a b
def for' (x : Nat) (lo hi : Q) (step : Nat) (ss : List Stmt) : Stmt := .for_ x lo hi (c step) (block ss)

/-- 16 slots of input `inp` from byte `off` on, in vectors `t` and `t + 1`. -/
def slots16 (inp : Nat) (off : Q) (t : Nat) : List Stmt :=
  [.vload 16 .i32 t (.inp inp) off, .vload 16 .i32 (t + 1) (.inp inp) (off + c 64)]
/-- The 16 numbers in them. -/
def unbox16 (t : Nat) : W16 :=
  .bin .or_ (.bin .lshr (.shuffle ((List.range 16).map (2 * ·)) (w t) (w (t + 1))) (wc 1))
    (.bin .shl (.shuffle ((List.range 16).map (2 * · + 1)) (w t) (w (t + 1))) (wc 31))
/-- The low and the high halves of the slots of the numbers in vector `x`. -/
def lo16 (x : Nat) : W16 := .bin .or_ (.bin .shl (w x) (wc 1)) (wc 1)
def hi16 (x : Nat) : W16 := .bin .lshr (w x) (wc 31)
/-- Slots `s, …, s + 7` of the numbers in vector `x`. -/
def box8 (x s : Nat) : W16 :=
  .shuffle ((List.range 16).map fun i => s + i / 2 + 16 * (i % 2)) (lo16 x) (hi16 x)
def unbox1 : Exp .i32 := .conv false .i32 (q 19 >>> c 1)

/-! ## Packing -/

def packbRow : List Stmt := (List.range 3).flatMap fun h =>
  slots16 2 (((q 12 + q 15) * q 0 + q 14 + c (16 * h)) * c 8) (50 + 2 * h) ++
    [.vstore 16 .i32 1 ((q 14 * q 22 + q 15 * c 48 + c (16 * h)) * c 4) (unbox16 (50 + 2 * h))]
def packbRest : List Stmt := [for' 18 (q 14) (q 0) 1
  [.load .i64 19 (.inp 2) (((q 12 + q 15) * q 0 + q 18) * c 8),
   .store .i32 1 ((q 14 * q 22 + q 15 * c 48 + (q 18 - q 14)) * c 4) unbox1]]
def packb : Stmt := for' 14 (c 0) (q 10) 48
  [.ite (.cmp .ule (q 14 + c 48) (q 0)) (for' 15 (c 0) (q 13) 1 packbRow) (for' 15 (c 0) (q 13) 1 packbRest)]

def packaVec : List Stmt := slots16 1 ((q 17 * q 0 + q 12 + q 15) * c 8) 50 ++
  [.vstore 16 .i32 2 (q 21 + q 15 * c 4) (unbox16 50)]
def packaRest : List Stmt := [.load .i64 19 (.inp 1) ((q 17 * q 0 + q 12 + q 15) * c 8),
  .store .i32 2 (q 21 + q 15 * c 4) unbox1]
def packa : Stmt := for' 17 (q 16) (q 20) 1
  [.set .i64 21 ((q 17 - q 16) * q 22 * c 4), .set .i64 23 (q 13 - .bin .urem (q 13) (c 16)),
   for' 15 (c 0) (q 23) 16 packaVec, for' 15 (q 23) (q 13) 1 packaRest]

/-! ## One tile -/

/-- The vector for columns `16 h, …, 16 h + 15` of row `i`. -/
def acc (i h : Nat) : Nat := 100 + i * 3 + h
def cell (i h : Nat) : Q := q 30 + c i * q 31 + c (64 * h)
def tileLoad : List Stmt := (List.range 6).flatMap fun i => (List.range 3).flatMap fun h =>
  [.vload 16 .i32 (acc i h) (.priv 3) (cell i h)]
def tileRow (i : Nat) : List Stmt :=
  [.load .i32 40 (.priv 2) (q 32 + q 15 * c 4 + c i * q 35), .vset 16 .i32 59 (.splat (.var 40))] ++
    (List.range 3).flatMap fun h =>
      [.vset 16 .i32 (acc i h) (.bin .add (w (acc i h)) (.bin .mul (w (60 + h)) (w 59)))]
def tileStep : List Stmt :=
  ((List.range 3).flatMap fun h =>
    [.vload 16 .i32 (60 + h) (.priv 1) (q 33 + q 15 * c 192 + c (64 * h))]) ++
  (List.range 6).flatMap tileRow
def tileStore : List Stmt := (List.range 6).flatMap fun i => (List.range 3).flatMap fun h =>
  [.vstore 16 .i32 3 (cell i h) (w (acc i h))]
def tileSet : List Stmt :=
  [.set .i64 30 ((q 17 * q 10 + q 14) * c 4), .set .i64 31 (q 10 * c 4),
   .set .i64 32 ((q 17 - q 16) * q 22 * c 4), .set .i64 35 (q 22 * c 4), .set .i64 33 (q 14 * q 22 * c 4)]
def tile : List Stmt := tileSet ++ (tileLoad ++ (for' 15 (c 0) (q 13) 1 tileStep :: tileStore))

/-! ## The whole -/

def mulK : Stmt := for' 12 (c 0) (q 0) 256
  [.set .i64 13 (minQ (c 256) (q 0 - q 12)), packb,
   for' 16 (c 0) (q 0) 96 [.set .i64 20 (minQ (q 16 + c 96) (q 0)), packa,
     for' 14 (c 0) (q 10) 48 [for' 17 (q 16) (q 20) 6 tile]]]

def boxVec : List Stmt := [.vload 16 .i32 58 (.priv 3) ((q 17 * q 10 + q 14) * c 4),
  .vstore 16 .i32 0 ((q 17 * q 0 + q 14) * c 8) (box8 58 0),
  .vstore 16 .i32 0 ((q 17 * q 0 + q 14) * c 8 + c 64) (box8 58 8)]
def boxRest : List Stmt := [.load .i32 41 (.priv 3) ((q 17 * q 10 + q 14) * c 4),
  .store .i64 0 ((q 17 * q 0 + q 14) * c 8) (.conv false .i64 (.var (w := .i32) 41) * c 2 + c 1)]
def boxK : Stmt := for' 17 (c 0) (q 0) 1
  [.set .i64 34 (q 0 - .bin .urem (q 0) (c 16)),
   for' 14 (c 0) (q 34) 16 boxVec, for' 14 (q 34) (q 0) 1 boxRest]

def matmulK : K where
  name := "lean_native_matmul"
  params := [.word .i64, .bytes, .bytes]
  out := .into (q 0 * q 0 * c 8)
  body := block [
    .set .i64 10 (.bin .udiv (q 0 + c 47) (c 48) * c 48), .set .i64 11 (.bin .udiv (q 0 + c 5) (c 6) * c 6),
    .set .i64 22 (minQ (c 256) (q 10)),
    .alloc 1 (q 10 * q 22 * c 4) <| .alloc 2 (minQ (q 11) (c 96) * q 22 * c 4) <|
      .alloc 3 (q 11 * q 10 * c 4) <| block [mulK, boxK]]

end LeanNative.Loop.E3
