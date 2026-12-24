import LeanNative.Roadmap.Loop.MatmulK
import LeanNative.Roadmap.Loop.PipeCode

/-!
# The matrix product on several threads

Four parallel loops, whose rounds write slices of a constant size, for `n` a multiple of 128:

1. `packB`: `b` in panels of 32 columns, 4-byte words. Round `p * n + k` writes row `k` of panel `p`.
2. `packA`: `a` in strips of 8 rows. Round `q * n + k` writes column `k` of strip `q`.
3. `tiles`: the product in blocks of 128 × 128 words. Round `g * (n / 128) + h` writes the rows from `128 * h` and
   the columns from `128 * g` on, by tiles of 8 × 32 sums and at most 256 values of `k` at a time.
4. `boxes`: the product as slots. Round `i * (n / 32) + p` writes 32 slots of row `i`.

The number of rounds does not depend on the number of threads. Other `n` go to `matmulK`.
-/

namespace LeanNative.Loop.E3
open LeanNative.Backend.TargetIR LeanNative.Loop

def dv (a b : Q) : Q := .bin .udiv a b
def md (a b : Q) : Q := .bin .urem a b
local infixl:70 " // " => dv
local infixl:70 " %% " => md

def packBS : Stmt := block ([.set .i64 14 (q 5 // q 0), .set .i64 15 (q 5 %% q 0)] ++
  (List.range 2).flatMap fun h =>
    slots16 2 ((q 15 * q 0 + q 14 * c 32 + c (16 * h)) * c 8) (50 + 2 * h) ++
      [.vstore 16 .i32 0 (q 5 * c 128 + c (64 * h)) (unbox16 (50 + 2 * h))])

def packBP : Par where
  name := "lean_native_matmul_b"
  params := [.word .i64, .bytes, .bytes]
  count := (q 0 // c 32) * q 0
  elem := packBS
  kind := .slices 128

def packAS : Stmt := block ([.set .i64 14 (q 6 // q 0), .set .i64 15 (q 6 %% q 0)] ++
  (List.range 8).flatMap fun y =>
    [.load .i64 19 (.inp 1) (((q 14 * c 8 + c y) * q 0 + q 15) * c 8),
     .store .i32 0 (q 6 * c 32 + c (4 * y)) unbox1])

def packAP : Par where
  name := "lean_native_matmul_a"
  params := [.word .i64, .bytes, .bytes, .bytes]
  count := (q 0 // c 8) * q 0
  elem := packAS
  kind := .slices 32

/-- The vector for columns `16 h, …, 16 h + 15` of row `y` of a tile. -/
def accP (y h : Nat) : Nat := 100 + y * 2 + h
def cellP (y h : Nat) : Q := q 7 * c 65536 + (q 18 * c 4096 + q 17 * c 128 + c (y * 512 + 64 * h))
def loadP : List Stmt := (List.range 8).flatMap fun y => (List.range 2).flatMap fun h =>
  [.vload 16 .i32 (accP y h) (.priv 0) (cellP y h)]
def rowP (y : Nat) : List Stmt :=
  [.load .i32 40 (.inp 4) (q 32 + q 15 * c 32 + c (4 * y)), .vset 16 .i32 59 (.splat (.var 40))] ++
    (List.range 2).flatMap fun h =>
      [.vset 16 .i32 (accP y h) (.bin .add (w (accP y h)) (.bin .mul (w (60 + h)) (w 59)))]
def stepP : List Stmt :=
  ((List.range 2).flatMap fun h => [.vload 16 .i32 (60 + h) (.inp 3) (q 33 + q 15 * c 128 + c (64 * h))]) ++
    (List.range 8).flatMap rowP
def storeP : List Stmt := (List.range 8).flatMap fun y => (List.range 2).flatMap fun h =>
  [.vstore 16 .i32 0 (cellP y h) (w (accP y h))]
def tileP : List Stmt :=
  [.set .i64 33 (((q 14 * c 4 + q 17) * q 0 + q 12) * c 128), .set .i64 32 (((q 16 * c 16 + q 18) * q 0 + q 12) * c 32)] ++
    (loadP ++ (for' 15 (c 0) (q 13) 1 stepP :: storeP))

def tilesS : Stmt := block [.set .i64 14 (q 7 // (q 0 // c 128)), .set .i64 16 (q 7 %% (q 0 // c 128)),
  for' 12 (c 0) (q 0) 256 [.set .i64 13 (minQ (c 256) (q 0 - q 12)),
    for' 17 (c 0) (c 4) 1 [for' 18 (c 0) (c 16) 1 tileP]]]

def tilesP : Par where
  name := "lean_native_matmul_c"
  params := [.word .i64, .bytes, .bytes, .bytes, .bytes]
  count := (q 0 // c 128) * (q 0 // c 128)
  elem := tilesS
  kind := .slices 65536

def boxesS : Stmt := block ([.set .i64 14 (q 8 // (q 0 // c 32)), .set .i64 15 (q 8 %% (q 0 // c 32)),
    .set .i64 30 (((q 15 // c 4) * (q 0 // c 128) + q 14 // c 128) * c 65536 + (q 14 %% c 128) * c 512 + (q 15 %% c 4) * c 128)] ++
  (List.range 2).flatMap fun h =>
    [.vload 16 .i32 58 (.inp 5) (q 30 + c (64 * h)),
     .vstore 16 .i32 0 (q 8 * c 256 + c (128 * h)) (box8 58 0),
     .vstore 16 .i32 0 (q 8 * c 256 + c (128 * h + 64)) (box8 58 8)])

def boxesP : Par where
  name := "lean_native_matmul_d"
  params := [.word .i64, .bytes, .bytes, .bytes, .bytes, .bytes]
  count := q 0 * (q 0 // c 32)
  elem := boxesS
  kind := .slices 256

/-- Threads are used above this size; no theorem depends on it. Measured with the finished program: 2 threads win from
2560 on (2048 is even), 4 and 8 threads from 2048 on (1536 is even). -/
def matmulPays (W : Nat) : Nat := if W < 4 then 2559 else 2047

def matmulS : PipeStage where
  name := "lean_native_matmul_s"
  whole := matmulK
  go W := .bin .and_ (.cmp .ult (c (matmulPays W)) (q 0))
    (.bin .and_ (.cmp .eq (q 0 %% c 128) (c 0)) (.cmp .ult (q 0) (c (2 ^ 20))))
  lets := [packBP, packAP, tilesP]
  last := boxesP

#guard [packBP, packAP, tilesP, boxesP].map (·.indep) == [true, true, true, true]
#guard [1, 2, 3, 4, 8, 16].all fun W => matmulS.placed W (matmulS.module W)

end LeanNative.Loop.E3
