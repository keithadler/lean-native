import LeanNative.Roadmap.Loop.MatmulK
import LeanNative.Roadmap.Loop.PipeCode
import LeanNative.Driver.WalshGuard

/-!
# The Walsh transform on several threads

The input is `m = n / 16` vectors of 16 words. A transform of size `m = r₁ * r₂` is two passes: groups of `r`
vectors that are `m / r` apart are gathered, and each group is transformed. So there are two parallel loops, whose
rounds make 4096 vectors, that is `4096 / r` groups:

1. `passA`: from the slots, `r = m / 256`. The result is 4-byte words.
2. `passB`: from the first result, `r = 256`. The transform is made in the lower half of the slice; then the
   16 lanes of each vector are transformed and written as slots, from the last vector to the first.

`r` is at most 4096, so `2^16 ≤ n ≤ 2^24`. Other `n` go to the sequential kernel.

Variables: 11 distance `h`, 12 start of a group, 13 offset in it, 14 `r`, 15 groups in a round, 16 `m / r`,
17 first group of the round, 18 `j`, 19 `i`.
-/

namespace LeanNative.Loop.WalshP
open LeanNative.Backend.TargetIR LeanNative.Loop LeanNative.Loop.E3

/-- Vector `i` of the slice of round `q x`, whose slices have `t` bytes. -/
def at_ (x t : Nat) (i : Q) : Q := q x * c t + (i &&& c 4095) * c 64
def ldv (x t v : Nat) (i : Q) : Stmt := .vload 16 .i32 v (.priv 0) (at_ x t i)
def stv (x t : Nat) (i : Q) (e : W16) : Stmt := .vstore 16 .i32 0 (at_ x t i) e
def addv (a b : Nat) : W16 := .bin .add (w a) (w b)
def subv (a b : Nat) : W16 := .bin .sub (w a) (w b)

/-- Radix-4 butterfly on the vectors `a, b, c, d`. -/
def but4 (x t : Nat) (a b c d : Q) : List Stmt :=
  [ldv x t 0 a, ldv x t 1 b, ldv x t 2 c, ldv x t 3 d,
   .vset 16 .i32 4 (addv 0 1), .vset 16 .i32 5 (subv 0 1), .vset 16 .i32 6 (addv 2 3), .vset 16 .i32 7 (subv 2 3),
   stv x t a (addv 4 6), stv x t b (addv 5 7), stv x t c (subv 4 6), stv x t d (subv 5 7)]
def but2 (x t : Nat) (a b : Q) : List Stmt :=
  [ldv x t 0 a, ldv x t 1 b, stv x t a (addv 0 1), stv x t b (subv 0 1)]

def pass4 (x t : Nat) : Stmt := .for_ 12 (c 0) (c 4096) (q 11 * c 4) (.for_ 13 (c 0) (q 11) (c 1)
  (block (but4 x t (q 12 + q 13) (q 12 + q 11 + q 13) (q 12 + q 11 * c 2 + q 13) (q 12 + q 11 * c 3 + q 13))))
def pass2 (x t : Nat) : Stmt := .for_ 12 (c 0) (c 4096) (q 11 * c 2) (.for_ 13 (c 0) (q 11) (c 1)
  (block (but2 x t (q 12 + q 13) (q 12 + q 11 + q 13))))

/-- Transform every group of `q 14` vectors of the slice. -/
def groups (x t : Nat) : List Stmt :=
  [.set .i64 11 (c 1),
   .for_ 10 (c 0) (c 8) (c 1) (.ite (.cmp .ule (q 11 * c 4) (q 14)) (.seq (pass4 x t) (.set .i64 11 (q 11 * c 4))) .skip),
   .ite (.cmp .ult (q 11) (q 14)) (pass2 x t) .skip]

/-- Vector `i` of group-member `j`; `body` gets the place in the source and writes vector `q 14 * i + j`. -/
def gather (body : List Stmt) : Stmt :=
  .for_ 18 (c 0) (q 14) (c 1) (.for_ 19 (c 0) (q 15) (c 1) (block body))
def src : Q := q 17 + q 19 + q 18 * q 16
def dst : Q := q 14 * q 19 + q 18

def passAS : Stmt := block ([.set .i64 14 (q 0 >>> c 15), .set .i64 15 (.bin .udiv (c 4096) (q 14)), .set .i64 16 (c 256),
    .set .i64 17 (q 3 * q 15),
    gather (slots16 0 (src * c 128) 50 ++ [stv 3 262144 dst (unbox16 50)])] ++ groups 3 262144)

def passA : Par where
  name := "lean_native_walsh_a"
  params := [.bytes]
  count := q 0 >>> c 19
  elem := passAS
  kind := .slices 262144

/-- One step of the transform of the lanes: sums where bit `d` of the lane is 0, differences where it is 1. -/
def laneStep (d : Nat) : List Stmt :=
  [.vset 16 .i32 1 (.shuffle ((List.range 16).map (· ^^^ d)) (w 0) (w 0)),
   .vset 16 .i32 0 (.shuffle ((List.range 16).map fun i => if i &&& d = 0 then i else 16 + i) (addv 0 1) (subv 1 0))]

def finish (x t : Nat) : Stmt := .for_ 19 (c 0) (c 4096) (c 1) (block ([ldv x t 0 (c 4095 - q 19)] ++
  ([1, 2, 4, 8].flatMap laneStep ++
  [.vstore 16 .i32 0 (q x * c t + ((c 4095 - q 19) &&& c 4095) * c 128) (box8 0 0),
   .vstore 16 .i32 0 (q x * c t + (((c 4095 - q 19) &&& c 4095) * c 128 + c 64)) (box8 0 8)])))

def passBS : Stmt := block ([.set .i64 14 (c 256), .set .i64 15 (c 16), .set .i64 16 (q 0 >>> c 15),
    .set .i64 17 (q 4 * q 15),
    gather [.vload 16 .i32 50 (.inp 1) (src * c 64), stv 4 524288 dst (w 50)]] ++ (groups 4 524288 ++ [finish 4 524288]))

def passB : Par where
  name := "lean_native_walsh_b"
  params := [.bytes, .bytes]
  count := q 0 >>> c 19
  elem := passBS
  kind := .slices 524288

/-- Threads are used from this number of bytes on, 2^22 or 2^21 elements: measured, no theorem depends on it. -/
def walshPays (W : Nat) : Nat := if W < 4 then 2 ^ 25 else 2 ^ 24

def walshS : PipeStage where
  name := "lean_native_walsh_s"
  whole := LoopABI.plain
  go W := .bin .and_ (.cmp .ule (c (walshPays W)) (q 0))
    (.bin .and_ (.cmp .ule (c (2 ^ 19)) (q 0)) (.cmp .ule (q 0) (c (2 ^ 27))))
  lets := [passA]
  last := passB

#guard [passA, passB].map (·.indep) == [true, true]
#guard [1, 2, 3, 4, 8, 16].all fun W => walshS.placed W (walshS.module W)

end LeanNative.Loop.WalshP
