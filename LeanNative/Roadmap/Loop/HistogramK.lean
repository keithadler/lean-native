import LeanNative.Roadmap.Loop.WalshK

/-!
# `histK`: the number of bytes of each value

The input is the payload of a `ByteArray`. Private buffer 1 holds `T` tables of 256 counters of 32 bits.
Byte `j` of each 8-byte word goes to table `j % T`, so that equal neighbours do not wait for each other's
store. The tables are added at the end, and the 256 sums are written to buffer 0 as slots `2 * v + 1`.

64-bit variables: 0 size, 1 size rounded down to a multiple of 8, 2 position, 3 loaded word, 4 offset.
32-bit variables: 0 counter, 1 sum.
-/

namespace LeanNative.Loop.Hist

open LeanNative.Backend.TargetIR LeanNative.Loop.Demo LeanNative.Loop.Walsh

/-- The byte offset of counter `e` in table `t`. -/
def at_ (t : Nat) (e : Exp .i64) : Exp .i64 := shl e 2 + c64 (1024 * t)

/-- Add 1 to counter `e` of table `t`. -/
def inc (t : Nat) (e : Exp .i64) : Stmt :=
  .seq (.set .i64 4 (at_ t e)) (.seq (.load .i32 0 (.priv 1) (v64 4))
    (.store .i32 1 (v64 4) (v32 0 + .lit 1#32)))

/-- Byte `j` of the loaded word. -/
def byteOf (j : Nat) : Exp .i64 := .bin .and_ (lshr (v64 3) (8 * j)) (c64 255)

def eight (T : Nat) : Stmt :=
  .seq (.load .i64 3 (.inp 0) (v64 2)) (block ((List.range 8).map fun j => inc (j % T) (byteOf j)))

def one : Stmt :=
  .seq (.load .i8 0 (.inp 0) (v64 2)) (inc 0 (.conv false .i64 (.var 0 : Exp .i8)))

def addT (t : Nat) : Stmt :=
  .seq (.load .i32 0 (.priv 1) (at_ t (v64 2))) (.set .i32 1 (v32 1 + v32 0))

def merge (T : Nat) : Stmt :=
  .seq (.set .i32 1 (.lit 0#32)) (.seq (block ((List.range T).map addT))
    (.store .i64 0 (shl (v64 2) 3) (shl (.conv false .i64 (v32 1)) 1 + c64 1)))

def body (T : Nat) : Stmt :=
  .seq (.set .i64 1 (shl (lshr (v64 0) 3) 3))
    (.seq (.for_ 2 (c64 0) (v64 1) (c64 8) (eight T))
      (.seq (.for_ 2 (v64 1) (v64 0) (c64 1) one)
        (.for_ 2 (c64 0) (c64 256) (c64 1) (merge T))))

/-- The program with `T` tables. The caller gives the 2048 bytes of the result. -/
def histK (T : Nat) : K where
  name := "v4_histogram"
  params := [.bytes]
  body := .alloc 1 (c64 (1024 * T)) (body T)
  out := .into (c64 2048)

/-- The program for the benchmark. -/
def hist : K := histK 2

end LeanNative.Loop.Hist
