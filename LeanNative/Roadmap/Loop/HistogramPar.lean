import LeanNative.Roadmap.Loop.HistogramK
import LeanNative.Roadmap.Loop.FillCode

/-!
# `hist` on several threads

The input is cut into 16 blocks. Block `i` is counted into its own two tables of 256 counters of 32 bits, which
are bytes `2048 * i` to `2048 * (i + 1)` of the area. `tablesK` adds the 32 tables. The number of blocks does not
depend on the number of threads, so all threads get the same work if their number divides 16.

Parameter: 0 the size. 64-bit variables of a round: 3 the index, 7 the bytes of a block, 8 the position, 9 the
loaded word, 10 the offset of a counter, 11 where the block starts, 12 where its 8-byte words end.
-/

namespace LeanNative.Loop.Hist

open LeanNative.Backend.TargetIR LeanNative.Loop.Demo LeanNative.Loop.Walsh
local notation "c64" => LeanNative.Loop.Demo.c64

/-- The offset of counter `e` in table `t` of the round. -/
def atP (t : Nat) (e : Exp .i64) : Exp .i64 := .bin .mul (v64 3) (c64 2048) + (shl e 2 + c64 (1024 * t))

def incP (t : Nat) (e : Exp .i64) : Stmt :=
  .seq (.load .i32 0 (.priv 0) (atP t e)) (.store .i32 0 (atP t e) (v32 0 + .lit 1#32))

/-- Byte `j` of the loaded word. -/
def byteP (j : Nat) : Exp .i64 := .bin .and_ (lshr (v64 9) (8 * j)) (c64 255)

def eightP : Stmt :=
  .seq (.load .i64 9 (.inp 0) (v64 8)) (block ((List.range 8).map fun j => incP (j % 2) (byteP j)))

def oneP : Stmt := .seq (.load .i8 0 (.inp 0) (v64 8)) (incP 0 (.conv false .i64 (.var 0 : Exp .i8)))

/-- All blocks have the same size, a multiple of 8. The last one also takes the rest, at most 127 bytes. -/
def blockP : Stmt :=
  .seq (.set .i64 7 (shl (lshr (v64 0) 7) 3)) (.seq (.set .i64 11 (v64 3 * v64 7))
    (.seq (.set .i64 12 (v64 11 + v64 7)) (.seq (.for_ 8 (v64 11) (v64 12) (c64 8) eightP)
      (.ite (.cmp .eq (v64 3) (c64 15)) (.for_ 8 (v64 12) (v64 0) (c64 1) oneP) .skip))))

def blocksP : Par where
  name := "k1p_histogram_blocks"
  params := [.bytes]
  count := c64 16
  elem := blockP
  kind := .slices 2048

def addP (t : Nat) : Stmt :=
  .seq (.load .i32 0 (.inp 1) (at_ t (v64 2))) (.set .i32 1 (v32 1 + v32 0))

def mergeP : Stmt :=
  .seq (.set .i32 1 (.lit 0#32)) (.seq (block ((List.range 32).map addP))
    (.store .i64 0 (shl (v64 2) 3) (shl (.conv false .i64 (v32 1)) 1 + c64 1)))

/-- The answer from the tables. -/
def tablesK : K where
  name := "k1_histogram_tables"
  params := [.bytes, .bytes]
  body := .for_ 2 (c64 0) (c64 256) (c64 1) mergeP
  out := .into (c64 2048)

/-- The size from which threads are used, measured on one machine: here four threads were faster and the other
numbers not slower, from `2 ^ 25` on all were faster. No theorem depends on it. -/
def payFrom (_ : Nat) : Nat := 16777216

def histS : FillStage where
  name := "k1s_histogram"
  whole := hist
  par := blocksP
  area := 32768
  go W := .cmp .ule (c64 (payFrom W)) (v64 0)
  post := tablesK

#guard tablesK.check && blocksP.indep && [1, 2, 3, 4, 8, 16].all fun W => histS.placed W (histS.module W)

end LeanNative.Loop.Hist
