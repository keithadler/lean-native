import LeanNative.Roadmap.Loop.Ahead

/-! # Where `K.ahead` puts a prefetch, and where it does not -/

namespace LeanNative.Loop.AheadExamples

open LeanNative.Backend.TargetIR

/-- A distance that also allows small strides; no kernel uses it. -/
def eightLines (stride : Nat) : Nat := 8 * max stride 64

def count : Stmt → Nat
  | .prefetch .. => 1
  | .seq a b | .ite _ a b => count a + count b
  | .for_ _ _ _ _ b | .alloc _ _ b | .while_ _ _ b => count b
  | _ => 0

/-- A kernel with one byte array and the given body; variable 0 is its size. -/
def one (body : Stmt) : K := { name := "k", params := [.bytes], body, out := .word .i64 (.var 3) }

def scan (step : Exp .i64) (body : Stmt) : Stmt := .for_ 1 (.lit 0) (.var 0) step body
def fetches (dist : Nat → Nat) (body : Stmt) : Nat := count ((one body).ahead dist).body
def line (off : Exp .i64) : Stmt := .vload 8 .i64 0 (.inp 0) off

/-- The size in the test before a loop, if the loop without prefetches follows it, and then the one with them. -/
def limit (body : Stmt) : Option Nat :=
  match ((one body).ahead eightSteps).body with
  | .ite (.cmp .ult (.var 0) (.lit v)) (.for_ _ _ _ _ (.vload ..)) (.for_ _ _ _ _ (.seq (.prefetch ..) (.vload ..))) =>
    some v.toNat
  | _ => none

-- The rule applies: at the counter, at a constant behind it, at an offset scaled from it, and in an inner loop.
#guard fetches eightSteps (scan (.lit 64) (line (.var 1))) = 1
#guard fetches eightSteps (scan (.lit 128) (.seq (line (.var 1)) (line (.bin .add (.var 1) (.lit 64))))) = 2
#guard fetches eightSteps (scan (.lit 8) (line (.bin .shl (.bin .add (.var 5) (.var 1)) (.lit 3)))) = 1
#guard fetches eightSteps (.for_ 2 (.lit 0) (.lit 9) (.lit 1) (scan (.lit 64) (line (.var 1)))) = 1
#guard fetches eightLines (scan (.lit 8) (.load .i64 4 (.inp 0) (.var 1))) = 1

-- Only for inputs that are not small: the loop without prefetches is still there, and nothing is copied in vain.
#guard limit (scan (.lit 64) (line (.var 1))) = some 262144
#guard limit (scan (.lit 8) (line (.bin .shl (.var 1) (.lit 3)))) = some 8388608
#guard ((one (scan (.lit 16) (.vload 2 .i64 0 (.inp 0) (.var 1)))).ahead eightSteps).body matches .for_ ..

-- With nested loops the choice is made once, before the outer one.
#guard ((one (.for_ 2 (.lit 0) (.lit 9) (.lit 1) (scan (.lit 64) (line (.var 1))))).ahead eightSteps).body matches
  .ite _ (.for_ _ _ _ _ (.for_ ..)) (.for_ _ _ _ _ (.for_ ..))

-- A stride below a line, for the distance in steps.
#guard fetches eightSteps (scan (.lit 16) (.vload 2 .i64 0 (.inp 0) (.var 1))) = 0
-- Single bytes.
#guard fetches eightLines (scan (.lit 1) (.load .i8 4 (.inp 0) (.var 1))) = 0
-- Loads that overlap from round to round.
#guard fetches eightLines (scan (.lit 4) (.load .i64 4 (.inp 0) (.var 1))) = 0
-- An offset that does not depend on the counter, such as a lookup in a table.
#guard fetches eightLines (scan (.lit 64) (line (.var 2))) = 0
-- An offset that is not linear in the counter.
#guard fetches eightLines (scan (.lit 64) (line (.bin .mul (.var 1) (.var 1)))) = 0
-- A private buffer.
#guard fetches eightLines (.alloc 0 (.lit 4096) (scan (.lit 64) (.vload 8 .i64 0 (.priv 0) (.var 1)))) = 0
-- A step that is not a constant.
#guard fetches eightLines (scan (.var 2) (line (.var 1))) = 0
-- A load beside an inner loop.
#guard fetches eightLines (scan (.lit 64) (.seq (line (.var 1)) (.for_ 2 (.lit 0) (.lit 9) (.lit 1) .skip))) = 0
-- The variable with the size is changed, by an assignment or as a counter.
#guard fetches eightLines (.seq (.set .i64 0 (.lit 7)) (scan (.lit 64) (line (.var 1)))) = 0
#guard fetches eightLines (.for_ 0 (.lit 0) (.lit 9) (.lit 1) (scan (.lit 64) (line (.var 1)))) = 0

end LeanNative.Loop.AheadExamples
