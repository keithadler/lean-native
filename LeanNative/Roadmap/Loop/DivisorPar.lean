import LeanNative.Roadmap.Loop.DivisorProof
import LeanNative.Roadmap.Loop.ParExamples
import LeanNative.Roadmap.Loop.ParCorrect

/-!
# `divisorK` on several threads

The main loop of `divisorK` as a reduction over the odd candidates. Parameters: 0 `n`, 1 the root of its odd
part, which `rootK` computes before. Variables of a round: 4 the index, 20 the odd part of `n`, 21 `d`,
22 its inverse, 23 scratch, 24 `q`. The odd part is computed in the round, from the parameter: a round
reads nothing that another round wrote. LLVM moves this division out of the loop.
-/

namespace LeanNative.Loop.Divisor

open LeanNative.Backend.TargetIR LeanNative.Loop.Demo

/-- The root of the odd part of `n`. -/
def rootK : K where
  name := "k1_divisor_root"
  params := [.word .i64]
  body := .seq head L1
  out := .word .i64 (v64 3)

def inverseP : List Stmt :=
  [set 22 (.bin .xor (c64 3 * v64 21) (c64 2)), set 23 (c64 1 - v64 21 * v64 22),
    set 22 (v64 22 * (c64 1 + v64 23)), set 23 (v64 23 * v64 23),
    set 22 (v64 22 * (c64 1 + v64 23)), set 23 (v64 23 * v64 23),
    set 22 (v64 22 * (c64 1 + v64 23)), set 23 (v64 23 * v64 23),
    set 22 (v64 22 * (c64 1 + v64 23))]

def exactP : Exp .i1 :=
  .cmp .eq (lshr (lshr (v64 24) 32 * low (v64 21) + lshr (low (v64 24) * low (v64 21)) 32) 32) (c64 0)

def pairP : Exp .i64 := v64 21 + .sel (.cmp .eq (v64 24) (v64 21)) (c64 0) (v64 24)

def pairsP : Par where
  name := "k1p_divisor_pairs"
  params := [.word .i64, .word .i64]
  count := lshr (v64 1 + c64 1) 1
  elem := block (set 20 (.bin .udiv (v64 0) (.bin .and_ (v64 0) (c64 0 - v64 0))) ::
    set 21 (v64 4 + v64 4 + c64 1) :: (inverseP ++ [set 24 (v64 20 * v64 22)]))
  kind := .reduce [0] [.sel exactP pairP (c64 0)] [v64 5 + v64 6]

/-- The answer from the sum over the odd part. -/
def scaleK : K where
  name := "k1_divisor_scale"
  params := [.word .i64, .word .i64, .bytes]
  body := .seq (set 4 (.bin .and_ (v64 0) (c64 0 - v64 0))) (.load .i64 5 (.inp 2) (c64 0))
  out := .word .i64 (v64 5 * (v64 4 + v64 4 - c64 1))

#guard rootK.check && scaleK.check && pairsP.indep && pairsP.ok 1 && pairsP.ok 8 && pairsP.ok 64

end LeanNative.Loop.Divisor
