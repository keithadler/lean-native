import LeanNative.Roadmap.Loop.MatmulK

/-! # The transform of the 16 lanes of a vector: the statements -/

namespace LeanNative.Loop.WalshP
open LeanNative.Backend.TargetIR LeanNative.Loop LeanNative.Loop.E3

def addv (a b : Nat) : W16 := .bin .add (w a) (w b)
def subv (a b : Nat) : W16 := .bin .sub (w a) (w b)

/-- One step of the transform of the lanes: sums where bit `d` of the lane is 0, differences where it is 1. -/
def laneStep (d : Nat) : List Stmt :=
  [.vset 16 .i32 1 (.shuffle ((List.range 16).map (· ^^^ d)) (w 0) (w 0)),
   .vset 16 .i32 0 (.shuffle ((List.range 16).map fun i => if i &&& d = 0 then i else 16 + i) (addv 0 1) (subv 1 0))]

end LeanNative.Loop.WalshP
