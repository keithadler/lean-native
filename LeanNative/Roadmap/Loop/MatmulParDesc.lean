import LeanNative.Roadmap.Loop.MatmulPar
import LeanNative.Roadmap.Loop.MatmulDesc
import LeanNative.Roadmap.Loop.WrapUserPar

/-!
# The functions around the stage `matmulS`: definitions

As `MatmulDesc.lean`, with the stage in the place of the kernel; the theorem is in `WrapUserMatmulPar.lean`.
-/

namespace LeanNative.Loop.E3
open LeanNative.Backend.TargetIR LeanNative.Backend.LLVMAst LeanNative.Loop

/-- The functions that stand for the compiled `matmul` on `W` threads, without the sequential kernel. -/
def matmulFnsPar (name word back old : String) (W : Nat) : List LLVMFn :=
  (matmulS.fns W).filter (·.name != matmulK.name) ++
    [natOut back old, wrap ((matmulDesc word back).staged matmulS), natIn name word old]

/-- The check of the finished module; as `matmulPlaced`, with the stage in the place of the kernel. -/
def matmulPlacedPar (name word back old : String) (W : Nat) (M : LLVMModule) : Bool :=
  !reserved.contains name && fnOf M name == some (natIn name word old) && fnOf M back == some (natOut back old) &&
  (matmulDesc word back).stagePlaced matmulS W M

end LeanNative.Loop.E3
