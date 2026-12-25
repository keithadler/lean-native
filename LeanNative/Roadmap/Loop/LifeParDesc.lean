import LeanNative.Roadmap.Loop.WrapUserPar
import LeanNative.Roadmap.Loop.Consume
import LeanNative.Driver.LifeParK

/-!
# The functions around the stage of `life`: definitions

As `CheckDesc.lean` and `Consume.lean`, with a stage in the place of the kernel of `inner`; the theorems are in
`WrapUserLifePar.lean`. The threads write a new object. So the kernel that works in place runs only where the stage does not use
threads: `mid` asks this first.
-/

namespace LeanNative.Loop

open LeanNative.Backend.TargetIR LeanNative.Backend.LLVMAst

/-- When the stage uses threads. -/
def Threaded.go : Threaded → Nat → Exp .i1
  | .word s => s.go
  | .fill s => s.go
  | .pipe s => s.go

def Checked.staged (v : Checked) (s : Threaded) : Checked := { v with inner := v.inner.staged s }

/-- The check of the finished module; as `Checked.placed`, with the stage in the place of the kernel. -/
def Checked.stagePlaced (v : Checked) (s : Threaded) (W : Nat) (c : K) (M : LLVMModule) : Bool :=
  v.inner.stagePlaced s W M && fnOf M v.name == some (v.staged s).front &&
  fnOf M v.inner.old == some (Checked.oneOut v.inner.old v.old) &&
  fnOf M c.name == some (lower c) && v.check == c.name && !reserved.contains v.name

def CheckedOwn.staged (v : CheckedOwn) (s : Threaded) (W : Nat) : CheckedOwn :=
  { v with base := v.base.staged s, test := .bin .and_ v.test (.bin .xor (s.go W) (.lit 1)) }

/-- The check of the finished module; as `CheckedOwn.placed`, with the stage in the place of the kernel. -/
def CheckedOwn.stagePlaced (v : CheckedOwn) (s : Threaded) (W : Nat) (k' c : K) (M : LLVMModule) : Bool :=
  v.base.inner.stagePlaced s W M && fnOf M v.base.name == some (v.staged s W).front.front &&
  fnOf M v.base.inner.old == some (Checked.oneOut v.base.inner.old v.base.old) &&
  fnOf M c.name == some (lower c) && v.base.check == c.name && !reserved.contains v.base.name &&
  fnOf M v.mid == some (v.staged s W).midFn && !reserved.contains v.mid &&
  fnOf M k'.name == some (lower k') && v.kernel == k'.name && (fnOf M isExclusive).isNone

end LeanNative.Loop
