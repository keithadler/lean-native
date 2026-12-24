import LeanNative.Roadmap.Loop.Wrap
import LeanNative.Driver.KRules
import LeanNative.Driver.CrcFold

/-!
# The descriptions and the checks that the driver uses

Definitions only: the driver runs what is here, the theorems about it are in the other `Wrap` files.
* `Desc.fresh`: the names of a wrapper do not meet those of a module.
* `Desc.placed`: a finished module contains the wrapper and its kernel, and leaves the runtime external.
-/

namespace LeanNative.Loop

open LeanNative.Backend.TargetIR LeanNative.Backend.LLVMAst
open LeanNative.KRules (placements)

/-- Names that a wrapper may not have. -/
def wrapTaken : List String :=
  reserved ++ ["pthread_create", "pthread_join", "abort", mkArray, mkBytes, decRef]

/-- The words of the Lean function have the width of a register, so its call needs no extension
attributes. -/
def Desc.wide (d : Desc) : Bool :=
  (d.params.all fun | .word w to => (w == .i32 || w == .i64) && to != .i1 | _ => true) &&
  match d.ret with | .word w => w == .i32 || w == .i64 | _ => true

/-- All that is asked of the names: the wrapper is new in `M`, the runtime and the original function are
external. -/
def Desc.fresh (d : Desc) (M : LLVMModule) : Bool :=
  d.wide && !wrapTaken.contains d.name && !reserved.contains d.old && d.old != d.name &&
  M.fns.all fun f => ![d.name, d.old, mkArray, mkBytes, decRef].contains f.name

/-- The function called `g` in `M`. -/
def fnOf (M : LLVMModule) (g : String) : Option LLVMFn := M.fns.find? (fun f => f.name == g)

/-- **What the theorems ask of the module that is printed**: the names of the wrapper and of the kernel
stand for `wrap d` and `lower k`, and the allocator and the runtime are not defined in it. -/
def Desc.placed (d : Desc) (k : K) (M : LLVMModule) : Bool :=
  fnOf M d.name == some (wrap d) && fnOf M k.name == some (lower k) &&
  !reserved.contains d.name && !reserved.contains d.old &&
  ["calloc", "free", mkArray, mkBytes, decRef].all fun g => (fnOf M g).isNone

/-! ## Two functions -/

/-- The number of elements of an array argument, from its size in bytes. -/
def lenE (j : Nat) : Exp .i64 := .bin .lshr (.var j) (.lit 3)

/-- The array has a power of two of elements, less than `2^32`. -/
def powerE (n : Exp .i64) : Exp .i1 :=
  .bin .and_ (.cmp .eq (.bin .and_ n (.bin .sub n (.lit 1))) (.lit 0))
    (.bin .and_ (.cmp .ult n (.lit (BitVec.ofNat 64 (2 ^ 32)))) (.cmp .ne n (.lit 0)))

/-- The kernel of the Walsh transform. -/
abbrev walshKernel : K := Walsh.callerK (.var 0) (.lit 0)

/-- The wrapper for a function on `Array UInt32`. -/
def walshDesc (name old : String) (owned : Bool) : Desc where
  name := name
  old := old
  kernel := walshKernel.name
  params := [.words owned]
  guard := powerE (lenE 0)
  ret := .words (.var 0)

/-- The wrapper for a function `UInt32 → UInt64`, for arguments up to `top`. -/
def countDesc (name old kernel : String) (top : Nat) : Desc where
  name := name
  old := old
  kernel := kernel
  params := [.word .i32 .i64]
  guard := .cmp .ule (.var (w := .i64) 0) (.lit (BitVec.ofNat 64 top))
  ret := .word .i64

abbrev queensDesc (name old : String) : Desc := countDesc name old (placements 1 1).name 32

def crcDesc (name old : String) (owned : Bool) : Desc where
  name := name
  old := old
  kernel := CrcFold.tailKernel.name
  params := [.bytes owned]
  guard := .cmp .ule (CrcFold.c 256) (.var 0)
  ret := .word .i32

end LeanNative.Loop
