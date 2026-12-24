import LeanNative.Driver.BorrowedView
import LeanNative.Roadmap.Loop.Wrap
import LeanNative.Roadmap.Loop.ParCalls

/-!
# What the wrapper assumes of the Lean runtime

Three functions of the runtime are called, all of them already used by lean-native: one makes an empty
array, one an empty byte array, one gives back a reference. As `calloc` and `free` they are external
calls, answered by the oracle of an `Allocator`. In words:

* `Makes`: asked for capacity `c`, as a boxed number, the function returns an object in a block of its
  own, with room for the header and `c` elements. Its reference count is 1, its capacity is `c`, tag and
  element size are those of its kind. No live block changes. (The size field is set by the wrapper, so
  nothing is said about it, nor about the bytes of the elements.) The runtime ends the process if there
  is no memory; that case is the premise `Room`.
* `Drops`: `Refs m ps` says that the caller holds one reference to an object *without pointers in it*
  for each entry of `ps`, so an object may be there more than once. References do not go away while the
  live blocks stay and keep their bytes. Giving one back touches at most the block of its object. If
  another entry of the list still names the object, the block stays, and only its first eight bytes,
  where the count is, may change. A persistent object, with count 0, just stays as it is.

Nothing is assumed about `lean_is_exclusive`: the wrapper never writes into an argument.
-/

namespace LeanNative.Loop

open LeanNative.Backend.TargetIR LeanNative.Backend.LLVMAst
open LeanNative.LoopABI (Ptr offset Object)

/-- The header of a new object at `p`, besides the size: reference count 1, element size, tag, capacity. -/
structure Head (m : ByteMem) (p tag elem cap : Nat) : Prop where
  rc : ByteMem.bytesToNat? (m.readBytesAt p 4) = some 1
  elem : m.readByte (p + 6) = .init (BitVec.ofNat 8 elem)
  tag : m.readByte (p + 7) = .init (BitVec.ofNat 8 tag)
  cap : ByteMem.bytesToNat? (m.readBytesAt (p + 16) 8) = some cap

/-- **Assumption**: `g` makes empty arrays with elements of `stride` bytes. -/
structure Makes (A : Allocator) (g : GlobalSym) (stride tag elem : Nat) : Prop where
  make : ∀ (m : ByteMem) (c r : Nat), WF m → stride * c < 2 ^ 63 →
    A.Room (r + allocCost (24 + stride * c)) m → ∃ k m',
      A.oracle g [.ptr (BitVec.ofNat 64 (2 * c + 1))] m =
        some ⟨some (.ptr (BitVec.ofNat 64 k.base)), m'⟩ ∧
      Sane k ∧ k.base % 8 = 0 ∧ k.writable = true ∧ 24 + stride * c ≤ k.size ∧
      (∀ k' ∈ m.allocs, Apart k k') ∧ m'.allocs = k :: m.allocs ∧ Head m' k.base tag elem c ∧
      Keeps (fun _ => True) m m' ∧ A.Room r m'

/-- **Assumption**: `lean_native_rt_dec_ref` gives back one reference. -/
structure Drops (A : Allocator) where
  Refs : ByteMem → List Ptr → Prop
  keep : ∀ {m m' ps}, Refs m ps → (∀ k ∈ m.allocs, k ∈ m'.allocs) → Keeps (fun _ => True) m m' →
    Refs m' ps
  drop : ∀ {m p ps}, WF m → Refs m (p :: ps) → ∃ m',
    A.oracle decRef [.ptr p] m = some ⟨none, m'⟩ ∧ Refs m' ps ∧ m'.allocs.Sublist m.allocs ∧
    (∀ k ∈ m.allocs, k.base ≠ p.toNat → k ∈ m'.allocs ∧ ∀ a, In a k → m'.readByte a = m.readByte a) ∧
    (∀ k ∈ m.allocs, k.base = p.toNat → p ∈ ps →
      k ∈ m'.allocs ∧ ∀ a, In a k → k.base + 8 ≤ a → m'.readByte a = m.readByte a)

/-- The three assumptions. 246 and 248 are the tags `LeanArray` and `LeanScalarArray`. -/
structure Runtime (A : Allocator) where
  array : Makes A mkArray 8 246 0
  bytes : Makes A mkBytes 1 248 1
  refs : Drops A

end LeanNative.Loop
