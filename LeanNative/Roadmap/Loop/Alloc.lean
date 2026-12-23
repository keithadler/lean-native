import LeanNative.Roadmap.Loop.Lang
import LeanNative.Backend.LLVMAst.Eval

/-! # Memory seen from outside, and the allocator contract -/

namespace LeanNative.Loop

open LeanNative.Backend.TargetIR LeanNative.Backend.LLVMAst

/-- Address `a` lies in the block. -/
def In (a : Nat) (k : AllocBlock) : Prop := k.base ≤ a ∧ a < k.base + k.size

def Apart (k k' : AllocBlock) : Prop := k.base + k.size ≤ k'.base ∨ k'.base + k'.size ≤ k.base

/-- A block of the address space: not empty, not at 0, below `2^64`. -/
def Sane (k : AllocBlock) : Prop := 0 < k.size ∧ 0 < k.base ∧ k.base + k.size ≤ 2 ^ 64

/-- The live blocks are sane and pairwise apart. -/
structure WF (m : ByteMem) : Prop where
  sane : ∀ k ∈ m.allocs, Sane k
  apart : m.allocs.Pairwise Apart

/-- The bytes of `b` are in memory from address `p` on. -/
def Holds (m : ByteMem) (p : Nat) (b : ByteArray) : Prop :=
  ∀ i, i < b.size → m.readByte (p + i) = .init (getB b i).toBitVec

/-- The blocks satisfying `P` keep their bytes. -/
def Keeps (P : AllocBlock → Prop) (m m' : ByteMem) : Prop :=
  ∀ k ∈ m.allocs, P k → ∀ a, In a k → m'.readByte a = m.readByte a

abbrev Oracle := GlobalSym → List LLVMVal → ByteMem → Option ExtResult

/-- What the lowered code assumes of the external functions `calloc` and `free`.

`Room r m` means that requests of total cost `r` (see `allocCost`) can still be served from `m`;
`Heap k` marks blocks handed out by `calloc`, the only ones that may be given to `free`. -/
structure Allocator where
  oracle : Oracle
  Room : Nat → ByteMem → Prop
  Heap : AllocBlock → Prop
  room_mono : ∀ {r r' m}, Room r m → r' ≤ r → Room r' m
  /-- Stores do not change the room. -/
  room_cells : ∀ {r} {m m' : ByteMem}, Room r m → m'.allocs = m.allocs →
    m'.nextAlloc = m.nextAlloc → Room r m'
  /-- `calloc n 1` gives a fresh, zeroed, writable block of at least `n` bytes. -/
  calloc : ∀ (m : ByteMem) (n : BitVec 64) (r : Nat), WF m → n.toNat < 2 ^ 63 →
    Room (r + allocCost n.toNat) m → ∃ k m',
      oracle "calloc" [.bits .i64 n, .bits .i64 1#64] m =
        some ⟨some (.ptr (BitVec.ofNat 64 k.base)), m'⟩ ∧
      Heap k ∧ Sane k ∧ k.writable = true ∧ n.toNat ≤ k.size ∧ (∀ k' ∈ m.allocs, Apart k k') ∧
      m'.allocs = k :: m.allocs ∧ (∀ i, i < n.toNat → m'.readByte (k.base + i) = .init 0#8) ∧
      Keeps (fun _ => True) m m' ∧ Room r m'
  /-- `free` takes a live block of `calloc` away and leaves the others alone. -/
  free : ∀ (m : ByteMem) (k : AllocBlock) (r : Nat), WF m → k ∈ m.allocs → Heap k → Room r m →
    ∃ m', oracle "free" [.ptr (BitVec.ofNat 64 k.base)] m = some ⟨none, m'⟩ ∧
      m'.allocs = m.allocs.filter (fun k' => k'.base ≠ k.base) ∧
      Keeps (fun k' => k'.base ≠ k.base) m m' ∧ Room r m'

end LeanNative.Loop
