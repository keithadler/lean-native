import LeanNative.Backend.ParLLVMCheck
import LeanNative.Proofs.Par.LL.Threads

/-!
# What is assumed about the runtime, at the level of LLVM

The four functions of the runtime that the parent calls are external, like the two of threads
(`Threads.lean`): this file says what is assumed of them (`Runtime`), and has the rules for running code
with calls. `Runtime` is not an axiom: it is a structure, and theorems take it as an argument.
-/

namespace ThreadRules.LL

open LeanNative.Backend.TargetIR LeanNative.Backend.LLVMAst

abbrev RunCall := ExecState → Option RegName → CallingConv → LLVMType → GlobalSym → List LLVMVal →
  ExecOutcome ⊕ ExecState

/-! ## Memory -/

/-- Disjoint, and not even adjacent. The gap is needed because of `Eval` alone: `inboundsInAlloc` takes
the first block with `base ≤ p ≤ base + size`, so for the first address of a block it can find the block
that ends there, and an `inbounds` address computation in the right block then gives poison. -/
def Apart (k k' : AllocBlock) : Prop := k.base + k.size < k'.base ∨ k'.base + k'.size < k.base

structure WF (m : ByteMem) : Prop where
  sane : ∀ k ∈ m.allocs, Sane k
  apart : m.allocs.Pairwise Apart

/-- The blocks satisfying `P` keep their bytes. -/
def Keeps (P : AllocBlock → Prop) (m m' : ByteMem) : Prop :=
  ∀ k ∈ m.allocs, P k → ∀ a, In a k → m'.readByte a = m.readByte a

/-! ## Calls and code, for all large fuels -/

/-- The handler of calls in a function of `M` called with fuel `f + 1`. -/
abbrev RC (M : LLVMModule) (O : Oracle) (f : Nat) : RunCall :=
  fun s d c r g a => runCallWith M f s d c r g a O

/-- The code `is` leads from `st` to `st'`. -/
def Steps (M : LLVMModule) (O : Oracle) (st : ExecState) (is : List LLVMInstr) (st' : ExecState) :
    Prop := ∃ F, ∀ f, F ≤ f → execInstrsBy (RC M O f) st is = .inr st'

/-- Block `b` of `fn`, entered in `st`, ends with `res`. -/
def Ends (M : LLVMModule) (O : Oracle) (fn : LLVMFn) (st : ExecState) (b : LLVMBlock)
    (res : CalleeRes) : Prop :=
  ∃ F, ∀ f k, F ≤ f → F ≤ k → execBlockBy (RC M O f) fn k st b = res

/-! ## The runtime -/

/-- **Assumed of the runtime**: the four functions the parent calls, for constructor objects without
pointer fields. `Room r m`: at least `r` more small objects can be allocated from `m`. `Own m k`: the
block `k` is such an object, live, and held by the caller alone; this depends on its header (the
first 8 bytes) only. The scalar byte `n` of an object is byte `8 + n` of its block. -/
structure Runtime (O : Oracle) where
  Room : Nat → ByteMem → Prop
  Own : ByteMem → AllocBlock → Prop
  own_keep : ∀ {m m' k}, Own m k → k ∈ m.allocs → k ∈ m'.allocs →
    (∀ a, k.base ≤ a → a < k.base + 8 → m'.readByte a = m.readByte a) → Own m' k
  alloc : ∀ {m : ByteMem} {r : Nat} {sz : BitVec 32}, WF m → Room (r + 1) m → (sz = 16 ∨ sz = 24) →
    ∃ k m', O "lean_native_rt_alloc_ctor" [.bits .i32 0, .bits .i32 0, .bits .i32 sz] m =
        some ⟨some (.ptr (BitVec.ofNat 64 k.base)), m'⟩ ∧
      Sane k ∧ k.writable = true ∧ k.base % 8 = 0 ∧ 8 + sz.toNat ≤ k.size ∧
      (∀ k' ∈ m.allocs, Apart k k') ∧ m'.allocs = k :: m.allocs ∧ Keeps (fun _ => True) m m' ∧
      Own m' k ∧ Room r m'
  set : ∀ {m : ByteMem} {k : AllocBlock} {r : Nat} {n : BitVec 32} {v : BitVec 64}, WF m →
    k ∈ m.allocs → Own m k → n.toNat % 8 = 0 → 8 + n.toNat + 8 ≤ k.size → Room r m →
    ∃ m', O "lean_native_rt_ctor_set_uint64" [.ptr (BitVec.ofNat 64 k.base), .bits .i32 n, .bits .i64 v] m =
        some ⟨none, m'⟩ ∧
      word m' (k.base + (8 + n.toNat)) = .bits .i64 v ∧
      SameBut (Word8 (k.base + (8 + n.toNat))) m m' ∧ Room r m'
  get : ∀ {m : ByteMem} {k : AllocBlock} {n : BitVec 32}, WF m →
    k ∈ m.allocs → Own m k → n.toNat % 8 = 0 → 8 + n.toNat + 8 ≤ k.size →
    O "lean_native_rt_ctor_get_uint64" [.ptr (BitVec.ofNat 64 k.base), .bits .i32 n] m =
      some ⟨some (word m (k.base + (8 + n.toNat))), m⟩
  dec : ∀ {m : ByteMem} {k : AllocBlock} {r : Nat}, WF m → k ∈ m.allocs → Own m k → Room r m →
    ∃ m', O "lean_native_rt_dec" [.ptr (BitVec.ofNat 64 k.base)] m = some ⟨none, m'⟩ ∧
      m'.allocs = m.allocs.filter (fun k' => k'.base != k.base) ∧
      Keeps (fun k' => k'.base ≠ k.base) m m' ∧ Room r m'

/-- Names that `Eval` handles itself, before it looks into the module. -/
def intrinsics : List String :=
  ["llvm.trap", "llvm.uadd.with.overflow.i64", "llvm.uadd.with.overflow.i256", "llvm.bswap.i64",
   "llvm.bswap.i256", "llvm.ctlz.i64", "llvm.ctlz.i256"]

/-- The functions of the runtime that the parent calls. -/
def rtNames : List String :=
  ["lean_native_rt_alloc_ctor", "lean_native_rt_ctor_set_uint64", "lean_native_rt_ctor_get_uint64",
   "lean_native_rt_dec"]

/-- What `threadsOk` does not check, but the theorem needs (found by refutation: with either one
dropped, `threadsOk` accepts a module that gives a wrong value). -/
structure Names (ll : LLVMModule) (f : String) : Prop where
  rt : ∀ n ∈ rtNames, ll.fns.find? (·.name == n) = none
  intr : f ∉ intrinsics

end ThreadRules.LL
