import LeanNative.Roadmap.Loop.WrapQueens
import LeanNative.Roadmap.Loop.WrapWords
import LeanNative.Roadmap.Loop.WrapSearch
import LeanNative.Roadmap.Loop.WrapCipher
import LeanNative.Roadmap.Loop.WrapHistogram
import LeanNative.Roadmap.Loop.WrapCRC
import LeanNative.Roadmap.Loop.WrapGrid
import LeanNative.Roadmap.Loop.WrapConsume

/-!
# The function in the user's file

`walsh_placed` and `queens_placed` speak about functions of this library. The driver proves for each build
that the function `f` of the user is that function, and applies one of the theorems below, `user_lowerBounds` (`WrapSearch.lean`),
`user_chacha20` (`WrapCipher.lean`), `user_histogram` (`WrapHistogram.lean`) or `user_grid_both` (`WrapConsume.lean`). The result
speaks about `f` and about every module that passes `Desc.placed`; the driver evaluates this check on the
module that it prints.
-/

namespace LeanNative.Loop

open LeanNative.Backend.TargetIR LeanNative.Backend.LLVMAst
open LeanNative.LoopABI (Ptr Object)
open LeanNative.Loop.Walsh (slots)
open LeanNative.Queens (place)
open LeanNative.KRules (placements)

/-- **The function called `name` computes `f : Array UInt32 → Array UInt32`.** In every module that passes
the check, for every array object `p` with the value `a`: if the size of `a` is a power of two below
`2^32`, the call returns a new object with the value `f a`; an owned argument is given back and all other
live blocks stay as they are. For all other sizes the call is the call of the function that Lean compiled,
which the module contains under the name `old`. -/
def ComputesWords (f : Array UInt32 → Array UInt32) (name : String) : Prop :=
  ∀ {A : Allocator} (R : Runtime A) (old : String) (owned : Bool) (M : LLVMModule),
    (walshDesc name old owned).placed walshKernel M = true →
  ∀ (st : ExecState), WF st.mem → ∀ (p : Ptr) (a : Array UInt32), Object st.mem p 8 a.size (slots a) →
  ∀ (rest : List Ptr), R.refs.Refs st.mem ((if owned then [p] else []) ++ rest) →
    (a.size < 2 ^ 32 → A.Room (4 * a.size + 32 + allocCost (24 + 8 * a.size)) st.mem) →
    ((a.size < 2 ^ 32 ∧ ∃ k, a.size = 2 ^ k) → ∃ q m', New st.mem m' q 8 246 0 (f a).size (slots (f a)) ∧
      Kept st.mem m' (if owned then [p] else []) rest ∧ R.refs.Refs m' rest ∧ WF m' ∧
      ∃ F, ∀ n, F ≤ n → ∀ dst, runCallWith M n st (some dst) .ccc ptrTy name [.ptr p] A.oracle =
        .inr (bindReg { st with mem := m' } dst (.ptr q))) ∧
    (¬ (a.size < 2 ^ 32 ∧ ∃ k, a.size = 2 ^ k) → ∀ n dst,
      runCallWith M (n + 2) st (some dst) .ccc ptrTy name [.ptr p] A.oracle =
        runCallWith M (n + 1) st (some dst) .ccc ptrTy old [.ptr p] A.oracle)

/-- **The function called `name` computes `f : UInt32 → UInt64`** for arguments up to 32; for all others
its call is the call of the function that Lean compiled. -/
def ComputesCount (f : UInt32 → UInt64) (name : String) : Prop :=
  ∀ {A : Allocator} (R : Runtime A) (old : String) (M : LLVMModule),
    (queensDesc name old).placed (placements 1 1) M = true →
  ∀ (st : ExecState), WF st.mem → ∀ (n : UInt32) (rest : List Ptr), R.refs.Refs st.mem rest →
    A.Room (allocCost 1024) st.mem →
    (n.toNat ≤ 32 → ∃ m', Kept st.mem m' [] rest ∧ R.refs.Refs m' rest ∧ WF m' ∧
      ∃ F, ∀ k, F ≤ k → ∀ dst,
        runCallWith M k st (some dst) .ccc (.int .i64) name [.bits .i32 n.toBitVec] A.oracle =
          .inr (bindReg { st with mem := m' } dst (.bits .i64 (f n).toBitVec))) ∧
    (¬ n.toNat ≤ 32 → ∀ k dst,
      runCallWith M (k + 2) st (some dst) .ccc (.int .i64) name [.bits .i32 n.toBitVec] A.oracle =
        runCallWith M (k + 1) st (some dst) .ccc (.int .i64) old [.bits .i32 n.toBitVec] A.oracle)

/-- **The function called `name` computes `f : Array Int32 → Int64`** for arrays of at most `2^32` elements,
whatever the elements are. For larger arrays its call is the call of the function that Lean compiled. -/
def ComputesInts (f : Array Int32 → Int64) (name : String) : Prop :=
  ∀ {A : Allocator} (R : Runtime A) (old : String) (owned : Bool) (M : LLVMModule),
    (intsDesc name old owned).placed MaxSub.maxlanesK M = true →
  ∀ (st : ExecState), WF st.mem → ∀ (p : Ptr) (a : Array Int32), Object st.mem p 8 a.size (slots32 a) →
  ∀ (rest : List Ptr), R.refs.Refs st.mem ((if owned then [p] else []) ++ rest) → A.Room 0 st.mem →
    (a.size ≤ 2 ^ 32 →
      ReturnsWord A R M st name [.ptr p] (if owned then [p] else []) rest (f a).toBitVec) ∧
    (¬ a.size ≤ 2 ^ 32 → SameCall A.oracle M st (.int .i64) name old [.ptr p])

/-- **The function called `name` computes `f : UInt64 → UInt64`** for every argument. -/
def ComputesWord (f : UInt64 → UInt64) (name : String) : Prop :=
  ∀ {A : Allocator} (R : Runtime A) (old : String) (M : LLVMModule),
    (sumDesc name old).placed Divisor.divisorK M = true →
  ∀ (st : ExecState), WF st.mem → ∀ (n : UInt64) (rest : List Ptr), R.refs.Refs st.mem rest →
    A.Room 0 st.mem → ReturnsWord A R M st name [.bits .i64 n.toBitVec] [] rest (f n).toBitVec

/-- `ComputesWord` for the kernel with the 32-bit sieve: **the function called `name` computes
`f : UInt64 → UInt64`** for every argument. -/
def ComputesSieved (f : UInt64 → UInt64) (name : String) : Prop :=
  ∀ {A : Allocator} (R : Runtime A) (old : String) (M : LLVMModule),
    (sumDesc name old).placed Divisor.sieveK M = true →
  ∀ (st : ExecState), WF st.mem → ∀ (n : UInt64) (rest : List Ptr), R.refs.Refs st.mem rest →
    A.Room 0 st.mem → ReturnsWord A R M st name [.bits .i64 n.toBitVec] [] rest (f n).toBitVec

theorem user_walsh {f : Array UInt32 → Array UInt32} (h : f = _root_.Walsh.walshHadamard) (name : String) :
    ComputesWords f name := by
  subst h
  intro A R old owned M hf st hm p a ho rest href hr
  exact walsh_placed R hf st hm ho href hr

theorem user_queens {f : UInt32 → UInt64} (h : f = fun n => place n n.toNat []) (name : String) :
    ComputesCount f name := by
  subst h
  intro A R old M hf st hm n rest href hr
  exact queens_placed R hf st hm n href hr

theorem user_ints {f : Array Int32 → Int64} (h : f = _root_.MaxSub.maxSubarray) (name : String) :
    ComputesInts f name := by
  subst h
  intro A R old owned M hf st hm p a ho rest href hr
  exact ints_placed R hf st hm ho href hr

theorem user_sum {f : UInt64 → UInt64} (h : f = _root_.DivisorSum.divisorSum) (name : String) :
    ComputesWord f name := by
  subst h
  intro A R old M hf st hm n rest href hr
  exact sum_placed R hf st hm n href hr

theorem user_sieve {f : UInt64 → UInt64} (h : f = _root_.DivisorSum.divisorSum) (name : String) :
    ComputesSieved f name := by
  subst h
  intro A R old M hf st hm n rest href hr
  exact sieve_placed R hf st hm n href hr

end LeanNative.Loop
