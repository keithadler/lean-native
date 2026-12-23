import LeanNative.Roadmap.Loop.Demos
import LeanNative.Roadmap.Loop.Witness
import LeanNative.Roadmap.Loop.SSAProof

/-! # The premises of the theorems hold for concrete programs and inputs -/

namespace LeanNative.Loop.Demo

open LeanNative.Backend.TargetIR LeanNative.Backend.LLVMAst

/-! ## A: sum of squares, for every `n` -/

theorem loop_frame {f : Nat → St → St} (h : ∀ i s, (f i s).ok = s.ok ∧ (f i s).used = s.used)
    (d : Nat) : ∀ n i s, (loop f d n i s).ok = s.ok ∧ (loop f d n i s).used = s.used
  | 0, _, _ => ⟨rfl, rfl⟩
  | n + 1, i, s =>
    have h1 := loop_frame h d n (i + d) (f i s)
    ⟨h1.1.trans (h i s).1, h1.2.trans (h i s).2⟩

theorem sumSquares_run (n : BitVec 64) :
    sumSquares.inBounds [.word .i64 n] = true ∧ sumSquares.used [.word .i64 n] = 0 := by
  have hn := n.isLt
  have h := loop_frame (f := fun i t => (Stmt.set .i64 2 (v64 2 + v64 1 * v64 1)).exec
    (inputBuf [.word .i64 n]) (t.setVar (.i64, 1) (BitVec.ofNat 64 i))) (fun _ _ => ⟨rfl, rfl⟩) 1
    (trip 0 n.toNat 1) 0
    (({ vars := [⟨(.i64, 0), n⟩] } : St).need (decide (1 ≠ 0 ∧ n.toNat + 1 ≤ 2 ^ 64)))
  refine ⟨h.1.trans ?_, h.2⟩
  show (true && decide (1 ≠ 0 ∧ n.toNat + 1 ≤ 2 ^ 64)) = true
  simp only [Bool.true_and, decide_eq_true_eq]
  omega

/-- The premises of `lower_exec` hold for `sumSquares` on every word. -/
theorem sumSquares_exec (A : Allocator) (hA : A.Room 0 {}) (n : BitVec 64) :
    ∃ F v m', Returns A {} (sumSquares.denote [.word .i64 n]) v m' ∧ ∀ f, F ≤ f →
      execFn (lowerModule sumSquares) (lower sumSquares) [.bits .i64 n] f A.oracle =
        .returned (some v) :=
  lower_exec A sumSquares (by decide) (.word .i64 n .nil) (sumSquares_run n).1
    ((sumSquares_run n).2 ▸ hA)

/-! ## B: the Walsh transform of 4 words -/

def walshArgs : List Arg := [.word .i64 2, .word .i32 7]

theorem walsh_exec : ∃ F v m', Returns bump {} (walshSeed.denote walshArgs) v m' ∧ ∀ f, F ≤ f →
    execFn (lowerModule walshSeed) (lower walshSeed) [.bits .i64 2, .bits .i32 7] f bump.oracle =
      .returned (some v) :=
  lower_exec bump walshSeed (by decide) (.word .i64 2 (.word .i32 7 .nil)) (by decide +kernel)
    (bump_room (by decide +kernel))

/-! ## C and D: borrowed memory -/

/-- The words 5, -7, 3. -/
def threeWords : ByteArray :=
  ⟨#[5, 0, 0, 0, 0, 0, 0, 0, 249, 255, 255, 255, 255, 255, 255, 255, 3, 0, 0, 0, 0, 0, 0, 0]⟩

/-- A read-only block at 4096 with these words. -/
def threeMem : ByteMem :=
  { cells := (List.range 24).map fun i => (4096 + i, .init (getB threeWords i).toBitVec)
    allocs := [⟨4096, 24, 8, false⟩]
    nextAlloc := 4120 }

theorem threeMem_wf : WF threeMem :=
  ⟨fun k h => by
    obtain rfl := List.mem_singleton.mp h
    exact ⟨by decide, by decide, by decide⟩, List.pairwise_singleton _ _⟩

theorem threeMem_borrowed : Borrowed threeMem 4096 threeWords :=
  ⟨by decide, fun _ => ⟨_, List.mem_singleton.mpr rfl, by decide, by decide⟩,
    show ∀ i, i < 24 → threeMem.readByte (4096 + i) = .init (getB threeWords i).toBitVec by
      decide +kernel⟩

theorem threeMem_room {r : Nat} (h : r < 2 ^ 63) : bump.Room r threeMem :=
  ⟨fun k h => by obtain rfl := List.mem_singleton.mp h; decide,
    by show max 4120 4096 + r < _; omega⟩

theorem maxSubarray_call : ∃ F v m',
    Returns bump threeMem (maxSubarray.denote [.bytes threeWords]) v m' ∧ ∀ f, F ≤ f → ∀ dst,
      runCallWith (lowerModule maxSubarray) f { mem := threeMem } (some dst) .ccc (.int .i64)
          "k1_max_subarray" [.ptr 4096, .bits .i64 24] bump.oracle =
        .inr (bindReg { mem := m' } dst v) :=
  lower_correct bump maxSubarray _ (by decide) (lowerModule_hosts (by decide)) { mem := threeMem }
    threeMem_wf (.bytes threeWords 4096 threeMem_borrowed .nil) (by decide +kernel)
    (threeMem_room (by decide +kernel))

theorem windowSums_call : ∃ F v m',
    Returns bump threeMem (windowSums.denote [.bytes threeWords, .word .i64 2]) v m' ∧
    ∀ f, F ≤ f → ∀ dst,
      runCallWith (lowerModule windowSums) f { mem := threeMem } (some dst) .ccc ptrTy
          "k1_window_sums" [.ptr 4096, .bits .i64 24, .bits .i64 2] bump.oracle =
        .inr (bindReg { mem := m' } dst v) :=
  lower_correct bump windowSums _ (by decide) (lowerModule_hosts (by decide)) { mem := threeMem }
    threeMem_wf (.bytes threeWords 4096 threeMem_borrowed (.word .i64 2 .nil)) (by decide +kernel)
    (threeMem_room (by decide +kernel))

/-! ## E: a buffer lent by the caller, whose old bytes are poison -/

def lentMem : ByteMem :=
  { threeMem with allocs := ⟨8192, 40, 8, true⟩ :: threeMem.allocs, nextAlloc := 8232 }

theorem prefixInto_call : ∃ F m',
    Fills lentMem (prefixInto.denote [.bytes threeWords]) 8200 32 m' ∧ ∀ f, F ≤ f → ∀ dst,
      runCallWith (lowerModule prefixInto) f { mem := lentMem } (some dst) .ccc ptrTy
          "k1_prefix_into" [.ptr 4096, .bits .i64 24, .ptr 8200, .bits .i64 32] bump.oracle =
        .inr (bindReg { mem := m' } dst (.ptr 8200)) :=
  lower_into_correct bump prefixInto _ (by decide) (lowerModule_hosts (by decide))
    { mem := lentMem }
    ⟨fun k h => by
      rcases List.mem_cons.mp h with rfl | h
      · exact ⟨by decide, by decide, by decide⟩
      · exact threeMem_wf.sane k h,
      List.pairwise_cons.mpr ⟨fun k h => by
        obtain rfl := List.mem_singleton.mp h
        exact Or.inr (by decide), threeMem_wf.apart⟩⟩
    (.bytes threeWords 4096 ⟨by decide, fun _ =>
      ⟨_, List.mem_cons_of_mem _ (List.mem_singleton.mpr rfl), by decide, by decide⟩,
      threeMem_borrowed.bytes⟩ .nil) (by decide +kernel)
    ⟨fun k h => by
      rcases List.mem_cons.mp h with rfl | h
      · decide
      · obtain rfl := List.mem_singleton.mp h
        decide, by decide +kernel⟩ rfl
    (fun _ => ⟨_, List.mem_cons_self .., rfl, by decide, by decide, fun q h => by
      obtain rfl := List.mem_singleton.mp h
      unfold In; decide⟩)

/-! ## F: `while_` and `popcount` -/

theorem gcdBits_exec : ∃ F v m',
    Returns bump {} (gcdBits.denote [.word .i64 1155, .word .i64 1470]) v m' ∧ ∀ f, F ≤ f →
      execFn (lowerModule gcdBits) (lower gcdBits) [.bits .i64 1155, .bits .i64 1470] f
        bump.oracle = .returned (some v) :=
  lower_exec bump gcdBits (by decide) (.word .i64 1155 (.word .i64 1470 .nil)) (by decide +kernel)
    (bump_room (by decide +kernel))

/-! ## G: lanes -/

/-- 17 words of 32 bits: 1000003 * i modulo 2^32 for i = 1 … 17, the last one the largest. -/
def manyWords : ByteArray :=
  writeWords (zeros 68) 0 4 ((List.range 17).map fun i => 1000003 * (i + 1))

/-- A read-only block at 4096 with these words, and a writable block of poison at 8192. -/
def laneMem : ByteMem :=
  { cells := (List.range 68).map fun i => (4096 + i, .init (getB manyWords i).toBitVec)
    allocs := [⟨8192, 100, 8, true⟩, ⟨4096, 68, 8, false⟩]
    nextAlloc := 8292 }

theorem laneMem_wf : WF laneMem :=
  ⟨fun k h => by
    rcases List.mem_cons.mp h with rfl | h
    · exact ⟨by decide, by decide, by decide⟩
    · obtain rfl := List.mem_singleton.mp h
      exact ⟨by decide, by decide, by decide⟩,
    List.pairwise_cons.mpr ⟨fun k h => by
      obtain rfl := List.mem_singleton.mp h
      exact Or.inr (by decide), List.pairwise_singleton _ _⟩⟩

theorem manyWords_size : manyWords.size = 68 := by decide +kernel

theorem laneMem_borrowed : Borrowed laneMem 4096 manyWords :=
  ⟨by rw [manyWords_size]; decide,
    fun _ => ⟨_, List.mem_cons_of_mem _ (List.mem_singleton.mpr rfl), by decide, by
      rw [manyWords_size]; decide⟩,
    fun i h => by
      rw [manyWords_size] at h
      exact (show ∀ i, i < 68 → laneMem.readByte (4096 + i) = .init (getB manyWords i).toBitVec by
        decide +kernel) i h⟩

theorem laneMem_arg {ps : List PTy} {xs : List Arg} {vs : List LLVMVal}
    (h : ArgsRep laneMem ps xs vs) : ArgsRep laneMem (.bytes :: ps) (.bytes manyWords :: xs)
      (.ptr 4096 :: .bits .i64 68 :: vs) := by
  have := ArgsRep.bytes manyWords 4096 laneMem_borrowed h
  rwa [manyWords_size] at this

theorem laneMem_room {r : Nat} (h : r < 2 ^ 63) : bump.Room r laneMem :=
  ⟨fun k h => by
    rcases List.mem_cons.mp h with rfl | h
    · decide
    · obtain rfl := List.mem_singleton.mp h
      decide, by show max 8292 4096 + r < _; omega⟩

theorem maxWord_call : ∃ F v m',
    Returns bump laneMem (maxWord.denote [.bytes manyWords]) v m' ∧ ∀ f, F ≤ f → ∀ dst,
      runCallWith (lowerModule maxWord) f { mem := laneMem } (some dst) .ccc (.int .i32)
          "k1_max_word" [.ptr 4096, .bits .i64 68] bump.oracle =
        .inr (bindReg { mem := m' } dst v) :=
  lower_correct bump maxWord _ (by decide) (lowerModule_hosts (by decide)) { mem := laneMem }
    laneMem_wf (laneMem_arg .nil) (by decide +kernel)
    (laneMem_room (by decide +kernel))

theorem mixWords_call : ∃ F m',
    Fills laneMem (mixWords.denote [.bytes manyWords, .word .i32 5000000]) 8216 68 m' ∧
    ∀ f, F ≤ f → ∀ dst,
      runCallWith (lowerModule mixWords) f { mem := laneMem } (some dst) .ccc ptrTy
          "k1_mix_words" [.ptr 4096, .bits .i64 68, .bits .i32 5000000, .ptr 8216, .bits .i64 68]
          bump.oracle =
        .inr (bindReg { mem := m' } dst (.ptr 8216)) := by
  have hs : mixWords.outSize [.bytes manyWords, .word .i32 5000000] = 68#64 := by decide +kernel
  have hp : inputPtrs [.bytes manyWords, .word .i32 5000000]
      [.ptr 4096, .bits .i64 68, .bits .i32 5000000] = [4096] := by decide +kernel
  have h := lower_into_correct bump mixWords _ (by decide) (lowerModule_hosts (by decide))
    (xs := [.bytes manyWords, .word .i32 5000000])
    (vals := [.ptr 4096, .bits .i64 68, .bits .i32 5000000]) (p := 8216)
    { mem := laneMem } laneMem_wf
    (laneMem_arg (.word .i32 5000000 .nil))
    (by decide +kernel) (laneMem_room (by decide +kernel)) rfl (by
      rw [hs]
      exact fun _ => ⟨_, List.mem_cons_self .., rfl, by decide, by decide, fun q h => by
        rw [hp] at h
        obtain rfl := List.mem_singleton.mp h
        unfold In; decide⟩)
  rw [hs] at h
  exact h

/-- The meanings are the intended numbers: the gcd is 105 = 0b1101001. -/
theorem values : maxSubarray.denote [.bytes threeWords] = .word .i64 5 ∧
    sumSquares.denote [.word .i64 5] = .word .i64 30 ∧
    gcdBits.denote [.word .i64 1155, .word .i64 1470] = .word .i64 4 ∧
    maxWord.denote [.bytes manyWords] = .word .i32 17000051 ∧
    windowSums.denote [.bytes threeWords, .word .i64 2] =
      .buf ⟨#[254, 255, 255, 255, 255, 255, 255, 255, 252, 255, 255, 255, 255, 255, 255, 255]⟩ := by
  decide +kernel

/-! ## SSA -/

/-- Reads input 7, which does not exist, in a branch that never runs. The old `check` accepted it and
the code used a register that nothing defines; `Stmt.sources` rejects it. -/
def badSource : K := ⟨"bad_source", [.word .i64],
  .ite (.lit 0#1) (.load .i64 1 (.inp 7) (.lit 0#64)) .skip, .word .i64 (.var 1)⟩

theorem badSource_rejected : badSource.check = false ∧ ssaCheck (lower badSource) = false := by
  constructor <;> decide +kernel

/-- `x` is defined twice: the interpreter runs it, LLVM rejects it. -/
def twice : LLVMFn := { name := "twice", retTy := .int .i64, params := [], blocks := [⟨"b", [],
  [.add "x" .none .i64 (.constInt .i64 1) (.constInt .i64 1),
    .add "x" .none .i64 (.reg "x") (.constInt .i64 1)], .ret (some (.int .i64, .reg "x"))⟩] }

theorem twice_rejected : ¬ SSA twice := fun h => absurd h.regs (by decide +kernel)

theorem maxWord_ssa : SSA (lower maxWord) := lower_ssa _ (by decide +kernel)
theorem mixWords_ssa : SSA (lower mixWords) := lower_ssa _ (by decide +kernel)
theorem prefixInto_ssa : SSA (lower prefixInto) := lower_ssa _ (by decide +kernel)

end LeanNative.Loop.Demo
