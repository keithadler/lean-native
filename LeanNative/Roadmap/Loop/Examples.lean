import LeanNative.Roadmap.Loop.Demos
import LeanNative.Roadmap.Loop.Witness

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

/-- The meanings are the intended numbers: the gcd is 105 = 0b1101001. -/
theorem values : maxSubarray.denote [.bytes threeWords] = .word .i64 5 ∧
    sumSquares.denote [.word .i64 5] = .word .i64 30 ∧
    gcdBits.denote [.word .i64 1155, .word .i64 1470] = .word .i64 4 ∧
    windowSums.denote [.bytes threeWords, .word .i64 2] =
      .buf ⟨#[254, 255, 255, 255, 255, 255, 255, 255, 252, 255, 255, 255, 255, 255, 255, 255]⟩ := by
  decide +kernel

end LeanNative.Loop.Demo
