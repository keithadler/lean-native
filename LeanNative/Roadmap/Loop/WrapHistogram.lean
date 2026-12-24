import LeanNative.Roadmap.Loop.WrapWalsh
import LeanNative.Roadmap.Loop.HistogramProof

/-!
# The histogram, from the Lean function to the called function

The wrapper around `Hist.hist`, the kernel of `Histogram.histogram : ByteArray → Array UInt32`. The argument may
be owned or borrowed. The guard is `true`; every wrapper itself asks that the size is below `2 ^ 63`.
-/

set_option linter.unusedSimpArgs false

namespace LeanNative.Loop

open LeanNative.Backend.TargetIR LeanNative.Backend.LLVMAst
open LeanNative.LoopABI (Ptr Object)
open LeanNative.Loop.Walsh (slots size_slots)
open LeanNative.Loop.Hist (hist)

theorem hist_wraps (name old : String) (o : Bool) : (histDesc name old o).Wraps hist :=
  ⟨rfl, rfl, Hist.hist_check, rfl⟩

theorem hist_hit (name old : String) (o : Bool) {a : ByteArray} (h : a.size < 2 ^ 64) :
    (histDesc name old o).hit [.bytes a] = decide (a.size < 2 ^ 63) := by
  have he : ((histDesc name old o).env [.bytes a]).get (.i64, 0) = BitVec.ofNat 64 a.size :=
    Env.get_set_same ..
  refine (truth_andE _ _ _).trans ?_
  refine (congr (congrArg and ((truth_andE _ _ _).trans ?_)) (rfl : _ = true)).trans (Bool.and_true _)
  rw [small_eval h he]; exact Bool.and_true _

/-- **The function called `name` computes `f : ByteArray → Array UInt32`.** In every module that passes the
check, for every byte array object `p` with the value `a`, smaller than `2 ^ 63` bytes: the call returns a new
object with the value `f a`; an owned argument is given back and all other live blocks stay as they are. For a
larger array the call is the call of the function that Lean compiled. -/
def ComputesBytes (f : ByteArray → Array UInt32) (name : String) : Prop :=
  ∀ {A : Allocator} (R : Runtime A) (old : String) (owned : Bool) (M : LLVMModule),
    (histDesc name old owned).placed hist M = true →
  ∀ (st : ExecState), WF st.mem → ∀ (p : Ptr) (a : ByteArray), Object st.mem p 1 a.size a →
  ∀ (rest : List Ptr), R.refs.Refs st.mem ((if owned then [p] else []) ++ rest) →
    A.Room (2080 + allocCost (24 + 2048)) st.mem →
    (a.size < 2 ^ 63 → ∃ q m', New st.mem m' q 8 246 0 (f a).size (slots (f a)) ∧
      Kept st.mem m' (if owned then [p] else []) rest ∧ R.refs.Refs m' rest ∧ WF m' ∧
      ∃ F, ∀ n, F ≤ n → ∀ dst, runCallWith M n st (some dst) .ccc ptrTy name [.ptr p] A.oracle =
        .inr (bindReg { st with mem := m' } dst (.ptr q))) ∧
    (¬ a.size < 2 ^ 63 → ∀ n dst,
      runCallWith M (n + 2) st (some dst) .ccc ptrTy name [.ptr p] A.oracle =
        runCallWith M (n + 1) st (some dst) .ccc ptrTy old [.ptr p] A.oracle)

/-- **From the function in the user's file to the called function.** -/
theorem user_histogram {f : ByteArray → Array UInt32} (h : f = Histogram.histogram) (name : String) :
    ComputesBytes f name := by
  intro A R old owned M hf st hm p a ho rest href hr
  have hrep : ObjRep st.mem (histDesc name old owned).params [.bytes a] [.ptr p] := .bytes owned a p ho .nil
  have hs := hrep.lt hm _ (List.mem_singleton.mpr rfl)
  have hown : ownedPtrs (histDesc name old owned).params [.ptr p] = if owned then [p] else [] := by
    cases owned <;> rfl
  have hit := hist_hit name old owned hs
  obtain ⟨hL, hM⟩ := Desc.placed_links hf
  obtain ⟨h1, h2⟩ := wrap_correct R hL (hist_wraps name old owned) hM st hm hrep (need := 2080)
    (fun hh => by
      obtain ⟨ok, _, used⟩ := Hist.user_histogram h a (of_decide_eq_true (hit.symm.trans hh))
      exact ⟨ok, Nat.le_of_eq used,
        (by decide : (2048#64 : BitVec 64).toNat < 2 ^ 63 ∧ (2048#64 : BitVec 64).toNat % 8 = 0)⟩)
    (rest := rest) (by rw [hown]; exact href) (fun _ => hr)
  constructor
  · intro hc
    obtain ⟨v, m', g, h3⟩ := h1 (hit.trans (decide_eq_true hc))
    obtain ⟨q, b, e, rfl, g⟩ : ∃ q b, hist.denote [.bytes a] = .buf b ∧ v = .ptr q ∧
      New st.mem m' q 8 246 0 (b.size / 8) b := g
    obtain rfl : slots (f a) = b := Res.buf.inj ((Hist.user_histogram h a hc).2.1.symm.trans e)
    rw [size_slots, Nat.mul_div_cancel _ (by decide)] at g
    rw [hown] at h3
    exact ⟨q, m', g, h3⟩
  · intro hc
    exact h2 (hit.trans (decide_eq_false hc))

end LeanNative.Loop
