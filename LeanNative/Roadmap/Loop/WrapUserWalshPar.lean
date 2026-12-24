import LeanNative.Roadmap.Loop.WalshParFits
import LeanNative.Roadmap.Loop.WrapUser
import LeanNative.Roadmap.Loop.WrapUserPar

/-!
# `walshHadamard` in the user's file, on several threads

As `ComputesWords`, for a module whose kernel is the stage `walshS`. The premise about threads is `Threads`, the
same one as for the other stages, for the start function of each of the two phases (`Starts`).
-/

namespace LeanNative.Loop

open LeanNative.Backend.TargetIR LeanNative.Backend.LLVMAst
open LeanNative.LoopABI (Ptr Object plain)
open LeanNative.Loop.Walsh (slots size_slots)
open LeanNative.Loop.WalshP (walshS walsh_fits)

/-- **The function called `name` computes `f : Array UInt32 → Array UInt32` on `W` threads**, for every array whose
size is a power of two below `2 ^ 32`, as `ComputesWords`. -/
def ComputesWordsPar (f : Array UInt32 → Array UInt32) (name : String) : Prop :=
  ∀ {A : Allocator} (R : Runtime A) (old : String) (owned : Bool) (W : Nat) (M : LLVMModule),
    (walshDesc name old owned).stagePlaced walshS W M = true →
  ∀ (st : ExecState) (T : Starts A M st.globals walshS.pars), (∀ k, A.Heap k → k.base % 8 = 0) →
    WF st.mem → ∀ (p : Ptr) (a : Array UInt32), Object st.mem p 8 a.size (slots a) →
  ∀ (rest : List Ptr), R.refs.Refs st.mem ((if owned then [p] else []) ++ rest) →
    (a.size < 2 ^ 32 → A.Room (walshS.need W T.cost (4 * a.size + 32) [.bytes (slots a)] +
      allocCost (24 + 8 * a.size)) st.mem) →
    ((a.size < 2 ^ 32 ∧ ∃ k, a.size = 2 ^ k) → ∃ q m', New st.mem m' q 8 246 0 (f a).size (slots (f a)) ∧
      Kept st.mem m' (if owned then [p] else []) rest ∧ R.refs.Refs m' rest ∧ WF m' ∧
      ∃ F, ∀ n, F ≤ n → ∀ dst, runCallWith M n st (some dst) .ccc ptrTy name [.ptr p] A.oracle =
        .inr (bindReg { st with mem := m' } dst (.ptr q))) ∧
    (¬ (a.size < 2 ^ 32 ∧ ∃ k, a.size = 2 ^ k) → SameCall A.oracle M st ptrTy name old [.ptr p])

theorem user_walsh_par {f : Array UInt32 → Array UInt32} (h : f = _root_.Walsh.walshHadamard) (name : String) :
    ComputesWordsPar f name := by
  subst h
  intro A R old owned W M hf st T hal hm p a ho rest href hr
  simp only [Desc.stagePlaced, Bool.and_eq_true] at hf
  have hL := Desc.alone_linked hf.1
  have hrep : ObjRep st.mem ((walshDesc name old owned).staged walshS).params [.bytes (slots a)] [.ptr p] :=
    .words owned a p ho .nil
  have hs := hrep.lt hm _ (List.mem_singleton.mpr rfl)
  have hown : ownedPtrs ((walshDesc name old owned).staged walshS).params [.ptr p] = if owned then [p] else [] := by
    cases owned <;> rfl
  have hit : ((walshDesc name old owned).staged walshS).hit [.bytes (slots a)] = true ↔
      a.size < 2 ^ 32 ∧ ∃ k, a.size = 2 ^ k := walsh_hit name old owned hs
  have hd := wrap_does R hL st hm hrep (r := plain.denote [.bytes (slots a)])
    (need := walshS.need W T.cost (4 * a.size + 32) [.bytes (slots a)]) (fun hh => by
      obtain ⟨small, k, hk⟩ := hit.mp hh
      have safe := walsh_safe name old owned hs hh
      exact ⟨pipe_gives (PipeStage.placed_linked hf.2) T hal (walsh_fits W hk small) safe.2.1, safe.2.2⟩)
    (rest := rest) (by rw [hown]; exact href) (fun hh => by
      have h1 := (hit.mp hh).1
      have : ((walshDesc name old owned).staged walshS).cost [.bytes (slots a)] = allocCost (24 + 8 * a.size) := by
        show allocCost (24 + ((walshDesc name old owned).size _).toNat) = _
        rw [walsh_size, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hs, size_slots, Nat.mul_comm]
      rw [this]; exact hr h1)
  refine ⟨fun hc => ?_, fun hc => hd.fallback (by rw [Bool.eq_false_iff]; exact fun h => hc (hit.mp h))⟩
  obtain ⟨v, m', g, h3⟩ := hd.fast (hit.mpr hc)
  obtain ⟨q, b, e, rfl, g⟩ : ∃ q b, plain.denote [.bytes (slots a)] = .buf b ∧ v = .ptr q ∧
    New st.mem m' q 8 246 0 (b.size / 8) b := g
  have hk := (Walsh.callerK_correct (elt := .var 0) (bias := .lit 0) (e := id) (c := 0)
    (fun _ => rfl) (fun _ => rfl) a hc.2 hc.1).2.1
  obtain rfl : slots (_root_.Walsh.walshHadamard a) = b := Res.buf.inj (hk.symm.trans e)
  rw [size_slots, Nat.mul_div_cancel _ (by decide)] at g
  rw [hown] at h3
  exact ⟨q, m', g, h3⟩

#guard [2, 4, 8, 16].all fun W => walshS.placed W (walshS.module W)

end LeanNative.Loop
