import LeanNative.Roadmap.Loop.WrapKernel
import LeanNative.Driver.WalshGuard

/-!
# The Walsh transform, from the Lean function to the called function

The wrapper around `plain`, the kernel of `Walsh.walshHadamard : Array UInt32 → Array UInt32`. The
argument may be owned or borrowed.
-/

set_option linter.unusedSimpArgs false

namespace LeanNative.Loop

open LeanNative.Backend.TargetIR LeanNative.Backend.LLVMAst
open LeanNative.LoopABI (Ptr offset Object accepts accepts_iff plain)
open LeanNative.Loop.Walsh (slots size_slots)

theorem powerE_eval (n : Exp .i64) (env : Env) : truth ((powerE n).eval env) = accepts (n.eval env) := by
  simp only [powerE, truth_andE]
  have h : ∀ x : BitVec 64, (truth (BitVec.ofBool ((x &&& (x - 1)) == 0)) &&
      (truth (BitVec.ofBool (x.ult (BitVec.ofNat 64 (2 ^ 32)))) && truth (BitVec.ofBool (x != 0)))) =
        accepts x := fun x => by simp only [truth_ofBool]; rfl
  exact h (n.eval env)

theorem walsh_wraps (name old : String) (o : Bool) : (walshDesc name old o).Wraps plain :=
  ⟨rfl, rfl, by decide, rfl⟩

theorem lenE_eval {a : Array UInt32} (h : (slots a).size < 2 ^ 64) {env : Env} {j : Nat}
    (he : env.get (.i64, j) = BitVec.ofNat 64 (slots a).size) :
    (lenE j).eval env = BitVec.ofNat 64 a.size :=
  (slotCount_eval (e := .var j) he h).trans (by rw [size_slots, Nat.mul_div_cancel _ (by decide)])

theorem small_eval {b : ByteArray} (h : b.size < 2 ^ 64) {env : Env} {j : Nat}
    (he : env.get (.i64, j) = BitVec.ofNat 64 b.size) :
    truth ((Exp.cmp .ult (.var (w := .i64) j) (.lit (BitVec.ofNat 64 (2 ^ 63)))).eval env) =
      decide (b.size < 2 ^ 63) := by
  refine (truth_ofBool _).trans ?_
  show BitVec.ult (env.get (.i64, j)) (BitVec.ofNat 64 (2 ^ 63)) = _
  rw [he]
  show decide ((BitVec.ofNat 64 b.size).toNat < _) = _
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h]; rfl

/-- **The guard is right**: it holds for the sizes for which the kernel is proved. -/
theorem walsh_hit (name old : String) (o : Bool) {a : Array UInt32} (h : (slots a).size < 2 ^ 64) :
    (walshDesc name old o).hit [.bytes (slots a)] = true ↔ a.size < 2 ^ 32 ∧ ∃ k, a.size = 2 ^ k := by
  have hs := size_slots a
  have he : ((walshDesc name old o).env [.bytes (slots a)]).get (.i64, 0) =
      BitVec.ofNat 64 (slots a).size := Env.get_set_same ..
  have h1 : (walshDesc name old o).hit [.bytes (slots a)] =
      (decide ((slots a).size < 2 ^ 63) && accepts (BitVec.ofNat 64 a.size)) := by
    refine (truth_andE _ _ _).trans ?_
    refine congr (congrArg and ((truth_andE _ _ _).trans ?_)) ((powerE_eval _ _).trans ?_)
    · rw [small_eval h he]; exact Bool.and_true _
    · rw [lenE_eval h he]
  have h2 := accepts_iff (BitVec.ofNat 64 a.size)
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at h2
  rw [h1, Bool.and_eq_true, h2, decide_eq_true_eq]
  constructor
  · exact fun h => h.2
  · exact fun h => ⟨by omega, h⟩

theorem walsh_size (name old : String) (o : Bool) (a : Array UInt32) :
    (walshDesc name old o).size [.bytes (slots a)] = BitVec.ofNat 64 (slots a).size := Env.get_set_same ..

theorem walsh_safe (name old : String) (o : Bool) {a : Array UInt32} (h : (slots a).size < 2 ^ 64) :
    (walshDesc name old o).Safe plain [.bytes (slots a)] (4 * a.size + 32) := by
  intro hh
  obtain ⟨small, power⟩ := (walsh_hit name old o h).mp hh
  obtain ⟨ok, _, used⟩ := Walsh.callerK_correct (elt := .var 0) (bias := .lit 0) (e := id) (c := 0)
    (fun _ => rfl) (fun _ => rfl) a power small
  refine ⟨ok, Nat.le_of_eq used, ?_⟩
  show ((walshDesc name old o).size _).toNat < 2 ^ 63 ∧ ((walshDesc name old o).size _).toNat % 8 = 0
  have hs := size_slots a
  rw [walsh_size, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h]
  omega

/-- **From `Walsh.walshHadamard` to the called function.** The argument is an object for `a`.
If `a` has a power of two of elements, less than `2^32`, the call returns a new object for
`walshHadamard a`; an owned argument is given back, all else is as before. In all other cases the call is
the call of the original function. `R`, `href` and `hr` are about the runtime: what its functions do, that
the caller holds a reference to an owned argument, and that there is memory. -/
theorem walsh_placed {A : Allocator} (R : Runtime A) {name old : String} {owned : Bool}
    {M : LLVMModule}
    (hf : (walshDesc name old owned).placed plain M = true) (st : ExecState) (hm : WF st.mem)
    {p : Ptr} {a : Array UInt32} (ho : Object st.mem p 8 a.size (slots a)) {rest : List Ptr}
    (href : R.refs.Refs st.mem ((if owned then [p] else []) ++ rest))
    (hr : a.size < 2 ^ 32 → A.Room (4 * a.size + 32 + allocCost (24 + 8 * a.size)) st.mem) :
    let out := _root_.Walsh.walshHadamard a
    ((a.size < 2 ^ 32 ∧ ∃ k, a.size = 2 ^ k) → ∃ q m', New st.mem m' q 8 246 0 out.size (slots out) ∧
      Kept st.mem m' (if owned then [p] else []) rest ∧ R.refs.Refs m' rest ∧ WF m' ∧
      ∃ F, ∀ f, F ≤ f → ∀ dst, runCallWith M f st (some dst) .ccc ptrTy name [.ptr p] A.oracle =
        .inr (bindReg { st with mem := m' } dst (.ptr q))) ∧
    (¬ (a.size < 2 ^ 32 ∧ ∃ k, a.size = 2 ^ k) → ∀ f dst,
      runCallWith M (f + 2) st (some dst) .ccc ptrTy name [.ptr p] A.oracle =
        runCallWith M (f + 1) st (some dst) .ccc ptrTy old [.ptr p] A.oracle) := by
  intro out
  have hrep : ObjRep st.mem (walshDesc name old owned).params [.bytes (slots a)] [.ptr p] :=
    .words owned a p ho .nil
  have hs := hrep.lt hm _ (List.mem_singleton.mpr rfl)
  have hown : ownedPtrs (walshDesc name old owned).params [.ptr p] = if owned then [p] else [] := by
    cases owned <;> rfl
  have hit := walsh_hit name old owned hs
  obtain ⟨hL, hM⟩ := Desc.placed_links hf
  have hD := wrap_correct R hL (walsh_wraps name old owned) hM st hm hrep (walsh_safe name old owned hs)
    (rest := rest) (by rw [hown]; exact href) (fun h => by
      have h1 := (hit.mp h).1
      have : (walshDesc name old owned).cost [.bytes (slots a)] = allocCost (24 + 8 * a.size) := by
        show allocCost (24 + ((walshDesc name old owned).size _).toNat) = _
        rw [walsh_size, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hs, size_slots, Nat.mul_comm]
      rw [this]; exact hr h1)
  obtain ⟨h1, h2⟩ := hD
  constructor
  · intro hc
    obtain ⟨v, m', g, h3⟩ := h1 (hit.mpr hc)
    obtain ⟨q, b, e, rfl, g⟩ : ∃ q b, plain.denote [.bytes (slots a)] = .buf b ∧ v = .ptr q ∧
      New st.mem m' q 8 246 0 (b.size / 8) b := g
    have hd := (Walsh.callerK_correct (elt := .var 0) (bias := .lit 0) (e := id) (c := 0)
      (fun _ => rfl) (fun _ => rfl) a hc.2 hc.1).2.1
    obtain rfl : slots out = b := Res.buf.inj (hd.symm.trans e)
    rw [size_slots, Nat.mul_div_cancel _ (by decide)] at g
    rw [hown] at h3
    exact ⟨q, m', g, h3⟩
  · intro hc
    exact h2 (by rw [Bool.eq_false_iff]; exact fun h => hc (hit.mp h))

/-- `walsh_placed` for the module of the kernel and the wrapper alone. The argument is an object for `a`.
If `a` has a power of two of elements, less than `2^32`, the call returns a new object for
`walshHadamard a`; an owned argument is given back, all else is as before. In all other cases the call is
the call of the original function. `R`, `href` and `hr` are about the runtime: what its functions do, that
the caller holds a reference to an owned argument, and that there is memory. -/
theorem walsh_correct {A : Allocator} (R : Runtime A) {name old : String} {owned : Bool}
    (hf : (walshDesc name old owned).fresh (lowerModule plain) = true) (st : ExecState) (hm : WF st.mem)
    {p : Ptr} {a : Array UInt32} (ho : Object st.mem p 8 a.size (slots a)) {rest : List Ptr}
    (href : R.refs.Refs st.mem ((if owned then [p] else []) ++ rest))
    (hr : a.size < 2 ^ 32 → A.Room (4 * a.size + 32 + allocCost (24 + 8 * a.size)) st.mem) :
    let M := wrapInto (walshDesc name old owned) (lowerModule plain)
    let out := _root_.Walsh.walshHadamard a
    ((a.size < 2 ^ 32 ∧ ∃ k, a.size = 2 ^ k) → ∃ q m', New st.mem m' q 8 246 0 out.size (slots out) ∧
      Kept st.mem m' (if owned then [p] else []) rest ∧ R.refs.Refs m' rest ∧ WF m' ∧
      ∃ F, ∀ f, F ≤ f → ∀ dst, runCallWith M f st (some dst) .ccc ptrTy name [.ptr p] A.oracle =
        .inr (bindReg { st with mem := m' } dst (.ptr q))) ∧
    (¬ (a.size < 2 ^ 32 ∧ ∃ k, a.size = 2 ^ k) → ∀ f dst,
      runCallWith M (f + 2) st (some dst) .ccc ptrTy name [.ptr p] A.oracle =
        runCallWith M (f + 1) st (some dst) .ccc ptrTy old [.ptr p] A.oracle) :=
  walsh_placed R (Desc.placed_wrapInto (walsh_wraps name old owned).check hf) st hm ho href hr

end LeanNative.Loop
