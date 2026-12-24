import LeanNative.Roadmap.Loop.WrapWalsh
import LeanNative.Driver.QueensDenote

/-!
# The queens count, from the Lean function to the called function

The wrapper around `placements 1 1`, the kernel of `fun n : UInt32 => place n n.toNat []`: the number of
ways to put `n` queens on a board of `n` rows. For more than 32 rows the original function is called.
-/

set_option linter.unusedSimpArgs false

namespace LeanNative.Loop

open LeanNative.Backend.TargetIR LeanNative.Backend.LLVMAst
open LeanNative.LoopABI (Ptr offset Object)
open LeanNative.Queens (place queens_denote)
open LeanNative.KRules (placements)

theorem queens_wraps (name old : String) : (queensDesc name old).Wraps (placements 1 1) :=
  ⟨rfl, rfl, by decide +kernel, _, rfl⟩

theorem count_hit (name old kernel : String) {top : Nat} (ht : top < 2 ^ 64) (x : BitVec 64) :
    (countDesc name old kernel top).hit [.word .i64 x] = decide (x.toNat ≤ top) := by
  have he : ((countDesc name old kernel top).env [.word .i64 x]).get (.i64, 0) = x := Env.get_set_same ..
  refine (truth_andE _ _ _).trans ((Bool.true_and _).trans ((truth_ofBool _).trans ?_))
  show BitVec.ule (((countDesc name old kernel top).env [.word .i64 x]).get (.i64, 0)) (BitVec.ofNat 64 top) = _
  rw [he]
  show decide (x.toNat ≤ (BitVec.ofNat 64 top).toNat) = _
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt ht]

/-- The kernel takes at most its one array of 1024 bytes. -/
theorem queens_used (xs : List Arg) : (placements 1 1).used xs ≤ allocCost 1024 := by
  show (((placements 1 1).run xs).used) ≤ _
  have h : ∀ (c : Exp .i1) (x : Exp .i64) (body : Stmt) (inp : Nat → ByteArray) (s : St), body.allocs = false →
      ((Stmt.ite c (.set .i64 7 x) (.alloc 1 1024 body)).exec inp s).used ≤ s.used + allocCost 1024 := by
    intro c x body inp s hb
    simp only [Stmt.exec]
    split
    · exact Nat.le_add_right _ _
    · exact Nat.le_of_eq (exec_used inp body hb _)
  have := h (.cmp .ult (KRules.q 0) 2) 1 Queens.outer (inputBuf xs) ((placements 1 1).start xs) (by decide +kernel)
  exact Nat.le_trans this (by show 0 + _ ≤ _; omega)

theorem word_arg (n : UInt32) : n.toBitVec.setWidth 64 = BitVec.ofNat 64 n.toNat := by
  refine BitVec.eq_of_toNat_eq ?_
  rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat]; rfl

/-- **From `fun n => place n n.toNat []` to the called function.** For at most 32 rows the call returns
the number that the Lean function returns, for more it is the call of the original function. All live
blocks stay as they are. -/
theorem queens_placed {A : Allocator} (R : Runtime A) {name old : String}
    {M : LLVMModule} (hf : (queensDesc name old).placed (placements 1 1) M = true) (st : ExecState)
    (hm : WF st.mem) (n : UInt32) {rest : List Ptr} (href : R.refs.Refs st.mem rest)
    (hr : A.Room (allocCost 1024) st.mem) :
    (n.toNat ≤ 32 → ∃ m', Kept st.mem m' [] rest ∧ R.refs.Refs m' rest ∧ WF m' ∧
      ∃ F, ∀ f, F ≤ f → ∀ dst,
        runCallWith M f st (some dst) .ccc (.int .i64) name [.bits .i32 n.toBitVec] A.oracle =
          .inr (bindReg { st with mem := m' } dst (.bits .i64 (place n n.toNat []).toBitVec))) ∧
    (¬ n.toNat ≤ 32 → ∀ f dst,
      runCallWith M (f + 2) st (some dst) .ccc (.int .i64) name [.bits .i32 n.toBitVec] A.oracle =
        runCallWith M (f + 1) st (some dst) .ccc (.int .i64) old [.bits .i32 n.toBitVec] A.oracle) := by
  have hrep : ObjRep st.mem (queensDesc name old).params [.word .i64 (BitVec.ofNat 64 n.toNat)]
      [.bits .i32 n.toBitVec] := word_arg n ▸ ObjRep.word .i32 .i64 n.toBitVec .nil
  have hit := count_hit name old (placements 1 1).name (top := 32) (by decide) (BitVec.ofNat 64 n.toNat)
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := n.toNat_lt; omega)] at hit
  obtain ⟨hL, hM⟩ := Desc.placed_links hf
  obtain ⟨h1, h2⟩ := wrap_correct R hL (queens_wraps name old) hM st hm hrep (need := allocCost 1024)
    (fun h => ⟨(queens_denote n (of_decide_eq_true (hit.symm.trans h))).1, queens_used _, trivial⟩)
    (rest := rest) href fun _ => hr
  constructor
  · intro hc
    obtain ⟨v, m', g, h3⟩ := h1 (hit.trans (decide_eq_true hc))
    obtain ⟨x, e, rfl⟩ : ∃ x, (placements 1 1).denote [.word .i64 (BitVec.ofNat 64 n.toNat)] = .word .i64 x ∧
      v = .bits .i64 x := g
    have hd := (queens_denote n hc).2
    obtain rfl : (place n n.toNat []).toBitVec = x := by
      have := hd.symm.trans e
      injection this
    exact ⟨m', h3⟩
  · intro hc
    exact h2 (hit.trans (decide_eq_false hc))

/-- `queens_placed` for the module of the kernel and the wrapper alone. For at most 32 rows the call returns
the number that the Lean function returns, for more it is the call of the original function. All live
blocks stay as they are. -/
theorem queens_correct {A : Allocator} (R : Runtime A) {name old : String}
    (hf : (queensDesc name old).fresh (lowerModule (placements 1 1)) = true) (st : ExecState)
    (hm : WF st.mem) (n : UInt32) {rest : List Ptr} (href : R.refs.Refs st.mem rest)
    (hr : A.Room (allocCost 1024) st.mem) :
    let M := wrapInto (queensDesc name old) (lowerModule (placements 1 1))
    (n.toNat ≤ 32 → ∃ m', Kept st.mem m' [] rest ∧ R.refs.Refs m' rest ∧ WF m' ∧
      ∃ F, ∀ f, F ≤ f → ∀ dst,
        runCallWith M f st (some dst) .ccc (.int .i64) name [.bits .i32 n.toBitVec] A.oracle =
          .inr (bindReg { st with mem := m' } dst (.bits .i64 (place n n.toNat []).toBitVec))) ∧
    (¬ n.toNat ≤ 32 → ∀ f dst,
      runCallWith M (f + 2) st (some dst) .ccc (.int .i64) name [.bits .i32 n.toBitVec] A.oracle =
        runCallWith M (f + 1) st (some dst) .ccc (.int .i64) old [.bits .i32 n.toBitVec] A.oracle) :=
  queens_placed R (Desc.placed_wrapInto (queens_wraps name old).check hf) st hm n href hr

end LeanNative.Loop
