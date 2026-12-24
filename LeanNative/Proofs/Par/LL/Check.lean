import LeanNative.Proofs.Par.LL.Witness

/-!
# The check of the names

The last conjunct of `threadsOk`, `rtOk`, gives `Names`. So the theorem has no premise about names left, and the runtime functions are declared with the types of the C code.
-/

set_option autoImplicit false

namespace ThreadRules.LL

open LeanNative.Backend.TargetIR LeanNative.Backend.LLVMAst

open LeanNative.IR.LNIR0 LeanNative.Replace

theorem names_of_check {m : Module} {ll : LLVMModule} {f : String} {e : Exp} {W minN : Nat}
    (h : threadsOk m ll f e W minN = true) : Names ll f := by
  unfold threadsOk at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨-, h2⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, hr⟩ := h
  have h2 := of_decide_eq_true h2
  simp only [rtOk, Bool.and_eq_true, Bool.not_eq_true'] at hr
  constructor
  · intro n hn
    have hn : n ∈ rtExterns.map (·.name) := hn
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hn
    exact extern_free h2 (by simpa using List.all_eq_true.mp hr.1.2 x hx)
  · intro hf
    have : ∀ g ∈ intrinsics, "llvm.".toList.isPrefixOf g.toList = true := by decide
    rw [this f hf] at hr
    exact Bool.noConfusion hr.2

/-- `threads_ok` without a premise about names. -/
theorem threads_ok_checked {m : Module} {ll : LLVMModule} {f : String} {e : Exp} {W minN : Nat}
    (h : threadsOk m ll f e W minN = true) {O : Oracle} (R : Runtime O)
    {gl : List (GlobalSym × BitVec 64)} {a : BitVec 64} (ha : gl.lookup (startName f) = some a)
    (T : Threads O R.Room rtNames ll gl (startName f) a)
    (n : BitVec 64) {μ : ByteMem} (hm : Heap μ) (hr : R.Room ((2 + T.cost) * W) μ) :
    ∃ μ', μ'.allocs = μ.allocs ∧ Keeps (fun _ => True) μ μ' ∧
      Gives ll O gl w64 f [.bits .i64 n] μ (.bits .i64 (value e n)) μ' := by
  exact threads_ok h (names_of_check h) R ha T n hm hr

end ThreadRules.LL

#print axioms ThreadRules.LL.threads_ok_checked
