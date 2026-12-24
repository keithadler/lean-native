import LeanNative.Proofs.Par.LL.Witness

/-!
# The missing check

`threadsOk` leaves two things open that the theorem needs. `rtOk` is the check that closes them; the
proposal is to add it to `threadsOk` as one more conjunct. With it the theorem has no premise about
names left, and the runtime functions are declared with the types of the C code.
-/

set_option autoImplicit false

namespace ThreadRules.LL

open LeanNative.Backend.TargetIR LeanNative.Backend.LLVMAst

/-- The runtime functions that the parent calls, with the types of the C code. -/
def rtExterns : List LLVMExtern :=
  [{ name := "lean_native_rt_alloc_ctor", retTy := .ptr 0, paramTys := [.int .i32, .int .i32, .int .i32] },
   { name := "lean_native_rt_ctor_set_uint64", retTy := .void, paramTys := [.ptr 0, .int .i32, .int .i64] },
   { name := "lean_native_rt_ctor_get_uint64", retTy := .int .i64, paramTys := [.ptr 0, .int .i32] },
   { name := "lean_native_rt_dec", retTy := .void, paramTys := [.ptr 0] }]

/-- They are declared, not defined, and `f` is not named like an LLVM intrinsic. -/
def rtOk (ll : LLVMModule) (f : String) : Bool :=
  rtExterns.all (fun x => ll.externs.contains x) && !"llvm.".toList.isPrefixOf f.toList

open LeanNative.IR.LNIR0 LeanNative.Replace

theorem names_of_check {m : Module} {ll : LLVMModule} {f : String} {e : Exp} {W minN : Nat}
    (h : threadsOk m ll f e W minN = true) (hr : rtOk ll f = true) : Names ll f := by
  unfold threadsOk at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨-, h2⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩ := h
  have h2 := of_decide_eq_true h2
  simp only [rtOk, Bool.and_eq_true, Bool.not_eq_true'] at hr
  constructor
  · intro n hn
    have hn : n ∈ rtExterns.map (·.name) := hn
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hn
    exact extern_free h2 (by simpa using List.all_eq_true.mp hr.1 x hx)
  · intro hf
    have : ∀ g ∈ intrinsics, "llvm.".toList.isPrefixOf g.toList = true := by decide
    rw [this f hf] at hr
    exact Bool.noConfusion hr.2

/-- `threads_ok` for a module that also passes `rtOk`. -/
theorem threads_ok_checked {m : Module} {ll : LLVMModule} {f : String} {e : Exp} {W minN : Nat}
    (h : (threadsOk m ll f e W minN && rtOk ll f) = true) {O : Oracle} (R : Runtime O)
    {gl : List (GlobalSym × BitVec 64)} {a : BitVec 64} (ha : gl.lookup (startName f) = some a)
    (T : Threads O R.Room ll gl (startName f) a)
    (n : BitVec 64) {μ : ByteMem} (hm : WF μ) (hr : R.Room (2 * W) μ) :
    ∃ μ', μ'.allocs = μ.allocs ∧ Keeps (fun _ => True) μ μ' ∧
      Gives ll O gl w64 f [.bits .i64 n] μ (.bits .i64 (value e n)) μ' := by
  rw [Bool.and_eq_true] at h
  exact threads_ok h.1 (names_of_check h.1 h.2) R ha T n hm hr

end ThreadRules.LL

#print axioms ThreadRules.LL.threads_ok_checked
