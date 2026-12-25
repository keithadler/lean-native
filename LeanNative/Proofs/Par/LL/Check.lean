import LeanNative.Proofs.Par.LL.Witness
import LeanNative.Proofs.Par.ParCheck

/-!
# The check of the names

The last conjunct of `threadsOk`, `rtOk`, gives `Names`. So the theorem has no premise about names left, and the runtime functions are declared with the types of the C code.
-/

set_option autoImplicit false

namespace ThreadRules.LL

open LeanNative.Backend.TargetIR LeanNative.Backend.LLVMAst

open LeanNative.IR.LNIR0 LeanNative.Replace LeanNative.Backend.LLVMLower

theorem names_of_check {m : Module} {ll : LLVMModule} {f : String} {p : Plan} {W minN : Nat}
    (h : threadsOk m ll f p W minN = true) : Names ll f := by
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

/-- For a sum: the value of the sequential loop itself. -/
theorem outV_sum (e : Exp) (n : BitVec 64) : outV (.sum e) (UInt64.ofBitVec (seqVal (.sum e) n [])) = .bits .i64 (value e n) :=
  congrArg (LLVMVal.bits .i64) (BitVec.setWidth_eq _)

/-- For a fold: the step of the source folded over the bytes, then its last expression. -/
theorem outV_fold {F : Fold} (hp : (Plan.fold F).ok = true) {d : ByteArray} (hs : d.size < 2 ^ 63) :
    outV (.fold F) (UInt64.ofBitVec (seqVal (.fold F) (BitVec.ofNat 64 d.size) [.bytes d])) =
      .bits (intWidthOfScalar (scal (.fold F)))
        (BitVec.ofNat _ (F.finish.val ((d.data.toList.map (·.toNat)).foldl F.stepV F.seeds) 0)) :=
  congrArg (LLVMVal.bits _) ((BitVec.ofNat_toNat ..).symm.trans (congrArg (BitVec.ofNat _) (fold_value hp (Nat.lt_trans hs (by decide)))))

/-- `threads_ok` without a premise about names, for a sum: a call returns the value of the sequential loop. -/
theorem threads_ok_checked {m : Module} {ll : LLVMModule} {f : String} {e : Exp} {W minN : Nat}
    (h : threadsOk m ll f (.sum e) W minN = true) {O : Oracle} (R : Runtime O)
    {gl : List (GlobalSym × BitVec 64)} {a : BitVec 64} (ha : gl.lookup (startName f) = some a)
    (T : Threads O R.Room rtNames ll gl (startName f) a)
    (n : BitVec 64) {μ : ByteMem} (hm : Heap μ) (hr : R.Room ((2 + T.cost) * W) μ) :
    ∃ μ', μ'.allocs = μ.allocs ∧ Keeps (fun _ => True) μ μ' ∧
      Gives ll O gl w64 f [.bits .i64 n] μ (.bits .i64 (value e n)) μ' :=
  outV_sum e n ▸ threads_ok h (names_of_check h) R ha T (.sum e n) hm hr

/-- The same for a fold: called with the array object at `a'` that holds the bytes `d`, `f` returns the step of the
source folded over these bytes and then its last expression, for every `W` and whichever starts are refused. -/
theorem threads_ok_fold {m : Module} {ll : LLVMModule} {f : String} {F : Fold} {W minN : Nat}
    (h : threadsOk m ll f (.fold F) W minN = true) {O : Oracle} (R : Runtime O)
    {gl : List (GlobalSym × BitVec 64)} {a : BitVec 64} (ha : gl.lookup (startName f) = some a)
    (T : Threads O R.Room rtNames ll gl (startName f) a)
    {μ : ByteMem} {a' : Nat} {d : ByteArray} (hd : Arr μ a' d) (hm : Heap μ) (hr : R.Room ((2 + T.cost) * W) μ) :
    ∃ μ', μ'.allocs = μ.allocs ∧ Keeps (fun _ => True) μ μ' ∧
      Gives ll O gl (retT (.fold F)) f [.ptr (BitVec.ofNat 64 a')] μ
        (.bits (intWidthOfScalar (scal (.fold F))) (BitVec.ofNat _ (F.finish.val ((d.data.toList.map (·.toNat)).foldl F.stepV F.seeds) 0))) μ' :=
  outV_fold (accepted h).plan hd.small ▸ threads_ok h (names_of_check h) R ha T (.fold F hd) hm hr

end ThreadRules.LL
