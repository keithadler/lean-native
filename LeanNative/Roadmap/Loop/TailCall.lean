import LeanNative.Roadmap.Loop.WrapView

/-! # A function that ends with a call of another one, and the pointer for a small `Nat` -/

namespace LeanNative.Loop.E3
open LeanNative.Backend.TargetIR LeanNative.Backend.LLVMAst LeanNative.Loop
open LeanNative.LoopABI (Ptr)

/-- A block that ends with a call and returns its value does what the call does. -/
theorem tail_call {M : LLVMModule} {O : Oracle} {k f : Nat} {fn : LLVMFn} {st s s' : ExecState} {l : BlockLabel}
    {is : List LLVMInstr} {x : RegName} {g : GlobalSym} {ops : List (LLVMType × Operand)} {args : List LLVMVal}
    (h : execInstrsBy (RC M O k) (commitPhis s []) is = .inr s')
    (hm : s'.mem = st.mem) (hg : s'.globals = st.globals)
    (ha : ops.map (fun a => evalTypedOperand s' a.1 a.2) = args) (dst : RegName) :
    ∃ res, execBlockBy (RC M O k) fn (f + 1) s ⟨l, [], is ++ [.call (some x) ptrTy g ops], .ret (some (ptrTy, .reg x))⟩ = res ∧
      handBack st dst res = runCallWith M k st (some dst) .ccc ptrTy g args O := by
  refine ⟨_, rfl, ?_⟩
  have e : ∀ rc : RunCall, execInstrsBy rc s' [.call (some x) ptrTy g ops] =
      match rc s' (some x) .ccc ptrTy g (ops.map (fun a => evalTypedOperand s' a.1 a.2)) with
      | .inl o => .inl o
      | .inr t => .inr t := fun rc => by
    simp only [execInstrsBy, stepInstrBy, show (ptrTy == pclTy) = false from rfl, show (ptrTy == cmpTy) = false from rfl, Bool.and_false, Bool.false_and,
      Bool.false_eq_true, ite_false]
    rfl
  have h' := (execInstrs_append (RC M O k) is [.call (some x) ptrTy g ops] _ _ h).trans (e _)
  rw [ha] at h'
  rcases call_shape M O k ptrTy rfl g args st.mem st.globals with ⟨o, h1, h2⟩ | ⟨v, m', h2⟩
  · have h3 : execInstrsBy (RC M O k) (commitPhis s (evalPhis s s.prevBlock [])) (is ++ [.call (some x) ptrTy g ops]) = .inl o := by
      refine h'.trans ?_
      show (match runCallWith M k s' (some x) .ccc ptrTy g args O with | .inl o => (Sum.inl o : Sum ExecOutcome ExecState) | .inr t => Sum.inr t) = _
      rw [h2 s' x hm hg]
    rw [h2 st dst rfl rfl]
    simp only [execBlockBy, h3]
    cases o with
    | returned rv => exact absurd rfl (h1 rv)
    | ub => rfl
    | outOfFuel => rfl
  · have h3 : execInstrsBy (RC M O k) (commitPhis s (evalPhis s s.prevBlock [])) (is ++ [.call (some x) ptrTy g ops]) =
        .inr (bindReg { s' with mem := m' } x v) := by
      refine h'.trans ?_
      show (match runCallWith M k s' (some x) .ccc ptrTy g args O with | .inl o => (Sum.inl o : Sum ExecOutcome ExecState) | .inr t => Sum.inr t) = _
      rw [h2 s' x hm hg]
    rw [h2 st dst rfl rfl]
    simp only [execBlockBy, h3]
    have e : evalTypedOperand (bindReg { s' with mem := m' } x v) ptrTy (.reg x) = v := by
      show ((List.lookup x ((x, v) :: _)).getD .poison) = v
      simp
    rw [e]; rfl

/-- The pointer that stands for the small number `n`. -/
def tagged (n : Nat) : Ptr := BitVec.ofNat 64 (2 * n + 1)

theorem tagged_bit (n : Nat) : tagged n &&& 1#64 = 1#64 := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and]
  show (2 * n + 1) % 2 ^ 64 &&& 1 = 1
  rw [Nat.and_one_is_mod]; omega

theorem tagged_shr {n : Nat} (h : n < 2 ^ 63) : tagged n >>> 1 = BitVec.ofNat 64 n := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  show (2 * n + 1) % 2 ^ 64 / 2 ^ 1 = n % 2 ^ 64
  omega

theorem tagged_shl {n : Nat} (h : n < 2 ^ 63) : BitVec.ofNat 64 n <<< 1 ||| 1#64 = tagged n := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_or, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
  show (n % 2 ^ 64 * 2 ^ 1) % 2 ^ 64 ||| 1 = (2 * n + 1) % 2 ^ 64
  have e : (n % 2 ^ 64 * 2 ^ 1) % 2 ^ 64 = 2 ^ 1 * n := by omega
  rw [e, ← Nat.two_pow_add_eq_or_of_lt (i := 1) (by decide) n]; omega

end LeanNative.Loop.E3
