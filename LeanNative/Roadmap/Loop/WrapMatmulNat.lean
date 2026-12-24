import LeanNative.Roadmap.Loop.NatShim

/-!
# The function `matmul` in a module

`matmul_call` says what a call of `name` does in every module that contains the functions `matmulFns` and the
kernel: `name` has the signature of the compiled `matmul`, `old` is the compiled `matmul` itself.
-/

namespace LeanNative.Loop.E3
open LeanNative.Backend.TargetIR LeanNative.Backend.LLVMAst LeanNative.Loop
open LeanNative.LoopABI (Ptr Object)
open LeanNative.Loop.Walsh (slots)

/-- The module `M` contains the four functions, and leaves the allocator and the runtime external. -/
structure MatmulIn (M : LLVMModule) (name word back old : String) : Prop where
  free : reserved.contains name = false
  enter : fnOf M name = some (natIn name word old)
  leave : fnOf M back = some (natOut back old)
  placed : (matmulDesc word back).placed matmulK M = true

/-- The check of the driver gives the links. -/
theorem matmulPlaced_in {M : LLVMModule} {name word back old : String} (h : matmulPlaced name word back old M = true) :
    MatmulIn M name word back old := by
  simp only [matmulPlaced, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at h
  exact ⟨h.1.1.1, h.1.1.2, h.1.2, h.2⟩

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

/-- **A call of `name` with a small number `n` and the arrays `a`, `b`.** If both arrays have `n * n`
elements and `4 ≤ n < 2 ^ 20`, the call returns a new object with the value `matmul n a b`, and everything else
stays as it was. Otherwise the call is the call of `old` with the same arguments. -/
theorem matmul_call {A : Allocator} (R : Runtime A) {name word back old : String} {M : LLVMModule}
    (hM : MatmulIn M name word back old)
    (st : ExecState) (hm : WF st.mem) {n : Nat} (hn : n < 2 ^ 63) {pa pb : Ptr} {a b : Array UInt32}
    (oa : Object st.mem pa 8 a.size (slots a)) (ob : Object st.mem pb 8 b.size (slots b)) {rest : List Ptr}
    (href : R.refs.Refs st.mem rest)
    (hr : n < 2 ^ 20 → A.Room (matmulNeed n + allocCost (24 + n * n * 8)) st.mem) :
    (Square n a b → ∃ q m', New st.mem m' q 8 246 0 (matmul n a b).size (slots (matmul n a b)) ∧
      Kept st.mem m' [] rest ∧ R.refs.Refs m' rest ∧ WF m' ∧
      ∃ F, ∀ f, F ≤ f → ∀ dst, runCallWith M f st (some dst) .ccc ptrTy name
          [.ptr (tagged n), .ptr pa, .ptr pb] A.oracle =
        .inr (bindReg { st with mem := m' } dst (.ptr q))) ∧
    (¬ Square n a b → ∀ f dst,
      runCallWith M (f + 4) st (some dst) .ccc ptrTy name [.ptr (tagged n), .ptr pa, .ptr pb] A.oracle =
        runCallWith M (f + 1) st (some dst) .ccc ptrTy old [.ptr (tagged n), .ptr pa, .ptr pb] A.oracle) := by
  have enter : ∀ k dst, runCallWith M (k + 2) st (some dst) .ccc ptrTy name [.ptr (tagged n), .ptr pa, .ptr pb] A.oracle =
      runCallWith M (k + 1) st (some dst) .ccc ptrTy word [.bits .i64 (BitVec.ofNat 64 n), .ptr pa, .ptr pb] A.oracle := by
    intro k dst
    have h := (natIn_call (O := A.oracle) hM.free hM.enter st (tagged n) pa pb k dst).1 (tagged_bit n)
    rwa [tagged_shr hn] at h
  obtain ⟨h1, h2⟩ := matmul_placed R hM.placed st hm (Nat.lt_trans hn (by decide)) oa ob href hr
  constructor
  · intro hs
    obtain ⟨q, m', g1, g2, g3, g4, F, g5⟩ := h1 hs
    refine ⟨q, m', g1, g2, g3, g4, F + 2, fun f hf dst => ?_⟩
    obtain ⟨k, rfl⟩ : ∃ k, f = k + 2 := ⟨f - 2, by omega⟩
    exact (enter k dst).trans (g5 (k + 1) (by omega) dst)
  · intro hs f dst
    have h := natOut_call (O := A.oracle) (Desc.placed_links hM.placed).1.old hM.leave st (BitVec.ofNat 64 n) pa pb (f + 1) dst
    rw [tagged_shl hn] at h
    exact (enter (f + 2) dst).trans ((h2 hs (f + 1) dst).trans h)

/-- **A call with a number that is an object** (its address is even) is the call of `old`. -/
theorem matmul_call_big {M : LLVMModule} {name word back old : String}
    (hM : MatmulIn M name word back old) {O : Oracle}
    (st : ExecState) {p : Ptr} (hp : p &&& 1#64 ≠ 1#64) (pa pb : Ptr) (f : Nat) (dst : RegName) :
    runCallWith M (f + 2) st (some dst) .ccc ptrTy name [.ptr p, .ptr pa, .ptr pb] O =
      runCallWith M (f + 1) st (some dst) .ccc ptrTy old [.ptr p, .ptr pa, .ptr pb] O :=
  (natIn_call hM.free hM.enter st p pa pb f dst).2 hp

end LeanNative.Loop.E3
