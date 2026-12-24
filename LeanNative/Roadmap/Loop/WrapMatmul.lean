import LeanNative.Roadmap.Loop.MatmulAll
import LeanNative.Roadmap.Loop.MatmulDesc
import LeanNative.Roadmap.Loop.WrapWalsh

/-!
# The matrix product, from the Lean function to the called function

The wrapper around `matmulK`. It takes `n` as a word and two borrowed arrays. If `4 ≤ n < 2 ^ 20` and both
arrays have `n * n` elements it calls the kernel, in all other cases the original function.
-/

namespace LeanNative.Loop.E3
open LeanNative.Backend.TargetIR LeanNative.Backend.LLVMAst LeanNative.Loop
open LeanNative.LoopABI (Ptr Object)
open LeanNative.Loop.Walsh (slots size_slots)

theorem matmul_wraps (name old : String) : (matmulDesc name old).Wraps matmulK :=
  ⟨rfl, rfl, by decide, rfl⟩

/-- The arguments of the kernel. -/
def matArgs (n : Nat) (a b : Array UInt32) : List Arg :=
  [.word .i64 (BitVec.ofNat 64 n), .bytes (slots a), .bytes (slots b)]

/-- The input for which the kernel runs. It is proved for all `n < 2 ^ 20`, and from 4 on it is the faster one. -/
def Square (n : Nat) (a b : Array UInt32) : Prop := (4 ≤ n ∧ n < 2 ^ 20) ∧ a.size = n * n ∧ b.size = n * n

section
variable (name old : String) {n : Nat} {a b : Array UInt32}

theorem env0 : ((matmulDesc name old).env (matArgs n a b)).get (.i64, 0) = BitVec.ofNat 64 n := rfl
theorem env1 : ((matmulDesc name old).env (matArgs n a b)).get (.i64, 1) = BitVec.ofNat 64 (slots a).size := rfl
theorem env2 : ((matmulDesc name old).env (matArgs n a b)).get (.i64, 2) = BitVec.ofNat 64 (slots b).size := rfl

theorem bytes_eval :
    (q 0 * q 0 * c 8 : Q).eval ((matmulDesc name old).env (matArgs n a b)) = BitVec.ofNat 64 (n * n * 8) := by
  show BitVec.ofNat 64 n * BitVec.ofNat 64 n * BitVec.ofNat 64 8 = _
  exact (congrArg (· * BitVec.ofNat 64 8) (BitVec.ofNat_mul (n := 64) n n).symm).trans (BitVec.ofNat_mul (n := 64) (n * n) 8).symm

theorem ofNat_inj {x y : Nat} (hx : x < 2 ^ 64) (hy : y < 2 ^ 64) (h : BitVec.ofNat 64 x = BitVec.ofNat 64 y) : x = y := by
  have := congrArg BitVec.toNat h
  rwa [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy] at this

/-- **The guard is right**: it holds for the inputs `Square`, for which the kernel is proved. -/
theorem matmul_hit (hn : n < 2 ^ 64) (ha : (slots a).size < 2 ^ 64) (hb : (slots b).size < 2 ^ 64) :
    (matmulDesc name old).hit (matArgs n a b) = true ↔ Square n a b := by
  have h1 : (matmulDesc name old).hit (matArgs n a b) =
      ((decide ((slots a).size < 2 ^ 63) && (decide ((slots b).size < 2 ^ 63) && true)) &&
        (((BitVec.ofNat 64 4).ule (BitVec.ofNat 64 n) && (BitVec.ofNat 64 n).ult (BitVec.ofNat 64 (2 ^ 20))) &&
          ((BitVec.ofNat 64 (slots a).size == (q 0 * q 0 * c 8 : Q).eval ((matmulDesc name old).env (matArgs n a b))) &&
          (BitVec.ofNat 64 (slots b).size == (q 0 * q 0 * c 8 : Q).eval ((matmulDesc name old).env (matArgs n a b)))))) := by
    refine (truth_andE _ _ _).trans (congr (congrArg and ?_) ?_)
    · refine (truth_andE _ _ _).trans (congr (congrArg and (small_eval ha (env1 name old))) ?_)
      exact (truth_andE _ _ _).trans (congr (congrArg and (small_eval hb (env2 name old))) rfl)
    · refine (truth_andE _ _ _).trans (congr (congrArg and ((truth_andE _ _ _).trans
        (congr (congrArg and (truth_ofBool _)) (truth_ofBool _)))) ?_)
      exact (truth_andE _ _ _).trans (congr (congrArg and (truth_ofBool _)) (truth_ofBool _))
  have h2 : (BitVec.ofNat 64 n).ult (BitVec.ofNat 64 (2 ^ 20)) = decide (n < 2 ^ 20) := by
    rw [BitVec.ult, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn]
  have h3 : (BitVec.ofNat 64 4).ule (BitVec.ofNat 64 n) = decide (4 ≤ n) := by
    rw [BitVec.ule, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn]
  have sa := size_slots a
  have sb := size_slots b
  rw [h1, h2, h3]
  simp only [Bool.and_eq_true, decide_eq_true_eq, and_true]
  constructor
  · rintro ⟨-, h, e1, e2⟩
    have nn : n * n ≤ 2 ^ 20 * 2 ^ 20 := Nat.mul_le_mul (by omega) (by omega)
    rw [bytes_eval name old] at e1 e2
    have e1 := ofNat_inj ha (by omega) (eq_of_beq e1)
    have e2 := ofNat_inj hb (by omega) (eq_of_beq e2)
    exact ⟨h, by omega, by omega⟩
  · rintro ⟨h, e1, e2⟩
    have nn : n * n ≤ 2 ^ 20 * 2 ^ 20 := Nat.mul_le_mul (by omega) (by omega)
    rw [bytes_eval name old, sa, sb, e1, e2]
    exact ⟨⟨by omega, by omega⟩, h, beq_self_eq_true _, beq_self_eq_true _⟩

theorem matmul_size (hn : n < 2 ^ 20) : ((matmulDesc name old).size (matArgs n a b)).toNat = n * n * 8 := by
  have nn : n * n ≤ 2 ^ 20 * 2 ^ 20 := Nat.mul_le_mul (by omega) (by omega)
  exact (congrArg BitVec.toNat (bytes_eval name old)).trans
    ((BitVec.toNat_ofNat _ 64).trans (Nat.mod_eq_of_lt (by omega)))

theorem matmul_safe (hn : n < 2 ^ 64) (ha : (slots a).size < 2 ^ 64) (hb : (slots b).size < 2 ^ 64) :
    (matmulDesc name old).Safe matmulK (matArgs n a b) (matmulNeed n) := by
  intro hh
  obtain ⟨⟨_, h⟩, e1, e2⟩ := (matmul_hit name old hn ha hb).mp hh
  obtain ⟨ok, _, used⟩ := matmulK_correct h e1 e2
  have nn : n * n ≤ 2 ^ 20 * 2 ^ 20 := Nat.mul_le_mul (by omega) (by omega)
  refine ⟨ok, Nat.le_of_eq used, ?_⟩
  show ((matmulDesc name old).size _).toNat < 2 ^ 63 ∧ ((matmulDesc name old).size _).toNat % 8 = 0
  rw [matmul_size name old h]
  omega
end

/-- **From `matmul` to the called function.** `n` is a word, the arguments `pa` and `pb` are objects for `a`
and `b`, borrowed. If `4 ≤ n < 2 ^ 20` and both have `n * n` elements, the call returns a new object for
`matmul n a b` and all else is as before. In all other cases the call is the call of the original function.
`R`, `href` and `hr` are about the runtime: what its functions do, the caller's references, and that there
is memory. -/
theorem matmul_placed {A : Allocator} (R : Runtime A) {name old : String} {M : LLVMModule}
    (hf : (matmulDesc name old).placed matmulK M = true) (st : ExecState) (hm : WF st.mem)
    {n : Nat} (hn : n < 2 ^ 64) {pa pb : Ptr} {a b : Array UInt32} (oa : Object st.mem pa 8 a.size (slots a))
    (ob : Object st.mem pb 8 b.size (slots b)) {rest : List Ptr} (href : R.refs.Refs st.mem rest)
    (hr : n < 2 ^ 20 → A.Room (matmulNeed n + allocCost (24 + n * n * 8)) st.mem) :
    (Square n a b → ∃ q m', New st.mem m' q 8 246 0 (matmul n a b).size (slots (matmul n a b)) ∧
      Kept st.mem m' [] rest ∧ R.refs.Refs m' rest ∧ WF m' ∧
      ∃ F, ∀ f, F ≤ f → ∀ dst, runCallWith M f st (some dst) .ccc ptrTy name
          [.bits .i64 (BitVec.ofNat 64 n), .ptr pa, .ptr pb] A.oracle =
        .inr (bindReg { st with mem := m' } dst (.ptr q))) ∧
    (¬ Square n a b → ∀ f dst,
      runCallWith M (f + 2) st (some dst) .ccc ptrTy name [.bits .i64 (BitVec.ofNat 64 n), .ptr pa, .ptr pb] A.oracle =
        runCallWith M (f + 1) st (some dst) .ccc ptrTy old [.bits .i64 (BitVec.ofNat 64 n), .ptr pa, .ptr pb] A.oracle) := by
  have hrep : ObjRep st.mem (matmulDesc name old).params (matArgs n a b)
      [.bits .i64 (BitVec.ofNat 64 n), .ptr pa, .ptr pb] := by
    have h := ObjRep.word .i64 .i64 (BitVec.ofNat 64 n) (.words false a pa oa (.words false b pb ob .nil))
    have e : (BitVec.ofNat 64 n).setWidth 64 = BitVec.ofNat 64 n := BitVec.setWidth_eq _
    exact (congrArg (fun v => ObjRep st.mem (matmulDesc name old).params
      [.word .i64 v, .bytes (slots a), .bytes (slots b)] [.bits .i64 (BitVec.ofNat 64 n), .ptr pa, .ptr pb]) e).mp h
  have ha := hrep.lt hm (slots a) (by simp [matArgs])
  have hb := hrep.lt hm (slots b) (by simp [matArgs])
  have hit := matmul_hit name old hn ha hb
  obtain ⟨hL, hM⟩ := Desc.placed_links hf
  obtain ⟨h1, h2⟩ := wrap_correct R hL (matmul_wraps name old) hM st hm hrep (matmul_safe name old hn ha hb)
    (rest := rest) href (fun h => by
      have h1 := (hit.mp h).1.2
      have : (matmulDesc name old).cost (matArgs n a b) = allocCost (24 + n * n * 8) :=
        congrArg (fun z => allocCost (24 + z)) (matmul_size name old h1)
      rw [this]; exact hr h1)
  constructor
  · intro hc
    obtain ⟨v, m', g, h3⟩ := h1 (hit.mpr hc)
    obtain ⟨p, r, e, rfl, g⟩ : ∃ p r, matmulK.denote (matArgs n a b) = .buf r ∧ v = .ptr p ∧
      New st.mem m' p 8 246 0 (r.size / 8) r := g
    have hd := (matmulK_correct hc.1.2 hc.2.1 hc.2.2).2.1
    obtain rfl : slots (matmul n a b) = r := Res.buf.inj (hd.symm.trans e)
    rw [size_slots, Nat.mul_div_cancel _ (by decide)] at g
    exact ⟨p, m', g, h3⟩
  · intro hc
    exact h2 (by rw [Bool.eq_false_iff]; exact fun h => hc (hit.mp h))

end LeanNative.Loop.E3
