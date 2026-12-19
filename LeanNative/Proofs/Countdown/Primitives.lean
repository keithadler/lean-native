import LeanNative.Proofs.Countdown.Ownership
import LeanNative.Proofs.Countdown.External

/-!
Relative primitive laws for one fixed client and frame. Allocation is assumed
to succeed for a represented input owner above that frame. Intermediate stores
with two outstanding references need no further allocation before release.
-/
namespace LeanNative.Countdown.Primitives

open LeanNative.Backend.TargetIR LeanNative.Backend.LLVMAst
open LeanNative.Countdown.Ownership

abbrev Oracle := GlobalSym → List LLVMVal → ByteMem → Option ExtResult

/-- A fixed client supplies its own observation of unrelated memory. -/
structure Model (frame : Store) (oracle : Oracle) where
  represents : Store → ByteMem → Prop
  client : ByteMem → Prop
  frameValid : Valid frame
  valid : ∀ {h mem}, represents h mem → Valid h ∧ client mem
  unique : ∀ {h h' mem}, represents h mem → represents h' mem → h = h'
  box : ∀ {h mem}, represents h mem → ∀ i : BitVec 64, i = 0 ∨ i = 1 →
    oracle "lean_native_rt_box" [.bits .i64 i] mem = some ⟨some (.ptr (2*i+1)), mem⟩
  eqZero : ∀ {h mem p n}, represents h mem → Own frame p n h → 2^63 ≤ n →
    oracle "lean_native_rt_nat_dec_eq" [.ptr p, .ptr 1] mem =
      some ⟨some (.bits .i8 0), mem⟩
  subOne : ∀ {h mem p m}, represents h mem → Own frame p (m+1) h → 2^63 ≤ m+1 →
    ∃ q next mem', Fresh h q m next ∧ represents next mem' ∧
      oracle "lean_native_rt_nat_sub" [.ptr p, .ptr 3] mem = some ⟨some (.ptr q), mem'⟩
  release : ∀ {h mem p c}, represents h mem → h p = some c →
    ∃ mem', represents (drop h p) mem' ∧
      oracle "lean_native_rt_dec" [.ptr p] mem = some ⟨none, mem'⟩
  /-- External low-word conversion law. The owned payload remains a Nat. -/
  lowWord : ∀ {h mem p n}, represents h mem → Own frame p n h →
    oracle "lean_native_rt_uint64_of_nat" [.ptr p] mem =
      some ⟨some (.bits .i64 (BitVec.ofNat 64 n)), mem⟩

private theorem retained {frame h next : Store} {p q : Ptr} {m : Nat}
    (own : Own frame p (m+1) h) (big : 2^63 ≤ m+1) (pred : Fresh h q m next) :
    ∃ k, next p = some ⟨m+1, k⟩ := by
  cases own with
  | immediate small => exact False.elim (Nat.not_lt_of_ge big small)
  | @heap p _ k addr large cell =>
    refine ⟨k, ?_⟩
    cases pred with
    | immediate => simp [put]
    | @heap q _ qa qbig free =>
      have ne : p ≠ q := by intro e; subst q; simp [put] at free
      simp [put, ne]

/-- Compose individual runtime transitions, including the memory between
subtraction and release. No execution of the step or self-call is assumed. -/
theorem predecessor {frame : Store} {oracle : Oracle} (model : Model frame oracle)
    {h : Store} {mem : ByteMem} {p : Ptr} {m : Nat}
    (rep : model.represents h mem) (own : Own frame p (m+1) h) (big : 2^63 ≤ m+1) :
    ∃ q next mid final mem',
      oracle "lean_native_rt_nat_sub" [.ptr p, .ptr 3] mem = some ⟨some (.ptr q), mid⟩ ∧
      Fresh h q m next ∧ model.represents next mid ∧
      oracle "lean_native_rt_dec" [.ptr p] mid = some ⟨none, mem'⟩ ∧
      final = drop next p ∧ model.represents final mem' ∧ Own frame q m final ∧
      oracle "lean_native_rt_uint64_of_nat" [.ptr q] mem' =
        some ⟨some (.bits .i64 (BitVec.ofNat 64 m)), mem'⟩ := by
  obtain ⟨q, next, mid, fresh, intermediate, sub⟩ := model.subOne rep own big
  obtain ⟨_, live⟩ := retained own big fresh
  obtain ⟨mem', final, dec⟩ := model.release intermediate live
  have post := release_after_sub own big fresh
  exact ⟨q, next, mid, _, mem', sub, fresh, intermediate, dec, rfl, final, post,
    model.lowWord final post⟩

end LeanNative.Countdown.Primitives
#print axioms LeanNative.Countdown.Primitives.predecessor
