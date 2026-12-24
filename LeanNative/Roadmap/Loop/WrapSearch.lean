import LeanNative.Roadmap.Loop.WrapView

/-!
# Binary search in a sorted array, from the Lean function to the called function

The user's function takes a structure with the fields `keys`, `queries` and a proof that `keys` is sorted.
The proof is not there at run time, and nothing is checked at run time: that the keys are sorted follows
from the type of the argument. `search_placed` has it as the premise `sorted`; `ComputesRecord` speaks
about values `x` of the structure, and `user_lowerBounds` takes the premise from the structure.
-/

set_option linter.unusedSimpArgs false

namespace LeanNative.Loop

open LeanNative.Backend.TargetIR LeanNative.Backend.LLVMAst
open LeanNative.LoopABI (Ptr offset Object)
open LeanNative.Loop.Walsh (slots size_slots rd_slots)
open _root_.Walsh (val)
open LeanNative.Loop.LowerBound (body_ok slots_split Ks Qs)
open _root_.LowerBound (Input lowerBounds firstGE)

/-! ## The kernel with the caller's buffer -/

theorem into_start (a b : ByteArray) (ha : a.size < 2 ^ 63) (hb : b.size < 2 ^ 63) :
    ∃ s, lowerBoundInto.start [.bytes a, .bytes b] = s ∧ s.ok = true ∧ LowerBound.V s 0 a.size ∧
      LowerBound.V s 1 b.size ∧ (s.bufs.get 0).size = b.size ∧ s.used = 0 := by
  have v0 : (BitVec.ofNat 64 a.size).toNat = a.size := by
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  have v1 : (BitVec.ofNat 64 b.size).toNat = b.size := by
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  refine ⟨_, rfl, ?_, v0, v1, ?_, rfl⟩
  · show (true && decide ((BitVec.ofNat 64 b.size).toNat < 2 ^ 63)) = true
    rw [v1, Bool.true_and, decide_eq_true_eq]; exact hb
  · exact (congrArg ByteArray.size (Bufs.get_put_same _ _ _)).trans ((size_zeros _).trans v1)

theorem into_run (x : Input) (hN : x.keys.size < 2 ^ 60) (hM : x.queries.size < 2 ^ 60) :
    let u := lowerBoundInto.run [.bytes (slots x.keys), .bytes (slots x.queries)]
    u.ok = true ∧ u.bufs.get 0 = slots (lowerBounds x) ∧ u.used = 544 := by
  obtain ⟨s, hs, ok, v0, v1, b0, hu⟩ := into_start (slots x.keys) (slots x.queries)
    (by rw [size_slots]; omega) (by rw [size_slots]; omega)
  have e : lowerBoundInto.run [.bytes (slots x.keys), .bytes (slots x.queries)] =
      LowerBound.lowerBoundK.body.exec (inputBuf [.bytes (slots x.keys), .bytes (slots x.queries)])
        (lowerBoundInto.start [.bytes (slots x.keys), .bytes (slots x.queries)]) := rfl
  rw [e, hs]
  have h0 : inputBuf [.bytes (slots x.keys), .bytes (slots x.queries)] 0 = slots x.keys := rfl
  have h1 : inputBuf [.bytes (slots x.keys), .bytes (slots x.queries)] 1 = slots x.queries := rfl
  generalize inputBuf [.bytes (slots x.keys), .bytes (slots x.queries)] = inp at *
  rw [size_slots] at v0 v1 b0
  obtain ⟨r1, r2, r3, r4⟩ := body_ok (inp := inp) hN hM (by rw [h0, size_slots])
    (by rw [h1, size_slots]) ok v0 v1 b0 (r := fun i => firstGE x.keys (val x.queries i) 0)
    (fun i hi => by
      have e : Qs inp i = (box32 (val x.queries i).toBitVec).toNat := by
        rw [Qs, h1, rd_slots _ hi]; rfl
      rw [e]; exact slots_split x.sorted _ h0)
  refine ⟨r1, ?_, by rw [r3, hu]⟩
  rw [slots, _root_.LowerBound.lowerBounds_size]
  refine eq_packW (w := .i64) (by decide) r2 fun i hi => ?_
  rw [r4 i hi, _root_.LowerBound.lowerBounds_val x hi]; rfl

/-! ## The wrapper for the two arrays -/

theorem search_wraps (name : String) : (searchDesc name).Wraps lowerBoundInto :=
  ⟨rfl, rfl, by decide +kernel, rfl⟩

theorem search_size (name : String) (a b : Array UInt32) :
    (searchDesc name).size [.bytes (slots a), .bytes (slots b)] = BitVec.ofNat 64 (slots b).size :=
  Env.get_set_same ..

theorem search_hit (name : String) {a b : Array UInt32} (ha : a.size < 2 ^ 60) (hb : b.size < 2 ^ 60) :
    (searchDesc name).hit [.bytes (slots a), .bytes (slots b)] = true := by
  have s0 := size_slots a
  have s1 := size_slots b
  have e0 : ((searchDesc name).env [.bytes (slots a), .bytes (slots b)]).get (.i64, 0) =
      BitVec.ofNat 64 (slots a).size :=
    (Env.get_set_ne _ _ (by decide)).trans (Env.get_set_same ..)
  have e1 : ((searchDesc name).env [.bytes (slots a), .bytes (slots b)]).get (.i64, 1) =
      BitVec.ofNat 64 (slots b).size := Env.get_set_same ..
  have t0 := (small_eval (by omega) e0).trans (decide_eq_true (by omega))
  have t1 := (small_eval (by omega) e1).trans (decide_eq_true (by omega))
  exact (truth_andE _ _ _).trans (congr (congrArg and ((truth_andE _ _ _).trans (congr (congrArg and t0)
    ((truth_andE _ _ _).trans (congr (congrArg and t1) rfl))))) rfl)

/-- A call of the wrapper with two array objects. -/
theorem search_inner {A : Allocator} (R : Runtime A) {name : String} {M : LLVMModule}
    (hf : (searchDesc name).placed lowerBoundInto M = true) (st : ExecState) (hm : WF st.mem)
    {k q : Ptr} (x : Input) (hk : Object st.mem k 8 x.keys.size (slots x.keys))
    (hq : Object st.mem q 8 x.queries.size (slots x.queries)) {rest : List Ptr}
    (href : R.refs.Refs st.mem rest) (hN : x.keys.size < 2 ^ 60) (hM : x.queries.size < 2 ^ 60)
    (hr : A.Room (544 + allocCost (24 + 8 * x.queries.size)) st.mem) :
    GivesNew A R M st name [.ptr k, .ptr q] rest (lowerBounds x) := by
  have hit := search_hit name hN hM
  have hz : ((searchDesc name).size [.bytes (slots x.keys), .bytes (slots x.queries)]).toNat =
      x.queries.size * 8 := by
    rw [search_size, BitVec.toNat_ofNat, size_slots, Nat.mod_eq_of_lt (by omega)]
  obtain ⟨r1, r2, r3⟩ := into_run x hN hM
  obtain ⟨hL, hH⟩ := Desc.placed_links hf
  have hD := wrap_correct R hL (search_wraps name) hH st (xs := [.bytes (slots x.keys), .bytes (slots x.queries)])
    (vs := [.ptr k, .ptr q]) hm (.words false _ k hk (.words false _ q hq .nil)) (need := 544)
    (fun _ => ⟨r1, Nat.le_of_eq r3, by
      show ((searchDesc name).size _).toNat < 2 ^ 63 ∧ ((searchDesc name).size _).toNat % 8 = 0
      rw [hz]; omega⟩) (rest := rest) href (fun _ => by
      have : (searchDesc name).cost [.bytes (slots x.keys), .bytes (slots x.queries)] =
          allocCost (24 + 8 * x.queries.size) := by
        show allocCost (24 + ((searchDesc name).size _).toNat) = _
        rw [hz, Nat.mul_comm]
      rw [this]; exact hr)
  obtain ⟨v, m', g, h3⟩ := hD.fast hit
  obtain ⟨p, b, e, rfl, g⟩ : ∃ p b, lowerBoundInto.denote [.bytes (slots x.keys), .bytes (slots x.queries)] =
    .buf b ∧ v = .ptr p ∧ New st.mem m' p 8 246 0 (b.size / 8) b := g
  have hd : lowerBoundInto.denote [.bytes (slots x.keys), .bytes (slots x.queries)] =
      .buf (slots (lowerBounds x)) := congrArg Res.buf r2
  obtain rfl : slots (lowerBounds x) = b := Res.buf.inj (hd.symm.trans e)
  rw [size_slots, Nat.mul_div_cancel _ (by decide)] at g
  exact ⟨p, m', g, h3⟩

/-! ## The function -/

/-- What a call with the record `x` at `p` does that returns a new array for `out`: the caller's reference
to the record is given back; its `more` other references and those in `rest` are still good. -/
def ReturnsNew (A : Allocator) (R : Runtime A) (D : DropsRecord A R.refs) (M : LLVMModule) (st : ExecState)
    (name : String) (p : Ptr) (fs : List Ptr) (more : Nat) (rest : List Ptr) (out : Array UInt32) : Prop :=
  ∃ r m', New st.mem m' r 8 246 0 out.size (slots out) ∧ KeptRecord st.mem m' p fs more rest ∧
    R.refs.Refs m' rest ∧ (∀ n, more = n + 1 → D.Refs m' p fs n rest) ∧ WF m' ∧
    ∃ F, ∀ f, F ≤ f → ∀ dst, runCallWith M f st (some dst) .ccc ptrTy name [.ptr p] A.oracle =
      .inr (bindReg { st with mem := m' } dst (.ptr r))

/-- **From `lowerBounds` to the called function.** The argument is a record of two array objects. If both
have less than `2^60` elements, the call returns a new object for `lowerBounds x`; otherwise it is the call
of the original function. `R`, `D`, `href` and `hr` are about the runtime. -/
theorem search_placed {A : Allocator} (R : Runtime A) (D : DropsRecord A R.refs) {name old inner : String}
    {M : LLVMModule} (hf : (searchView name old inner).placed lowerBoundInto M = true) (st : ExecState)
    (hm : WF st.mem) {p k q : Ptr} (x : Input) (hp : Pair st.mem p k q)
    (hk : Object st.mem k 8 x.keys.size (slots x.keys))
    (hq : Object st.mem q 8 x.queries.size (slots x.queries)) {more : Nat} {rest : List Ptr}
    (href : D.Refs st.mem p [k, q] more rest)
    (hr : A.Room (544 + allocCost (24 + 8 * x.queries.size)) st.mem) :
    (x.keys.size < 2 ^ 60 ∧ x.queries.size < 2 ^ 60 →
      ReturnsNew A R D M st name p [k, q] more rest (lowerBounds x)) ∧
    (¬ (x.keys.size < 2 ^ 60 ∧ x.queries.size < 2 ^ 60) → ∀ f dst,
      runCallWith M (f + 2) st (some dst) .ccc ptrTy name [.ptr p] A.oracle =
        runCallWith M (f + 1) st (some dst) .ccc ptrTy old [.ptr p] A.oracle) := by
  obtain ⟨hi, hL⟩ := View.placed_links hf
  constructor
  · rintro ⟨hN, hM⟩
    refine view_fast R D hL st hm hp hk hq (by rw [viewHit, decide_eq_true hN, decide_eq_true hM]; rfl) href
      fun s hs => ?_
    refine search_inner R hi s (hs ▸ hm) x (hs ▸ hk) (hs ▸ hq) ?_ hN hM (hs ▸ hr)
    rw [hs]; exact D.plain href
  · intro h f dst
    refine view_fallback hL A.oracle st hm hp hk hq ?_ f dst
    rw [viewHit, ← Bool.decide_and]; exact decide_eq_false h

/-- **The function called `name` computes `f : I → Array UInt32`** for a structure `I` with the arrays
`keys` and `queries`. In every module that passes the check, for every record `p` of two array objects with
the values `keys x` and `queries x`: if both have less than `2^60` elements, the call returns a new object
with the value `f x`, gives back the record and leaves all else as it is. Otherwise the call is the call of
the function that Lean compiled. -/
def ComputesRecord {I : Type} (keys queries : I → Array UInt32) (f : I → Array UInt32) (name : String) : Prop :=
  ∀ {A : Allocator} (R : Runtime A) (D : DropsRecord A R.refs) (old inner : String) (M : LLVMModule),
    (searchView name old inner).placed lowerBoundInto M = true →
  ∀ (st : ExecState), WF st.mem → ∀ (p k q : Ptr) (x : I), Pair st.mem p k q →
    Object st.mem k 8 (keys x).size (slots (keys x)) → Object st.mem q 8 (queries x).size (slots (queries x)) →
  ∀ (more : Nat) (rest : List Ptr), D.Refs st.mem p [k, q] more rest →
    A.Room (544 + allocCost (24 + 8 * (queries x).size)) st.mem →
    ((keys x).size < 2 ^ 60 ∧ (queries x).size < 2 ^ 60 →
      ReturnsNew A R D M st name p [k, q] more rest (f x)) ∧
    (¬ ((keys x).size < 2 ^ 60 ∧ (queries x).size < 2 ^ 60) → ∀ n dst,
      runCallWith M (n + 2) st (some dst) .ccc ptrTy name [.ptr p] A.oracle =
        runCallWith M (n + 1) st (some dst) .ccc ptrTy old [.ptr p] A.oracle)

/-- `sorted` comes from the user's structure. -/
theorem user_lowerBounds {I : Type} (keys queries : I → Array UInt32)
    (sorted : ∀ x i, (h : i + 1 < (keys x).size) → (keys x)[i] ≤ (keys x)[i + 1]) {f : I → Array UInt32}
    (h : f = fun x => (queries x).map fun q => (firstGE (keys x) q 0).toUInt32) (name : String) :
    ComputesRecord keys queries f name := by
  subst h
  intro A R D old inner M hf st hm p k q x hp hk hq more rest href hr
  exact search_placed R D hf st hm ⟨keys x, queries x, sorted x⟩ hp hk hq href hr

end LeanNative.Loop
