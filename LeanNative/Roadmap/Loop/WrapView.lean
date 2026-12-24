import LeanNative.Roadmap.Loop.WrapWalsh
import LeanNative.Roadmap.Loop.WrapViewDesc
import LeanNative.Roadmap.Loop.LowerBoundProof

/-!
# The function for a record with two arrays is correct

`DropsRecord` is one more assumption about `lean_native_rt_dec_ref`. `Drops` speaks about objects without
pointers. A record holds references to its fields: when its last reference is given back, the fields
lose one reference each.
-/

set_option linter.unusedSimpArgs false

namespace LeanNative.Loop

open LeanNative.Backend.TargetIR LeanNative.Backend.LLVMAst
open LeanNative.LoopABI (Ptr offset Object)
open LeanNative.Loop.Walsh (slots size_slots)

/-- What stays when one reference to the record `x` with the fields `fs` is given back, while the caller
has `more` other references to it and the references `rest` to objects without pointers: every block that
is neither the record nor a field; the record and the fields if `more` is not 0; every object in `rest`.
Of the last two the first eight bytes, where the count is, may change. -/
def KeptRecord (m m' : ByteMem) (x : Ptr) (fs : List Ptr) (more : Nat) (rest : List Ptr) : Prop :=
  ∀ k ∈ m.allocs,
    ((∀ q ∈ x :: fs, q.toNat ≠ k.base) → k ∈ m'.allocs ∧ ∀ a, In a k → m'.readByte a = m.readByte a) ∧
    ((more ≠ 0 ∧ ∃ q ∈ x :: fs, q.toNat = k.base) ∨ (∃ q ∈ rest, q.toNat = k.base) →
      k ∈ m'.allocs ∧ ∀ a, In a k → k.base + 8 ≤ a → m'.readByte a = m.readByte a)

/-- **Assumption**: `lean_native_rt_dec_ref` gives back one reference to a record.
`Refs m x fs more rest`: the caller holds `more + 1` references to the record `x`, whose fields are the
objects `fs`, and the references `rest` to objects without pointers. The record holds a reference to each
field, so the caller may use the fields as long as it has the record. -/
structure DropsRecord (A : Allocator) (D : Drops A) where
  Refs : ByteMem → Ptr → List Ptr → Nat → List Ptr → Prop
  plain : ∀ {m x fs more rest}, Refs m x fs more rest → D.Refs m rest
  keep : ∀ {m m' x fs more rest}, Refs m x fs more rest → (∀ k ∈ m.allocs, k ∈ m'.allocs) →
    Keeps (fun _ => True) m m' → Refs m' x fs more rest
  drop : ∀ {m x fs more rest}, WF m → Refs m x fs more rest → ∃ m',
    A.oracle decRef [.ptr x] m = some ⟨none, m'⟩ ∧ m'.allocs.Sublist m.allocs ∧ D.Refs m' rest ∧
    (∀ n, more = n + 1 → Refs m' x fs n rest) ∧ KeptRecord m m' x fs more rest

/-- `x` is a live object with the pointers `k` and `q` as its first two fields. -/
structure Pair (m : ByteMem) (x k q : Ptr) : Prop where
  live : ∃ b ∈ m.allocs, b.base = x.toNat ∧ 24 ≤ b.size
  fst : loadVal m (offset x 8) ptrTy = .ptr k
  snd : loadVal m (offset x 16) ptrTy = .ptr q

theorem Pair.offset {m : ByteMem} {x k q : Ptr} (h : Pair m x k q) (hm : WF m) {i : Nat} (hi : i < 24) :
    (offset x i).toNat = x.toNat + i := by
  obtain ⟨b, h1, h2, h3⟩ := h.live
  have := (hm.sane b h1).2.2
  rw [LoopABI.offset, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]

/-! ## The entry block -/

/-- One field. -/
theorem field_ok {st : ExecState} {x k q v : Ptr} (hm : WF st.mem) (h : Pair st.mem x k q) {j n i : Nat}
    (hi : i + 8 ≤ 24) (hx : evalOperand st (reg j) = .ptr x)
    (hv : loadVal st.mem (offset x i) ptrTy = .ptr v) :
    ∃ st', Fresh' n st [gep n (reg j) (c64 i), .load (rn (n + 1)) false ptrTy (reg n) 1] st' ∧
      evalOperand st' (reg (n + 1)) = .ptr v := by
  obtain ⟨b, b1, b2, b3⟩ := h.live
  have ho := h.offset hm (i := i) (by omega)
  have s2 := step_loadT noCalls
  refine ⟨_, (Fresh'.one (Nat.le_refl _) fun rc => gep_const rc st n (by omega) hx).append
    (.one (Nat.le_refl _) fun rc => step_loadT rc _ _ ptrTy (eval_reg_bind _ _ _)
      (access_ok hm b1 (n := 8) (by decide) (by omega) (by omega) false (fun h => by cases h))) (by omega), ?_⟩
  exact (eval_reg_bind _ _ _).trans hv

/-- One size. -/
theorem count_ok {st : ExecState} {p : Ptr} {s c : Nat} {b : ByteArray} (hm : WF st.mem)
    (o : Object st.mem p s c b) {j n : Nat} (hp : evalOperand st (reg j) = .ptr p) :
    ∃ st', Fresh' n st [gep n (reg j) (c64 8), .load (rn (n + 1)) false (.int .i64) (reg n) 1] st' ∧
      evalOperand st' (reg (n + 1)) = .bits .i64 (BitVec.ofNat 64 c) := by
  obtain ⟨k, hk, hb, hs⟩ := o.live
  have ho := offset_toNat o hm (i := 8) (by decide)
  exact ⟨_, (Fresh'.one (Nat.le_refl _) fun rc => gep_const rc st n (by decide) hp).append
    (.one (Nat.le_refl _) fun rc => step_load rc _ (n + 1) .i64 (eval_reg_bind _ _ _)
      (access_ok hm hk (n := 8) (by decide) (by omega) (by omega) false (fun h => by cases h))
      (x := c) (by rw [ho]; exact o.header)) (by omega), eval_reg_bind _ _ _⟩

/-- The sizes that the entry block accepts. -/
def viewHit (a b : Nat) : Bool := decide (a < 2 ^ 60) && decide (b < 2 ^ 60)

/-- The state after the entry block. -/
structure Viewed (st s s' : ExecState) (x k q : Ptr) (a b : Nat) : Prop where
  run : ∀ rc, execInstrsBy rc s View.entry.body = .inr s'
  mem : s'.mem = st.mem
  globals : s'.globals = st.globals
  arg : evalOperand s' (reg 0) = .ptr x
  fst : evalOperand s' (reg 2) = .ptr k
  snd : evalOperand s' (reg 4) = .ptr q
  test : evalOperand s' viewCode.op = .bits .i1 (BitVec.ofBool (viewHit a b))
  le : 9 ≤ viewCode.n

theorem viewed_ok {st : ExecState} {v : View} {x k q : Ptr} {a b : Array UInt32} (hm : WF st.mem)
    (h : Pair st.mem x k q) (ha : Object st.mem k 8 a.size (slots a)) (hb : Object st.mem q 8 b.size (slots b)) :
    ∃ s s', bindArgs { mem := st.mem, globals := st.globals } (wrapView v).params [.ptr x] = some s ∧
      Viewed st s s' x k q a.size b.size := by
  let s : ExecState := bindReg { mem := st.mem, globals := st.globals } (rn 0) (.ptr x)
  have r0 : evalOperand s (reg 0) = .ptr x := eval_reg_bind _ _ _
  obtain ⟨s1, f1, e1⟩ := field_ok (st := s) hm h (n := 1) (i := 8) (by decide) r0 h.fst
  have r1 := ((Op.reg (n := 1) 0 (by decide)).eval f1.frame).trans r0
  have hm1 : WF s1.mem := by rw [f1.mem]; exact hm
  obtain ⟨s2, f2, e2⟩ := field_ok (st := s1) (x := x) (k := k) (q := q) hm1 (by rw [f1.mem]; exact h) (n := 3) (i := 16)
    (by decide) r1 (by rw [f1.mem]; exact h.snd)
  have g2 := f1.append f2 (by decide)
  have k2 := ((Op.reg (n := 3) 2 (by decide)).eval f2.frame).trans e1
  have m2 : s2.mem = st.mem := g2.mem
  obtain ⟨s3, f3, e3⟩ := count_ok (st := s2) (n := 5) (by rw [m2]; exact hm) (m2 ▸ ha) k2
  have g3 := g2.append f3 (by decide)
  have q3 := ((Op.reg (n := 5) 4 (by decide)).eval f3.frame).trans e2
  have m3 : s3.mem = st.mem := g3.mem
  obtain ⟨s4, f4, e4⟩ := count_ok (st := s3) (n := 7) (by rw [m3]; exact hm) (m3 ▸ hb) q3
  have g4 := g3.append f4 (by decide)
  have a4 := ((Op.reg (n := 7) 6 (by decide)).eval f4.frame).trans e3
  have vb : VBound 9 viewVars :=
    ((zero_bound 9).set (.i64, 0) (.reg _ _ (by decide))).set (.i64, 1) (.reg _ _ (by decide))
  let env : Env := (Env.set [] (.i64, 0) (BitVec.ofNat 64 a.size)).set (.i64, 1) (BitVec.ofNat 64 b.size)
  have vr : VRel viewVars env s4 :=
    ((zero_rel s4).set (.i64, 0) (b := BitVec.ofNat 64 a.size) a4).set (.i64, 1) (b := BitVec.ofNat 64 b.size) e4
  have r := lowerE_ok viewTest vb vr
  obtain ⟨s5, f5, e5⟩ := r.fresh
  have g5 := g4.append f5 (by decide)
  have f25 : Frame 3 s1 s5 := (((f2.append f3 (by decide)).append f4 (by decide)).append f5 (by decide)).frame
  have f35 : Frame 5 s2 s5 := ((f3.append f4 (by decide)).append f5 (by decide)).frame
  refine ⟨s, s5, rfl, fun rc => g5.run rc, g5.mem, g5.globals, ((Op.reg (n := 1) 0 (by decide)).eval g5.frame).trans r0,
    ((Op.reg (n := 3) 2 (by decide)).eval f25).trans e1, ((Op.reg (n := 5) 4 (by decide)).eval f35).trans e2,
    e5.trans ?_, r.le⟩
  have la : a.size < 2 ^ 64 := by have := ha.end_le hm; have := ha.size; omega
  have lb : b.size < 2 ^ 64 := by have := hb.end_le hm; have := hb.size; omega
  have cmp : ∀ n : Nat, n < 2 ^ 64 → BitVec.ult (BitVec.ofNat 64 n) (BitVec.ofNat 64 (2 ^ 60)) = decide (n < 2 ^ 60) := by
    intro n hn
    show decide ((BitVec.ofNat 64 n).toNat < (BitVec.ofNat 64 (2 ^ 60)).toNat) = _
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn]; rfl
  have c1 := cmp _ la
  have c2 := cmp _ lb
  refine congrArg (LLVMVal.bits .i1) ?_
  refine (congr (congrArg (fun a b => BitVec.ofBool a &&& BitVec.ofBool b) c1) c2).trans ?_
  rw [viewHit]
  cases decide (a.size < 2 ^ 60) <;> cases decide (b.size < 2 ^ 60) <;> rfl

/-! ## The function -/

structure View.Linked (v : View) (M : LLVMModule) : Prop where
  self : M.fns.find? (fun f => f.name == v.name) = some (wrapView v)
  name : reserved.contains v.name = false
  old : reserved.contains v.old = false
  ext : M.fns.find? (fun f => f.name == decRef) = none

theorem View.placed_links {v : View} {k : K} {M : LLVMModule} (h : v.placed k M = true) :
    v.inner.placed k M = true ∧ v.Linked M := by
  simp only [View.placed, Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
  exact ⟨h1, h2, h3, h4, (Desc.placed_links h1).1.ext decRef (.inr (.inr rfl))⟩

/-- A call, up to the end of the entry block. -/
theorem view_enter {v : View} {M : LLVMModule} (hL : v.Linked M) {O : Oracle} {st s s' : ExecState}
    {x k q : Ptr} {a b : Nat}
    (hb : bindArgs { mem := st.mem, globals := st.globals } (wrapView v).params [.ptr x] = some s)
    (hE : Viewed st s s' x k q a b) (f : Nat) (dst : RegName) {res : CalleeRes}
    (h : execBlockBy (RC M O (f + 1)) (wrapView v) (f + 1) { s' with prevBlock := some "entry" }
      (if viewHit a b then v.fast else v.fallback) = res) :
    runCallWith M (f + 2) st (some dst) .ccc ptrTy v.name [.ptr x] O = handBack st dst res := by
  obtain ⟨n1, n2⟩ := intrinsic_none hL.name [.ptr x]
  have hcc : ((wrapView v).cc != CallingConv.ccc) = false := rfl
  have h6 : execBlockBy (RC M O (f + 1)) (wrapView v) (f + 2) s View.entry = res := by
    rw [execBlock_eq (st' := s') (hE.run _)]
    show stepTerm _ _ _ _ (.condBr viewCode.op "fast" "fallback") s' = _
    simp only [stepTerm, hE.test]
    cases hx : viewHit a b with
    | true => rw [hx] at h; exact h
    | false => rw [hx] at h; exact h
  exact run_fn (r := .words (.lit 0)) n1 n2 hL.self hcc rfl hb h6

/-- **If an array is too large, calling the function is calling the original one.** -/
theorem view_fallback {v : View} {M : LLVMModule} (hL : v.Linked M) (O : Oracle) (st : ExecState)
    {x k q : Ptr} {a b : Array UInt32} (hm : WF st.mem) (h : Pair st.mem x k q)
    (ha : Object st.mem k 8 a.size (slots a)) (hb : Object st.mem q 8 b.size (slots b))
    (hg : viewHit a.size b.size = false) (f : Nat) (dst : RegName) :
    runCallWith M (f + 2) st (some dst) .ccc ptrTy v.name [.ptr x] O =
      runCallWith M (f + 1) st (some dst) .ccc ptrTy v.old [.ptr x] O := by
  obtain ⟨s, s', hs, hE⟩ := viewed_ok (v := v) hm h ha hb
  have hargs : [(ptrTy, reg 0)].map
      (fun a => evalTypedOperand { s' with prevBlock := some "entry" } a.1 a.2) = [.ptr x] :=
    congrArg (· :: []) hE.arg
  rcases call_shape M O (f + 1) ptrTy rfl v.old [.ptr x] st.mem st.globals with ⟨o, h1, h2⟩ | ⟨r, m', h2⟩
  · have := h2 { s' with prevBlock := some "entry" } "old" hE.mem hE.globals
    rw [h2 st dst rfl rfl]
    refine (view_enter hL hs hE f dst (res := match o with
      | .ub msg => .ub msg | _ => .outOfFuel) ?_).trans ?_
    · rw [hg]
      show execBlockBy _ _ _ _ v.fallback = _
      simp only [execBlockBy, View.fallback, evalPhis, commitPhis, List.map_nil, List.foldl_nil, execInstrsBy,
        stepInstrBy, hargs, show (ptrTy == pclTy) = false from rfl, show (ptrTy == cmpTy) = false from rfl, Bool.and_false, Bool.false_and,
        Bool.false_eq_true, ite_false, RC, this]
      cases o with
      | returned rv => exact absurd rfl (h1 rv)
      | ub => rfl
      | outOfFuel => rfl
    · cases o with
      | returned rv => exact absurd rfl (h1 rv)
      | ub => rfl
      | outOfFuel => rfl
  · have := h2 { s' with prevBlock := some "entry" } "old" hE.mem hE.globals
    rw [h2 st dst rfl rfl]
    refine view_enter hL hs hE f dst (res := .returned (some r) m') ?_
    rw [hg]
    show execBlockBy _ _ _ _ v.fallback = _
    simp only [execBlockBy, View.fallback, evalPhis, commitPhis, List.map_nil, List.foldl_nil, execInstrsBy,
      stepInstrBy, hargs, show (ptrTy == pclTy) = false from rfl, show (ptrTy == cmpTy) = false from rfl, Bool.and_false, Bool.false_and,
      Bool.false_eq_true, ite_false, RC, this]
    have e : ∀ (t : ExecState), evalOperand t (.reg "old") = r →
        evalTypedOperand t ptrTy (.reg "old") = r := fun t h => h
    rw [e _ (by simp [evalOperand])]
    rfl

/-- What the wrapper of the two arrays does when called with `k` and `q`: a new array `out`, nothing else
changes. -/
def GivesNew (A : Allocator) (R : Runtime A) (M : LLVMModule) (st : ExecState) (g : String)
    (vs : List LLVMVal) (rest : List Ptr) (out : Array UInt32) : Prop :=
  ∃ r m', New st.mem m' r 8 246 0 out.size (slots out) ∧ Kept st.mem m' [] rest ∧ R.refs.Refs m' rest ∧
    WF m' ∧ ∃ F, ∀ f, F ≤ f → ∀ dst, runCallWith M f st (some dst) .ccc ptrTy g vs A.oracle =
      .inr (bindReg { st with mem := m' } dst (.ptr r))

/-- **If both arrays are small enough, the function returns the array of `wrap d`** and gives back the
record. -/
theorem view_fast {A : Allocator} (R : Runtime A) (D : DropsRecord A R.refs) {v : View} {M : LLVMModule}
    (hL : v.Linked M) (st : ExecState) {x k q : Ptr} {a b out : Array UInt32} (hm : WF st.mem)
    (h : Pair st.mem x k q) (ha : Object st.mem k 8 a.size (slots a)) (hb : Object st.mem q 8 b.size (slots b))
    (hg : viewHit a.size b.size = true) {more : Nat} {rest : List Ptr}
    (href : D.Refs st.mem x [k, q] more rest)
    (hin : ∀ s : ExecState, s.mem = st.mem → GivesNew A R M s v.inner.name [.ptr k, .ptr q] rest out) :
    ∃ r m', New st.mem m' r 8 246 0 out.size (slots out) ∧ KeptRecord st.mem m' x [k, q] more rest ∧
      R.refs.Refs m' rest ∧ (∀ n, more = n + 1 → D.Refs m' x [k, q] n rest) ∧ WF m' ∧
      ∃ F, ∀ f, F ≤ f → ∀ dst, runCallWith M f st (some dst) .ccc ptrTy v.name [.ptr x] A.oracle =
        .inr (bindReg { st with mem := m' } dst (.ptr r)) := by
  obtain ⟨s, s', hs, hE⟩ := viewed_ok (v := v) hm h ha hb
  obtain ⟨r, m1, N, K, _, W, F1, hF1⟩ := hin { s' with prevBlock := some "entry" } hE.mem
  have em : ({ s' with prevBlock := some "entry" } : ExecState).mem = st.mem := hE.mem
  rw [em] at N K
  have K1 : ∀ b ∈ st.mem.allocs, b ∈ m1.allocs ∧ ∀ a, In a b → m1.readByte a = st.mem.readByte a :=
    fun b hb => (K b hb).1 fun _ h => (List.not_mem_nil h).elim
  obtain ⟨m', d1, d2, d3, d4, d5⟩ := D.drop W
    (D.keep href (fun b hb => (K1 b hb).1) fun b hb _ a ha => (K1 b hb).2 a ha)
  -- the state after the call of `wrap d`
  let t : ExecState := bindReg { s' with prevBlock := some "entry", mem := m1 } (rn viewCode.n) (.ptr r)
  have ht0 : evalOperand t (reg 0) = .ptr x :=
    (eval_reg_bind_ne _ _ (by have := hE.le; omega)).trans hE.arg
  have htr : evalOperand t (reg viewCode.n) = .ptr r := eval_reg_bind _ _ _
  have c1 : Steps M A.oracle { s' with prevBlock := some "entry" }
      [.call (some (rn viewCode.n)) ptrTy v.inner.name [(ptrTy, reg 2), (ptrTy, reg 4)]] t := by
    refine Steps.call (vs := [.ptr k, .ptr q]) ?_ ⟨F1, fun f hf => hF1 f hf _⟩
    show [evalOperand s' (reg 2), evalOperand s' (reg 4)] = _
    rw [hE.fst, hE.snd]
  obtain ⟨i1, i2⟩ := intrinsic_none (g := decRef) (by decide) [.ptr x]
  have c2 : Steps M A.oracle t [.call none .void decRef [(ptrTy, reg 0)]] { t with mem := m' } :=
    Steps.call (vs := [.ptr x]) (congrArg (· :: []) ht0) (Calls.void i1 i2 hL.ext d1)
  have hEnds : Ends M A.oracle (wrapView v) { s' with prevBlock := some "entry" } v.fast
      (.returned (some (.ptr r)) m') := by
    refine Ends.ret (st' := { t with mem := m' }) (rv := some (.ptr r)) rfl (c1.append c2) fun rc f => ?_
    show CalleeRes.returned (some (evalTypedOperand { t with mem := m' } ptrTy (reg viewCode.n))) _ = _
    rw [← htr]; rfl
  obtain ⟨F, hF⟩ := hEnds
  refine ⟨r, m', ?_, fun b hb => ⟨fun hq => ?_, fun hq => ?_⟩, d3, d4, W.sub d2, F + 2, fun f hf dst => ?_⟩
  · obtain ⟨b, a1, a2, a3, a4⟩ := N.block
    have old : ∀ {p : Ptr}, (∃ b ∈ st.mem.allocs, b.base = p.toNat) → p.toNat ≠ b.base := by
      rintro p ⟨b', b1, b2⟩ he
      have s1 := (hm.sane b' b1).1
      have s2 := (W.sane _ a1).1
      exact (a4 b' b1).not_in (a := b.base) ⟨Nat.le_refl _, by omega⟩ ⟨by omega, by omega⟩
    have key : ∀ b' ∈ m1.allocs, b'.base = r.toNat →
        b' ∈ m'.allocs ∧ ∀ a, In a b' → m'.readByte a = m1.readByte a := fun b' hb' hbr => by
      obtain rfl := W.eq_of_base hb' a1 (hbr.trans a2.symm)
      refine (d5 b' hb').1 fun p hp => old ?_
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl
      · exact h.live.imp fun _ h => ⟨h.1, h.2.1⟩
      · exact ha.live.imp fun _ h => ⟨h.1, h.2.1⟩
      · exact hb.live.imp fun _ h => ⟨h.1, h.2.1⟩
    obtain ⟨c1, c2⟩ := key b a1 a2
    obtain ⟨b0, e1, e2, e3⟩ := N.object.live
    obtain rfl := W.eq_of_base a1 e1 (a2.trans e2.symm)
    exact ⟨object_move N.object key, N.head.congr (fun a x y => c2 a ⟨by omega, by omega⟩)
      fun a x y => c2 a ⟨by omega, by omega⟩, ⟨b, c1, a2, a3, a4⟩⟩
  · obtain ⟨a1, a2⟩ := K1 b hb
    obtain ⟨b1, b2⟩ := (d5 b a1).1 hq
    exact ⟨b1, fun a ha => (b2 a ha).trans (a2 a ha)⟩
  · obtain ⟨a1, a2⟩ := K1 b hb
    obtain ⟨b1, b2⟩ := (d5 b a1).2 hq
    exact ⟨b1, fun a ha hc => (b2 a ha hc).trans (a2 a ha)⟩
  · obtain ⟨f, rfl⟩ : ∃ g, f = g + 2 := ⟨f - 2, by omega⟩
    refine view_enter hL hs hE f dst (res := .returned (some (.ptr r)) m') ?_
    rw [hg]
    exact hF (f + 1) (f + 1) (by omega) (by omega)

end LeanNative.Loop
