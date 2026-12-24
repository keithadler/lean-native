import LeanNative.Roadmap.Loop.WrapStage
import LeanNative.Roadmap.Loop.FillCode
import LeanNative.Roadmap.Loop.WrapFill

/-!
# A stage that fills a buffer computes its sequential kernel

`fill_gives`: a call of `s.name` puts the result of `s.whole` into the lent bytes, whichever threads start,
leaves no block behind and changes no other live byte. As `WrapStage.lean`, for `FillStage`.
-/

set_option linter.unusedSimpArgs false

namespace LeanNative.Loop

open LeanNative.Backend.TargetIR LeanNative.Backend.LLVMAst
open ThreadRules (startName startFn spawnFn joinFn workerName)

/-- **The obligation**: if threads pay, the rounds are defined, their area has the given size, and `post` makes
from it the result of `whole`. -/
def FillStage.Fits (s : FillStage) (W : Nat) (xs : List Arg) : Prop :=
  s.whole.inBounds xs = true ∧ (truth ((s.go W).eval (s.par.vars0 xs)) = true →
    s.par.seq.inBounds xs = true ∧ s.par.Splittable xs ∧ s.par.seq.outSize xs = BitVec.ofNat 64 s.area ∧
    ∀ B, s.par.seq.denote xs = .buf B →
      s.post.inBounds (xs ++ [.bytes B]) = true ∧ s.post.denote (xs ++ [.bytes B]) = s.whole.denote xs ∧
      s.post.outSize (xs ++ [.bytes B]) = s.whole.outSize xs)

/-- All that the theorem needs of the module. -/
structure FillStage.Linked (s : FillStage) (W : Nat) (M : LLVMModule) : Prop where
  self : M.fns.find? (fun f => f.name == s.name) = some (s.fn W)
  name : reserved.contains s.name = false
  whole : s.whole.check = true ∧ s.whole.out.isInto = true ∧ Hosts M s.whole
  post : Quiet s.post ∧ M.fns.find? (fun f => f.name == s.post.name) = some (lower s.post)
  par : Par.Linked M s.par W
  area : 0 < s.area ∧ s.area < 2 ^ 63
  params : s.par.params = s.whole.params ∧ s.post.params = s.whole.params ++ [.bytes]

theorem FillStage.placed_linked {s : FillStage} {W : Nat} {M : LLVMModule} (h : s.placed W M = true) :
    s.Linked W M := by
  simp only [FillStage.placed, FillStage.ok, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    Bool.not_eq_true', beq_iff_eq, Option.isNone_iff_eq_none, Bool.or_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩, h12⟩, hf⟩, hx⟩, hj⟩ := h
  have hp : ∀ f ∈ s.par.parFns W, f ∈ s.fns W := fun f hf => by simp [FillStage.fns, hf]
  have hs : ∀ f ∈ s.par.parFns W, M.fns.find? (fun g => g.name == f.name) = some f :=
    fun f h => (hf f (hp f h)).1
  have hr : ∀ f ∈ s.par.parFns W, reserved.contains f.name = false := fun f h => (hf f (hp f h)).2
  have m1 : startFn s.par.name ∈ s.par.parFns W := by simp [Par.parFns]
  have m2 : spawnFn s.par.name ∈ s.par.parFns W := by simp [Par.parFns]
  have m3 : joinFn s.par.name ∈ s.par.parFns W := by simp [Par.parFns]
  have m4 : finishFn s.par.name ∈ s.par.parFns W := by simp [Par.parFns]
  have m5 : s.par.workerFn ∈ s.par.parFns W := by simp [Par.parFns]
  refine ⟨(hf (s.fn W) (by simp [FillStage.fns])).1, (hf (s.fn W) (by simp [FillStage.fns])).2,
    ⟨h7, h8, (hf (lower s.whole) (by simp [FillStage.fns])).1, hx _ (by simp), hx _ (by simp)⟩,
    ⟨Par.quietB_ok h9, (hf (lower s.post) (by simp [FillStage.fns])).1⟩, ?_, h10, h11, h12⟩
  refine ⟨⟨hs, fun g hg => hx g (by rcases hg with rfl | rfl | rfl | rfl <;> simp)⟩,
    ⟨fun g hg => ?_, hs _ m1, hs _ m2, hs _ m3, hs _ m4, hx _ (by simp), hx _ (by simp), ⟨hj, ?_⟩⟩,
    hr (s.par.parentFn W) (by simp [Par.parFns]), h1, Par.quietB_ok h2, fun hred => ?_, h5, h6⟩
  · rcases hg with rfl | rfl | rfl | rfl | rfl
    · exact hr _ m1
    · exact hr _ m2
    · exact hr _ m3
    · exact hr _ m4
    · exact hr _ m5
  · exact Par.shallow_start (hs _ m1) (hs _ m5) (hs (lower s.par.chunk) (by simp [Par.parFns]))
      (Par.quietB_ok h2).quiet
  · rcases h4 with h | h
    · rw [hred] at h; cases h
    · exact Par.quietB_ok h

variable {A : Allocator} {M : LLVMModule} {s : FillStage} {W : Nat} {e : BitVec 64}
  {gl : List (GlobalSym × BitVec 64)} {xs : List Arg}

/-- The room: the threads, the control area, the private block, and what `whole` asks for. -/
def FillStage.need (s : FillStage) (W cost whole : Nat) : Nat :=
  W * cost + allocCost (s.par.ctlSize W) + allocCost s.area + whole

theorem inputPtrs_append {m : ByteMem} {ps : List PTy} {xs : List Arg} {vs : List LLVMVal}
    (h : ArgsRep m ps xs vs) (ys : List Arg) (us : List LLVMVal) :
    inputPtrs (xs ++ ys) (vs ++ us) = inputPtrs xs vs ++ inputPtrs ys us := by
  induction h with
  | nil => rfl
  | word w v _ ih => exact ih
  | bytes b p _ _ ih =>
    simp only [List.cons_append, inputPtrs, ih]
    split <;> rfl

/-- **A stage that fills a buffer computes its sequential kernel.** -/
theorem fill_gives (hL : s.Linked W M) (T : Threads A M gl (startName s.par.name) e)
    (he : gl.lookup (startName s.par.name) = some e) (hal : ∀ k, A.Heap k → k.base % 8 = 0)
    (hs : s.Fits W xs) {u : Nat} (hu : s.whole.used xs ≤ u) :
    FillsBuf A M gl s.name s.whole.params xs (s.whole.denote xs) (s.whole.outSize xs) (s.need W T.cost u) := by
  intro st us p dst hm hg ha hr hl
  subst hg
  obtain ⟨p1, p2⟩ := hL.params
  obtain ⟨b1, b2⟩ := hs
  generalize hz : s.whole.outSize xs = z at *
  -- the arguments
  obtain ⟨sa, a1, a2, -, a4, a5, -⟩ := bind_ok ha (j := 0) (st := { mem := st.mem, globals := st.globals })
    (zero_bound _) (zero_rel _)
  obtain ⟨o1, -, o3, o4⟩ := bind_ops ha a1
  simp only [Nat.zero_add] at a4 o4
  let s1 := bindReg sa (rn s.outAt) (.ptr p)
  let s0 := bindReg s1 (rn (s.outAt + 1)) (.bits .i64 z)
  have f0 : Frame s.outAt sa s0 :=
    Frame.trans (.bind sa _ (Nat.le_refl _)) (.bind s1 _ (Nat.le_succ _)) (Nat.le_refl _)
  have hp0 : evalOperand s0 (reg s.outAt) = .ptr p :=
    (eval_reg_bind_ne s1 _ (by omega)).trans (eval_reg_bind _ _ _)
  have hz0 : evalOperand s0 (reg (s.outAt + 1)) = .bits .i64 z := eval_reg_bind _ _ _
  have hbind : bindArgs { mem := st.mem, globals := st.globals } (s.fn W).params
      (us ++ [.ptr p, .bits .i64 z]) = some s0 := by
    show bindArgs _ (lowerParams 0 s.whole.params ++ _) _ = _
    rw [bindArgs_append a1]; rfl
  -- the condition
  have R := lowerE_ok (s.go W) (a4.mono (by unfold FillStage.outAt; omega : 2 * s.whole.params.length ≤ s.outAt + 2))
    (VRel.frame a5 a4 f0)
  obtain ⟨s2, r1, r2⟩ := R.fresh
  have rle := R.le
  have hgo : (Exp.eval (initVars 0 s.whole.params xs []).1 (s.go W)) = (s.go W).eval (s.par.vars0 xs) := by
    unfold Par.vars0; rw [p1]
  rw [hgo] at r2
  have hm2 : s2.mem = st.mem := r1.mem.trans a2
  have hg2 : s2.globals = st.globals := r1.globals.trans o3
  have f2 : Frame (s.outAt + 2) s0 s2 := r1.frame
  -- operands in later states
  have outs : ∀ {t : ExecState}, Frame (s.outAt + 2) s0 t → evalOperand t (reg s.outAt) = .ptr p ∧
      s.outArgs.map (fun a => evalTypedOperand t a.1 a.2) = [.ptr p, .bits .i64 z] := by
    intro t hf
    have h1 := ((Op.reg (n := s.outAt + 2) s.outAt (by omega)).eval hf).trans hp0
    have h2 := ((Op.reg (n := s.outAt + 2) (s.outAt + 1) (by omega)).eval hf).trans hz0
    exact ⟨h1, congr (congrArg List.cons h1) (congrArg (· :: []) h2)⟩
  have args : ∀ {t : ExecState}, Frame (s.outAt + 2) s0 t →
      (callArgs 0 s.whole.params).map (fun a => evalTypedOperand t a.1 a.2) = us := fun hf =>
    callArgs_eval o1 o4 (f0.trans hf (by omega))
  have finish : ∀ {m' : ByteMem}, Fills st.mem (s.whole.denote xs) p z m' →
      Ends M A.oracle (s.fn W) s0 ⟨bn 0, [], (s.goCode W).is, .condBr (s.goCode W).op (bn 1) (bn 2)⟩
        (.returned (some (.ptr p)) m') → ∃ m', Fills st.mem (s.whole.denote xs) p z m' ∧
        Calls M A.oracle st (some dst) ptrTy s.name (us ++ [.ptr p, .bits .i64 z])
          (bindReg { st with mem := m' } dst (.ptr p)) := fun h1 h2 =>
    ⟨_, h1, Calls.fn (fn := s.fn W) (dst := some dst) (ty := ptrTy) hL.name hL.self rfl rfl hbind h2⟩
  have hbody : Steps M A.oracle s0 (s.goCode W).is s2 := Steps.of_all r1.run
  by_cases ht : truth ((s.go W).eval (s.par.vars0 xs)) = true
  · -- threads
    obtain ⟨g1, g2, g0, g3⟩ := b2 ht
    obtain ⟨ar0, ar1⟩ := hL.area
    have hza : (BitVec.ofNat 64 s.area).toNat = s.area := ofNat_toNat (by omega)
    generalize hn : (s.goCode W).n = n at *
    have hle : s.outAt + 2 ≤ n := hn ▸ rle
    obtain ⟨kc, m2, e1, e2, e3, e4, e5, e6, e7, _, e9, e10⟩ := A.calloc st.mem
      (BitVec.ofNat 64 s.area) (W * T.cost + allocCost (s.par.ctlSize W)) hm (by omega)
      (by rw [hza]; exact A.room_mono hr (by unfold FillStage.need; omega))
    rw [hza] at e5
    have hkb : (BitVec.ofNat 64 kc.base).toNat = kc.base := ofNat_toNat (by have := e3; unfold Sane at this; omega)
    have hm2' : WF m2 := by
      refine ⟨fun k hk => ?_, by rw [e7, List.pairwise_cons]; exact ⟨e6, hm.apart⟩⟩
      rw [e7] at hk
      rcases List.mem_cons.mp hk with rfl | hk
      · exact e3
      · exact hm.sane k hk
    have ha2 : ArgsRep m2 s.par.params xs us :=
      p1 ▸ ha.congr (fun k hk => e7 ▸ List.mem_cons_of_mem _ hk) fun a hta => by
        obtain ⟨k, hk, hin, _⟩ := ha.touch hta
        exact e9 k hk trivial a hin
    let s3 := bindReg { ({ s2 with prevBlock := some (bn 0) } : ExecState) with mem := m2 } (rn n)
      (.ptr (BitVec.ofNat 64 kc.base))
    have f3 : Frame (s.outAt + 2) s0 s3 :=
      f2.trans (b := s2) (.bind { ({ s2 with prevBlock := some (bn 0) } : ExecState) with mem := m2 } _
        (Nat.le_refl n)) hle
    -- the rounds
    have hlent : Lent m2 xs us (BitVec.ofNat 64 kc.base) (s.par.seq.outSize xs) := by
      rw [g0]
      intro _
      refine ⟨kc, e7 ▸ List.mem_cons_self .., e4, by omega, by omega, fun q hq hin => ?_⟩
      obtain ⟨k, hk, hin'⟩ := ha.ptr hq
      exact (e6 k hk).not_in hin hin'
    obtain ⟨m3, ⟨k1, k2, B, k3, k4, k5⟩, k6, k7⟩ := par_call hL.par T he hal (st := s3) hg2 hm2' ha2 g1 g2
      hlent e10
    rw [g0] at k2 k4 k7
    rw [hkb] at k2 k5
    rw [hza] at k2 k4
    obtain ⟨g4, g5, g6⟩ := g3 B k3
    have k1 : m3.allocs = kc :: st.mem.allocs := k1.trans e7
    have hm3 : WF m3 := hm2'.same (k1.trans e7.symm)
    have old3 : ∀ k ∈ st.mem.allocs, ∀ a, In a k → m3.readByte a = st.mem.readByte a := fun k hk a hin =>
      (k2 k (show k ∈ m2.allocs from e7 ▸ List.mem_cons_of_mem _ hk) a hin fun h =>
        (e6 k hk).not_in (a := a) ⟨h.1, by omega⟩ hin).trans (e9 k hk trivial a hin)
    have ha3 : ArgsRep m3 s.post.params (xs ++ [.bytes B])
        (us ++ [.ptr (BitVec.ofNat 64 kc.base), .bits .i64 (BitVec.ofNat 64 s.area)]) := by
      rw [p2, ← k4]
      refine (ha.congr (fun k hk => k1 ▸ List.mem_cons_of_mem _ hk) fun a hta => ?_).append
        (.bytes B _ ⟨by omega, fun _ => ⟨kc, k1 ▸ List.mem_cons_self .., by omega, by omega⟩, ?_⟩ .nil)
      · obtain ⟨k, hk, hin, _⟩ := ha.touch hta
        exact old3 k hk a hin
      · rw [hkb]; exact k5
    -- `post`
    let s4 := bindReg { s3 with mem := m3 } (rn (n + 1)) (.ptr (BitVec.ofNat 64 kc.base))
    have f4 : Frame (n + 1) s3 s4 := .bind { s3 with mem := m3 } _ (Nat.le_refl _)
    have hl4 : Lent m3 (xs ++ [.bytes B])
        (us ++ [.ptr (BitVec.ofNat 64 kc.base), .bits .i64 (BitVec.ofNat 64 s.area)]) p
        (s.post.outSize (xs ++ [.bytes B])) := by
      rw [g6]
      intro h0
      obtain ⟨k, i1, i2, i3, i4, i5⟩ := hl h0
      refine ⟨k, k1 ▸ List.mem_cons_of_mem _ i1, i2, i3, i4, fun q hq hin => ?_⟩
      rw [inputPtrs_append ha] at hq
      rcases List.mem_append.mp hq with hq | hq
      · exact i5 q hq hin
      · have : q = BitVec.ofNat 64 kc.base := by
          simp only [inputPtrs] at hq
          split at hq
          · cases hq
          · exact List.mem_singleton.mp hq
        subst this
        rw [hkb] at hin
        exact (e6 k i1).not_in (a := kc.base) ⟨Nat.le_refl _, by omega⟩ hin
    obtain ⟨m4, ⟨l2, l4, B', l6, l7, l8⟩, l3, l5⟩ :=
      quiet_call hL.post.1 hL.post.2 st.globals hm3 ha3 g4 hl4
    rw [g5] at l6
    rw [g6] at l4 l5 l7
    let s5 := bindReg { s4 with mem := m4 } (rn (n + 2)) (.ptr p)
    have f5 : Frame (n + 2) s4 s5 := .bind { s4 with mem := m4 } _ (Nat.le_refl _)
    -- `free`
    have l2' : m4.allocs = kc :: st.mem.allocs := l2.trans k1
    have hm4 : WF m4 := hm3.same l2
    obtain ⟨m5, n1, n2, n3, _⟩ := A.free m4 kc 0 hm4 (l2' ▸ List.mem_cons_self ..) e2 (A.room_cells k6 l2 l3)
    have hne : ∀ k ∈ st.mem.allocs, k.base ≠ kc.base := fun k hk => (e6 k hk).ne e3 (hm.sane k hk)
    have n2 : m5.allocs = st.mem.allocs := by
      rw [n2, l2', List.filter_cons_of_neg (by simp), List.filter_eq_self]
      exact fun k hk => decide_eq_true (hne k hk)
    have n3 : ∀ k ∈ st.mem.allocs, ∀ a, In a k → m5.readByte a = m4.readByte a := fun k hk a hin =>
      n3 k (l2' ▸ List.mem_cons_of_mem _ hk) (hne k hk) a hin
    have r3 : evalOperand s3 (reg n) = .ptr (BitVec.ofNat 64 kc.base) := eval_reg_bind _ _ _
    have r4 : evalOperand s4 (reg n) = .ptr (BitVec.ofNat 64 kc.base) :=
      ((Op.reg (n := n + 1) n (by omega)).eval f4).trans r3
    have r5 : evalOperand s5 (reg n) = .ptr (BitVec.ofNat 64 kc.base) :=
      ((Op.reg (n := n + 2) n (by omega)).eval f5).trans r4
    have f04 : Frame (s.outAt + 2) s0 s4 := f3.trans f4 (by omega)
    have f05 : Frame (s.outAt + 2) s0 s5 := f04.trans f5 (by omega)
    have args' : ∀ {t : ExecState}, Frame (s.outAt + 2) s0 t →
        evalOperand t (reg n) = .ptr (BitVec.ofNat 64 kc.base) →
        (callArgs 0 s.whole.params ++ s.lentArgs n).map (fun a => evalTypedOperand t a.1 a.2) =
          us ++ [.ptr (BitVec.ofNat 64 kc.base), .bits .i64 (BitVec.ofNat 64 s.area)] := by
      intro t hf ht
      rw [List.map_append, args hf]
      congr 1
      exact congrArg (· :: [_]) ht
    have hthreads : Steps M A.oracle { s2 with prevBlock := some (bn 0) } (s.threadsBody n)
        { s5 with mem := m5 } := by
      refine Steps.append (a := [_]) (t := s3) (Steps.call
        (vs := [.bits .i64 (BitVec.ofNat 64 s.area), .bits .i64 1#64]) rfl
        (Calls.ext (by decide) (by unfold intrinsicResult; rfl) (hL.par.hosts.ext _ (by simp))
          (by rw [← hm2] at e1; exact e1))) ?_
      refine Steps.append (a := [_]) (t := s4) (Steps.call (args' f3 r3) (k7 _)) ?_
      refine Steps.append (a := [_]) (t := s5)
        (Steps.call (by rw [List.map_append, args' f04 r4, (outs f04).2])
          (l5 A.oracle s4 (some (rn (n + 2))) rfl hg2)) ?_
      exact Steps.call (vs := [.ptr (BitVec.ofNat 64 kc.base)]) (congrArg (· :: []) r5)
        (Calls.void (by decide) (by unfold intrinsicResult; rfl) (hL.par.hosts.ext _ (by simp)) n1)
    have hret : Ends M A.oracle (s.fn W) { s2 with prevBlock := some (bn 0) }
        ⟨bn 1, [], s.threadsBody n, .ret (some (ptrTy, reg s.outAt))⟩
        (.returned (some (.ptr p)) m5) :=
      Ends.ret (st' := { s5 with mem := m5 }) rfl hthreads fun rc f => by
        show CalleeRes.returned (some (evalOperand s5 (reg s.outAt))) _ = _
        rw [(outs f05).1]
    refine finish (m' := m5) ⟨n2, fun k hk a hin hout => ?_, B', l6, l7, fun i hi => ?_⟩ (Ends.cond (b' :=
      ⟨bn 1, [], s.threadsBody n, .ret (some (ptrTy, reg s.outAt))⟩) rfl hbody r2 rfl ?_ hret)
    · exact (n3 k hk a hin).trans ((l4 k (k1 ▸ List.mem_cons_of_mem _ hk) a hin hout).trans (old3 k hk a hin))
    · obtain ⟨k, i1, _, i3, i4, _⟩ := hl (by omega)
      exact (n3 k i1 _ ⟨by omega, by omega⟩).trans (l8 i hi)
    · refine Eq.trans (congrArg (findBlock (s.fn W)) (ite_eq_left ht)) ?_
      rw [← hn]
      rfl
  · -- the sequential kernel
    let t0 : ExecState := { s2 with prevBlock := some (bn 0) }
    obtain ⟨F, m2, l1, l2⟩ := lower_into_correct A s.whole M hL.whole.1 hL.whole.2.2 (xs := xs) (vals := us) t0
      (by rw [show t0.mem = st.mem from hm2]; exact hm) (by rw [show t0.mem = st.mem from hm2]; exact ha) b1
      (by rw [show t0.mem = st.mem from hm2]; exact A.room_mono hr (by unfold FillStage.need; omega))
      hL.whole.2.1 (p := p) (by rw [show t0.mem = st.mem from hm2, hz]; exact hl)
    rw [show t0.mem = st.mem from hm2, hz] at l1
    have hty : s.whole.out.ty = ptrTy := by
      have := hL.whole.2.1
      cases h : s.whole.out <;> rw [h] at this <;> first | rfl | cases this
    rw [hz, hty] at l2
    let s3 := bindReg { t0 with mem := m2 } (rn ((s.goCode W).n + 3)) (.ptr p)
    have fr : Frame (s.outAt + 2) s0 t0 := f2
    have fr3 : Frame (s.outAt + 2) s0 s3 := fr.trans (.bind { t0 with mem := m2 } _ (Nat.le_refl _))
      (Nat.le_trans rle (Nat.le_add_right _ 3))
    have hret : Ends M A.oracle (s.fn W) t0
        ⟨bn 2, [], [.call (some (rn ((s.goCode W).n + 3))) ptrTy s.whole.name
          (callArgs 0 s.whole.params ++ s.outArgs)], .ret (some (ptrTy, reg s.outAt))⟩
        (.returned (some (.ptr p)) m2) :=
      Ends.ret (st' := s3) rfl (Steps.call (by rw [List.map_append, args fr, (outs fr).2])
        ⟨F, fun f hf => l2 f hf _⟩) fun rc f => by
        show CalleeRes.returned (some (evalOperand s3 (reg s.outAt))) _ = _
        rw [(outs fr3).1]
    refine finish l1 (Ends.cond rfl hbody r2 rfl ?_ hret)
    refine Eq.trans (congrArg (findBlock (s.fn W)) (ite_eq_right ht)) ?_
    rfl

end LeanNative.Loop
