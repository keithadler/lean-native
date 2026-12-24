import LeanNative.Roadmap.Loop.WrapFillStage
import LeanNative.Roadmap.Loop.PipeCode

/-!
# Several parallel phases compute the sequential kernel

`pipe_gives`: a call of `s.name` puts the result of `s.whole` into the lent bytes, whichever threads start,
leaves no block behind and changes no other live byte. The assumption about threads is the one of
`Proofs/Par/LL/Threads.lean`, at the start function of each phase.

`par_call` says nothing about the room that is left after a phase. `Allocator.keep` puts a part of the room
aside, so the same theorem also gives the room for the phases behind it.
-/

set_option linter.unusedSimpArgs false

namespace LeanNative.Loop

open LeanNative.Backend.TargetIR LeanNative.Backend.LLVMAst
open ThreadRules (startName startFn spawnFn joinFn workerName)

/-- The same system; the room `R` is put aside and not counted. -/
def Allocator.keep (A : Allocator) (R : Nat) : Allocator where
  oracle := A.oracle
  Room := fun r m => A.Room (r + R) m
  Heap := A.Heap
  room_mono := fun h hr => A.room_mono h (by omega)
  room_cells := A.room_cells
  calloc := fun m n r hm hn hr => A.calloc m n (r + R) hm hn (A.room_mono hr (by omega))
  free := fun m k r hm hk hh hr => A.free m k (r + R) hm hk hh hr

/-- The assumption about threads does not see what is put aside. -/
def Threads.keep {A : Allocator} {M : LLVMModule} {gl : List (GlobalSym × BitVec 64)} {g : GlobalSym}
    {e : BitVec 64} (T : Threads A M gl g e) (R : Nat) : Threads (A.keep R) M gl g e where
  Live := T.Live
  cost := T.cost
  none := T.none
  call := fun h => nomatch h
  work := T.work
  create := by
    intro m L J t h0 h1 h2 h3 h4 h5 h6 h7
    obtain ⟨s, m', a1, a2, a3⟩ := T.create h0 h1 h2 h3 h4 h5 h6 h7
    exact ⟨s, m', a1, fun r hr => a2 (r + R) (A.room_mono hr (by omega)), a3⟩
  join := by
    intro m L L' J id q h0 h1 h2 h3
    obtain ⟨m', a1, a2, a3⟩ := T.join h0 h1 h2 h3
    exact ⟨m', a1, fun r hr => a2 (r + R) hr, a3⟩

/-- As `FillsBuf`; all room beyond `need` is there afterwards. -/
def FillsR (A : Allocator) (M : LLVMModule) (gl : List (GlobalSym × BitVec 64)) (g : GlobalSym)
    (ps : List PTy) (xs : List Arg) (r : Res) (z : BitVec 64) (need : Nat) : Prop :=
  ∀ (st : ExecState) (us : List LLVMVal) (p : BitVec 64) (dst : RegName) (R : Nat), WF st.mem → st.globals = gl →
    ArgsRep st.mem ps xs us → A.Room (need + R) st.mem → Lent st.mem xs us p z →
    ∃ m', Fills st.mem r p z m' ∧ A.Room R m' ∧
      Calls M A.oracle st (some dst) ptrTy g (us ++ [.ptr p, .bits .i64 z])
        (bindReg { st with mem := m' } dst (.ptr p))

variable {A : Allocator} {M : LLVMModule} {W : Nat} {gl : List (GlobalSym × BitVec 64)}

/-- One phase. -/
theorem par_fills {P : Par} {e : BitVec 64} (hL : Par.Linked M P W) (T : Threads A M gl (startName P.name) e)
    (he : gl.lookup (startName P.name) = some e) (hal : ∀ k, A.Heap k → k.base % 8 = 0) {xs : List Arg}
    (hb : P.seq.inBounds xs = true) (hs : P.Splittable xs) {cost : Nat} (hc : T.cost ≤ cost) :
    FillsR A M gl P.name P.params xs (P.seq.denote xs) (P.seq.outSize xs)
      (W * cost + allocCost (P.ctlSize W)) := by
  intro st us p dst R hm hg ha hr hl
  have hc' := Nat.mul_le_mul_left W hc
  obtain ⟨m', h1, h2, h3⟩ := par_call (A := A.keep R) hL (T.keep R) he hal hg hm ha hb hs hl
    (A.room_mono hr (by show W * T.cost + _ + R ≤ _; omega))
  exact ⟨m', h1, A.room_mono (r' := R) h2 (by omega), h3 dst⟩

/-- **A phase with a private block, and all that comes behind it.** -/
theorem let_fills {P : Par} {next : String} {xs : List Arg} {B : ByteArray} {r : Res} {z : BitVec 64}
    {c1 c2 : Nat} (hself : M.fns.find? (fun f => f.name == P.letName) = some (P.letFn next))
    (hname : reserved.contains P.letName = false) (hx : ∀ g ∈ ["calloc", "free"], fnOf M g = none)
    (hout : P.seq.outSize xs = P.bytes.eval (P.vars0 xs)) (h0 : 0 < (P.seq.outSize xs).toNat)
    (h1 : (P.seq.outSize xs).toNat < 2 ^ 63) (hB : P.seq.denote xs = .buf B)
    (hpar : FillsR A M gl P.name P.params xs (P.seq.denote xs) (P.seq.outSize xs) c1)
    (hnext : FillsR A M gl next (P.params ++ [.bytes]) (xs ++ [.bytes B]) r z c2) :
    FillsR A M gl P.letName P.params xs r z (allocCost (P.seq.outSize xs).toNat + c1 + c2) := by
  intro st us p dst R hm hg ha hr hl
  subst hg
  generalize hy : P.seq.outSize xs = y at *
  -- the arguments
  obtain ⟨sa, a1, a2, -, a4, a5, -⟩ := bind_ok ha (j := 0) (st := { mem := st.mem, globals := st.globals })
    (zero_bound _) (zero_rel _)
  obtain ⟨o1, -, o3, o4⟩ := bind_ops ha a1
  simp only [Nat.zero_add] at a4 o4
  obtain ⟨oa, hoa⟩ : ∃ oa, oa = 2 * P.params.length := ⟨_, rfl⟩
  rw [← hoa] at a4 o4
  let s1 := bindReg sa (rn oa) (.ptr p)
  let s0 := bindReg s1 (rn (oa + 1)) (.bits .i64 z)
  have f0 : Frame oa sa s0 :=
    Frame.trans (.bind sa _ (Nat.le_refl _)) (.bind s1 _ (Nat.le_succ _)) (Nat.le_refl _)
  have hp0 : evalOperand s0 (reg oa) = .ptr p :=
    (eval_reg_bind_ne s1 _ (by omega)).trans (eval_reg_bind _ _ _)
  have hz0 : evalOperand s0 (reg (oa + 1)) = .bits .i64 z := eval_reg_bind _ _ _
  have hbind : bindArgs { mem := st.mem, globals := st.globals } (P.letFn next).params
      (us ++ [.ptr p, .bits .i64 z]) = some s0 := by
    show bindArgs _ (lowerParams 0 P.params ++ _) _ = _
    rw [bindArgs_append a1]; subst hoa; rfl
  -- the size
  have E := lowerE_ok P.bytes (a4.mono (by omega : oa ≤ oa + 2)) (VRel.frame a5 a4 f0)
  have E' : (Exp.eval (initVars 0 P.params xs []).1 P.bytes) = y := hout.symm
  have rle := E.le; have rop := E.op
  obtain ⟨s2, r1, r2⟩ := E.fresh
  rw [E'] at r2
  have hcode : lowerE (paramVars 0 P.params fun v => v.1.zeroOp) P.bytes (oa + 2) = P.bytesCode := by
    subst hoa; rfl
  rw [hcode] at rle rop r1 r2
  have hm2 : s2.mem = st.mem := r1.mem.trans a2
  have hg2 : s2.globals = st.globals := r1.globals.trans o3
  have f2 : Frame (oa + 2) s0 s2 := r1.frame
  have outs : ∀ {t : ExecState}, Frame (oa + 2) s0 t → evalOperand t (reg oa) = .ptr p ∧
      (outArgsAt P.params.length).map (fun a => evalTypedOperand t a.1 a.2) = [.ptr p, .bits .i64 z] := by
    intro t hf
    have h1 := ((Op.reg (n := oa + 2) oa (by omega)).eval hf).trans hp0
    have h2 := ((Op.reg (n := oa + 2) (oa + 1) (by omega)).eval hf).trans hz0
    refine ⟨h1, ?_⟩
    unfold outArgsAt
    rw [← hoa]
    exact congr (congrArg List.cons h1) (congrArg (· :: []) h2)
  have args : ∀ {t : ExecState}, Frame (oa + 2) s0 t →
      (callArgs 0 P.params).map (fun a => evalTypedOperand t a.1 a.2) = us := fun hf =>
    callArgs_eval o1 o4 (f0.trans hf (by omega))
  have hbody : Steps M A.oracle s0 P.bytesCode.is s2 := Steps.of_all r1.run
  generalize hn : P.bytesCode.n = n at *
  generalize ho : P.bytesCode.op = zo at *
  -- the block
  obtain ⟨kc, m2, e1, e2, e3, e4, e5, e6, e7, _, e9, e10⟩ := A.calloc st.mem y (c1 + (c2 + R)) hm h1
    (A.room_mono hr (by omega))
  have hkb : (BitVec.ofNat 64 kc.base).toNat = kc.base := ofNat_toNat (by have := e3; unfold Sane at this; omega)
  have hm2' : WF m2 := by
    refine ⟨fun k hk => ?_, by rw [e7, List.pairwise_cons]; exact ⟨e6, hm.apart⟩⟩
    rw [e7] at hk
    rcases List.mem_cons.mp hk with rfl | hk
    · exact e3
    · exact hm.sane k hk
  have ha2 : ArgsRep m2 P.params xs us :=
    ha.congr (fun k hk => e7 ▸ List.mem_cons_of_mem _ hk) fun a hta => by
      obtain ⟨k, hk, hin, _⟩ := ha.touch hta
      exact e9 k hk trivial a hin
  let s3 := bindReg { s2 with mem := m2 } (rn n) (.ptr (BitVec.ofNat 64 kc.base))
  have fn3 : Frame n s2 s3 := .bind { s2 with mem := m2 } _ (Nat.le_refl n)
  have f3 : Frame (oa + 2) s0 s3 := f2.trans fn3 rle
  -- the rounds
  have hlent : Lent m2 xs us (BitVec.ofNat 64 kc.base) y := by
    intro _
    refine ⟨kc, e7 ▸ List.mem_cons_self .., e4, by omega, by omega, fun q hq hin => ?_⟩
    obtain ⟨k, hk, hin'⟩ := ha.ptr hq
    exact (e6 k hk).not_in hin hin'
  obtain ⟨m3, ⟨k1, k2, B0, k3, k4, k5⟩, k6, k7⟩ :=
    hpar s3 us (BitVec.ofNat 64 kc.base) (rn (n + 1)) (c2 + R) hm2' hg2 ha2 e10 hlent
  obtain rfl : B = B0 := Res.buf.inj (hB.symm.trans k3)
  rw [hkb] at k2 k5
  have k1 : m3.allocs = kc :: st.mem.allocs := k1.trans e7
  have hm3 : WF m3 := hm2'.same (k1.trans e7.symm)
  have old3 : ∀ k ∈ st.mem.allocs, ∀ a, In a k → m3.readByte a = st.mem.readByte a := fun k hk a hin =>
    (k2 k (show k ∈ m2.allocs from e7 ▸ List.mem_cons_of_mem _ hk) a hin fun h =>
      (e6 k hk).not_in (a := a) ⟨h.1, by omega⟩ hin).trans (e9 k hk trivial a hin)
  have hyB : BitVec.ofNat 64 B.size = y := by rw [k4]; exact BitVec.eq_of_toNat_eq (ofNat_toNat (by omega))
  have ha3 : ArgsRep m3 (P.params ++ [.bytes]) (xs ++ [.bytes B])
      (us ++ [.ptr (BitVec.ofNat 64 kc.base), .bits .i64 y]) := by
    rw [← hyB]
    refine (ha.congr (fun k hk => k1 ▸ List.mem_cons_of_mem _ hk) fun a hta => ?_).append
      (.bytes B _ ⟨by omega, fun _ => ⟨kc, k1 ▸ List.mem_cons_self .., by omega, by omega⟩, ?_⟩ .nil)
    · obtain ⟨k, hk, hin, _⟩ := ha.touch hta
      exact old3 k hk a hin
    · rw [hkb]; intro i hi; exact k5 i (by omega)
  -- what comes behind
  let s4 := bindReg { s3 with mem := m3 } (rn (n + 1)) (.ptr (BitVec.ofNat 64 kc.base))
  have f4 : Frame (n + 1) s3 s4 := .bind { s3 with mem := m3 } _ (Nat.le_refl _)
  have hl4 : Lent m3 (xs ++ [.bytes B]) (us ++ [.ptr (BitVec.ofNat 64 kc.base), .bits .i64 y]) p z := by
    intro h0'
    obtain ⟨k, i1, i2, i3, i4, i5⟩ := hl h0'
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
  obtain ⟨m4, ⟨l2, l4, B', l6, l7, l8⟩, l3, l5⟩ := hnext s4 _ p (rn (n + 2)) R hm3 hg2 ha3 k6 hl4
  let s5 := bindReg { s4 with mem := m4 } (rn (n + 2)) (.ptr p)
  have f5 : Frame (n + 2) s4 s5 := .bind { s4 with mem := m4 } _ (Nat.le_refl _)
  -- `free`
  have l2' : m4.allocs = kc :: st.mem.allocs := l2.trans k1
  have hm4 : WF m4 := hm3.same l2
  obtain ⟨m5, n1, n2, n3, n4⟩ := A.free m4 kc R hm4 (l2' ▸ List.mem_cons_self ..) e2 l3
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
  have z3 : evalTypedOperand s3 (.int .i64) zo = .bits .i64 y :=
    ((rop.typed s3 .i64).trans (rop.eval fn3)).trans r2
  have z4 : evalTypedOperand s4 (.int .i64) zo = .bits .i64 y :=
    ((rop.typed s4 .i64).trans (rop.eval (fn3.trans f4 (by omega)))).trans r2
  have f04 : Frame (oa + 2) s0 s4 := f3.trans f4 (by omega)
  have f05 : Frame (oa + 2) s0 s5 := f04.trans f5 (by omega)
  have args' : ∀ {t : ExecState}, Frame (oa + 2) s0 t →
      evalOperand t (reg n) = .ptr (BitVec.ofNat 64 kc.base) →
      evalTypedOperand t (.int .i64) zo = .bits .i64 y →
      (callArgs 0 P.params ++ [(ptrTy, reg n), (.int .i64, zo)]).map (fun a => evalTypedOperand t a.1 a.2) =
        us ++ [.ptr (BitVec.ofNat 64 kc.base), .bits .i64 y] := by
    intro t hf ht hz
    rw [List.map_append, args hf]
    congr 1
    exact congr (congrArg List.cons ht) (congrArg (· :: []) hz)
  have hrun : Steps M A.oracle s2 (P.letBody next n zo) { s5 with mem := m5 } := by
    refine Steps.append (a := [_]) (t := s3) (Steps.call (vs := [.bits .i64 y, .bits .i64 1#64])
      (congr (congrArg List.cons ((rop.typed s2 .i64).trans r2)) rfl)
      (Calls.ext (by decide) (by unfold intrinsicResult; rfl) (hx _ (by simp))
        (by rw [← hm2] at e1; exact e1))) ?_
    refine Steps.append (a := [_]) (t := s4) (Steps.call (args' f3 r3 z3) k7) ?_
    refine Steps.append (a := [_]) (t := s5)
      (Steps.call (by rw [List.map_append, args' f04 r4 z4, (outs f04).2]) l5) ?_
    exact Steps.call (vs := [.ptr (BitVec.ofNat 64 kc.base)]) (congrArg (· :: []) r5)
      (Calls.void (by decide) (by unfold intrinsicResult; rfl) (hx _ (by simp)) n1)
  have hret : Ends M A.oracle (P.letFn next) s0
      ⟨bn 0, [], P.bytesCode.is ++ P.letBody next P.bytesCode.n P.bytesCode.op,
        .ret (some (ptrTy, reg (2 * P.params.length)))⟩ (.returned (some (.ptr p)) m5) := by
    rw [hn, ho, ← hoa]
    exact Ends.ret (st' := { s5 with mem := m5 }) rfl (hbody.append hrun) fun rc f => by
      show CalleeRes.returned (some (evalOperand s5 (reg oa))) _ = _
      rw [(outs f05).1]
  refine ⟨m5, ⟨n2, fun k hk a hin hout => ?_, B', l6, l7, fun i hi => ?_⟩, n4,
    Calls.fn (fn := P.letFn next) (dst := some dst) (ty := ptrTy) hname hself rfl rfl hbind hret⟩
  · exact (n3 k hk a hin).trans ((l4 k (k1 ▸ List.mem_cons_of_mem _ hk) a hin hout).trans (old3 k hk a hin))
  · obtain ⟨k, i1, _, i3, i4, _⟩ := hl (by omega)
    exact (n3 k i1 _ ⟨by omega, by omega⟩).trans (l8 i hi)

/-! ## All phases -/

theorem Par.seq_bytes (P : Par) (xs : List Arg) : P.seq.outSize xs = P.bytes.eval (P.vars0 xs) := by
  unfold Par.bytes K.outSize Par.vars0 Par.seq
  cases P.kind <;> rfl

/-- **The obligation**: every phase is defined, its block has a size that `calloc` takes, and the last one makes
the result `r` of `z` bytes. -/
def Chain (r : Res) (z : BitVec 64) : List Par → Par → List Arg → Prop
  | [], last, xs => last.seq.inBounds xs = true ∧ last.Splittable xs ∧ last.seq.outSize xs = z ∧
      last.seq.denote xs = r
  | P :: ps, last, xs => P.seq.inBounds xs = true ∧ P.Splittable xs ∧ 0 < (P.seq.outSize xs).toNat ∧
      (P.seq.outSize xs).toNat < 2 ^ 63 ∧ ∃ B, P.seq.denote xs = .buf B ∧ Chain r z ps last (xs ++ [.bytes B])

/-- The room for all phases: their threads, their control areas and the private blocks. -/
def chainNeed (W cost : Nat) : List Par → Par → List Arg → Nat
  | [], last, _ => W * cost + allocCost (last.ctlSize W)
  | P :: ps, last, xs => allocCost (P.seq.outSize xs).toNat + (W * cost + allocCost (P.ctlSize W)) +
      chainNeed W cost ps last (xs ++ [match P.seq.denote xs with | .buf B => .bytes B | _ => .bytes .empty])

/-- The threads of all phases: for each start function its address, and the one assumption. -/
structure Starts (A : Allocator) (M : LLVMModule) (gl : List (GlobalSym × BitVec 64)) (ps : List Par) where
  at_ : GlobalSym → BitVec 64
  threads : ∀ P ∈ ps, Threads A M gl (startName P.name) (at_ P.name)
  looked : ∀ P ∈ ps, gl.lookup (startName P.name) = some (at_ P.name)
  cost : Nat
  le : ∀ P h, (threads P h).cost ≤ cost

theorem chain_fills {r : Res} {z : BitVec 64} (hal : ∀ k, A.Heap k → k.base % 8 = 0)
    (hx : ∀ g ∈ ["calloc", "free"], fnOf M g = none) {last : Par} {all : List Par} (T : Starts A M gl all)
    (hL : ∀ P ∈ all, Par.Linked M P W) : ∀ (ps : List Par) (params : List PTy) (xs : List Arg),
    (∀ P ∈ ps ++ [last], P ∈ all) →
    (∀ f ∈ letFns ps last, M.fns.find? (fun g => g.name == f.name) = some f ∧ reserved.contains f.name = false) →
    chained params ps last = true → Chain r z ps last xs →
    FillsR A M gl (headName ps last) params xs r z (chainNeed W T.cost ps last xs) := by
  intro ps
  induction ps with
  | nil =>
    intro params xs hm _ hc ⟨h1, h2, h3, h4⟩
    have hp : last.params = params := of_decide_eq_true hc
    have hl := hm last (by simp)
    have := par_fills (hL _ hl) (T.threads _ hl) (T.looked _ hl) hal h1 h2 (T.le _ hl)
    rw [h3, h4, hp] at this
    exact this
  | cons P ps ih =>
    intro params xs hm hf hc ⟨h1, h2, h3, h4, B, h5, h6⟩
    simp only [chained, Bool.and_eq_true, decide_eq_true_eq] at hc
    have hl := hm P (by simp)
    have hself := hf (P.letFn (headName ps last)) (by simp [letFns])
    have next := ih (params ++ [.bytes]) (xs ++ [.bytes B]) (fun Q hQ => hm Q (by simp at hQ ⊢; exact .inr hQ))
      (fun f h => hf f (by simp [letFns, h])) hc.2 h6
    have := let_fills hself.1 hself.2 hx (P.seq_bytes xs) h3 h4 h5
      (par_fills (hL _ hl) (T.threads _ hl) (T.looked _ hl) hal h1 h2 (T.le _ hl)) (hc.1 ▸ next)
    rw [hc.1] at this
    simp only [chainNeed, h5]
    exact this

namespace PipeStage

/-- **The obligation for a stage.** -/
def Fits (s : PipeStage) (W : Nat) (xs : List Arg) : Prop :=
  s.whole.inBounds xs = true ∧ (truth ((s.go W).eval (initVars 0 s.whole.params xs []).1) = true →
    Chain (s.whole.denote xs) (s.whole.outSize xs) s.lets s.last xs)

/-- All that the theorem needs of the module. -/
structure Linked (s : PipeStage) (W : Nat) (M : LLVMModule) : Prop where
  self : M.fns.find? (fun f => f.name == s.name) = some (s.fn W)
  name : reserved.contains s.name = false
  whole : s.whole.check = true ∧ s.whole.out.isInto = true ∧ Hosts M s.whole
  pars : ∀ P ∈ s.pars, Par.Linked M P W
  lets : ∀ f ∈ letFns s.lets s.last,
    M.fns.find? (fun g => g.name == f.name) = some f ∧ reserved.contains f.name = false
  params : chained s.whole.params s.lets s.last = true

theorem placed_linked {s : PipeStage} {W : Nat} {M : LLVMModule} (h : s.placed W M = true) : s.Linked W M := by
  simp only [PipeStage.placed, PipeStage.ok, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    Bool.not_eq_true', beq_iff_eq, Option.isNone_iff_eq_none] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, hf⟩, hx⟩, hj⟩ := h
  refine ⟨(hf (s.fn W) (by simp [PipeStage.fns])).1, (hf (s.fn W) (by simp [PipeStage.fns])).2,
    ⟨h3, h4, (hf (lower s.whole) (by simp [PipeStage.fns])).1, hx _ (by simp), hx _ (by simp)⟩, fun P hP => ?_,
    fun f h => hf f (by simp [PipeStage.fns, h]), h5⟩
  have hq := h2 P hP
  simp only [Par.phaseOk, Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true, Bool.not_eq_true'] at hq
  obtain ⟨⟨⟨q1, q2⟩, q3⟩, q4⟩ := hq
  have hp : ∀ f ∈ P.parFns W, f ∈ s.fns W := fun f h => by
    simp only [PipeStage.fns, List.mem_cons, List.mem_append, List.mem_flatMap]
    exact .inr (.inr (.inr ⟨P, hP, h⟩))
  have hs : ∀ f ∈ P.parFns W, M.fns.find? (fun g => g.name == f.name) = some f :=
    fun f h => (hf f (hp f h)).1
  have hr : ∀ f ∈ P.parFns W, reserved.contains f.name = false := fun f h => (hf f (hp f h)).2
  have m1 : startFn P.name ∈ P.parFns W := by simp [Par.parFns]
  have m2 : spawnFn P.name ∈ P.parFns W := by simp [Par.parFns]
  have m3 : joinFn P.name ∈ P.parFns W := by simp [Par.parFns]
  have m4 : finishFn P.name ∈ P.parFns W := by simp [Par.parFns]
  have m5 : P.workerFn ∈ P.parFns W := by simp [Par.parFns]
  refine ⟨⟨hs, fun g hg => hx g (by rcases hg with rfl | rfl | rfl | rfl <;> simp)⟩,
    ⟨fun g hg => ?_, hs _ m1, hs _ m2, hs _ m3, hs _ m4, hx _ (by simp), hx _ (by simp), ⟨hj, ?_⟩⟩,
    hr (P.parentFn W) (by simp [Par.parFns]), q1, Par.quietB_ok q2, fun hred => ?_, h1, q4⟩
  · rcases hg with rfl | rfl | rfl | rfl | rfl
    · exact hr _ m1
    · exact hr _ m2
    · exact hr _ m3
    · exact hr _ m4
    · exact hr _ m5
  · exact Par.shallow_start (hs _ m1) (hs _ m5) (hs (lower P.chunk) (by simp [Par.parFns]))
      (Par.quietB_ok q2).quiet
  · rcases q3 with h | h
    · rw [hred] at h; cases h
    · exact Par.quietB_ok h

/-- The room: that of the phases, and what `whole` asks for. -/
def need (s : PipeStage) (W cost whole : Nat) (xs : List Arg) : Nat :=
  chainNeed W cost s.lets s.last xs + whole

end PipeStage

/-- **A stage of several phases computes its sequential kernel.** -/
theorem pipe_gives {s : PipeStage} {xs : List Arg} (hL : s.Linked W M) (T : Starts A M gl s.pars)
    (hal : ∀ k, A.Heap k → k.base % 8 = 0) (hs : s.Fits W xs) {u : Nat} (hu : s.whole.used xs ≤ u) :
    FillsBuf A M gl s.name s.whole.params xs (s.whole.denote xs) (s.whole.outSize xs) (s.need W T.cost u xs) := by
  intro st us p dst hm hg ha hr hl
  subst hg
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
  have R := lowerE_ok (s.go W) (a4.mono (by unfold PipeStage.outAt; omega : 2 * s.whole.params.length ≤ s.outAt + 2))
    (VRel.frame a5 a4 f0)
  obtain ⟨s2, r1, r2⟩ := R.fresh
  have rle : s.outAt + 2 ≤ (s.goCode W).n := R.le
  have hm2 : s2.mem = st.mem := r1.mem.trans a2
  have hg2 : s2.globals = st.globals := r1.globals.trans o3
  have f2 : Frame (s.outAt + 2) s0 s2 := r1.frame
  have outs : ∀ {t : ExecState}, Frame (s.outAt + 2) s0 t → evalOperand t (reg s.outAt) = .ptr p ∧
      (outArgsAt s.whole.params.length).map (fun a => evalTypedOperand t a.1 a.2) = [.ptr p, .bits .i64 z] := by
    intro t hf
    have h1 := ((Op.reg (n := s.outAt + 2) s.outAt (by omega)).eval hf).trans hp0
    have h2 := ((Op.reg (n := s.outAt + 2) (s.outAt + 1) (by omega)).eval hf).trans hz0
    exact ⟨h1, congr (congrArg List.cons h1) (congrArg (· :: []) h2)⟩
  have args : ∀ {t : ExecState}, Frame (s.outAt + 2) s0 t →
      (callArgs 0 s.whole.params).map (fun a => evalTypedOperand t a.1 a.2) = us := fun hf =>
    callArgs_eval o1 o4 (f0.trans hf (by omega))
  have hbody : Steps M A.oracle s0 (s.goCode W).is s2 := Steps.of_all r1.run
  let t0 : ExecState := { s2 with prevBlock := some (bn 0) }
  -- one branch
  have branch : ∀ {m' : ByteMem} {n : Nat} {g : String} {l : BlockLabel}, s.outAt + 2 ≤ n →
      findBlock (s.fn W) (if truth ((s.go W).eval (initVars 0 s.whole.params xs []).1) = true then bn 1 else bn 2)
        = some ⟨l, [], [s.callTo n g], .ret (some (ptrTy, reg s.outAt))⟩ →
      Fills st.mem (s.whole.denote xs) p z m' →
      Calls M A.oracle t0 (some (rn n)) ptrTy g (us ++ [.ptr p, .bits .i64 z])
        (bindReg { t0 with mem := m' } (rn n) (.ptr p)) →
      ∃ m', Fills st.mem (s.whole.denote xs) p z m' ∧
        Calls M A.oracle st (some dst) ptrTy s.name (us ++ [.ptr p, .bits .i64 z])
          (bindReg { st with mem := m' } dst (.ptr p)) := by
    intro m' n g l hn hb h1 h2
    let s3 := bindReg { t0 with mem := m' } (rn n) (.ptr p)
    have fr3 : Frame (s.outAt + 2) s0 s3 :=
      Frame.trans (b := t0) f2 (.bind { t0 with mem := m' } _ (Nat.le_refl _)) hn
    have hret : Ends M A.oracle (s.fn W) t0 ⟨l, [], [s.callTo n g], .ret (some (ptrTy, reg s.outAt))⟩
        (.returned (some (.ptr p)) m') :=
      Ends.ret (st' := s3) rfl
        (Steps.call (by rw [List.map_append, args (t := t0) f2, (outs (t := t0) f2).2]) h2) fun rc f => by
        show CalleeRes.returned (some (evalOperand s3 (reg s.outAt))) _ = _
        rw [(outs fr3).1]
    exact ⟨_, h1, Calls.fn (fn := s.fn W) (dst := some dst) (ty := ptrTy) hL.name hL.self rfl rfl hbind
      (Ends.cond (b := ⟨bn 0, [], (s.goCode W).is, .condBr (s.goCode W).op (bn 1) (bn 2)⟩) rfl hbody r2 rfl hb hret)⟩
  by_cases ht : truth ((s.go W).eval (initVars 0 s.whole.params xs []).1) = true
  · -- threads
    have hc := chain_fills hal (fun g hg => (by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
        rcases hg with rfl | rfl
        · exact hL.whole.2.2.calloc
        · exact hL.whole.2.2.free)) T hL.pars s.lets _ xs (fun _ h => h) hL.lets hL.params (b2 ht)
    obtain ⟨m', h1, _, h2⟩ := hc t0 us p (rn (s.goCode W).n) u (show WF s2.mem from hm2 ▸ hm) hg2
      (show ArgsRep s2.mem _ _ _ from hm2 ▸ ha) (show A.Room _ s2.mem from hm2 ▸ hr)
      (show Lent s2.mem _ _ _ _ from hm2 ▸ hl)
    rw [show t0.mem = st.mem from hm2] at h1
    refine branch (l := bn 1) rle ?_ h1 h2
    rw [ite_eq_left ht]; rfl
  · -- the sequential kernel
    obtain ⟨F, m2, l1, l2⟩ := lower_into_correct A s.whole M hL.whole.1 hL.whole.2.2 (xs := xs) (vals := us) t0
      (by rw [show t0.mem = st.mem from hm2]; exact hm) (by rw [show t0.mem = st.mem from hm2]; exact ha) b1
      (by rw [show t0.mem = st.mem from hm2]; exact A.room_mono hr (by unfold PipeStage.need; omega))
      hL.whole.2.1 (p := p) (by rw [show t0.mem = st.mem from hm2, hz]; exact hl)
    rw [show t0.mem = st.mem from hm2, hz] at l1
    have hty : s.whole.out.ty = ptrTy := by
      have := hL.whole.2.1
      cases h : s.whole.out <;> rw [h] at this <;> first | rfl | cases this
    rw [hz, hty] at l2
    refine branch (l := bn 2) (n := (s.goCode W).n + 1) (by omega) ?_ l1 ⟨F, fun f hf => l2 f hf _⟩
    rw [ite_eq_right ht]; rfl

end LeanNative.Loop
