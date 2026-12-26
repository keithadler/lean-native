import LeanNative.Roadmap.Loop.VecProof

/-! # The caller's buffer: clearing it, and the scope it opens -/

set_option linter.unusedSimpArgs false

namespace LeanNative.Loop

open LeanNative.Backend.TargetIR LeanNative.Backend.LLVMAst

/-! ## The loop that clears -/

/-- `m'` is `m` with `i` zero bytes from `p` on. -/
structure Cleared (m : ByteMem) (p i : Nat) (m' : ByteMem) : Prop where
  allocs : m'.allocs = m.allocs
  next : m'.nextAlloc = m.nextAlloc
  zero : ∀ j, j < i → m'.readByte (p + j) = .init 0#8
  other : ∀ a, ¬ (p ≤ a ∧ a < p + i) → m'.readByte a = m.readByte a

theorem Cleared.step {m m' : ByteMem} {p i : Nat} (h : Cleared m p i m') :
    Cleared m p (i + 1) (m'.writeAt (p + i) (.init 0#8)) := by
  refine ⟨h.allocs, h.next, fun j hj => ?_, fun a ha => ?_⟩
  · rw [readByte_writeAt]
    split
    · rfl
    · exact h.zero j (by omega)
  · rw [readByte_writeAt, ite_eq_right (by omega)]
    exact h.other a (by omega)

section

variable {A : Allocator} {fn : LLVMFn} {T : Terminator}

def clearPhis (n : Nat) : List PhiNode :=
  [⟨rn n, .int .i64, [(.constInt .i64 0, bn 0), (reg (n + 3), bn 2)]⟩]

/-- `clearItems` from the test on. -/
def clearHdr (p size : Operand) (n : Nat) (r : List Item) : List Item :=
  .ins (.icmp (rn (n + 1)) .ult (.int .i64) (reg n) size) ::
    .blk (.condBr (reg (n + 1)) (bn 2) (bn 3)) (bn 2) [] ::
    .ins (gep (n + 2) p (reg n)) ::
    .ins (.store false (.int .i8) (.constInt .i8 0) (reg (n + 2)) 1) ::
    .ins (.add (rn (n + 3)) .nuw .i64 (reg n) (.constInt .i64 1)) ::
    .blk (.br (bn 1)) (bn 3) [] :: r

theorem clear_loop {po so : Operand} {n : Nat} {r : List Item} {st0 : ExecState} {p z : BitVec 64}
    (hp : Op n po) (hs : Op n so) (ep : evalOperand st0 po = .ptr p)
    (es : evalOperand st0 so = .bits .i64 z) (hz : z.toNat < 2 ^ 63)
    (hpz : z.toNat ≠ 0 → p.toNat + z.toNat ≤ 2 ^ 64)
    (acc : ∀ m : ByteMem, m.allocs = st0.mem.allocs → ∀ a : BitVec 64, p.toNat ≤ a.toNat →
      a.toNat < p.toNat + z.toNat → accessCheck m a 1 1 true = none)
    (here : Here fn T (.blk (.br (bn 1)) (bn 1) (clearPhis n) :: clearHdr po so n r)) :
    ∀ (N i : Nat) (st : ExecState), i + N = z.toNat → Frame n st0 st →
      evalOperand st (reg n) = .bits .i64 (BitVec.ofNat 64 i) →
      Cleared st0.mem p.toNat i st.mem →
      ∃ st', Frame n st0 st' ∧ Cleared st0.mem p.toNat z.toNat st'.mem ∧
        ∀ res, Runs A.oracle fn T r st' 3 res →
          Runs A.oracle fn T (clearHdr po so n r) st 1 res := by
  have hH := here.head
  have here1 := here.tail
  have hB := here1.tail.head
  have hE := here1.tail.tail.tail.tail.tail.head
  intro N
  induction N with
  | zero =>
    intro i st hi hf ei hc
    obtain rfl : i = z.toNat := by omega
    let st1 := bindReg st (rn (n + 1)) (.bits .i1 (BitVec.ofBool (decide (z.toNat < z.toNat))))
    have hd : decide (z.toNat < z.toNat) = false := decide_eq_false (Nat.lt_irrefl _)
    refine ⟨jump st1 1 [], ?_, hc, fun res hr => ?_⟩
    · exact (hf.trans (.bind st _ (Nat.le_succ n)) (Nat.le_refl _) : Frame n st0 st1)
    · refine .ins (st' := st1) (fun rc _ => ?_) ?_
      · have h5 := step_icmp rc st (rn (n + 1)) .ult .i64 ei ((hs.eval hf).trans es)
        rw [ult_ofNat z.isLt] at h5; exact h5
      · refine .condBr (ph := []) (r := r) (eval_reg_bind _ _ _) ?_ ?_
        · simpa only [truth_ofBool, hd, Bool.false_eq_true, ite_false] using hE
        · simpa only [truth_ofBool, hd, Bool.false_eq_true, ite_false] using hr
  | succ N IH =>
    intro i st hi hf ei hc
    have hlt : i < z.toNat := by omega
    have hi63 : (BitVec.ofNat 64 i).toNat = i := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    have hd : decide (i < z.toNat) = true := decide_eq_true hlt
    let st1 := bindReg st (rn (n + 1)) (.bits .i1 (BitVec.ofBool (decide (i < z.toNat))))
    let st2 := jump st1 1 []
    have f2 : Frame (n + 1) st st2 := Frame.bind st _ (Nat.le_refl _)
    have ei2 : evalOperand st2 (reg n) = .bits .i64 (BitVec.ofNat 64 i) :=
      ((Op.reg (n := n + 1) n (Nat.lt_succ_self _)).eval f2).trans ei
    have ep2 : evalOperand st2 po = .ptr p := (hp.eval (hf.trans f2 (Nat.le_succ n))).trans ep
    obtain ⟨a, ea⟩ : ∃ a, a = BitVec.ofNat 64 (p.toNat + (BitVec.ofNat 64 i).toNat) := ⟨_, rfl⟩
    have ha : a.toNat = p.toNat + i := by
      have := hpz (by omega)
      rw [ea, BitVec.toNat_ofNat, hi63, Nat.mod_eq_of_lt (by omega)]
    let st3 := bindReg st2 (rn (n + 2)) (.ptr a)
    let st4 : ExecState := { st3 with mem := st3.mem.writeAt (p.toNat + i) (.init 0#8) }
    let st5 := bindReg st4 (rn (n + 3)) (.bits .i64 (BitVec.ofNat 64 (i + 1)))
    have f4 : Frame (n + 2) st2 st4 := Frame.bind st2 (.ptr a) (Nat.le_refl _)
    have f5 : Frame n st0 st5 := (hf.trans (f2.trans (f4.trans (Frame.bind st4 _ (Nat.le_refl _))
      (Nat.le_succ _)) (Nat.le_succ _)) (Nat.le_succ _))
    have ei4 : evalOperand st4 (reg n) = .bits .i64 (BitVec.ofNat 64 i) :=
      ((Op.reg (n := n + 2) n (by omega)).eval f4).trans ei2
    have hj : jump st5 2 (clearPhis n) = bindReg { st5 with prevBlock := some (bn 2) } (rn n)
        (.bits .i64 (BitVec.ofNat 64 (i + 1))) := by
      have h3 : (bn 0 == bn 2) = false := beq_eq_false_iff_ne.mpr fun e => by
        have := bn_inj e; omega
      have h4 : evalOperand { st5 with prevBlock := some (bn 2) } (reg (n + 3)) =
        .bits .i64 (BitVec.ofNat 64 (i + 1)) := eval_reg_bind st4 (n + 3) _
      simp only [jump, clearPhis, evalPhis, resolvePhi, List.find?, List.map_cons, List.map_nil, h3,
        BEq.rfl, (Op.reg (n + 3) (Nat.lt_succ_self _)).typed, h4]
      rfl
    obtain ⟨st', h1, h2, h3⟩ := IH (i + 1) (jump st5 2 (clearPhis n)) (by omega)
      (by rw [hj]; exact f5.trans (Frame.bind _ _ (Nat.le_refl _)) (Nat.le_refl _))
      (by rw [hj]; exact eval_reg_bind _ _ _) (by rw [hj]; exact hc.step)
    refine ⟨st', h1, h2, fun res hr => ?_⟩
    refine .ins (st' := st1) (fun rc _ => ?_) ?_
    · have h5 := step_icmp rc st (rn (n + 1)) .ult .i64 ei ((hs.eval hf).trans es)
      rw [ult_ofNat (by omega)] at h5; exact h5
    refine .condBr (ph := []) (eval_reg_bind _ _ _)
      (r := .ins (gep (n + 2) po (reg n)) ::
        .ins (.store false (.int .i8) (.constInt .i8 0) (reg (n + 2)) 1) ::
        .ins (.add (rn (n + 3)) .nuw .i64 (reg n) (.constInt .i64 1)) ::
        .blk (.br (bn 1)) (bn 3) [] :: r) ?_ ?_
    · simpa only [truth_ofBool, hd, ite_true] using hB
    simp only [truth_ofBool, hd, ite_true]
    refine .ins (st' := st3) (fun rc _ => ?_) (.ins (st' := st4) (fun rc _ => ?_)
      (.ins (st' := st5) (fun rc _ => ?_) (.br hH (h3 res hr))))
    · have h5 := step_gep rc st2 (n + 2) ep2 ei2 (by rw [hi63]; omega)
      rw [← ea] at h5; exact h5
    · have h5 := step_store rc st3 (w := .i8) (by decide) (p := reg (n + 2)) (eval_reg_bind _ _ _)
        (.const (n := 0) .i8 0) (eval_const _ _ _)
        (acc st3.mem hc.allocs a (by omega) (by omega))
      rw [ha] at h5; exact h5
    · have h5 := step_incr rc st4 (n + 3) (b := .constInt .i64 1) (d := 1) ei4 rfl
        (by rw [hi63]; show i + 1 < _; omega)
      rw [hi63] at h5; exact h5

theorem clear_ok {po so : Operand} {n : Nat} {r : List Item} {st0 : ExecState} {p z : BitVec 64}
    (hp : Op n po) (hs : Op n so) (ep : evalOperand st0 po = .ptr p)
    (es : evalOperand st0 so = .bits .i64 z) (hz : z.toNat < 2 ^ 63)
    (hpz : z.toNat ≠ 0 → p.toNat + z.toNat ≤ 2 ^ 64)
    (acc : ∀ m : ByteMem, m.allocs = st0.mem.allocs → ∀ a : BitVec 64, p.toNat ≤ a.toNat →
      a.toNat < p.toNat + z.toNat → accessCheck m a 1 1 true = none)
    (here : Here fn T (clearItems po so n ++ r)) :
    ∃ st', Frame n st0 st' ∧ Cleared st0.mem p.toNat z.toNat st'.mem ∧
      ∀ res, Runs A.oracle fn T r st' 3 res →
        Runs A.oracle fn T (clearItems po so n ++ r) st0 0 res := by
  have here' : Here fn T (.blk (.br (bn 1)) (bn 1) (clearPhis n) :: clearHdr po so n r) := here
  have hj : jump st0 0 (clearPhis n) = bindReg { st0 with prevBlock := some (bn 0) } (rn n)
      (.bits .i64 (BitVec.ofNat 64 0)) := by
    simp only [jump, clearPhis, evalPhis, resolvePhi, List.find?, List.map_cons, List.map_nil,
      BEq.rfl, (Op.const (n := 0) .i64 0).typed]
    rfl
  obtain ⟨st', h1, h2, h3⟩ := clear_loop (A := A) hp hs ep es hz hpz acc here' z.toNat 0
    (jump st0 0 (clearPhis n)) (Nat.zero_add _)
    (by rw [hj]; exact Frame.bind _ _ (Nat.le_refl _)) (by rw [hj]; exact eval_reg_bind _ _ _)
    (by rw [hj]; exact ⟨rfl, rfl, fun j h => absurd h (Nat.not_lt_zero _), fun _ _ => rfl⟩)
  exact ⟨st', h1, h2, fun res hr => .br here'.head (h3 res hr)⟩

end

/-! ## The scope -/

/-- The caller's buffer as private buffer 0. An empty one lies nowhere. -/
def lentLay (k : AllocBlock) (p z : Nat) : Nat → Option Area :=
  fun c => if c = 0 ∧ z ≠ 0 then some ⟨k, p, z⟩ else none

theorem lend_enter {A : Allocator} {inp : Nat → ByteArray} {R : Nat} {m : ByteMem}
    {ik : Nat → AllocBlock} {ip : Nat → BitVec 64} (hG : Geo.OK ⟨A, inp, R, m, fun _ => none, ik, ip, none⟩)
    {pm : Nat → Operand} {vm : VMap} {n n' : Nat} {st st' : ExecState} {s : St}
    (hs : SRel ⟨A, inp, R, m, fun _ => none, ik, ip, none⟩ pm vm n st s) (hm : st.mem = m)
    (hf : Frame n st st') (hn : n ≤ n') {k : AllocBlock} {p z : BitVec 64}
    (hz : z.toNat < 2 ^ 63)
    (hk : z.toNat ≠ 0 → k ∈ m.allocs ∧ k.writable = true ∧ k.base ≤ p.toNat ∧
      p.toNat + z.toNat ≤ k.base + k.size ∧ ∀ j, (inp j).size ≠ 0 → k ≠ ik j)
    (hc : Cleared m p.toNat z.toNat st'.mem) {o : Operand} (oo : Op n' o)
    (eo : evalOperand st' o = .ptr p) :
    Geo.OK ⟨A, inp, R, st'.mem, lentLay k p.toNat z.toNat, ik, ip, none⟩ ∧
    SRel ⟨A, inp, R, st'.mem, lentLay k p.toNat z.toNat, ik, ip, none⟩
      (pushPtr pm 0 o) vm n' st' (s.lend 0 z.toNat) := by
  have lay : ∀ {b r}, lentLay k p.toNat z.toNat b = some r →
      b = 0 ∧ z.toNat ≠ 0 ∧ r = ⟨k, p.toNat, z.toNat⟩ := fun {b r} h => by
    unfold lentLay at h
    split at h
    · rename_i e; exact ⟨e.1, e.2, (Option.some.inj h).symm⟩
    · cases h
  have wf : WF st'.mem := ⟨fun k hk => hG.wf.sane k (hc.allocs ▸ hk), hc.allocs ▸ hG.wf.apart⟩
  refine ⟨⟨wf, fun h => ?_, fun h h' _ => ?_, fun {j} hj => ?_⟩, ?_⟩
  · obtain ⟨_, h0, rfl⟩ := lay h
    obtain ⟨h1, h2, h3, h4, _⟩ := hk h0
    exact ⟨hc.allocs ▸ h1, h2, h3, h4⟩
  · rw [(lay h).1, (lay h').1]
  · obtain ⟨h1, _, h3, h4, h5, h6⟩ := hG.inp hj
    refine ⟨hc.allocs ▸ h1, fun b r h => ?_, h3, h4, fun i hi => ?_, h6⟩
    · obtain ⟨_, h0, rfl⟩ := lay h
      exact (hk h0).2.2.2.2 j hj
    · refine (hc.other _ fun hin => ?_).trans (h5 i hi)
      have hi : i < (inp j).size := hi
      obtain ⟨g1, _, g3, g4, g5⟩ := hk (by omega)
      have h4 : (ip j).toNat + (inp j).size ≤ (ik j).base + (ik j).size := h4
      have h3 : (ik j).base ≤ (ip j).toNat := h3
      dsimp only at hin h3 h4 hi
      exact g5 j hj (hG.wf.eq_of_in g1 h1 (a := (ip j).toNat + i) ⟨by omega, by omega⟩
        ⟨by omega, by omega⟩)
  · refine ⟨hs.vb.mono hn, hs.vr.frame hs.vb hf, fun {b r} h => ?_, fun hj => ?_, ?_⟩
    · obtain ⟨rfl, _, rfl⟩ := lay h
      refine ⟨oo, eo.trans ?_⟩
      rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
    · exact ⟨Nat.lt_of_lt_of_le (hs.ib hj).1 hn,
        ((Op.reg _ (hs.ib hj).1).eval hf).trans (hs.ib hj).2⟩
    · refine ⟨rfl, fun {b r} h => ?_, fun {b} h => ?_, fun _ _ _ _ _ => rfl, ?_⟩
      · obtain ⟨rfl, _, rfl⟩ := lay h
        simp only [St.lend, Bufs.get_put_same, size_zeros]
        refine ⟨Nat.le_refl _, hz, Holds.soft fun i hi => ?_⟩
        rw [size_zeros] at hi
        rw [getB_zeros]; exact hc.zero i hi
      · by_cases e : b = 0
        · subst e
          simp only [St.lend, Bufs.get_put_same, size_zeros]
          apply Decidable.byContradiction; intro h0
          have h' : lentLay k p.toNat z.toNat 0 = none := h
          rw [lentLay, ite_eq_left ⟨rfl, h0⟩] at h'; cases h'
        · simp only [St.lend, Bufs.get_put_ne _ _ e]
          exact hs.mi.none rfl
      · exact A.room_cells (hm ▸ hs.mi.room) hc.allocs hc.next

/-! ## Buffers keep their size -/

theorem size_writeWords (b : ByteArray) (off n : Nat) (vs : List Nat) :
    (writeWords b off n vs).size = b.size := by
  induction vs generalizing b off with
  | nil => rfl
  | cons v vs ih => rw [writeWords, ih, size_writeLE]

theorem size_modify (bs : Bufs) (b c : Nat) (f : ByteArray → ByteArray)
    (hf : ∀ a, (f a).size = a.size) : (Bufs.get (bs.modify b f) c).size = (bs.get c).size := by
  by_cases h : b < bs.size
  · rw [get_modify _ _ _ _ h]
    split
    · rename_i e; rw [e, hf]
    · rfl
  · rw [Bufs.get, Bufs.get, Array.getD_eq_getD_getElem?, Array.getD_eq_getD_getElem?,
      Array.getElem?_modify]
    split
    · rename_i e; subst e
      rw [Array.getElem?_eq_none (by omega)]; rfl
    · rfl

/-- No statement changes the size of a buffer. -/
theorem exec_size (inp : Nat → ByteArray) (c : Stmt) (s : St) (b : Nat) :
    ((c.exec inp s).bufs.get b).size = (s.bufs.get b).size := by
  induction c generalizing s with
  | seq a c iha ihc => exact (ihc _).trans (iha _)
  | store w b off e =>
    simp only [Stmt.exec]; split
    · exact size_modify _ _ _ _ fun a => size_writeLE _ _ _ _
    · rfl
  | vstore n w b off e =>
    simp only [Stmt.exec]; split
    · exact size_modify _ _ _ _ fun a => size_writeWords _ _ _ _
    · rfl
  | ite c a c' iha ihc =>
    simp only [Stmt.exec]; split
    · exact iha _
    · exact ihc _
  | for_ x lo hi step body ih =>
    have key : ∀ d n i (s : St), ((loop (fun i t => body.exec inp
        (t.setVar (.i64, x) (BitVec.ofNat 64 i))) d n i s).bufs.get b).size =
        (s.bufs.get b).size := by
      intro d n
      induction n with
      | zero => intro i s; rfl
      | succ n IH => intro i s; exact (IH _ _).trans (ih _)
    exact key _ _ _ _
  | while_ fuel c body ih =>
    have key : ∀ n (s : St), ((whileLoop (fun t => truth (c.eval t.vars)) (body.exec inp) n
        s).bufs.get b).size = (s.bufs.get b).size := by
      intro n
      induction n with
      | zero => intro s; rfl
      | succ n IH =>
        intro s; simp only [whileLoop]; split
        · exact (IH _).trans (ih _)
        · rfl
    exact key _ _
  | alloc c size body ih =>
    simp only [Stmt.exec]
    by_cases e : b = c
    · subst e; rw [Bufs.get_put_same]
    · rw [Bufs.get_put_ne _ _ e, ih]
      simp only [St.push, Bufs.get_put_ne _ _ e]
  | _ => rfl

end LeanNative.Loop
