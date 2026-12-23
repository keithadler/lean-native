import LeanNative.Roadmap.Loop.StmtProof

/-! # Every statement is translated correctly -/

set_option linter.unusedSimpArgs false

namespace LeanNative.Loop

open LeanNative.Backend.TargetIR LeanNative.Backend.LLVMAst

theorem correct_skip : Correct .skip := by
  intro G pm vm n l cur st s fn T r _ hs _ _ _ _
  exact ⟨st, hs, .refl _ _, fun _ h => h⟩

theorem correct_seq {a b : Stmt} (iha : Correct a) (ihb : Correct b) : Correct (.seq a b) := by
  intro G pm vm n l cur st s fn T r hG hs hl hok hus here
  have hlat := exec_later G.inp b (a.exec G.inp s)
  simp only [lowerS, List.append_assoc] at here
  have sa := lowerS_static a (pm := pm) l cur hs.vb
  obtain ⟨st1, h1, f1, run1⟩ := iha hG hs hl (hlat.1 hok) (Nat.le_trans hlat.2 hus) here
  obtain ⟨st2, h2, f2, run2⟩ := ihb hG h1 (by have := sa.hcur; have := sa.hl; omega) hok hus
    here.right
  refine ⟨st2, h2, f1.trans f2 sa.hn, fun res hr => ?_⟩
  simp only [lowerS, List.append_assoc]
  exact run1 res (run2 res hr)

theorem correct_set (w : IntWidth) (x : Nat) (e : Exp w) : Correct (.set w x e) := by
  intro G pm vm n l cur st s fn T r _ hs _ _ _ _
  obtain ⟨⟨st1, r1, e1, f1, m1⟩, le, op⟩ := lowerE_ok e hs.vb hs.vr
  exact Goes.instrs r1 ((hs.regs f1 m1 le).setVar (.int w, x) (op.int w) e1) f1

theorem byteSize_pos (w : IntWidth) : 0 < w.byteSize := by cases w <;> decide

theorem correct_load (w : IntWidth) (x : Nat) (src : Src) (off : Exp .i64) :
    Correct (.load w x src off) := by
  intro G pm vm n l cur st s fn T r hG hs _ hok _ _
  obtain ⟨⟨st1, r1, e1, f1, m1⟩, le, op⟩ := lowerE_ok off hs.vb hs.vr
  have hs1 := hs.regs f1 m1 le
  obtain ⟨o, ho⟩ : ∃ o : BitVec 64, o = off.eval s.vars := ⟨_, rfl⟩
  have hb : o.toNat + w.byteSize ≤ (src.get G.inp s).size := by
    subst ho; exact of_decide_eq_true (Bool.and_eq_true_iff.mp hok).2
  have e1' : evalOperand st1 (lowerE vm off n).op = .bits .i64 o := by rw [ho]; exact e1
  have hw := byteSize_pos w
  obtain ⟨k, hk, p, op', ep, h1, h2, h3, h4⟩ := hs1.src hG src (by omega)
  have wf := hs1.mi.wf hG
  let c := lowerE vm off n
  let a := BitVec.ofNat 64 (p.toNat + o.toNat)
  have ha : a.toNat = p.toNat + o.toNat := add_toNat (wf.sane k hk) (by omega)
  let st2 := bindReg st1 (rn c.n) (.ptr a)
  let v := BitVec.ofNat w.bits (readLE (src.get G.inp s) o.toNat w.byteSize)
  let st3 := bindReg st2 (rn (c.n + 1)) (.bits w v)
  have f3 : Frame c.n st1 st3 := (Frame.bind _ _ (Nat.le_refl _)).trans
    (.bind _ _ (Nat.le_succ _)) (Nat.le_refl _)
  have hc : accessCheck st2.mem a w.byteSize 1 false = none :=
    access_ok (m := st1.mem) wf hk hw (by rw [ha]; omega) (by rw [ha]; omega) _ (by simp)
  have hx : ByteMem.bytesToNat? (st2.mem.readBytesAt a.toNat w.byteSize) =
      some (readLE (src.get G.inp s) o.toNat w.byteSize) := by
    rw [ha]; exact h4.read hb
  refine Goes.instrs (st' := st3) (fun rc => ?_) ?_ (f1.trans f3 le)
  · have g1 := step_gep rc st1 c.n ep e1' (by omega)
    have g2 := step_load rc st2 (c.n + 1) w (eval_reg_bind _ _ _) hc hx
    rw [execInstrs_append rc _ _ _ _ (r1 rc)]
    simp only [execInstrsBy, c] at g1 g2 ⊢
    rw [g1]
    simp only []
    rw [g2]
  · subst ho
    exact ((hs1.regs (n' := c.n + 2) f3 rfl (Nat.le_add_right _ _)).need _).setVar (.int w, x)
      (.reg _ _ (Nat.lt_succ_self _)) (eval_reg_bind _ _ _)

theorem correct_store (w : IntWidth) (b : Nat) (off : Exp .i64) (e : Exp w) :
    Correct (.store w b off e) := by
  intro G pm vm n l cur st s fn T r hG hs _ hok _ _
  obtain ⟨o, ho⟩ : ∃ o : BitVec 64, o = off.eval s.vars := ⟨_, rfl⟩
  have hb : o.toNat + w.byteSize ≤ (s.bufs.get b).size := by
    subst ho
    apply Decidable.byContradiction; intro hn
    have h : (Stmt.store w b off e).exec G.inp s = s.need false := ite_eq_right hn
    rw [h] at hok
    exact absurd (Bool.and_eq_true_iff.mp hok).2 Bool.false_ne_true
  have hex : (Stmt.store w b off e).exec G.inp s = { s with bufs := (s.bufs.modify b fun q =>
      writeLE q o.toNat w.byteSize (e.eval s.vars).toNat) } := by
    subst ho; exact ite_eq_left hb
  have hw := byteSize_pos w
  obtain ⟨⟨st1, r1, e1, f1, m1⟩, le1, op1⟩ := lowerE_ok off hs.vb hs.vr
  have e1' : evalOperand st1 (lowerE vm off n).op = .bits .i64 o := by rw [ho]; exact e1
  have hs1 := hs.regs f1 m1 le1
  obtain ⟨⟨st2, r2, e2, f2, m2⟩, le2, op2⟩ := lowerE_ok e hs1.vb hs1.vr
  have hs2 := hs1.regs f2 m2 le2
  cases hk : G.lay b with
  | none => rw [hs.mi.none hk] at hb; omega
  | some k =>
    obtain ⟨hm, hwr, hlo, hhi⟩ := hG.mem hk
    have hsane := hG.wf.sane _ hm
    obtain ⟨h1, h2, _⟩ := hs2.mi.priv hk
    have hbase := base_area hG.wf hm hlo hhi (by omega)
    let c := lowerE vm off n
    let d := lowerE vm e c.n
    let a := BitVec.ofNat 64 ((BitVec.ofNat 64 k.base).toNat + o.toNat)
    have ha : a.toNat = k.base + o.toNat :=
      (add_toNat hsane (by rw [hbase]; omega)).trans (by rw [hbase])
    let st3 := bindReg st2 (rn d.n) (.ptr a)
    let st4 : ExecState := { st3 with mem := (st3.mem.writeBytesAt a.toNat
      (ByteMem.initBytes (ByteMem.natToLEBytes w.byteSize (e.eval s.vars).toNat))) }
    have f4 : Frame d.n st2 st4 := Frame.bind st2 (.ptr a) (Nat.le_refl d.n)
    have hc : accessCheck st3.mem a w.byteSize 1 true = none :=
      access_ok (m := st2.mem) (hs2.mi.wf hG) (hs2.mi.allocs ▸ hm) hw (by rw [ha]; omega)
        (by rw [ha]; omega) _ (fun _ => hwr)
    rw [hex]
    refine Goes.instrs (st' := st4) (fun rc => ?_) ?_ ((f1.trans f2 le1).trans f4
      (Nat.le_trans le1 le2))
    · have g1 := step_gep rc st2 d.n (hs2.pb hk).2 ((op1.eval f2).trans e1') (by omega)
      have g2 := step_store rc st3 w (eval_reg_bind _ _ _) op2
        ((op2.eval (Frame.bind st2 (.ptr a) (Nat.le_refl d.n))).trans e2) hc
      rw [execInstrs_append rc _ _ _ _ (r1 rc), execInstrs_append rc _ _ _ _ (r2 rc)]
      simp only [execInstrsBy, c, d] at g1 g2 ⊢
      rw [g1]
      simp only []
      rw [g2]
    · have hle := Nat.le_succ d.n
      refine ⟨hs2.vb.mono hle, hs2.vr.frame hs2.vb f4, fun hb' => ?_, fun hj => ?_, ?_⟩
      · exact ⟨(hs2.pb hb').1.mono hle, ((hs2.pb hb').1.eval f4).trans (hs2.pb hb').2⟩
      · exact ⟨Nat.lt_of_lt_of_le (hs2.ib hj).1 hle,
          ((Op.reg _ (hs2.ib hj).1).eval f4).trans (hs2.ib hj).2⟩
      · show MInv G (st2.mem.writeBytesAt a.toNat _) _
        rw [ha]
        exact hs2.mi.write hG hk hb hw _

/-- The jump into a join block. -/
theorem jump_mk (st : ExecState) {f g : VMap} {l l' cur : Nat} (vs : List Var) (n : Nat)
    {nf ng : Nat} (hf : VBound nf f) (hg : VBound ng g) (hc : cur = l ∨ (cur = l' ∧ l ≠ l')) :
    jump st cur (mkPhis f g (bn l) (bn l') n vs) =
      commitPhis { st with prevBlock := some (bn cur) }
        (binds (fun v => evalOperand st ((if cur = l then f else g) v)) n vs) := by
  have h := evalPhis_mk { st with prevBlock := some (bn cur) } (cur := cur) vs n hf hg hc
  simp only [jump, h]
  congr 2
  funext v
  split
  · exact (hf v).eval fun _ _ => rfl
  · exact (hg v).eval fun _ _ => rfl

theorem correct_ite (c : Exp .i1) {a b : Stmt} (iha : Correct a) (ihb : Correct b) :
    Correct (.ite c a b) := by
  intro G pm vm n l cur st s fn T r hG hs _ hok hus here
  obtain ⟨⟨st1, r1, e1, f1, m1⟩, le, op⟩ := lowerE_ok c hs.vb hs.vr
  let cc := lowerE vm c n
  let ca := lowerS a pm vm cc.n (l + 3) l
  let cb := lowerS b pm vm ca.n ca.l (l + 1)
  let vs := (a.assigned ++ b.assigned).eraseDups
  let ph := mkPhis ca.vm cb.vm (bn ca.cur) (bn cb.cur) cb.n vs
  have hitems : (lowerS (.ite c a b) pm vm n l cur).items ++ r = cc.is.map .ins ++
      (.blk (.condBr cc.op (bn l) (bn (l + 1))) (bn l) [] ::
        (ca.items ++ (.blk (.br (bn (l + 2))) (bn (l + 1)) [] ::
        (cb.items ++ (.blk (.br (bn (l + 2))) (bn (l + 2)) ph :: r))))) := by
    simp only [lowerS, List.append_assoc, List.cons_append, List.nil_append]; rfl
  rw [hitems] at here
  have here1 := here.right
  have hA := here1.head
  have hB := here1.tail.right.head
  have hJ := here1.tail.right.tail.right.head
  let st2 := jump st1 cur []
  have hs2 : SRel G pm vm cc.n st2 s := hs.regs (st' := st2) f1 m1 le
  have sa := lowerS_static a (pm := pm) (l + 3) l (hs.vb.mono le)
  have sb := lowerS_static b (pm := pm) ca.l (l + 1) ((hs.vb.mono le).mono sa.hn)
  have hne : ca.cur ≠ cb.cur := by
    have h1 : ca.cur = l ∨ (l + 3 ≤ ca.cur ∧ ca.cur < ca.l) := sa.hcur
    have h2 : cb.cur = l + 1 ∨ (ca.l ≤ cb.cur ∧ cb.cur < cb.l) := sb.hcur
    have h3 : l + 3 ≤ ca.l := sa.hl
    omega
  have hal : l + 3 ≤ ca.l := sa.hl
  have hvb : VBound cb.n vm := ((hs.vb.mono le).mono sa.hn).mono sb.hn
  have hnot : ∀ v, v ∉ vs → v ∉ a.assigned ∧ v ∉ b.assigned := fun v hv => by
    simpa only [vs, List.mem_eraseDups, List.mem_append, not_or] using hv
  simp only [Goes, hitems]
  cases ht : truth (c.eval s.vars) with
  | true =>
    have hex : (Stmt.ite c a b).exec G.inp s = a.exec G.inp s := by
      simp only [Stmt.exec, ht, ite_true]
    rw [hex] at hok hus ⊢
    obtain ⟨st3, hs3, f3, run3⟩ := iha hG hs2 (by omega : l < l + 3) hok hus here1.tail
    have hj := jump_mk st3 (cur := ca.cur) (l := ca.cur) (l' := cb.cur) vs cb.n sa.vb sb.vb (.inl rfl)
    simp only [ite_true] at hj
    refine ⟨jump st3 ca.cur ph, ?_, ?_, fun res hr => ?_⟩
    · rw [hj]
      exact hs3.commit (st' := { st3 with prevBlock := some (bn ca.cur) }) (fun _ _ => rfl) rfl
        sb.hn hvb fun v hv => (sa.same v (hnot v hv).1).symm
    · rw [hj]
      exact ((f1.trans f3 le : Frame n st st3)).trans (b := st3) (commit_frame _ vs cb.n _)
        (Nat.le_trans le (Nat.le_trans sa.hn sb.hn))
    · refine .instrs r1 (.condBr e1 (ph := []) (r := ca.items ++ (.blk (.br (bn (l + 2)))
        (bn (l + 1)) [] :: (cb.items ++ (.blk (.br (bn (l + 2))) (bn (l + 2)) ph :: r)))) ?_ ?_)
      · simp only [ht, ite_true]; exact hA
      · simp only [ht, ite_true]; exact run3 res (.br hJ hr)
  | false =>
    have hex : (Stmt.ite c a b).exec G.inp s = b.exec G.inp s := by
      simp only [Stmt.exec, ht, Bool.false_eq_true, ite_false]
    rw [hex] at hok hus ⊢
    obtain ⟨st3, hs3, f3, run3⟩ := ihb hG (hs2.regs (st' := st2) (.refl _ _) rfl sa.hn)
      (by omega : l + 1 < ca.l) hok hus here1.tail.right.tail
    have hj := jump_mk st3 (cur := cb.cur) (l := ca.cur) (l' := cb.cur) vs cb.n sa.vb sb.vb (.inr ⟨rfl, hne⟩)
    simp only [Ne.symm hne, ite_false] at hj
    refine ⟨jump st3 cb.cur ph, ?_, ?_, fun res hr => ?_⟩
    · rw [hj]
      exact hs3.commit (st' := { st3 with prevBlock := some (bn cb.cur) }) (fun _ _ => rfl) rfl
        (Nat.le_refl _) hvb fun v hv => (sb.same v (hnot v hv).2).symm
    · rw [hj]
      exact ((f1.trans f3 (Nat.le_trans le sa.hn) : Frame n st st3)).trans (b := st3)
        (commit_frame _ vs cb.n _) (Nat.le_trans le (Nat.le_trans sa.hn sb.hn))
    · refine .instrs r1 (.condBr e1 (ph := [])
        (r := cb.items ++ (.blk (.br (bn (l + 2))) (bn (l + 2)) ph :: r)) ?_ ?_)
      · simp only [ht, Bool.false_eq_true, ite_false]; exact hB
      · simp only [ht, Bool.false_eq_true, ite_false]; exact run3 res (.br hJ hr)

/-- Writing the value a variable already has. -/
theorem SRel.sameVar {G : Geo} {pm : Nat → Operand} {vm : VMap} {n : Nat} {st : ExecState} {s : St}
    (h : SRel G pm vm n st s) (v : Var) : SRel G pm vm n st (s.setVar v (s.vars.get v)) := by
  refine h.vars rfl rfl h.vb fun u => ?_
  by_cases e : u = v
  · subst e; rw [setVar_same]; exact h.vr u
  · rw [setVar_ne _ _ e]; exact h.vr u

theorem correct_for (x : Nat) (lo hi step : Exp .i64) {body : Stmt} (ih : Correct body) :
    Correct (.for_ x lo hi step body) := by
  intro G pm vm n l cur st s fn T r hG hs hl hok hus here
  obtain ⟨⟨st1, r1, e1, f1, m1⟩, le1, op1⟩ := lowerE_ok lo hs.vb hs.vr
  have hs1 := hs.regs f1 m1 le1
  obtain ⟨⟨st2, r2, e2, f2, m2⟩, le2, op2⟩ := lowerE_ok hi hs1.vb hs1.vr
  have hs2 := hs1.regs f2 m2 le2
  obtain ⟨⟨st3, r3, e3, f3, m3⟩, le3, op3⟩ := lowerE_ok step hs2.vb hs2.vr
  have hs3 := hs2.regs f3 m3 le3
  let cl := lowerE vm lo n
  let ch := lowerE vm hi cl.n
  let cd := lowerE vm step ch.n
  let vs := (body.assigned.filter (· ≠ (.i64, x))).eraseDups
  let iv := cd.n
  let t := iv + 1 + vs.length
  let vmH := vm.setRegs (iv + 1) vs
  let cb := lowerS body pm (vmH.set (.i64, x) (reg iv)) (t + 1) (l + 3) (l + 1)
  let ph : List PhiNode := ⟨rn iv, .int .i64, [(cl.op, bn cur), (reg cb.n, bn cb.cur)]⟩ ::
    mkPhis vm cb.vm (bn cur) (bn cb.cur) (iv + 1) vs
  let hdr : List Item := .ins (.icmp (rn t) .ult (.int .i64) (reg iv) ch.op) ::
      .blk (.condBr (reg t) (bn (l + 1)) (bn (l + 2))) (bn (l + 1)) [] ::
      (cb.items ++ (.ins (.add (rn cb.n) .nuw .i64 (reg iv) cd.op) ::
        .blk (.br (bn l)) (bn (l + 2)) [] :: r))
  have hitems : (lowerS (.for_ x lo hi step body) pm vm n l cur).items ++ r =
      (cl.is ++ (ch.is ++ cd.is)).map .ins ++ (.blk (.br (bn l)) (bn l) ph :: hdr) := by
    simp only [lowerS, List.append_assoc, List.cons_append, List.nil_append]; rfl
  rw [hitems] at here
  have here1 := here.right
  have hHvb : VBound t vmH := setRegs_bound hs3.vb vs (Nat.le_succ _)
  have sb := lowerS_static body (pm := pm) (l + 3) (l + 1)
    ((hHvb.mono (Nat.le_succ t)).set (.i64, x) (.reg _ iv (by omega)))
  have hcur : cur ≠ cb.cur := by
    have h1 : cb.cur = l + 1 ∨ (l + 3 ≤ cb.cur ∧ cb.cur < cb.l) := sb.hcur
    omega
  let L := (lo.eval s.vars).toNat
  let H := (hi.eval s.vars).toNat
  let D := (step.eval s.vars).toNat
  let s0 := s.need (decide (D ≠ 0 ∧ H + D ≤ 2 ^ 64))
  have hlat := loop_later (f := fun i t => body.exec G.inp (t.setVar (.i64, x) (BitVec.ofNat 64 i)))
    (fun i t => Later.trans (t := t.setVar _ _) ⟨id, Nat.le_refl _⟩ (exec_later G.inp body _))
    D (trip L H D) L s0
  have hneed : D ≠ 0 ∧ H + D ≤ 2 ^ 64 :=
    of_decide_eq_true (Bool.and_eq_true_iff.mp (hlat.1 hok)).2
  -- entry into the header
  let st4 := bindReg { st3 with prevBlock := some (bn cur) } (rn iv) (.bits .i64 (lo.eval s.vars))
  have hL : evalOperand st3 cl.op = .bits .i64 (lo.eval s.vars) :=
    (op1.eval (f2.trans f3 le2)).trans e1
  have f4 : Frame iv st3 st4 := Frame.bind { st3 with prevBlock := some (bn cur) }
    (.bits .i64 (lo.eval s.vars)) (Nat.le_refl iv)
  have hj : jump st3 cur ph =
      commitPhis st4 (binds (fun v => evalOperand st3 (vm v)) (iv + 1) vs) := by
    have h2 := evalPhis_mk { st3 with prevBlock := some (bn cur) } (cur := cur) (l := cur)
      (l' := cb.cur) vs (iv + 1) hs3.vb sb.vb (.inl rfl)
    simp only [ite_true] at h2
    have h6 : (fun v => evalOperand { st3 with prevBlock := some (bn cur) } (vm v)) =
        fun v => evalOperand st3 (vm v) :=
      funext fun v => (hs3.vb v).eval (st := st3) fun _ _ => rfl
    have h1 : evalPhis { st3 with prevBlock := some (bn cur) } (some (bn cur)) ph =
        (rn iv, .bits .i64 (lo.eval s.vars)) :: binds (fun v => evalOperand st3 (vm v)) (iv + 1) vs := by
      show (_, _) :: evalPhis _ _ _ = _
      rw [h2, h6]
      simp only [resolvePhi, List.find?, BEq.rfl]
      rw [op1.typed]
      have h5 : evalOperand { st3 with prevBlock := some (bn cur) } cl.op = evalOperand st3 cl.op :=
        op1.eval (st := st3) fun _ _ => rfl
      rw [h5, hL]
    simp only [jump, h1]
    rfl
  let st5 := commitPhis st4 (binds (fun v => evalOperand st3 (vm v)) (iv + 1) vs)
  have fc := commit_frame (fun v => evalOperand st3 (vm v)) vs (iv + 1) st4
  have hs5 : SRel G pm vmH t st5 s0 :=
    (hs3.need _).commit (st' := st4) f4 rfl (Nat.le_succ iv) (hs3.vb.mono (Nat.le_succ _))
      fun _ _ => rfl
  have hLi : BitVec.ofNat 64 L = lo.eval s.vars :=
    (BitVec.ofNat_toNat 64 _).trans (BitVec.setWidth_eq _)
  have hiv : evalOperand st5 (reg iv) = .bits .i64 (BitVec.ofNat 64 L) := by
    rw [(Op.reg (n := iv + 1) iv (Nat.lt_succ_self _)).eval fc, hLi]
    exact eval_reg_bind _ _ _
  have f5 : Frame iv st3 st5 := f4.trans fc (Nat.le_succ _)
  obtain ⟨st6, hs6, f6, run6⟩ := loop_ok (st0 := st3) ih hG (x := x) (l := l) (l0 := cur) (iv := iv)
    (ch := ch.op) (cd := cd.op) (vs := vs) (r := r) (h := hi.eval s.vars) (d := step.eval s.vars)
    (old := s.vars.get (.i64, x)) (phis := ph) (cl := cl.op) rfl hl hs3.vb
    (fun hb => (hs3.pb hb).1) (fun hj => (hs3.ib hj).1) (op2.mono le3) op3
    ((op2.eval f3).trans e2) e3 hneed.1 hneed.2 (t := t) rfl (vmH := vmH) rfl (cb := cb) rfl rfl
    (hdr := hdr) rfl here1 (trip L H D) L st5 s0 rfl (lo.eval s.vars).isLt
    (hs5.sameVar (.i64, x)) hiv f5 hok hus
  have fn3 : Frame n st st3 := (f1.trans f2 le1).trans f3 (Nat.le_trans le1 le2)
  have lei : n ≤ iv := Nat.le_trans le1 (Nat.le_trans le2 le3)
  refine ⟨st6, hs6.regs (.refl _ _) rfl ?_, fn3.trans f6 lei, fun res hr => ?_⟩
  · have h1 : t + 1 ≤ cb.n := sb.hn
    show t ≤ cb.n + 1
    omega
  · rw [hitems]
    refine .instrs (st' := st3) (fun rc => ?_) (.br here1.head ?_)
    · rw [execInstrs_append rc _ _ _ _ (r1 rc), execInstrs_append rc _ _ _ _ (r2 rc), r3 rc]
    · rw [hj]; exact run6 res hr

theorem step_calloc {A : Allocator} {rc : RunCall} (ok : CallOk A.oracle rc) (st : ExecState)
    (d : Nat) {o : Operand} {m : Nat} (oo : Op m o) {n : BitVec 64}
    (ho : evalOperand st o = .bits .i64 n) {p : LLVMVal} {m' : ByteMem}
    (h : A.oracle "calloc" [.bits .i64 n, .bits .i64 1#64] st.mem = some ⟨some p, m'⟩) :
    stepInstrBy rc st (callocI d o) = .inr (bindReg { st with mem := m' } (rn d) p) := by
  have h1 : evalOperand st (.constInt .i64 1#64) = .bits .i64 1#64 := rfl
  simp only [stepInstrBy, callocI, List.map_cons, List.map_nil, fun w => oo.typed st w, ho,
    fun w => (Op.const (n := 0) .i64 1#64).typed st w, h1]
  rw [ok _ _ _ _ _ _ (.inl rfl)]
  simp only [extCall, h]

theorem step_free {A : Allocator} {rc : RunCall} (ok : CallOk A.oracle rc) (st : ExecState)
    {o : Operand} {m : Nat} (oo : Op m o) {p : BitVec 64} (ho : evalOperand st o = .ptr p)
    {m' : ByteMem} (h : A.oracle "free" [.ptr p] st.mem = some ⟨none, m'⟩) :
    stepInstrBy rc st (freeI o) = .inr { st with mem := m' } := by
  simp only [stepInstrBy, freeI, List.map_cons, List.map_nil, oo.typedPtr, ho]
  rw [ok _ _ _ _ _ _ (.inr rfl)]
  simp only [extCall, h]

theorem Apart.ne {k k' : AllocBlock} (h : Apart k k') (hs : Sane k) (hs' : Sane k') :
    k'.base ≠ k.base := by
  have := hs.1; have := hs'.1
  unfold Apart at h; omega

/-- One more private buffer in scope. -/
abbrev Geo.push (G : Geo) (b : Nat) (k : Area) (m : ByteMem) : Geo :=
  { G with m0 := m, lay := fun c => if c = b then some k else G.lay c }

abbrev pushPtr (pm : Nat → Operand) (b : Nat) (o : Operand) : Nat → Operand :=
  fun c => if c = b then o else pm c

/-- `calloc` opens the scope of a private buffer. -/
theorem alloc_enter {G : Geo} {pm : Nat → Operand} {vm : VMap} {n : Nat} {st1 : ExecState} {s : St}
    (hG : G.OK) (hs1 : SRel G pm vm n st1 s) (b : Nat) (z : BitVec 64) (hz63 : z.toNat < 2 ^ 63)
    (huse : s.used + allocCost z.toNat ≤ G.R) :
    ∃ k m', G.A.oracle "calloc" [.bits .i64 z, .bits .i64 1#64] st1.mem =
        some ⟨some (.ptr (BitVec.ofNat 64 k.base)), m'⟩ ∧ G.A.Heap k ∧ Sane k ∧
      (∀ k' ∈ G.m0.allocs, Apart k k') ∧ m'.allocs = k :: G.m0.allocs ∧
      (∀ k' ∈ G.m0.allocs, ∀ a, In a k' → m'.readByte a = st1.mem.readByte a) ∧
      (G.push b (whole k) m').OK ∧
      SRel (G.push b (whole k) m') (pushPtr pm b (reg n)) vm (n + 1)
        (bindReg { st1 with mem := m' } (rn n) (.ptr (BitVec.ofNat 64 k.base)))
        (s.push b z.toNat) := by
  have wf1 := hs1.mi.wf hG
  have hroom : G.A.Room (G.R - (s.used + allocCost z.toNat) + allocCost z.toNat) st1.mem :=
    G.A.room_mono hs1.mi.room (by omega)
  obtain ⟨k, m', hcall, hheap, hsane, hwr, hsz, hap, hal, hzero, hkeep, hroom'⟩ :=
    G.A.calloc st1.mem z _ wf1 hz63 hroom
  have hold : ∀ k' ∈ G.m0.allocs, Apart k k' := fun k' hk' => hap k' (hs1.mi.allocs ▸ hk')
  have hbne : ∀ k' ∈ G.m0.allocs, k'.base ≠ k.base := fun k' hk' =>
    (hold k' hk').ne hsane (hG.wf.sane k' hk')
  have hkeep' : ∀ k' ∈ G.m0.allocs, ∀ a, In a k' → m'.readByte a = st1.mem.readByte a :=
    fun k' hk' => hkeep k' (hs1.mi.allocs ▸ hk') trivial
  let G' : Geo := G.push b (whole k) m'
  have layb : G'.lay b = some (whole k) := ite_eq_left rfl
  have layn : ∀ {c'}, c' ≠ b → G'.lay c' = G.lay c' := fun h => ite_eq_right h
  have hal' : m'.allocs = k :: G.m0.allocs := by rw [hal, hs1.mi.allocs]
  have hG' : G'.OK := by
    refine ⟨⟨fun k' hk' => ?_, ?_⟩, fun {c' k'} h => ?_, fun {c1 c2 k1 k2} h h' ee => ?_, fun {j} hj => ?_⟩
    · rcases List.mem_cons.mp (hal' ▸ hk') with rfl | hk'
      · exact hsane
      · exact hG.wf.sane _ hk'
    · show m'.allocs.Pairwise Apart
      rw [hal']; exact List.pairwise_cons.mpr ⟨hold, hG.wf.apart⟩
    · show k'.blk ∈ m'.allocs ∧ _
      rw [hal']
      by_cases e : c' = b
      · subst e
        obtain rfl := Option.some.inj (layb.symm.trans h)
        exact ⟨List.mem_cons_self .., hwr, Nat.le_refl _, Nat.le_refl _⟩
      · rw [layn e] at h
        exact ⟨List.mem_cons_of_mem _ (hG.mem h).1, (hG.mem h).2⟩
    · by_cases e1 : c1 = b <;> by_cases e2 : c2 = b
      · rw [e1, e2]
      · rw [e1] at h; rw [layn e2] at h'
        obtain rfl := Option.some.inj (layb.symm.trans h)
        exact absurd (congrArg AllocBlock.base ee.symm) (hbne _ (hG.mem h').1)
      · rw [e2] at h'; rw [layn e1] at h
        obtain rfl := Option.some.inj (layb.symm.trans h')
        exact absurd (congrArg AllocBlock.base ee) (hbne _ (hG.mem h).1)
      · rw [layn e1] at h; rw [layn e2] at h'; exact hG.inj h h' ee
    · obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hG.inp hj
      refine ⟨?_, fun c' r h => ?_, h3, h4, fun i hi => ?_, h6⟩
      · show G.ik j ∈ m'.allocs
        rw [hal']; exact List.mem_cons_of_mem _ h1
      · by_cases e : c' = b
        · subst e
          obtain rfl := Option.some.inj (layb.symm.trans h)
          exact fun e2 => hbne _ h1 (congrArg AllocBlock.base e2.symm)
        · rw [layn e] at h; exact h2 c' r h
      · have hi : i < (G.inp j).size := hi
        have hin : In ((G.ip j).toNat + i) (G.ik j) := ⟨by omega, by omega⟩
        show m'.readByte _ = _
        rw [hkeep' _ h1 _ hin, hs1.mi.kept _ h1 _ hin fun b r hb hr =>
          h2 b r hb (hG.eq_blk hb hr h1 hin)]
        exact h5 i hi
  let pm' : Nat → Operand := pushPtr pm b (reg n)
  let s2 := s.push b z.toNat
  let st2 := bindReg { st1 with mem := m' } (rn n) (.ptr (BitVec.ofNat 64 k.base))
  have f2 : Frame n st1 st2 := Frame.bind { st1 with mem := m' } _ (Nat.le_refl _)
  have hle := Nat.le_succ n
  have hs2 : SRel G' pm' vm (n + 1) st2 s2 := by
    refine ⟨hs1.vb.mono hle, hs1.vr.frame hs1.vb f2, fun {c' k'} h => ?_, fun hj => ?_, ?_⟩
    · by_cases e : c' = b
      · subst e
        obtain rfl := Option.some.inj (layb.symm.trans h)
        simp only [pm', pushPtr, ite_true]
        exact ⟨.reg _ (Nat.lt_succ_self _), eval_reg_bind _ _ _⟩
      · rw [layn e] at h
        simp only [pm', pushPtr, e, ite_false]
        exact ⟨(hs1.pb h).1.mono hle, ((hs1.pb h).1.eval f2).trans (hs1.pb h).2⟩
    · exact ⟨Nat.lt_of_lt_of_le (hs1.ib hj).1 hle,
        ((Op.reg _ (hs1.ib hj).1).eval f2).trans (hs1.ib hj).2⟩
    · refine ⟨rfl, fun {c' k'} h => ?_, fun {c'} h => ?_, fun _ _ _ _ _ => rfl, hroom'⟩
      · by_cases e : c' = b
        · subst e
          obtain rfl := Option.some.inj (layb.symm.trans h)
          simp only [s2, St.push, Bufs.get_put_same, size_zeros]
          refine ⟨hsz, hz63, fun i hi => ?_⟩
          rw [size_zeros] at hi
          rw [getB_zeros]; exact hzero i hi
        · rw [layn e] at h
          simp only [s2, St.push, Bufs.get_put_ne _ _ e]
          obtain ⟨h1, h2, h3⟩ := hs1.mi.priv h
          refine ⟨h1, h2, fun i hi => ?_⟩
          obtain ⟨g1, _, g2, g3⟩ := hG.mem h
          exact (hkeep' _ g1 _ ⟨by omega, by omega⟩).trans (h3 i hi)
      · by_cases e : c' = b
        · subst e; rw [layb] at h; cases h
        · rw [layn e] at h
          simp only [s2, St.push, Bufs.get_put_ne _ _ e]
          exact hs1.mi.none h
  exact ⟨k, m', hcall, hheap, hsane, hold, hal', hkeep', hG', hs2⟩

theorem correct_alloc (b : Nat) (size : Exp .i64) {body : Stmt} (ih : Correct body) :
    Correct (.alloc b size body) := by
  intro G pm vm n l cur st s fn T r hG hs hl hok hus here
  obtain ⟨⟨st1, r1, e1, f1, m1⟩, le, op⟩ := lowerE_ok size hs.vb hs.vr
  have hs1 := hs.regs f1 m1 le
  obtain ⟨z, hz⟩ : ∃ z : BitVec 64, z = size.eval s.vars := ⟨_, rfl⟩
  have e1' : evalOperand st1 (lowerE vm size n).op = .bits .i64 z := by rw [hz]; exact e1
  let c := lowerE vm size n
  let s2 := s.push b z.toNat
  let s3 := body.exec G.inp s2
  have hex : (Stmt.alloc b size body).exec G.inp s =
      { s3 with bufs := s3.bufs.put b (s.bufs.get b) } := by subst hz; rfl
  rw [hex] at hok hus ⊢
  have hlat := exec_later G.inp body s2
  have hz63 : z.toNat < 2 ^ 63 :=
    of_decide_eq_true (Bool.and_eq_true_iff.mp (hlat.1 hok)).2
  have huse : s.used + allocCost z.toNat ≤ G.R := Nat.le_trans hlat.2 hus
  obtain ⟨k, m', hcall, hheap, hsane, hold, hal', hkeep', hG', hs2⟩ :=
    alloc_enter hG hs1 b z hz63 huse
  have hbne : ∀ k' ∈ G.m0.allocs, k'.base ≠ k.base := fun k' hk' =>
    (hold k' hk').ne hsane (hG.wf.sane k' hk')
  let G' : Geo := G.push b (whole k) m'
  have layb : G'.lay b = some (whole k) := ite_eq_left rfl
  have layn : ∀ {c'}, c' ≠ b → G'.lay c' = G.lay c' := fun h => ite_eq_right h
  let pm' : Nat → Operand := pushPtr pm b (reg c.n)
  let st2 := bindReg { st1 with mem := m' } (rn c.n) (.ptr (BitVec.ofNat 64 k.base))
  have f2 : Frame c.n st1 st2 := Frame.bind { st1 with mem := m' } _ (Nat.le_refl _)
  have hle := Nat.le_succ c.n
  simp only [lowerS, List.map_append, List.map_cons, List.map_nil, List.append_assoc,
    List.cons_append, List.nil_append] at here
  obtain ⟨st3, hs3, f3, run3⟩ := ih hG' hs2 hl hok hus here.right.tail
  let cb := lowerS body pm' vm (c.n + 1) l cur
  have hk3 : k ∈ st3.mem.allocs := by
    rw [hs3.mi.allocs]; show k ∈ m'.allocs; rw [hal']; exact List.mem_cons_self ..
  obtain ⟨m4, hfree, hal4, hkeep4, hroom4⟩ :=
    G.A.free st3.mem k _ (hs3.mi.wf hG') hk3 hheap hs3.mi.room
  have hpb : pm' b = reg c.n := ite_eq_left rfl
  have hp3 : Op cb.n (pm' b) ∧ evalOperand st3 (pm' b) = .ptr (BitVec.ofNat 64 k.base) :=
    hs3.pb layb
  rw [hpb] at hp3
  let st4 : ExecState := { st3 with mem := m4 }
  have f4 : Frame cb.n st3 st4 := fun _ _ => rfl
  have f14 : Frame c.n st1 st4 := (f2.trans f3 hle : Frame c.n st1 st3)
  have sb := lowerS_static body (pm := pm') l cur (hs1.vb.mono hle)
  have hle2 : c.n ≤ cb.n := Nat.le_trans hle sb.hn
  have back : ∀ k' ∈ G.m0.allocs, ∀ a, In a k' → m4.readByte a = st3.mem.readByte a :=
    fun k' hk' => hkeep4 k' (by
      rw [hs3.mi.allocs]; show k' ∈ m'.allocs; rw [hal']; exact List.mem_cons_of_mem _ hk')
      (hbne k' hk')
  have hs4 : SRel G pm cb.vm cb.n st4 { s3 with bufs := s3.bufs.put b (s.bufs.get b) } := by
    refine ⟨hs3.vb, hs3.vr.frame hs3.vb f4, fun h => ?_, fun hj => ?_, ?_⟩
    · exact ⟨(hs1.pb h).1.mono hle2, ((hs1.pb h).1.eval f14).trans (hs1.pb h).2⟩
    · exact hs3.ib hj
    · refine ⟨?_, fun {c' k'} h => ?_, fun {c'} h => ?_, fun k' hk' a ha hn => ?_, hroom4⟩
      · show m4.allocs = _
        rw [hal4, hs3.mi.allocs]
        show m'.allocs.filter _ = _
        rw [hal', List.filter_cons_of_neg (by simp), List.filter_eq_self]
        exact fun k' hk' => decide_eq_true (hbne k' hk')
      · obtain ⟨hm, _, g2, g3⟩ := hG.mem h
        by_cases e : c' = b
        · subst e
          simp only [Bufs.get_put_same]
          obtain ⟨h1, h2, h3⟩ := hs1.mi.priv h
          refine ⟨h1, h2, fun i hi => ?_⟩
          have hin : In (k'.base + i) k'.blk := ⟨by omega, by omega⟩
          have hnl : ∀ b' r', G'.lay b' = some r' → ¬ r'.Has (k'.base + i) := fun b' r' h' => by
            by_cases e : b' = c'
            · subst e
              obtain rfl := Option.some.inj (layb.symm.trans h')
              exact (hold _ hm).symm.not_in hin
            · rw [layn e] at h'
              exact hG.apart h h' (Ne.symm e) ⟨by omega, by omega⟩
          refine (back _ hm _ hin).trans ((hs3.mi.kept k'.blk ?_ _ hin hnl).trans
            ((hkeep' _ hm _ hin).trans (h3 i hi)))
          show k'.blk ∈ m'.allocs
          rw [hal']; exact List.mem_cons_of_mem _ hm
        · simp only [Bufs.get_put_ne _ _ e]
          obtain ⟨h1, h2, h3⟩ := hs3.mi.priv ((layn e).trans h)
          have h1 : (s3.bufs.get c').size ≤ k'.size := h1
          exact ⟨h1, h2, fun i hi => (back _ hm _ ⟨by omega, by omega⟩).trans (h3 i hi)⟩
      · by_cases e : c' = b
        · subst e; simp only [Bufs.get_put_same]; exact hs.mi.none h
        · simp only [Bufs.get_put_ne _ _ e]; exact hs3.mi.none ((layn e).trans h)
      · refine (back _ hk' _ ha).trans ((hs3.mi.kept k' ?_ _ ha (fun b' r' h' => ?_)).trans
          ((hkeep' _ hk' _ ha).trans (hs1.mi.kept k' hk' a ha hn)))
        · show k' ∈ m'.allocs
          rw [hal']; exact List.mem_cons_of_mem _ hk'
        · by_cases e : b' = b
          · subst e
            obtain rfl := Option.some.inj (layb.symm.trans h')
            exact (hold _ hk').symm.not_in ha
          · rw [layn e] at h'; exact hn b' r' h'
  refine ⟨st4, hs4, f1.trans f14 le, fun res hr => ?_⟩
  simp only [lowerS, List.map_append, List.map_cons, List.map_nil, List.append_assoc,
    List.cons_append, List.nil_append]
  refine .instrs r1 (.ins (st' := st2) (fun rc ok => step_calloc ok st1 c.n op e1' hcall) ?_)
  exact run3 res (.ins (st' := st4) (fun rc ok => step_free ok st3 hp3.1 hp3.2 hfree) hr)

/-- The jump back to a loop header: the registers of the phis are written again. -/
theorem SRel.back {G : Geo} {pm : Nat → Operand} {vm vm' : VMap} {n m : Nat} {st st' : ExecState}
    {s : St} (h : SRel G pm vm' m st s) (hvm : VBound n vm)
    (hpb : ∀ {b k}, G.lay b = some k → Op n (pm b)) (hib : ∀ {j}, (G.inp j).size ≠ 0 → 2 * j < n)
    {vs : List Var} (hs : ∀ v, v ∉ vs → vm' v = vm v) (hf : Frame n st st') (hm : st'.mem = st.mem) :
    SRel G pm (vm.setRegs n vs) (n + vs.length)
      (commitPhis st' (binds (fun v => evalOperand st (vm' v)) n vs)) s := by
  have fc := hf.trans (commit_frame (fun v => evalOperand st (vm' v)) vs n st') (Nat.le_refl n)
  have le := Nat.le_add_right n vs.length
  refine ⟨setRegs_bound hvm vs (Nat.le_refl _), fun v => ?_, fun hb => ?_, fun hj => ?_, ?_⟩
  · by_cases hv : v ∈ vs
    · rw [commit_setRegs _ _ hv]; exact h.vr v
    · rw [setRegs_notin hv, (hvm v).eval fc, ← hs v hv]; exact h.vr v
  · exact ⟨(hpb hb).mono le, ((hpb hb).eval fc).trans (h.pb hb).2⟩
  · exact ⟨Nat.lt_of_lt_of_le (hib hj) le, ((Op.reg _ (hib hj)).eval fc).trans (h.ib hj).2⟩
  · rw [commit_mem, hm]; exact h.mi

/-- The rounds of `while_`, entered at the header, after its phis. -/
theorem while_ok {G : Geo} {pm : Nat → Operand} {vm : VMap} {fn : LLVMFn} {T : Terminator}
    {body : Stmt} (ih : Correct body) (c : Exp .i1) (hG : G.OK) {l l0 n : Nat} {r : List Item}
    {st0 : ExecState} {vs : List Var} (hvs : vs = body.assigned.eraseDups) (hl0 : l0 < l)
    (hvm : VBound n vm) (hpb : ∀ {b k}, G.lay b = some k → Op n (pm b))
    (hib : ∀ {j}, (G.inp j).size ≠ 0 → 2 * j < n) {vmH : VMap} (hvmH : vmH = vm.setRegs n vs)
    {cc : ECode} (hcc : cc = lowerE vmH c (n + vs.length)) {cb : SCode}
    (hcb : cb = lowerS body pm vmH cc.n (l + 3) (l + 1)) {hdr : List Item}
    (hhdr : hdr = cc.is.map .ins ++ (.blk (.condBr cc.op (bn (l + 1)) (bn (l + 2))) (bn (l + 1)) []
      :: (cb.items ++ (.blk (.br (bn l)) (bn (l + 2)) [] :: r))))
    (here : Here fn T (.blk (.br (bn l)) (bn l)
      (mkPhis vm cb.vm (bn l0) (bn cb.cur) n vs) :: hdr)) :
    ∀ (N : Nat) (st : ExecState) (s : St), SRel G pm vmH (n + vs.length) st s → Frame n st0 st →
      (whileLoop (fun t => truth (c.eval t.vars)) (body.exec G.inp) N s).ok = true →
      (whileLoop (fun t => truth (c.eval t.vars)) (body.exec G.inp) N s).used ≤ G.R →
      ∃ st', SRel G pm vmH cb.n st'
          (whileLoop (fun t => truth (c.eval t.vars)) (body.exec G.inp) N s) ∧ Frame n st0 st' ∧
        ∀ res, Runs G.A.oracle fn T r st' (l + 2) res → Runs G.A.oracle fn T hdr st l res := by
  have hH : Target fn T l _ hdr := here.head
  have here1 : Here fn T hdr := here.tail
  rw [hhdr] at here1
  have hB := here1.right.head
  have hE := here1.right.tail.right.head
  have hbody := here1.right.tail
  have le0 := Nat.le_add_right n vs.length
  have hbv : VBound (n + vs.length) vmH := by
    rw [hvmH]; exact setRegs_bound hvm vs (Nat.le_refl _)
  -- the end of the loop, when the test fails
  have stop : ∀ (st : ExecState) (s : St), SRel G pm vmH (n + vs.length) st s → Frame n st0 st →
      truth (c.eval s.vars) = false →
      ∃ st', SRel G pm vmH cb.n st' s ∧ Frame n st0 st' ∧
        ∀ res, Runs G.A.oracle fn T r st' (l + 2) res → Runs G.A.oracle fn T hdr st l res := by
    intro st s hs hf hc
    obtain ⟨⟨st1, r1, e1, f1, m1⟩, le, _⟩ := lowerE_ok c hs.vb hs.vr
    rw [← hcc] at r1 e1 le
    have sb := lowerS_static body (pm := pm) (l + 3) (l + 1) (hbv.mono le)
    rw [← hcb] at sb
    refine ⟨jump st1 l [], hs.regs (st' := jump st1 l []) f1 m1 (Nat.le_trans le sb.hn),
      (hf.trans f1 le0 : Frame n st0 st1), fun res hr => ?_⟩
    rw [hhdr]
    refine .instrs r1 (.condBr e1 (ph := []) (r := r) ?_ ?_)
    · simp only [hc, Bool.false_eq_true, ite_false]; exact hE
    · simp only [hc, Bool.false_eq_true, ite_false]; exact hr
  intro N
  induction N with
  | zero =>
    intro st s hs hf hok _
    have hc : truth (c.eval s.vars) = false := by
      have h := (Bool.and_eq_true_iff.mp hok).2
      simpa using h
    obtain ⟨st', h1, h2, h3⟩ := stop st s hs hf hc
    exact ⟨st', h1.need _, h2, h3⟩
  | succ N IH =>
    intro st s hs hf hok hus
    cases hc : truth (c.eval s.vars) with
    | false =>
      simp only [whileLoop, hc, Bool.false_eq_true, ite_false]
      exact stop st s hs hf hc
    | true =>
      simp only [whileLoop, hc, ite_true] at hok hus ⊢
      obtain ⟨⟨st1, r1, e1, f1, m1⟩, le, _⟩ := lowerE_ok c hs.vb hs.vr
      rw [← hcc] at r1 e1 le
      have sb := lowerS_static body (pm := pm) (l + 3) (l + 1) (hbv.mono le)
      rw [← hcb] at sb
      have hlat := while_later (c := fun t => truth (c.eval t.vars)) (exec_later G.inp body) N
        (body.exec G.inp s)
      have hs2 := hs.regs (st' := jump st1 l []) f1 m1 le
      obtain ⟨st3, hs3, f3, run3⟩ := ih hG hs2 (by omega : l + 1 < l + 3) (hlat.1 hok)
        (Nat.le_trans hlat.2 hus) (by rw [← hcb]; exact hbody)
      rw [← hcb] at hs3 run3
      have hcur : l0 ≠ cb.cur := by
        have h1 : cb.cur = l + 1 ∨ (l + 3 ≤ cb.cur ∧ cb.cur < cb.l) := sb.hcur
        omega
      have hj := jump_mk st3 (cur := cb.cur) (l := l0) (l' := cb.cur) vs n hvm sb.vb
        (.inr ⟨rfl, hcur⟩)
      simp only [Ne.symm hcur, ite_false] at hj
      have hs5 := hs3.back (st' := { st3 with prevBlock := some (bn cb.cur) }) (n := n) (vs := vs)
        hvm hpb hib (fun v hv => by
          rw [sb.same v (fun h => hv (by rw [hvs, List.mem_eraseDups]; exact h)), hvmH,
            setRegs_notin hv]) (fun _ _ => rfl) rfl
      rw [← hvmH, ← hj] at hs5
      have f5 : Frame n st0 (jump st3 cb.cur (mkPhis vm cb.vm (bn l0) (bn cb.cur) n vs)) := by
        rw [hj]
        exact ((hf.trans f1 le0).trans f3 (Nat.le_trans le0 le) : Frame n st0 st3).trans (b := st3)
          (commit_frame _ vs n _) (Nat.le_refl _)
      obtain ⟨st', h1, h2, h3⟩ := IH _ _ hs5 f5 hok hus
      refine ⟨st', h1, h2, fun res hr => ?_⟩
      have h4 := h3 res hr
      rw [hhdr]
      refine .instrs r1 (.condBr e1 (ph := [])
        (r := cb.items ++ (.blk (.br (bn l)) (bn (l + 2)) [] :: r)) ?_ ?_)
      · simp only [hc, ite_true]; exact hB
      · simp only [hc, ite_true]; exact run3 res (.br hH h4)

theorem correct_while (fuel : Exp .i64) (c : Exp .i1) {body : Stmt} (ih : Correct body) :
    Correct (.while_ fuel c body) := by
  intro G pm vm n l cur st s fn T r hG hs hl hok hus here
  let vs := body.assigned.eraseDups
  let vmH := vm.setRegs n vs
  let cc := lowerE vmH c (n + vs.length)
  let cb := lowerS body pm vmH cc.n (l + 3) (l + 1)
  let hdr : List Item := cc.is.map .ins ++
    (.blk (.condBr cc.op (bn (l + 1)) (bn (l + 2))) (bn (l + 1)) [] ::
      (cb.items ++ (.blk (.br (bn l)) (bn (l + 2)) [] :: r)))
  have hitems : (lowerS (.while_ fuel c body) pm vm n l cur).items ++ r =
      .blk (.br (bn l)) (bn l) (mkPhis vm cb.vm (bn cur) (bn cb.cur) n vs) :: hdr := by
    simp only [lowerS, List.append_assoc, List.cons_append, List.nil_append]; rfl
  rw [hitems] at here
  have hbv : VBound (n + vs.length) vmH := setRegs_bound hs.vb vs (Nat.le_refl _)
  have le : n + vs.length ≤ cc.n := (lowerE_static c hbv).1
  have sb := lowerS_static body (pm := pm) (l + 3) (l + 1) (hbv.mono le)
  have hj := jump_mk st (cur := cur) (l := cur) (l' := cb.cur) vs n hs.vb sb.vb (.inl rfl)
  simp only [ite_true] at hj
  have hs1 := hs.back (st' := { st with prevBlock := some (bn cur) }) (n := n) (vs := vs) hs.vb
    (fun hb => (hs.pb hb).1) (fun hj => (hs.ib hj).1) (fun _ _ => rfl) (fun _ _ => rfl) rfl
  rw [← hj] at hs1
  have f1 : Frame n st (jump st cur (mkPhis vm cb.vm (bn cur) (bn cb.cur) n vs)) := by
    rw [hj]; exact commit_frame _ vs n _
  obtain ⟨st', h1, h2, h3⟩ := while_ok ih c hG (vs := vs) rfl hl hs.vb (fun hb => (hs.pb hb).1)
    (fun hj => (hs.ib hj).1) (vmH := vmH) rfl (cc := cc) rfl (cb := cb) rfl (hdr := hdr) rfl here
    (fuel.eval s.vars).toNat _ s hs1 f1 hok hus
  refine ⟨st', h1, h2, fun res hr => ?_⟩
  rw [hitems]
  exact .br here.head (h3 res hr)

/-- Statements without vectors. -/
def Stmt.plain : Stmt → Bool
  | .seq a b | .ite _ a b => a.plain && b.plain
  | .for_ _ _ _ _ body | .alloc _ _ body | .while_ _ _ body => body.plain
  | .vset .. | .vload .. | .vstore .. | .lane .. => false
  | _ => true

/-- The lowering of statements is correct. -/
theorem lowerS_ok : ∀ s : Stmt, s.plain = true → Correct s
  | .skip, _ => correct_skip
  | .seq a b, h => have h := Bool.and_eq_true_iff.mp h
    correct_seq (lowerS_ok a h.1) (lowerS_ok b h.2)
  | .set w x e, _ => correct_set w x e
  | .load w x src off, _ => correct_load w x src off
  | .store w b off e, _ => correct_store w b off e
  | .ite c a b, h => have h := Bool.and_eq_true_iff.mp h
    correct_ite c (lowerS_ok a h.1) (lowerS_ok b h.2)
  | .for_ x lo hi step body, h => correct_for x lo hi step (lowerS_ok body h)
  | .alloc b size body, h => correct_alloc b size (lowerS_ok body h)
  | .while_ fuel c body, h => correct_while fuel c (lowerS_ok body h)

end LeanNative.Loop
