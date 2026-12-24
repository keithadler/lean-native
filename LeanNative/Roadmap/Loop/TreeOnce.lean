import LeanNative.Roadmap.Loop.TreeOnceHeap
import LeanNative.Roadmap.Loop.TreeOnceDesc
import LeanNative.Roadmap.Loop.TreeUser

/-!
# One walk that checks and rewrites is correct

The proofs for `TreeOnceDesc.lean`. `try_ok` is the one proof about the emitted code of `try_` and of `undo`: they are the
same function with other data. That the way back gives the old data is `mark_back`; that the memory then has its old bytes
is `Only.same`. The walk for trees with any owners is used through its theorem `walk_ok`.
-/

set_option linter.unusedSimpArgs false

namespace LeanNative.Loop.Tree.Two.Checked

open LeanNative.Backend.TargetIR LeanNative.Backend.LLVMAst
open LeanNative.LoopABI (Ptr offset)

/-! ## The inverse of the data -/

theorem oddInv_mul {n : Nat} {c x y : BitVec n} (h : (c * oddInv c == 1) = true) (e : y = c * x) : y * oddInv c = x := by
  have h : c * oddInv c = 1 := beq_iff_eq.mp h
  rw [e, BitVec.mul_comm c x, BitVec.mul_assoc, h]; exact BitVec.mul_one x

theorem solve_ok {w : IntWidth} (e y : Exp w) {i : Exp w} {env env' : Env} (hs : solve e y = some i) (hy : y.eval env' = e.eval env) :
    i.eval env' = env.get (.int w, 0) := by
  fun_induction solve e y with
  | case1 => cases hs; exact hy
  | case2 w c e y ih => exact ih hs (by
      show y.eval env' - c = e.eval env
      rw [hy]; show c + e.eval env - c = _; rw [BitVec.add_comm, BitVec.add_sub_cancel])
  | case3 w e c y _ ih => exact ih hs (by
      show y.eval env' - c = e.eval env
      rw [hy]; show e.eval env + c - c = _; rw [BitVec.add_sub_cancel])
  | case4 w c e y ih => exact ih hs (by
      show c - y.eval env' = e.eval env
      rw [hy]; show c - (c - e.eval env) = _; exact (BitVec.eq_sub_iff_add_eq.mpr (by rw [BitVec.add_comm, BitVec.sub_add_cancel])).symm)
  | case5 w e c y _ ih => exact ih hs (by
      show y.eval env' + c = e.eval env
      rw [hy]; show e.eval env - c + c = _; rw [BitVec.sub_add_cancel])
  | case6 w c e y ih => exact ih hs (by
      show y.eval env' ^^^ c = e.eval env
      rw [hy]; show c ^^^ e.eval env ^^^ c = _; rw [BitVec.xor_comm c, BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero])
  | case7 w e c y _ ih => exact ih hs (by
      show y.eval env' ^^^ c = e.eval env
      rw [hy]; show e.eval env ^^^ c ^^^ c = _; rw [BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero])
  | case8 w c e y h ih => exact ih hs (oddInv_mul h hy)
  | case9 => cases hs
  | case10 w e c y _ h ih => exact ih hs (oddInv_mul h (hy.trans (BitVec.mul_comm ..)))
  | case11 => cases hs
  | case12 => cases hs

theorem invertOnto_ok {es : List (Exp .i32)} : ∀ {acc is : List (Exp .i32)}, invertOnto es acc = some is → ∀ v, evalL is (evalL es v) = evalL acc v := by
  induction es with
  | nil => intro acc is h v; cases h; rfl
  | cons e es ih =>
    intro acc is h v
    unfold invertOnto at h
    cases h1 : solve e (.var 0) with
    | none => rw [h1] at h; cases h
    | some i =>
      rw [h1] at h
      have h2 : evalL is (evalL (e :: es) v) = evalL acc (i.eval (Env.set [] (.i32, 0) (e.eval (Env.set [] (.i32, 0) v)))) := ih h _
      rw [h2]
      exact congrArg (evalL acc) ((solve_ok e (.var 0) (env := Env.set [] (.i32, 0) v) h1 rfl).trans rfl)

theorem invert_ok {es is : List (Exp .i32)} (h : invert es = some is) (v : BitVec 32) : evalL is (evalL es v) = v := invertOnto_ok h v

/-! ## `try_` and `undo` -/

variable {w : Walk} {M : LLVMModule} {O : Oracle}

theorem rewrite_only (w : Walk) {s : ExecState} {n j : Nat} {p : Ptr} {c v : BitVec 32} (hm : WF s.mem)
    (hc : LeafC s.mem p c v) (h1 : evalOperand s (reg j) = .ptr p) :
    ∃ s', Steps M O s (w.rewrite n j) s' ∧ Frame n s s' ∧ Touch [p] s.mem s'.mem ∧ WF s'.mem ∧ LeafC s'.mem p c (w.g v) ∧ Only [p] s.mem s'.mem := by
  obtain ⟨s1, f1, a1, a2⟩ := field_ok (n := n) hm h1 hc (f := (8, .int .i32, .bits .i32 v)) (by simp) (show 8 < 2 ^ 63 by decide)
  have er := chain_ok w.data (n := n + 2) (.reg _ (by omega)) a2
  obtain ⟨s2, f2, b2⟩ := er.fresh
  have g := f1.append f2 (by omega)
  have hm2 : WF s2.mem := g.mem ▸ hm
  have hc2 : LeafC s2.mem p c v := g.mem ▸ hc
  have ha := frame_reg f2.frame (by omega) a1
  have hv := (er.op.typed s2 .i32).trans b2
  have hu : Fit (.int .i32) (.bits .i32 (w.g v)) := .int .i32 _
  have al := store_allocs s2.mem (offset p 8) (.int .i32) (.bits .i32 (w.g v))
  let s3 : ExecState := { s2 with mem := storeTypedVal s2.mem (offset p 8) (.int .i32) (.bits .i32 (w.g v)) }
  have w3 : Writes M O (n + 2) s2 [.store false (.int .i32) (chain w.data (reg (n + 1)) (n + 2)).op (reg n) 1] s3 p :=
    ⟨.one fun rc => by rw [step_storeT rc s2 (.int .i32) ha (hc2.acc (i := 8) (n := 4) hm2 (by decide) (by decide) true)]; exact congrArg (fun x => Sum.inr { s2 with mem := storeTypedVal s2.mem (offset p 8) (.int .i32) x }) hv,
      .refl _ _, hc2.touch hm2 hu (by decide) (by decide), al.1, al.2⟩
  have wr := (Writes.of_fresh p f1).append ((Writes.of_fresh p f2).append w3 (Nat.le_refl _)) (by omega)
  refine ⟨s3, wr.steps, wr.frame, wr.touch, wr.wf hm, ?_, fun a ha => ?_, wr.allocs, wr.next⟩
  · exact hc2.set hm2 hu (by decide) (by decide) (fun g hg => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
      rcases hg with rfl | rfl | rfl | rfl <;> simp [LLVMType.byteSize, IntWidth.byteSize])
  · rw [← g.mem]
    have e : (offset p 8).toNat = p.toNat + 8 := hc.off hm (i := 8) (by decide)
    exact read_outside hu (by
      have := ha p (List.mem_singleton.mpr rfl)
      rw [e]; exact this)

/-- What the code reads of an object. -/
theorem Slot.look {m : ByteMem} {p : Ptr} {c : BitVec 32} {x : Cont} (h : (⟨p, c, x⟩ : Slot).Is m) : ∃ sz fs, Obj m p sz fs ∧ (0, .int .i32, .bits .i32 c) ∈ fs ∧
    (7, .int .i8, .bits .i8 (match x with | .leaf _ => 0#8 | .node k _ _ => k)) ∈ fs := by
  cases x with
  | leaf v => exact ⟨_, _, show LeafC m p c v from h, .head _, by simp⟩
  | node k a b => exact ⟨_, _, show NodeC m p c k a b from h, .head _, by simp⟩

/-- The object at `a` in the memory for the marked list. -/
theorem Heap.look {m : ByteMem} {L : List Slot} {H : List Ptr} {g : Fn} {qs : List Ptr} {a : Ptr} {c : BitVec 32} {x : Cont}
    (hh : Heap m (mark g qs L) H) (h : ⟨a, c, x⟩ ∈ L) : ∃ sz fs, Obj m a sz fs ∧ (0, .int .i32, .bits .i32 c) ∈ fs ∧
      (7, .int .i8, .bits .i8 (match x with | .leaf _ => 0#8 | .node k _ _ => k)) ∈ fs := by
  obtain ⟨sz, fs, h1, h2, h3⟩ := Slot.look (hh.is _ (mem_mark h))
  exact ⟨sz, fs, h1, h2, by cases x <;> exact h3⟩

theorem Heap.nodup {m : ByteMem} {L : List Slot} {H : List Ptr} {g : Fn} {qs : List Ptr} (hh : Heap m (mark g qs L) H) : (keys L).Nodup :=
  keys_mark g qs L ▸ hh.dist

/-- The function, entered at the loop with a node. -/
def TryOk (w : Walk) (M : LLVMModule) (O : Oracle) (f : GlobalSym) (L : List Slot) (p : Ptr) (b : Bool) (ps : List Ptr) : Prop :=
  ∀ {qs H} {s : ExecState}, Heap s.mem (mark w.g qs L) H → evalOperand s (reg 1) = .ptr p → (∀ c v, ⟨p, c, .leaf v⟩ ∉ L) →
    ∃ m', Ends M O (w.tryFn f) s (Walk.tryLoop []) (.returned (some (.bits .i1 (BitVec.ofBool b))) m') ∧
      Heap m' (mark w.g (qs ++ ps) L) H ∧ Only ps s.mem m'

variable {f : GlobalSym} {L : List Slot} {H : List Ptr} {p a : Ptr} {b : Bool} {ps qs : List Ptr}

theorem try_call (hf : fnOf M f = some (w.tryFn f)) (hn : reserved.contains f = false) (h : TryOk w M O f L p b ps) {st : ExecState}
    (hh : Heap st.mem (mark w.g qs L) H) (hl : ∀ c v, ⟨p, c, .leaf v⟩ ∉ L) (d : Nat) :
    ∃ m', Calls M O st (some (rn d)) (.int .i1) f [.ptr p] (bindReg { st with mem := m' } (rn d) (.bits .i1 (BitVec.ofBool b))) ∧
      Heap m' (mark w.g (qs ++ ps) L) H ∧ Only ps st.mem m' := by
  let s1 : ExecState := { start st p with prevBlock := some "entry" }
  have ph : commitPhis s1 (evalPhis s1 s1.prevBlock Walk.checkPhis) = bindReg s1 (rn 1) (.ptr p) := by
    show bindReg s1 (rn 1) (evalOperand s1 (reg 0)) = _
    rw [show evalOperand s1 (reg 0) = .ptr p from eval_reg_bind _ _ _]
  obtain ⟨m', en, h1, h2⟩ := h (s := bindReg s1 (rn 1) (.ptr p)) hh (eval_reg_bind _ _ _) hl
  refine ⟨m', Calls.fn (st := st) (dst := some (rn d)) (ty := .int .i1) (args := [.ptr p]) (fn := w.tryFn f) (entry := Walk.entry)
    (s := start st p) (rv := some _) (m := m') hn hf rfl rfl rfl ?_, h1, h2⟩
  exact Ends.jump (b' := Walk.tryLoop Walk.checkPhis) rfl (.nil _) rfl rfl (Ends.phis (ph.symm ▸ en))

/-- A child on the way is a leaf, or a node with a tag that is not 0. -/
theorem Sees.kid {c : BitVec 32} {x : Cont} (h : Sees L a b ps) (hd : (keys L).Nodup) (ha : ⟨a, c, x⟩ ∈ L) :
    (∃ v, x = .leaf v ∧ b = true ∧ ps = [a]) ∨ (∃ k l r, x = .node k l r ∧ k ≠ 0#8 ∧ ∀ c v, ⟨a, c, .leaf v⟩ ∉ L) := by
  have no : ∀ {c' k l r}, ⟨a, c', .node k l r⟩ ∈ L → k ≠ 0#8 → (∃ k l r, x = .node k l r ∧ k ≠ 0#8 ∧ ∀ c v, ⟨a, c, .leaf v⟩ ∉ L) := fun h1 hk =>
    ⟨_, _, _, congrArg Slot.cont (slot_eq hd ha h1 rfl), hk, fun _ _ h2 => nomatch slot_eq hd h1 h2 rfl⟩
  cases h with
  | leaf h1 => exact .inl ⟨_, congrArg Slot.cont (slot_eq hd ha h1 rfl), rfl, rfl⟩
  | stop h1 hk => exact .inr (no h1 hk)
  | left h1 hk => exact .inr (no h1 hk)
  | both h1 hk => exact .inr (no h1 hk)

/-- A leaf on the way is rewritten. -/
theorem leaf_mark {n j : Nat} {s : ExecState} {c v : BitVec 32} (hh : Heap s.mem (mark w.g qs L) H) (ha : ⟨a, c, .leaf v⟩ ∈ L)
    (hj : evalOperand s (reg j) = .ptr a) :
    ∃ s', Steps M O s (w.rewrite n j) s' ∧ Frame n s s' ∧ Heap s'.mem (mark w.g (qs ++ [a]) L) H ∧ Only [a] s.mem s'.mem := by
  have hs := mem_mark (g := w.g) (ps := qs) ha
  obtain ⟨s', e, fr, t, wf, o, on⟩ := rewrite_only (M := M) (O := O) w (n := n) hh.wf (show LeafC s.mem a c _ from hh.is _ hs) hj
  refine ⟨s', e, fr, ?_, on⟩
  rw [← mark_mark]
  exact hh.mark_one hs t wf o

/-- The first child. -/
theorem kind_ok (hf : fnOf M f = some (w.tryFn f)) (hn : reserved.contains f = false) (ih : TryOk w M O f L a b ps) (hs : Sees L a b ps)
    {x : Cont} {c : Ptr} (ha : ⟨a, 1#32, x⟩ ∈ L) {s : ExecState} (hh : Heap s.mem (mark w.g qs L) H)
    (h3 : evalOperand s (reg 3) = .ptr a) (h7 : evalOperand s (reg 7) = .ptr c) :
    ∃ s', Heap s'.mem (mark w.g (qs ++ ps) L) H ∧ Only ps s.mem s'.mem ∧ evalOperand s' (reg 7) = .ptr c ∧
      (b = true → ∀ res, Ends M O (w.tryFn f) s' w.tryRight res → Ends M O (w.tryFn f) s Walk.tryKind res) ∧
      (b = false → Ends M O (w.tryFn f) s Walk.tryKind (.returned (some (.bits .i1 (BitVec.ofBool false))) s'.mem)) := by
  have l1 : 16 ≤ w.b1 := code_le w 14
  have l2 : w.b1 + 5 ≤ w.b2 := code_le w (w.b1 + 3)
  obtain ⟨_, _, o, _, o2⟩ := hh.look ha
  obtain ⟨s1, f1, _, b1⟩ := leafTest_ok (n := 11) (s := s) (j := 3) hh.wf h3 o o2
  let t1 : ExecState := { s1 with prevBlock := some "kind" }
  have m1 : t1.mem = s.mem := f1.mem
  have a3 : evalOperand t1 (reg 3) = .ptr a := frame_reg (s' := s1) f1.frame (by omega) h3
  have a7 : evalOperand t1 (reg 7) = .ptr c := frame_reg (s' := s1) f1.frame (by omega) h7
  rcases hs.kid hh.nodup ha with ⟨v, rfl, rfl, rfl⟩ | ⟨k, l, r, rfl, hk, no⟩
  · obtain ⟨s2, e2, fr, h, on⟩ := leaf_mark (M := M) (O := O) (n := 14) (s := t1) (m1 ▸ hh) ha a3
    rw [m1] at on
    exact ⟨{ s2 with prevBlock := some "leaf" }, h, on, frame_reg (s' := s2) fr (by omega) a7, fun _ res h =>
      Ends.cond (b' := w.tryLeaf) rfl (.of_all f1.run) b1 rfl rfl (Ends.jump rfl e2 rfl rfl h), nofun⟩
  · obtain ⟨m', cl, h, on⟩ := try_call hf hn ih (st := t1) (m1 ▸ hh) no w.b2
    rw [m1] at on
    have e2 : Steps M O t1 [.call (some (rn w.b2)) (.int .i1) f [(ptrTy, reg 3)] .ccc (some .zeroext)] _ :=
      Steps.call (st := t1) (args := [(ptrTy, reg 3)]) (vs := [.ptr a]) (congrArg (fun x => [x]) a3) cl
    have b2 := eval_reg_bind { t1 with mem := m' } w.b2 (.bits .i1 (BitVec.ofBool b))
    have go : ∀ {res}, Ends M O (w.tryFn f) t1 (w.tryNode f) res → Ends M O (w.tryFn f) s Walk.tryKind res := fun h =>
      Ends.cond (b' := w.tryNode f) rfl (.of_all f1.run) (not_eq hk b1) rfl rfl h
    refine ⟨{ bindReg { t1 with mem := m' } (rn w.b2) (.bits .i1 (BitVec.ofBool b)) with prevBlock := some "node" }, h, on,
      past (t := { t1 with mem := m' }) a7 (by omega), fun hb res h => go ?_, fun hb => go ?_⟩
    · subst hb; exact Ends.cond (b' := w.tryRight) rfl e2 b2 rfl rfl h
    · subst hb; exact Ends.cond (b' := Walk.checkNo) rfl e2 b2 rfl rfl (Ends.ret rfl (.nil _) fun _ _ => rfl)

/-- The last child. -/
theorem right_ok (ih : TryOk w M O f L a b ps) (hs : Sees L a b ps) {x : Cont} (ha : ⟨a, 1#32, x⟩ ∈ L) {s : ExecState}
    (hh : Heap s.mem (mark w.g qs L) H) (h7 : evalOperand s (reg 7) = .ptr a) :
    ∃ m', Ends M O (w.tryFn f) s w.tryRight (.returned (some (.bits .i1 (BitVec.ofBool b))) m') ∧
      Heap m' (mark w.g (qs ++ ps) L) H ∧ Only ps s.mem m' := by
  have l1 : 16 ≤ w.b1 := code_le w 14
  obtain ⟨_, _, o, _, o2⟩ := hh.look ha
  obtain ⟨s1, f1, _, b1⟩ := leafTest_ok (n := w.b1) (s := s) (j := 7) hh.wf h7 o o2
  let t1 : ExecState := { s1 with prevBlock := some "right" }
  have m1 : t1.mem = s.mem := f1.mem
  have a7 : evalOperand t1 (reg 7) = .ptr a := frame_reg (s' := s1) f1.frame (by omega) h7
  rcases hs.kid hh.nodup ha with ⟨v, rfl, rfl, rfl⟩ | ⟨k, l, r, rfl, hk, no⟩
  · obtain ⟨s2, e2, fr, h, on⟩ := leaf_mark (M := M) (O := O) (n := w.b1 + 3) (s := t1) (m1 ▸ hh) ha a7
    rw [m1] at on
    exact ⟨s2.mem, Ends.cond (b' := w.tryLast) rfl (.of_all f1.run) b1 rfl rfl (Ends.ret rfl e2 fun _ _ => rfl), h, on⟩
  · let t2 : ExecState := bindReg t1 (rn 1) (.ptr a)
    have ph : commitPhis t1 (evalPhis t1 t1.prevBlock Walk.checkPhis) = t2 := by
      show bindReg t1 (rn 1) (evalOperand t1 (reg 7)) = _
      rw [a7]
    have m2 : t2.mem = s.mem := m1
    obtain ⟨m', en, h, on⟩ := ih (s := t2) (m2 ▸ hh) (eval_reg_bind _ _ _) no
    rw [m2] at on
    exact ⟨m', Ends.cond (b' := Walk.tryLoop Walk.checkPhis) rfl (.of_all f1.run) (not_eq hk b1) rfl rfl (Ends.phis (ph.symm ▸ en)), h, on⟩

/-- Both counts. -/
theorem loop_ok {c ca cb : BitVec 32} {k : BitVec 8} {a b : Ptr} {x y : Cont} {s : ExecState} (hh : Heap s.mem (mark w.g qs L) H) (h1 : evalOperand s (reg 1) = .ptr p)
    (hm : ⟨p, c, .node k a b⟩ ∈ L) (ha : ⟨a, ca, x⟩ ∈ L) (hb : ⟨b, cb, y⟩ ∈ L) :
    ∃ s', Fresh' 2 s (Walk.tryLoop []).body s' ∧ evalOperand s' (reg 3) = .ptr a ∧ evalOperand s' (reg 7) = .ptr b ∧
      evalOperand s' (reg 10) = .bits .i1 (BitVec.ofBool (ca == 1#32 && cb == 1#32)) := by
  have hc : NodeC s.mem p c k a b := hh.is _ (mem_mark hm)
  obtain ⟨_, _, oa, oa1, _⟩ := hh.look ha
  obtain ⟨_, _, ob, ob1, _⟩ := hh.look hb
  obtain ⟨s1, f1, _, a1, b1⟩ := kidCount_ok (n := 2) (i := 8) hh.wf h1 hc (c := a) (by simp) (by decide) oa oa1
  obtain ⟨s2, f2, _, a2, b2⟩ := kidCount_ok (n := 6) (i := 16) (f1.mem ▸ hh.wf) (frame_reg f1.frame (by omega) h1) (f1.mem ▸ hc) (c := b) (by simp) (by decide)
    (f1.mem ▸ ob) ob1
  have f5 : Fresh' 10 s2 [.and_ (rn 10) .i1 (reg 5) (reg 9)] (bindReg s2 (rn 10) (.bits .i1 (BitVec.ofBool (ca == 1#32 && cb == 1#32)))) :=
    .one (Nat.le_refl _) fun rc => and_ok rc s2 10 (frame_reg f2.frame (by omega) b1) b2
  refine ⟨_, f1.append (f2.append f5 (by omega)) (by omega), past (t := s2) (frame_reg f2.frame (by omega) a1) (by omega), past (t := s2) a2 (by omega), eval_reg_bind _ _ _⟩

/-- **The emitted code of `try_` and `undo`.** -/
theorem try_ok (hf : fnOf M f = some (w.tryFn f)) (hn : reserved.contains f = false) (h : Sees L p b ps) : TryOk w M O f L p b ps := by
  induction h with
  | leaf h => intro _ _ _ _ _ no; exact absurd h (no _ _)
  | @stop p c k a b ca x cb y hm hk ha hb h =>
    intro qs H s hh h1 _
    obtain ⟨s1, f1, _, _, b1⟩ := loop_ok hh h1 hm ha hb
    have e : (ca == 1#32 && cb == 1#32) = false := by
      rw [Bool.eq_false_iff]; intro e
      obtain ⟨e1, e2⟩ := Bool.and_eq_true_iff.mp e
      exact h ⟨beq_iff_eq.mp e1, beq_iff_eq.mp e2⟩
    rw [e] at b1
    refine ⟨s1.mem, Ends.cond (b' := Walk.checkNo) rfl (.of_all f1.run) b1 rfl rfl (Ends.ret (st' := { s1 with prevBlock := some "loop" }) rfl (.nil _) fun _ _ => rfl), ?_, ?_⟩
    · rw [List.append_nil, f1.mem]; exact hh
    · rw [f1.mem]; exact .refl _
  | left hm hk ha hb hl il =>
    intro qs H s hh h1 _
    obtain ⟨s1, f1, a3, a7, b1⟩ := loop_ok hh h1 hm ha hb
    have m1 : ({ s1 with prevBlock := some "loop" } : ExecState).mem = s.mem := f1.mem
    obtain ⟨s2, h2, on, _, _, no⟩ := kind_ok hf hn il hl ha (s := { s1 with prevBlock := some "loop" }) (m1 ▸ hh) a3 a7
    rw [m1] at on
    exact ⟨s2.mem, Ends.cond (b' := Walk.tryKind) rfl (.of_all f1.run) b1 rfl rfl (no rfl), h2, on⟩
  | both hm hk ha hb hl hr il ir =>
    intro qs H s hh h1 _
    obtain ⟨s1, f1, a3, a7, b1⟩ := loop_ok hh h1 hm ha hb
    have m1 : ({ s1 with prevBlock := some "loop" } : ExecState).mem = s.mem := f1.mem
    obtain ⟨s2, h2, on, b7, yes, _⟩ := kind_ok hf hn il hl ha (s := { s1 with prevBlock := some "loop" }) (m1 ▸ hh) a3 a7
    rw [m1] at on
    obtain ⟨m', en, h3, on'⟩ := right_ok ir hr hb h2 b7
    exact ⟨m', Ends.cond (b' := Walk.tryKind) rfl (.of_all f1.run) b1 rfl rfl (yes rfl _ en), List.append_assoc .. ▸ h3, on.trans on'⟩

/-! ## The function in front -/

/-- As `Leads`, but the second call starts with the memory `m`. -/
def LeadsWith (M : LLVMModule) (O : Oracle) (st : ExecState) (g : String) (vs : List LLVMVal) (m : ByteMem) (g' : String) (vs' : List LLVMVal) : Prop :=
  ∃ F c, ∀ f, F ≤ f → ∀ dst, runCallWith M (f + c) st (some dst) .ccc ptrTy g vs O =
    runCallWith M f { st with mem := m } (some dst) .ccc ptrTy g' vs' O

theorem LeadsWith.then {st : ExecState} {g1 g2 g3 v1 v2 v3} {m : ByteMem} (h : LeadsWith M O st g1 v1 m g2 v2) (h' : Leads M O { st with mem := m } g2 v2 g3 v3) :
    LeadsWith M O st g1 v1 m g3 v3 := by
  obtain ⟨F, c, h⟩ := h
  obtain ⟨F', c', h'⟩ := h'
  refine ⟨max F F', c' + c, fun f hf dst => ?_⟩
  rw [← Nat.add_assoc]
  exact (h (f + c') (by omega) dst).trans (h' f (by omega) dst)

theorem LeadsWith.calls {st : ExecState} {g g' vs vs'} {m m' : ByteMem} {dst : RegName} {v : LLVMVal} (h : LeadsWith M O st g vs m g' vs')
    (h' : Calls M O { st with mem := m } (some dst) ptrTy g' vs' (bindReg { st with mem := m' } dst v)) :
    Calls M O st (some dst) ptrTy g vs (bindReg { st with mem := m' } dst v) := by
  obtain ⟨F, c, h⟩ := h
  obtain ⟨F', h'⟩ := h'
  refine ⟨max F F' + c, fun f hf => ?_⟩
  obtain ⟨j, rfl⟩ : ∃ j, f = j + c := ⟨f - c, by omega⟩
  exact (h j (by omega) dst).trans (h' j (by omega))

theorem Arrives.br {fn : LLVMFn} {s s' : ExecState} {l l1 : BlockLabel} {is : List LLVMInstr} {b' : LLVMBlock} (h : Steps M O s is s')
    (hb : findBlock fn l1 = some b') : Arrives M O fn 1 s ⟨l, [], is, .br l1⟩ { s' with prevBlock := some l } b' := by
  obtain ⟨F, h⟩ := h
  refine ⟨F, fun k hk j => ?_⟩
  rw [execBlock_eq (st' := s') (h k hk)]
  simp [stepTerm, hb]

theorem Arrives.leadsWith {fn : LLVMFn} {g g' : String} {n : Nat} {st s s' : ExecState}
    {vs vs' : List LLVMVal} {b : LLVMBlock} {bs : List LLVMBlock} {l : BlockLabel} {x : Nat}
    {ops : List (LLVMType × Operand)} (hn : reserved.contains g = false) (hf : fnOf M g = some fn)
    (hc : fn.cc = .ccc) (hbs : fn.blocks = b :: bs)
    (hb : bindArgs { mem := st.mem, globals := st.globals } fn.params vs = some s)
    (h : Arrives M O fn n s b s' ⟨l, [], [] ++ [.call (some (rn x)) ptrTy g' ops], .ret (some (ptrTy, reg x))⟩)
    (hg : s'.globals = st.globals) (ha : ops.map (fun a => evalTypedOperand s' a.1 a.2) = vs') : LeadsWith M O st g vs s'.mem g' vs' := by
  obtain ⟨F, h⟩ := h
  refine ⟨F + n, 1, fun k hk dst => ?_⟩
  obtain ⟨j, rfl⟩ : ∃ j, k = j + n := ⟨k - n, by omega⟩
  obtain ⟨n1, n2⟩ := intrinsic_none hn vs
  obtain ⟨res, h1, h2⟩ := E3.tail_call (M := M) (O := O) (k := j + n) (f := j) (fn := fn) (st := { st with mem := s'.mem }) (s := s')
    (l := l) (x := rn x) (g := g') (ops := ops) (is := []) (s' := s') rfl rfl hg ha dst
  refine (run_fn (r := .words 0) n1 n2 hf (by rw [hc]; rfl) hbs hb ?_).trans ((?_ : handBack st dst res = handBack { st with mem := s'.mem } dst res).trans h2)
  · have := h (j + n) (by omega) (j + 1)
    rw [show j + 1 + n = j + n + 1 by omega] at this
    exact this.trans h1
  · cases res <;> rfl

theorem Same.refl (m : ByteMem) : Same m m := ⟨fun _ => rfl, rfl, rfl⟩

theorem Same.live {m m' : ByteMem} (h : Same m m') (p : Ptr) : Live m' p ↔ Live m p := by unfold Live; rw [h.allocs]

/-- What a call does to a memory it does to one with the same bytes. -/
theorem Done.of_same {A : Allocator} {m m1 m' : ByteMem} {O O' : List Slot} {t : Tree} {R : Nat} {r : Ptr} (h : Done A m1 O H p t R m' O' r) (hs : Same m m1) :
    Done A m O H p t R m' O' r :=
  ⟨h.heap, h.den, h.keep, ⟨fun k hk => h.touch.1 k (by rw [hs.allocs]; exact hk), fun k hk hx a ha =>
      (h.touch.2 k (by rw [hs.allocs]; exact hk) hx a ha).trans (hs.bytes a)⟩, h.kept,
    fun x hx => (h.new x hx).imp id fun h1 h2 => h1 ((hs.live x).mpr h2), fun x hx => h.same x ((hs.live x).mpr hx), h.room,
    fun k hk => ⟨(h.hdr k (by rw [hs.allocs]; exact hk)).1, fun a h1 h2 h3 => ((h.hdr k (by rw [hs.allocs]; exact hk)).2 a h1 h2 h3).trans (hs.bytes a)⟩, h.size⟩

/-- The three functions of the one-pass walk are in the module. -/
structure Front.Links (d : Front) (M : LLVMModule) : Prop where
  top : fnOf M d.top = some d.topFn
  try_ : fnOf M d.try_ = some (d.walk.tryFn d.try_)
  undo : fnOf M d.undo = some (d.back.tryFn d.undo)
  topName : reserved.contains d.top = false
  tryName : reserved.contains d.try_ = false
  undoName : reserved.contains d.undo = false

structure Front.Linked (d : Front) (M : LLVMModule) : Prop extends d.Links M where
  walk : d.walk.Linked M

theorem Front.placed_links {d : Front} (h : d.placed M = true) : d.Linked M := by
  simp only [Front.placed, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at h
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5, h6, h7⟩ := h
  exact ⟨⟨h2, h3, h4, h5, h6, h7⟩, Walk.placed_links h1⟩

/-- One call of `top`, without anything about the walk for any owners or about the runtime: either it returns the new tree, or it is
the call of `d.walk.top` with the same argument, in the same state but for a memory `m` with the same blocks and bytes. -/
theorem once_core {A : Allocator} {d : Front} (hL : d.Links M) (hi : ∀ v, evalL d.inv (evalL d.walk.data v) = v)
    {t : Tree} {R : Nat} (st : ExecState) (hh : Heap st.mem L (p :: H)) (hd : Den false L t p) (room : A.Room R st.mem) :
    (Den true L t p ∧ ∃ r m' L', (∀ dst, Calls M A.oracle st (some dst) ptrTy d.top [.ptr p] (bindReg { st with mem := m' } dst (.ptr r))) ∧
      Done A st.mem L H p (t.map d.walk.g) R m' L' r) ∨
    ∃ m, Same st.mem m ∧ Heap m L (p :: H) ∧ LeadsWith M A.oracle st d.top [.ptr p] m d.walk.top [.ptr p] := by
  have a0 : evalOperand (start st p) (reg 0) = .ptr p := eval_reg_bind _ _ _
  -- the other function
  have slow : ∀ {n s'}, Arrives M A.oracle d.topFn n (start st p) Front.topEntry s' d.topSlow → Heap s'.mem L (p :: H) → Same st.mem s'.mem →
      s'.globals = st.globals → evalOperand s' (reg 0) = .ptr p →
    (Den true L t p ∧ ∃ r m' L', (∀ dst, Calls M A.oracle st (some dst) ptrTy d.top [.ptr p] (bindReg { st with mem := m' } dst (.ptr r))) ∧
      Done A st.mem L H p (t.map d.walk.g) R m' L' r) ∨
    ∃ m, Same st.mem m ∧ Heap m L (p :: H) ∧ LeadsWith M A.oracle st d.top [.ptr p] m d.walk.top [.ptr p] := fun {n s'} h1 h2 h3 h4 h5 =>
    .inr ⟨s'.mem, h3, h2, Arrives.leadsWith (s := start st p) (vs := [.ptr p]) hL.topName hL.top rfl rfl rfl h1 h4 (congrArg (fun x => [x]) h5)⟩
  -- a result
  have fin : ∀ {m' L'}, Den true L t p → Ends M A.oracle d.topFn (start st p) Front.topEntry (.returned (some (.ptr p)) m') →
      Done A st.mem L H p (t.map d.walk.g) R m' L' p →
    (Den true L t p ∧ ∃ r m' L', (∀ dst, Calls M A.oracle st (some dst) ptrTy d.top [.ptr p] (bindReg { st with mem := m' } dst (.ptr r))) ∧
      Done A st.mem L H p (t.map d.walk.g) R m' L' r) ∨
    ∃ m, Same st.mem m ∧ Heap m L (p :: H) ∧ LeadsWith M A.oracle st d.top [.ptr p] m d.walk.top [.ptr p] := fun {m' L'} h1 h2 h3 =>
    .inl ⟨h1, p, m', L', fun dst => Calls.fn (st := st) (dst := some dst) (ty := ptrTy) (args := [.ptr p]) (fn := d.topFn) (entry := Front.topEntry)
      (s := start st p) (rv := some (.ptr p)) (m := m') hL.topName hL.top rfl rfl rfl h2, h3⟩
  obtain ⟨_, _, c, o, o1, o2, o3⟩ := hd.look hh
  obtain ⟨s1, f1, b1⟩ := oneTest_ok (n := 1) (s := start st p) (j := 0) hh.wf a0 o o1
  let t1 : ExecState := { s1 with prevBlock := some "entry" }
  have m1 : t1.mem = st.mem := f1.mem
  have a1 : evalOperand t1 (reg 0) = .ptr p := frame_reg (s' := s1) f1.frame (by omega) a0
  by_cases h1 : c = 1#32
  · subst h1
    have r1 : Arrives M A.oracle d.topFn 1 (start st p) Front.topEntry t1 Front.topOne := Arrives.cond (.of_all f1.run) b1 rfl
    obtain ⟨s2, f2, _, b2⟩ := leafTest_ok (n := 3) (s := t1) (m1 ▸ hh.wf) a1 (m1 ▸ o) o2
    let t2 : ExecState := { s2 with prevBlock := some "one" }
    have m2 : t2.mem = st.mem := f2.mem.trans m1
    have a2 : evalOperand t2 (reg 0) = .ptr p := frame_reg (s' := s2) f2.frame (by omega) a1
    have hp : Pos L p := fun e he hp => by rw [o3 e he hp]; decide
    cases t with
    | leaf v =>
      have hd := hd.leaf_pos hp
      obtain ⟨s3, L', e3, fr, dn⟩ := leafKid_ok (w := d.walk) (M := M) (A := A) (R := R) (n := 6) (s := t2) (m2 ▸ hh) hd o3
        (by rw [m2]; exact room) a2
      rw [m2] at dn
      exact fin hd (ends_of r1 (Ends.cond (b' := d.topLeaf) rfl (.of_all f2.run) b2 rfl rfl
        (Ends.ret rfl e3 fun _ _ => congrArg (fun x => CalleeRes.returned (some x) s3.mem) (frame_reg fr (by omega) a2)))) dn
    | node k l r =>
      have hk : k ≠ 0#8 := by cases hd; assumption
      have no : ∀ c v, ⟨p, c, .leaf v⟩ ∉ L := fun c v h => by
        cases hd with
        | node h1 => exact nomatch slot_eq hh.dist h1 h rfl
      have r2 := r1.trans (Arrives.cond (M := M) (O := A.oracle) (fn := d.topFn) (b' := d.topNode) (l := "one") (l1 := "leaf") (l2 := "node") (.of_all f2.run) (not_eq hk b2) rfl)
      obtain ⟨b, ps, sees⟩ := hd.sees
      have hh2 : Heap t2.mem (mark d.walk.g [] L) (p :: H) := by rw [mark_nil, m2]; exact hh
      obtain ⟨m3, cl, h3, on3⟩ := try_call hL.try_ hL.tryName (try_ok (O := A.oracle) hL.try_ hL.tryName sees) (st := t2) hh2 no d.z
      rw [m2] at on3
      rw [List.nil_append] at h3
      let s3 := bindReg { t2 with mem := m3 } (rn d.z) (.bits .i1 (BitVec.ofBool b))
      have e3 : Steps M A.oracle t2 [.call (some (rn d.z)) (.int .i1) d.try_ [(ptrTy, reg 0)] .ccc (some .zeroext)] s3 :=
        Steps.call (st := t2) (args := [(ptrTy, reg 0)]) (vs := [.ptr p]) (congrArg (fun x => [x]) a2) cl
      have b3 : evalOperand s3 (reg d.z) = .bits .i1 (BitVec.ofBool b) := eval_reg_bind _ _ _
      have lz : 8 ≤ d.z := code_le d.walk 6
      have a3 : evalOperand s3 (reg 0) = .ptr p := past (t := { t2 with mem := m3 }) a2 (by omega)
      cases b with
      | true =>
        obtain ⟨x, hx, _⟩ : ∃ x, ⟨p, 1#32, x⟩ ∈ L ∧ True := by
          obtain ⟨c, x, hx, _⟩ := hd.root
          obtain rfl : c = 1#32 := o3 _ hx rfl
          exact ⟨x, hx, trivial⟩
        obtain ⟨d1, d2, kp⟩ := sees.den d.walk.g hh.counts hx hd
        refine fin (L' := mark d.walk.g ps L) d1 (ends_of r2 (Ends.cond (b' := Front.topDone) rfl e3 b3 rfl rfl
          (Ends.ret (st' := { s3 with prevBlock := some "node" }) rfl (.nil _) fun _ _ => congrArg (fun x => CalleeRes.returned (some x) m3) a3))) ?_
        exact ⟨h3, d2, kp, on3.touch hh sees.leaves, fun x hx => by rw [keys_mark]; exact hx, fun x hx => by rw [keys_mark] at hx; exact .inl hx,
          fun x _ _ => refs_mark .., A.room_cells room on3.allocs on3.next,
          on3.hdr hh sees.leaves, fun x hx => by rw [keys_mark] at hx; exact .inl hx⟩
      | false =>
        let t3 : ExecState := { s3 with prevBlock := some "node" }
        have r3 := r2.trans (Arrives.cond (M := M) (O := A.oracle) (fn := d.topFn) (b' := d.topUndo) (l := "node") (l1 := "done") (l2 := "undo") e3 b3 rfl)
        have hh3 : Heap t3.mem (mark d.back.g [] (mark d.walk.g ps L)) (p :: H) := by rw [mark_nil]; exact h3
        have no3 : ∀ c v, ⟨p, c, .leaf v⟩ ∉ mark d.walk.g ps L := fun c v h => by
          obtain ⟨x, h1, h2⟩ := of_mark h
          cases x with
          | leaf v => exact no _ _ h1
          | node => cases h2
        obtain ⟨m4, cl4, h4, on4⟩ := try_call hL.undo hL.undoName (try_ok (O := A.oracle) hL.undo hL.undoName (sees.mark d.walk.g ps)) (st := t3) hh3 no3 (d.z + 1)
        rw [List.nil_append, mark_back (g := d.walk.g) (h := d.back.g) hi] at h4
        let s4 := bindReg { t3 with mem := m4 } (rn (d.z + 1)) (.bits .i1 (BitVec.ofBool false))
        have e4 : Steps M A.oracle t3 [.call (some (rn (d.z + 1))) (.int .i1) d.undo [(ptrTy, reg 0)] .ccc (some .zeroext)] s4 :=
          Steps.call (st := t3) (args := [(ptrTy, reg 0)]) (vs := [.ptr p]) (congrArg (fun x => [x]) a3) cl4
        have on : Only ps st.mem m4 := ⟨fun a ha => (on4.bytes a ha).trans (on3.bytes a ha), on4.allocs.trans on3.allocs, on4.next.trans on3.next⟩
        exact slow (s' := { s4 with prevBlock := some "undo" }) (r3.trans (Arrives.br (b' := d.topSlow) e4 rfl)) h4 (on.same hh h4 sees.leaves)
          (f2.globals.trans f1.globals) (past (t := { t3 with mem := m4 }) a3 (by omega))
  · exact slow (s' := t1) (Arrives.cond (b' := d.topSlow) (.of_all f1.run) (not_one h1 b1) rfl) (m1 ▸ hh) (m1 ▸ .refl _) f1.globals a1

/-- **The emitted functions with one walk**, called with one reference to any tree, whose objects may be shared.
* If no count in the tree is negative: as `walk_ok`.
* Else the call of `top` is the call of `old` with the same argument, in the same state but for the memory `m`, which has
  the same blocks with the same bytes: some leaves may have been written and then written back. -/
theorem once_ok {A : Allocator} (mk : Makes A mkBytes 1 248 1) {d : Front} (hL : d.Linked M) (hi : ∀ v, evalL d.inv (evalL d.walk.data v) = v)
    {t : Tree} {R : Nat} (st : ExecState)
    (hh : Heap st.mem L (p :: H)) (hd : Den false L t p) (room : A.Room (R + 56 * size t) st.mem) :
    (Den true L t p → ∃ r m' L', (∀ dst, Calls M A.oracle st (some dst) ptrTy d.top [.ptr p] (bindReg { st with mem := m' } dst (.ptr r))) ∧
      Done A st.mem L H p (t.map d.walk.g) R m' L' r) ∧
    (¬ Den true L t p → ∃ m, Same st.mem m ∧ LeadsWith M A.oracle st d.top [.ptr p] m d.walk.old [.ptr p]) := by
  rcases once_core (R := R) hL.toLinks hi st hh hd (A.room_mono room (by omega)) with ⟨h, r⟩ | ⟨m, h3, h2, ld⟩
  · exact ⟨fun _ => r, fun h' => absurd h h'⟩
  · have wk := walk_ok mk hL.walk (R := R) { st with mem := m } h2 hd (A.room_cells room h3.allocs h3.next)
    refine ⟨fun h => ?_, fun h => ⟨m, h3, ld.then (wk.2 h)⟩⟩
    obtain ⟨r, m', L', c, dn⟩ := wk.1 h
    exact ⟨r, m', L', fun dst => ld.calls (c dst), dn.of_same h3⟩

/-! ## A user's function -/

/-- As `ComputesTree`, for the functions of `TreeOnceDesc.lean`: one walk, with a way back. The assumptions are the same. The
difference is in the case of a tree with a negative count. The call is then the call of the function that Lean compiled with the
same argument, in the same state but for a memory `m` that has the same blocks with the same bytes: the walk may have written
leaves before it saw that count, and has written the old data back. -/
def ComputesTreeOnce {U : Type} (tree : U → Tree) (f : U → U) (d : Front) : Prop :=
  ∀ (M : LLVMModule) (A : Allocator), d.placed M = true → Makes A mkBytes 1 248 1 →
    ∀ (st : ExecState) (L : List Slot) (H : List Ptr) (R : Nat) (x : U) (p : Ptr),
      Heap st.mem L (p :: H) → Den false L (tree x) p → A.Room (R + 56 * size (tree x)) st.mem →
      (Den true L (tree x) p → ∃ r m' L',
        (∀ dst, Calls M A.oracle st (some dst) ptrTy d.top [.ptr p] (bindReg { st with mem := m' } dst (.ptr r))) ∧
        Done A st.mem L H p (tree (f x)) R m' L' r) ∧
      (¬ Den true L (tree x) p → ∃ m, Same st.mem m ∧ LeadsWith M A.oracle st d.top [.ptr p] m d.walk.old [.ptr p])

theorem user_tree_once {U : Type} (tree : U → Tree) (f : U → U) (d : Front) (h : Is tree f ⟨0, d.walk.data⟩) (hi : invert d.walk.data = some d.inv) :
    ComputesTreeOnce tree f d := by
  intro M A hp mk st L H R x p hh hd room
  rw [show tree (f x) = (tree x).map d.walk.g from (h x).trans (pass_none _ _)]
  exact once_ok mk (Front.placed_links hp) (invert_ok hi) st hh hd room

/-- `ComputesTreeOnce` for the name `top` and any names of the other functions. -/
def ComputesTreesOnce {U : Type} (tree : U → Tree) (f : U → U) (top : GlobalSym) (data inv : List (Exp .i32)) : Prop :=
  ∀ try_ undo slow check own copy share old, ComputesTreeOnce tree f ⟨top, try_, undo, ⟨slow, check, own, copy, share, old, data⟩, inv⟩

theorem user_trees_once {U : Type} (tree : U → Tree) (f : U → U) (top : GlobalSym) (data inv : List (Exp .i32)) (h : Is tree f ⟨0, data⟩)
    (hi : invert data = some inv) : ComputesTreesOnce tree f top data inv := fun try_ undo slow check own copy share old =>
  user_tree_once tree f ⟨top, try_, undo, ⟨slow, check, own, copy, share, old, data⟩, inv⟩ h hi

/-! ## Without the copying walk -/

/-- One walk with a way back, and for every tree with a shared object the function that Lean compiled: `d.walk.top` is its name.
**Nothing is assumed about the runtime.** The call of `top`
* returns the tree `f x`, with everything that `Done` says; or
* is the call of the compiled function with the same argument, in the same state but for a memory `m` with the same blocks and bytes. -/
def ComputesTreeAlone {U : Type} (tree : U → Tree) (f : U → U) (d : Front) : Prop :=
  ∀ (M : LLVMModule) (A : Allocator), d.placedAlone M = true →
    ∀ (st : ExecState) (L : List Slot) (H : List Ptr) (R : Nat) (x : U) (p : Ptr),
      Heap st.mem L (p :: H) → Den false L (tree x) p → A.Room R st.mem →
      (∃ r m' L', (∀ dst, Calls M A.oracle st (some dst) ptrTy d.top [.ptr p] (bindReg { st with mem := m' } dst (.ptr r))) ∧
        Done A st.mem L H p (tree (f x)) R m' L' r) ∨
      ∃ m, Same st.mem m ∧ LeadsWith M A.oracle st d.top [.ptr p] m d.walk.top [.ptr p]

theorem user_tree_alone {U : Type} (tree : U → Tree) (f : U → U) (d : Front) (h : Is tree f ⟨0, d.walk.data⟩) (hi : invert d.walk.data = some d.inv) :
    ComputesTreeAlone tree f d := by
  intro M A hp st L H R x p hh hd room
  rw [show tree (f x) = (tree x).map d.walk.g from (h x).trans (pass_none _ _)]
  simp only [Front.placedAlone, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at hp
  obtain ⟨⟨⟨h2, h3⟩, h4⟩, h5, h6, h7⟩ := hp
  exact (once_core ⟨h2, h3, h4, h5, h6, h7⟩ (invert_ok hi) st hh hd room).imp And.right fun ⟨m, h1, _, h2⟩ => ⟨m, h1, h2⟩

/-- `ComputesTreeAlone` for the name `top` and any names of the other functions; `old` is the function that Lean compiled. -/
def ComputesTreesAlone {U : Type} (tree : U → Tree) (f : U → U) (top : GlobalSym) (data inv : List (Exp .i32)) : Prop :=
  ∀ try_ undo old, ComputesTreeAlone tree f (.alone top try_ undo old data inv)

theorem user_trees_alone {U : Type} (tree : U → Tree) (f : U → U) (top : GlobalSym) (data inv : List (Exp .i32)) (h : Is tree f ⟨0, data⟩)
    (hi : invert data = some inv) : ComputesTreesAlone tree f top data inv := fun try_ undo old =>
  user_tree_alone tree f (.alone top try_ undo old data inv) h hi

end LeanNative.Loop.Tree.Two.Checked
