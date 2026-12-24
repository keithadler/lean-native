import LeanNative.Roadmap.Loop.TreeCode

/-!
# The emitted functions of `TreeDesc.lean` are correct

`walk_ok` is about any tree with this layout, shared or not. The proofs of `copy`, `share` and `own` say what the code
does to the objects; that all other references keep their trees is in `TreeHeap.lean`.
-/

set_option linter.unusedSimpArgs false

namespace LeanNative.Loop.Tree.Two.Checked

open LeanNative.Backend.TargetIR LeanNative.Backend.LLVMAst
open LeanNative.LoopABI (Ptr offset)

variable {w : Walk} {M : LLVMModule} {A : Allocator} {O : Oracle}

/-! ## The links -/

structure Walk.Linked (w : Walk) (M : LLVMModule) : Prop where
  top : fnOf M w.top = some w.topFn
  check : fnOf M w.check = some w.checkFn
  own : fnOf M w.own = some w.ownFn
  copy : fnOf M w.copy = some w.copyFn
  share : fnOf M w.share = some w.shareFn
  make : fnOf M mkBytes = none
  topName : reserved.contains w.top = false
  checkName : reserved.contains w.check = false
  ownName : reserved.contains w.own = false
  copyName : reserved.contains w.copy = false
  shareName : reserved.contains w.share = false

theorem Walk.placed_links (h : w.placed M = true) : w.Linked M := by
  simp only [Walk.placed, Walk.names, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq,
    Option.isNone_iff_eq_none] at h
  obtain ⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7, h8, h9, h10, h11⟩ := h
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩

/-- The registers of a function with one pointer argument at its start. -/
abbrev start (st : ExecState) (p : Ptr) : ExecState := bindReg { mem := st.mem, globals := st.globals } (rn 0) (.ptr p)

/-! ## The copy -/

def CopyOk (w : Walk) (M : LLVMModule) (A : Allocator) (t : Tree) : Prop :=
  ∀ {L : List Slot} {H : List Ptr} {R : Nat} {p : Ptr} {st : ExecState}, Heap st.mem L H → Den false L t p →
    A.Room (R + 56 * size t) st.mem → ∀ d, ∃ r m' N,
      Calls M A.oracle st (some (rn d)) ptrTy w.copy [.ptr p] (bindReg { st with mem := m' } (rn d) (.ptr r)) ∧
      Copied A st.mem L H (t.map w.g) R m' N r

theorem copy_ok (mk : Makes A mkBytes 1 248 1) (hL : w.Linked M) (t : Tree) : CopyOk w M A t := by
  induction t with
  | leaf v =>
    intro L H R p st hh hd room d
    cases hd with
    | @leaf _ c _ hm _ =>
    have hc : LeafC st.mem p c v := hh.is _ hm
    have a0 : evalOperand (start st p) (reg 0) = .ptr p := eval_reg_bind _ _ _
    obtain ⟨s1, f1, _, b1⟩ := leafTest_ok (n := 1) (s := start st p) (j := 0) hh.wf a0 hc (k := 0#8) (by simp)
    let t1 : ExecState := { s1 with prevBlock := some "entry" }
    have m1 : t1.mem = st.mem := f1.mem
    have a1 : evalOperand t1 (reg 0) = .ptr p := frame_reg (s' := s1) f1.frame (by omega) a0
    obtain ⟨s2, f2, _, a2⟩ := field_ok (n := 16) (s := t1) (m1 ▸ hh.wf) a1 (m1 ▸ hc) (f := (8, .int .i32, .bits .i32 v)) (by simp) (show 8 < 2 ^ 63 by decide)
    have er := chain_ok w.data (n := 18) (.reg _ (by omega)) a2
    obtain ⟨s3, f3, b3⟩ := er.fresh
    have g3 := f2.append f3 (by omega)
    have m3 : s3.mem = st.mem := g3.mem.trans m1
    obtain ⟨s4, q, e4, fr4, a4, new, tc4, wf4, rm4, o4⟩ := make_ok mk hL.make (n := w.q) (R := R) (s := s3) (m3 ▸ hh.wf) (m3 ▸ room)
    rw [m3] at new tc4
    obtain ⟨s5, w5, o5⟩ := put_ok (M := M) (O := A.oracle) (n := w.q + 2) (i := 6) (t := .int .i8) (o := .constInt .i8 0) (v := .bits .i8 0#8) wf4 a4 o4
      (fun _ _ => rfl) (.int .i8 _) (by decide) (by decide) (by decide) (gs := [(0, .int .i32, .bits .i32 1#32), (6, .int .i8, .bits .i8 0#8)])
      (by simp [LLVMType.byteSize, IntWidth.byteSize])
    obtain ⟨s6, w6, o6⟩ := put_ok (M := M) (O := A.oracle) (n := w.q + 3) (i := 7) (t := .int .i8) (o := .constInt .i8 0) (v := .bits .i8 0#8) (w5.wf wf4)
      (frame_reg w5.frame (by omega) a4) o5
      (fun _ _ => rfl) (.int .i8 _) (by decide) (by decide) (by decide) (gs := [(0, .int .i32, .bits .i32 1#32), (6, .int .i8, .bits .i8 0#8), (7, .int .i8, .bits .i8 0#8)])
      (by simp [LLVMType.byteSize, IntWidth.byteSize])
    have w56 := w5.append w6 (by omega)
    obtain ⟨s7, w7, o7⟩ := put_ok (M := M) (O := A.oracle) (n := w.q + 4) (i := 8) (t := .int .i32) (o := (w.code 16).op) (v := .bits .i32 (w.g v)) (w56.wf wf4)
      (frame_reg w56.frame (by omega) a4) o6
      (fun s' f' => (er.op.typed s' .i32).trans ((er.op.eval ((fr4.trans w56.frame (by omega)).trans f' (show w.q ≤ w.q + 4 by omega))).trans b3))
      (.int .i32 _) (by decide) (by decide) (by decide) (gs := [(0, .int .i32, .bits .i32 1#32), (6, .int .i8, .bits .i8 0#8), (7, .int .i8, .bits .i8 0#8), (8, .int .i32, .bits .i32 (w.g v))])
      (by simp [LLVMType.byteSize, IntWidth.byteSize])
    have w57' := w56.append w7 (by omega)
    obtain ⟨s8, w8, o8⟩ := put_ok (M := M) (O := A.oracle) (n := w.q + 5) (i := 4) (t := .int .i16) (o := .constInt .i16 16) (v := .bits .i16 16#16) (w57'.wf wf4)
      (frame_reg w57'.frame (by omega) a4) o7
      (fun _ _ => rfl) (.int .i16 _) (by decide) (by decide) (by decide)
      (gs := [(4, .int .i16, .bits .i16 16#16), (0, .int .i32, .bits .i32 1#32), (6, .int .i8, .bits .i8 0#8), (7, .int .i8, .bits .i8 0#8), (8, .int .i32, .bits .i32 (w.g v))])
      (by simp [LLVMType.byteSize, IntWidth.byteSize])
    have w57 := w57'.append w8 (by omega)
    have o9 : Obj s8.mem q 16 _ := Obj.less o8 (by decide) (by simp [LLVMType.byteSize, IntWidth.byteSize])
    have run : Steps M A.oracle t1 w.copyLeaf.body s8 :=
      (Steps.of_all f2.run).append ((Steps.of_all f3.run).append (e4.append (w5.steps.append (w6.steps.append (w7.steps.append w8.steps)))))
    refine ⟨q, s8.mem, _, Calls.fn (st := st) (dst := some (rn d)) (ty := ptrTy) (args := [.ptr p]) (fn := w.copyFn) (entry := Walk.copyEntry)
      (s := start st p) (rv := some (.ptr q)) (m := s8.mem) hL.copyName hL.copy rfl rfl rfl ?_,
      Copied.one hh new (tc4.trans w57.touch nofun fun _ => id) (w57.wf wf4) (o9.sub fun _ => List.mem_cons_of_mem _) (.inl (o9.sub (by simp)))
        (A.room_cells rm4 w57.allocs w57.next)⟩
    refine Ends.cond (b' := w.copyLeaf) rfl (.of_all f1.run) b1 rfl rfl (Ends.ret rfl run fun _ _ => ?_)
    exact congrArg (fun x => CalleeRes.returned (some x) s8.mem) (frame_reg w57.frame (by omega) a4)
  | node k l r il ir =>
    intro L H R p st hh hd room d
    cases hd with
    | @node _ _ _ _ c a b hm _ hk hl hr =>
    have hc : NodeC st.mem p c k a b := hh.is _ hm
    have a0 : evalOperand (start st p) (reg 0) = .ptr p := eval_reg_bind _ _ _
    obtain ⟨s1, f1, k1, b1⟩ := leafTest_ok (n := 1) (s := start st p) (j := 0) hh.wf a0 hc (k := k) (by simp)
    rw [show (k == 0#8) = false from beq_eq_false_iff_ne.mpr hk] at b1
    let t1 : ExecState := { s1 with prevBlock := some "entry" }
    have m1 : t1.mem = st.mem := f1.mem
    have a1 : evalOperand t1 (reg 0) = .ptr p := frame_reg (s' := s1) f1.frame (by omega) a0
    obtain ⟨s2, f2, _, a2⟩ := field_ok (n := 4) (s := t1) (m1 ▸ hh.wf) a1 (m1 ▸ hc) (f := (8, ptrTy, .ptr a)) (by simp) (show 8 < 2 ^ 63 by decide)
    have m2 : s2.mem = st.mem := f2.mem.trans m1
    have sz : size (.node k l r) = size l + size r + 1 := rfl
    obtain ⟨ra, m3, N, ca, co⟩ := il (st := s2) (R := R + 56 * size r + 56) (m2 ▸ hh) hl (by rw [m2]; refine A.room_mono room ?_; omega) 6
    rw [m2] at co
    let s3 := bindReg { s2 with mem := m3 } (rn 6) (.ptr ra)
    have e3 : Steps M A.oracle s2 [.call (some (rn 6)) ptrTy w.copy [(ptrTy, reg 5)]] s3 := Steps.call (vs := [.ptr a]) (congrArg (· :: []) a2) ca
    have fr3 : Frame 4 t1 s3 := f2.frame.trans (Frame.bind { s2 with mem := m3 } _ (by omega)) (Nat.le_refl _)
    have hc3 : NodeC m3 p c k a b := co.heap.is ⟨p, c, .node k a b⟩ (List.mem_append_right _ hm)
    obtain ⟨s4, f4, _, a4⟩ := field_ok (n := 7) (s := s3) (j := 0) co.heap.wf (frame_reg fr3 (by omega) a1) hc3 (f := (16, ptrTy, .ptr b)) (by simp) (show 16 < 2 ^ 63 by decide)
    have m4 : s4.mem = m3 := f4.mem
    obtain ⟨rb, m5, N', cb, co'⟩ := ir (st := s4) (R := R + 56) (m4 ▸ co.heap) (hr.sub fun _ => List.mem_append_right _)
      (by rw [m4]; refine A.room_mono co.room ?_; omega) 9
    rw [m4] at co'
    let s5 := bindReg { s4 with mem := m5 } (rn 9) (.ptr rb)
    have e5 : Steps M A.oracle s4 [.call (some (rn 9)) ptrTy w.copy [(ptrTy, reg 8)]] s5 := Steps.call (vs := [.ptr b]) (congrArg (· :: []) a4) cb
    have fr5 : Frame 7 s3 s5 := f4.frame.trans (Frame.bind { s4 with mem := m5 } _ (by omega)) (Nat.le_refl _)
    obtain ⟨s6, q, e6, fr6, a6, new, tc6, wf6, rm6, o6⟩ := make_ok mk hL.make (n := 10) (R := R) (s := s5) co'.heap.wf co'.room
    have k6 : evalOperand s6 (reg 2) = .bits .i8 k := frame_reg fr6 (by omega) (frame_reg fr5 (by omega) (frame_reg fr3 (by omega) (show evalOperand t1 (reg 2) = _ from k1)))
    have x6 : evalOperand s6 (reg 6) = .ptr ra := frame_reg fr6 (by omega) (frame_reg fr5 (by omega) (eval_reg_bind { s2 with mem := m3 } 6 _))
    have y6 : evalOperand s6 (reg 9) = .ptr rb := frame_reg fr6 (by omega) (eval_reg_bind { s4 with mem := m5 } 9 _)
    obtain ⟨s7, w7, o7⟩ := put_ok (M := M) (O := A.oracle) (n := 12) (i := 6) (t := .int .i8) (o := .constInt .i8 2) (v := .bits .i8 2#8) wf6 a6 o6
      (fun _ _ => rfl) (.int .i8 _) (by decide) (by decide) (by decide) (gs := [(0, .int .i32, .bits .i32 1#32), (6, .int .i8, .bits .i8 2#8)])
      (by simp [LLVMType.byteSize, IntWidth.byteSize])
    obtain ⟨s8, w8, o8⟩ := put_ok (M := M) (O := A.oracle) (n := 13) (i := 7) (t := .int .i8) (o := reg 2) (v := .bits .i8 k) (w7.wf wf6)
      (frame_reg w7.frame (by omega) a6) o7
      (fun s' f' => frame_reg (w7.frame.trans f' (by omega)) (by omega) k6) (.int .i8 _) (by decide) (by decide) (by decide)
      (gs := [(0, .int .i32, .bits .i32 1#32), (6, .int .i8, .bits .i8 2#8), (7, .int .i8, .bits .i8 k)])
      (by simp [LLVMType.byteSize, IntWidth.byteSize])
    have w78 := w7.append w8 (by omega)
    obtain ⟨s9, w9, o9⟩ := put_ok (M := M) (O := A.oracle) (n := 14) (i := 8) (t := ptrTy) (o := reg 6) (v := .ptr ra) (w78.wf wf6)
      (frame_reg w78.frame (by omega) a6) o8
      (fun s' f' => frame_reg (w78.frame.trans f' (by omega)) (by omega) x6) (.ptr _) (by decide) (by decide) (by decide)
      (gs := [(0, .int .i32, .bits .i32 1#32), (6, .int .i8, .bits .i8 2#8), (7, .int .i8, .bits .i8 k), (8, ptrTy, .ptr ra)])
      (by simp [LLVMType.byteSize, IntWidth.byteSize])
    have w79 := w78.append w9 (by omega)
    obtain ⟨s10, w10, o10⟩ := put_ok (M := M) (O := A.oracle) (n := 15) (i := 16) (t := ptrTy) (o := reg 9) (v := .ptr rb) (w79.wf wf6)
      (frame_reg w79.frame (by omega) a6) o9
      (fun s' f' => frame_reg (w79.frame.trans f' (by omega)) (by omega) y6) (.ptr _) (by decide) (by decide) (by decide)
      (gs := [(0, .int .i32, .bits .i32 1#32), (6, .int .i8, .bits .i8 2#8), (7, .int .i8, .bits .i8 k), (8, ptrTy, .ptr ra), (16, ptrTy, .ptr rb)])
      (by simp [LLVMType.byteSize, IntWidth.byteSize, ptrTy])
    have w7a' := w79.append w10 (by omega)
    have lq : 18 ≤ w.q := code_le w 16
    obtain ⟨s11, w11, o11⟩ := put_ok (M := M) (O := A.oracle) (n := w.q + 6) (i := 4) (t := .int .i16) (o := .constInt .i16 24) (v := .bits .i16 24#16) (w7a'.wf wf6)
      (frame_reg w7a'.frame (by omega) a6) o10
      (fun _ _ => rfl) (.int .i16 _) (by decide) (by decide) (by decide)
      (gs := [(4, .int .i16, .bits .i16 24#16), (0, .int .i32, .bits .i32 1#32), (6, .int .i8, .bits .i8 2#8), (7, .int .i8, .bits .i8 k), (8, ptrTy, .ptr ra), (16, ptrTy, .ptr rb)])
      (by simp [LLVMType.byteSize, IntWidth.byteSize, ptrTy])
    have w7a := w7a'.append w11 (by omega)
    have run : Steps M A.oracle t1 w.copyNode.body s11 :=
      (Steps.of_all f2.run).append (e3.append ((Steps.of_all f4.run).append (e5.append (e6.append
        (w7.steps.append (w8.steps.append (w9.steps.append (w10.steps.append w11.steps))))))))
    refine ⟨q, s11.mem, _, Calls.fn (st := st) (dst := some (rn d)) (ty := ptrTy) (args := [.ptr p]) (fn := w.copyFn) (entry := Walk.copyEntry)
      (s := start st p) (rv := some (.ptr q)) (m := s11.mem) hL.copyName hL.copy rfl rfl rfl ?_,
      Copied.node co co' hk new (tc6.trans w7a.touch nofun fun _ => id) (w7a.wf wf6) (o11.sub fun _ => List.mem_cons_of_mem _) (.inr (o11.sub (by simp))) (A.room_cells rm6 w7a.allocs w7a.next)⟩
    refine Ends.cond (b' := w.copyNode) rfl (.of_all f1.run) b1 rfl rfl (Ends.ret rfl run fun _ _ => ?_)
    exact congrArg (fun x => CalleeRes.returned (some x) s11.mem) (frame_reg w7a.frame (by omega) a6)

/-! ## One reference to a shared object -/

theorem Den.root {n : Bool} {L t p} (h : Den n L t p) : ∃ c x, ⟨p, c, x⟩ ∈ L ∧ (n = true → nonneg c = true) := by
  cases h with
  | leaf h hc => exact ⟨_, _, h, hc⟩
  | node h hc => exact ⟨_, _, h, hc⟩

/-- Write the count. -/
theorem putCount_ok {s : ExecState} {n j : Nat} {p : Ptr} {c c' : BitVec 32} {x : Cont} {o : Operand} (hm : WF s.mem) (h : evalOperand s (reg j) = .ptr p)
    (hc : (⟨p, c, x⟩ : Slot).Is s.mem) (hv : ∀ s', Frame n s s' → evalTypedOperand s' (.int .i32) o = .bits .i32 c') :
    ∃ s', Writes M O n s (put n j 0 (.int .i32) o) s' p ∧ (⟨p, c', x⟩ : Slot).Is s'.mem ∧ Hdr s.mem s'.mem := by
  cases x with
  | leaf v =>
    obtain ⟨s', w, ob, z⟩ := put_hdr (M := M) (O := O) (i := 0) hm h (show LeafC s.mem p c v from hc) hv (.int .i32 _) (by decide) (by decide) (by decide)
      (gs := [(0, .int .i32, .bits .i32 c'), (6, .int .i8, .bits .i8 0#8), (7, .int .i8, .bits .i8 0#8), (8, .int .i32, .bits .i32 v)]) (by simp [LLVMType.byteSize, IntWidth.byteSize])
    exact ⟨s', w, ob, z (.inl (by decide))⟩
  | node k a b =>
    obtain ⟨s', w, ob, z⟩ := put_hdr (M := M) (O := O) (i := 0) hm h (show NodeC s.mem p c k a b from hc) hv (.int .i32 _) (by decide) (by decide) (by decide)
      (gs := [(0, .int .i32, .bits .i32 c'), (6, .int .i8, .bits .i8 2#8), (7, .int .i8, .bits .i8 k), (8, ptrTy, .ptr a), (16, ptrTy, .ptr b)]) (by simp [LLVMType.byteSize, IntWidth.byteSize])
    exact ⟨s', w, ob, z (.inl (by decide))⟩

theorem share_ok (mk : Makes A mkBytes 1 248 1) (hL : w.Linked M) {t : Tree} {L : List Slot} {H : List Ptr} {R : Nat} {p : Ptr} {st : ExecState}
    (hh : Heap st.mem L (p :: H)) (hd : Den true L t p) (room : A.Room (R + 56 * size t) st.mem) (d : Nat) :
    ∃ r m' L', Calls M A.oracle st (some (rn d)) ptrTy w.share [.ptr p] (bindReg { st with mem := m' } (rn d) (.ptr r)) ∧
      Done A st.mem L H p (t.map w.g) R m' L' r := by
  obtain ⟨c, x, hx, hc⟩ := hd.root
  have a0 : evalOperand (start st p) (reg 0) = .ptr p := eval_reg_bind _ _ _
  obtain ⟨r, m1, N, ca, co⟩ := copy_ok mk hL t (st := start st p) (R := R) hh hd.any room 1
  let s1 := bindReg { start st p with mem := m1 } (rn 1) (.ptr r)
  have e1 : Steps M A.oracle (start st p) [.call (some (rn 1)) ptrTy w.copy [(ptrTy, reg 0)]] s1 := Steps.call (vs := [.ptr p]) (congrArg (· :: []) a0) ca
  have a1 : evalOperand s1 (reg 0) = .ptr p := past (t := { start st p with mem := m1 }) a0 (by omega)
  have r1 : evalOperand s1 (reg 1) = .ptr r := eval_reg_bind _ _ _
  have ho := co.heap.is _ (List.mem_append_right N hx)
  obtain ⟨_, _, ob, h0⟩ := ho.obj
  obtain ⟨s2, f2, _, a2⟩ := field_ok (n := 2) (s := s1) (j := 0) co.heap.wf a1 ob h0 (show 0 < 2 ^ 63 by decide)
  let s3 := bindReg s2 (rn 4) (.bits .i1 (BitVec.ofBool (c == 0#32)))
  have f3 : Fresh' 4 s2 [.icmp (rn 4) .eq (.int .i32) (reg 3) (.constInt .i32 0)] s3 := .one (Nat.le_refl _) fun rc => step_icmp rc s2 _ .eq .i32 a2 rfl
  have b3 : evalOperand s3 (reg 4) = .bits .i1 (BitVec.ofBool (c == 0#32)) := eval_reg_bind _ _ _
  have g3 := f2.append f3 (by omega)
  have run := e1.append (Steps.of_all (O := A.oracle) (M := M) g3.run)
  have m3 : s3.mem = m1 := g3.mem
  have fin : ∀ {m'}, Ends M A.oracle w.shareFn (start st p) w.shareEntry (.returned (some (.ptr r)) m') →
      Calls M A.oracle st (some (rn d)) ptrTy w.share [.ptr p] (bindReg { st with mem := m' } (rn d) (.ptr r)) := fun {m'} h =>
    Calls.fn (st := st) (dst := some (rn d)) (ty := ptrTy) (args := [.ptr p]) (fn := w.shareFn) (entry := w.shareEntry)
      (s := start st p) (rv := some (.ptr r)) (m := m') hL.shareName hL.share rfl rfl rfl h
  by_cases h2 : c = 0#32
  · rw [show (c == 0#32) = true from beq_iff_eq.mpr h2] at b3
    obtain ⟨L', dn⟩ := co.done hx (hc rfl) (.inl ⟨h2, h2⟩) (Touch.refl _ _) (Hdr.refl _) co.heap.wf ho co.room
    have en : Ends M A.oracle w.shareFn (start st p) w.shareEntry (.returned (some (.ptr r)) s3.mem) :=
      Ends.cond (b' := Walk.shareDone) rfl run b3 rfl rfl (Ends.ret (st' := { s3 with prevBlock := some "entry" }) rfl (.nil _) fun _ _ =>
        congrArg (fun x => CalleeRes.returned (some x) s3.mem) (frame_reg (s' := s3) g3.frame (by omega) r1))
    exact ⟨r, m1, L', fin (m3 ▸ en), dn⟩
  · rw [show (c == 0#32) = false from beq_eq_false_iff_ne.mpr h2] at b3
    let t3 : ExecState := { s3 with prevBlock := some "entry" }
    have er := chain_ok [.bin .sub (.var 0) (.lit 1)] (n := 5) (s := t3) (.reg 3 (by omega)) (frame_reg (s' := s3) f3.frame (by omega) a2)
    obtain ⟨s4, f4, b4⟩ := er.fresh
    have le : 5 ≤ Walk.lessCode.n := er.le
    have m4 : s4.mem = m1 := f4.mem.trans m3
    obtain ⟨s5, w5, o5, z5⟩ := putCount_ok (M := M) (O := A.oracle) (n := Walk.lessCode.n) (s := s4) (j := 0) (c' := c - 1#32) (o := Walk.lessCode.op) (m4 ▸ co.heap.wf)
      (frame_reg f4.frame (by omega) (frame_reg (s' := s3) g3.frame (by omega) a1)) (m4 ▸ ho)
      (fun s' f' => (er.op.typed s' .i32).trans ((er.op.eval f').trans b4))
    have hm5 := w5.wf (m4 ▸ co.heap.wf)
    have tc := w5.touch
    rw [m4] at tc z5
    obtain ⟨L', dn⟩ := co.done hx (hc rfl) (.inr ⟨h2, rfl⟩) tc z5 hm5 o5 (A.room_cells co.room (w5.allocs.trans (by rw [m4])) (w5.next.trans (by rw [m4])))
    refine ⟨r, s5.mem, L', fin (Ends.cond (b' := Walk.shareLess) rfl run b3 rfl rfl (Ends.jump (b' := Walk.shareDone) rfl ((Steps.of_all f4.run).append w5.steps) rfl rfl
      (Ends.ret (st' := { s5 with prevBlock := some "less" }) rfl (.nil _) fun _ _ => ?_))), dn⟩
    exact congrArg (fun x => CalleeRes.returned (some x) s5.mem)
      (frame_reg (s' := s5) w5.frame (show 1 < Walk.lessCode.n by omega) (frame_reg f4.frame (by omega) (frame_reg (s' := s3) g3.frame (by omega) r1)))

/-! ## In place -/

def tagOf : Tree → BitVec 8
  | .leaf _ => 0#8
  | .node k _ _ => k

/-- What the code reads of a child. -/
theorem Den.look {n : Bool} {m : ByteMem} {L H t p} (h : Den n L t p) (hh : Heap m L H) : ∃ sz fs c, Obj m p sz fs ∧ (0, .int .i32, .bits .i32 c) ∈ fs ∧
    (7, .int .i8, .bits .i8 (tagOf t)) ∈ fs ∧ ∀ e ∈ L, e.ptr = p → e.count = c := by
  cases h with
  | leaf h => exact ⟨_, _, _, hh.is _ h, .head _, by simp [tagOf], fun e he hp => congrArg Slot.count (slot_eq hh.dist he h hp)⟩
  | node h => exact ⟨_, _, _, hh.is _ h, .head _, by simp [tagOf], fun e he hp => congrArg Slot.count (slot_eq hh.dist he h hp)⟩

/-- A shared child is replaced by a copy. -/
theorem other_ok (mk : Makes A mkBytes 1 248 1) (hL : w.Linked M) {t : Tree} {L : List Slot} {H : List Ptr} {R n j l i sz : Nat} {c p : Ptr}
    {s : ExecState} {fs : List Field} {gs : Ptr → List Field} (hh : Heap s.mem L (c :: H)) (hd : Den true L t c)
    (room : A.Room (R + 56 * size t) s.mem) (hj : evalOperand s (reg j) = .ptr c) (hl : evalOperand s (reg l) = .ptr (offset p i)) (hln : l < n)
    (ob : Obj s.mem p sz fs) (hp : p ∉ keys L) (hi : i + 8 ≤ sz) (h8 : 8 ≤ i)
    (hg : ∀ r, ∀ g ∈ gs r, g = (i, ptrTy, .ptr r) ∨ g ∈ fs ∧ (g.1 + g.2.1.byteSize ≤ i ∨ i + 8 ≤ g.1)) :
    ∃ r s' m1 L', Steps M A.oracle s (w.other n j l) s' ∧ Frame n s s' ∧ Done A s.mem L H c (t.map w.g) R m1 L' r ∧
      Touch [p] m1 s'.mem ∧ WF s'.mem ∧ A.Room R s'.mem ∧ Obj s'.mem p sz (gs r) ∧ Hdr m1 s'.mem := by
  obtain ⟨r, m1, L', ca, dn⟩ := share_ok mk hL hh hd room n
  let s1 := bindReg { s with mem := m1 } (rn n) (.ptr r)
  have e1 : Steps M A.oracle s [.call (some (rn n)) ptrTy w.share [(ptrTy, reg j)]] s1 := Steps.call (vs := [.ptr c]) (congrArg (· :: []) hj) ca
  obtain ⟨s2, w2, o2, z2⟩ := store_hdr (M := M) (O := A.oracle) (n := n) (s := s1) (i := i) (t := ptrTy) (o := reg n) (a := reg l) dn.heap.wf (ob.congr hh.wf dn.touch hp)
    (past (t := { s with mem := m1 }) hl hln) (eval_reg_bind _ _ _) (.ptr r) (by decide) hi (hg r)
  exact ⟨r, s2, m1, L', e1.append w2.steps, (Frame.bind { s with mem := m1 } (.ptr r) (Nat.le_refl _)).trans w2.frame (Nat.le_refl _), dn, w2.touch,
    w2.wf dn.heap.wf, A.room_cells dn.room w2.allocs w2.next, o2, z2 (.inr h8)⟩

/-- `own`, entered at the loop with a node that has the count 1. -/
def OwnOk (w : Walk) (M : LLVMModule) (A : Allocator) (t : Tree) : Prop :=
  ∀ {L : List Slot} {H : List Ptr} {R : Nat} {p : Ptr} {s : ExecState}, Heap s.mem L (p :: H) → Den true L t p → tagOf t ≠ 0#8 →
    (∀ e ∈ L, e.ptr = p → e.count = 1#32) → A.Room (R + 56 * size t) s.mem → evalOperand s (reg 1) = .ptr p →
    ∃ m' L', Ends M A.oracle w.ownFn s (Walk.ownLoop []) (.returned none m') ∧ Done A s.mem L H p (t.map w.g) R m' L' p

theorem own_call (hL : w.Linked M) {t : Tree} (h : OwnOk w M A t) {L : List Slot} {H : List Ptr} {R : Nat} {p : Ptr} {st : ExecState}
    (hh : Heap st.mem L (p :: H)) (hd : Den true L t p) (ht : tagOf t ≠ 0#8) (h1 : ∀ e ∈ L, e.ptr = p → e.count = 1#32)
    (room : A.Room (R + 56 * size t) st.mem) :
    ∃ m' L', Calls M A.oracle st none .void w.own [.ptr p] { st with mem := m' } ∧ Done A st.mem L H p (t.map w.g) R m' L' p := by
  let s1 : ExecState := { start st p with prevBlock := some "entry" }
  have ph : commitPhis s1 (evalPhis s1 s1.prevBlock w.ownPhis) = bindReg s1 (rn 1) (.ptr p) := by
    show bindReg s1 (rn 1) (evalOperand s1 (reg 0)) = _
    rw [show evalOperand s1 (reg 0) = .ptr p from eval_reg_bind _ _ _]
  obtain ⟨m', L', en, dn⟩ := h (s := bindReg s1 (rn 1) (.ptr p)) hh hd ht h1 room (eval_reg_bind _ _ _)
  refine ⟨m', L', Calls.fn (st := st) (dst := none) (ty := .void) (args := [.ptr p]) (fn := w.ownFn) (entry := Walk.entry)
    (s := start st p) (rv := none) (m := m') hL.ownName hL.own rfl rfl rfl ?_, dn⟩
  exact Ends.jump (b' := Walk.ownLoop w.ownPhis) rfl (.nil _) rfl rfl (Ends.phis (ph.symm ▸ en))

/-- Load a child and look at its count. -/
theorem kidCount_ok {s : ExecState} {n i : Nat} {p sz fs} (hm : WF s.mem) (h : evalOperand s (reg 1) = .ptr p)
    (hc : Obj s.mem p sz fs) {c : Ptr} (hf : (i, ptrTy, .ptr c) ∈ fs) (hi : i < 2 ^ 63) {sz' fs'} {x : BitVec 32} (ho : Obj s.mem c sz' fs')
    (hx : (0, .int .i32, .bits .i32 x) ∈ fs') :
    ∃ s', Fresh' n s (child n i ++ oneTest (n + 2) (n + 1)) s' ∧ evalOperand s' (reg n) = .ptr (offset p i) ∧ evalOperand s' (reg (n + 1)) = .ptr c ∧
      evalOperand s' (reg (n + 3)) = .bits .i1 (BitVec.ofBool (x == 1#32)) := by
  obtain ⟨s1, f1, a1, a2⟩ := field_ok (n := n) hm h hc hf hi
  obtain ⟨s2, f2, b2⟩ := oneTest_ok (n := n + 2) (f1.mem ▸ hm) a2 (f1.mem ▸ ho) hx
  exact ⟨s2, f1.append f2 (by omega), frame_reg f2.frame (by omega) a1, frame_reg f2.frame (by omega) a2, b2⟩

/-- A child with one owner that is a leaf. -/
theorem leafKid_ok {v : BitVec 32} {L : List Slot} {H : List Ptr} {R n j : Nat} {c : Ptr} {s : ExecState} (hh : Heap s.mem L (c :: H))
    (hd : Den true L (.leaf v) c) (h1 : ∀ e ∈ L, e.ptr = c → e.count = 1#32) (room : A.Room R s.mem) (hj : evalOperand s (reg j) = .ptr c) :
    ∃ s' L', Steps M A.oracle s (w.rewrite n j) s' ∧ Frame n s s' ∧ Done A s.mem L H c ((Tree.leaf v).map w.g) R s'.mem L' c := by
  cases hd with
  | @leaf _ x _ hm _ =>
  obtain rfl : x = 1#32 := h1 _ hm rfl
  obtain ⟨s', wr, o, z⟩ := rewrite_ok (M := M) (O := A.oracle) w (n := n) hh.wf (show LeafC s.mem c 1#32 v from hh.is _ hm) hj
  obtain ⟨L', dn⟩ := Done.leaf (A := A) (R := R) (v' := w.g v) hh hm wr.touch z (wr.wf hh.wf) o (A.room_cells room wr.allocs wr.next)
  exact ⟨s', L', wr.steps, wr.frame, dn⟩

theorem not_eq {k : BitVec 8} (h : k ≠ 0#8) {o : LLVMVal} (e : o = .bits .i1 (BitVec.ofBool (k == 0#8))) : o = .bits .i1 (BitVec.ofBool false) := by
  rw [e, beq_eq_false_iff_ne.mpr h]

theorem not_one {k : BitVec 32} (h : k ≠ 1#32) {o : LLVMVal} (e : o = .bits .i1 (BitVec.ofBool (k == 1#32))) : o = .bits .i1 (BitVec.ofBool false) := by
  rw [e, beq_eq_false_iff_ne.mpr h]

theorem own_ok (mk : Makes A mkBytes 1 248 1) (hL : w.Linked M) (t : Tree) : OwnOk w M A t := by
  induction t with
  | leaf v => intro L H R p s _ _ h; exact absurd rfl h
  | node k l r il ir =>
    intro L H R p s hh hd _ h1 room r1
    cases hd with
    | @node _ _ _ _ x a b hm _ hk hl hr =>
    obtain rfl : x = 1#32 := h1 _ hm rfl
    have le : 11 ≤ w.a := code_le w 9
    have hc : NodeC s.mem p 1#32 k a b := hh.is _ hm
    obtain ⟨L1, hp, hh1, hq, h0⟩ := hh.take hm
    have hh1 : Heap s.mem L1 (a :: b :: H) := hh1
    have nk := not_kid h0
    have lp : Live s.mem p := (hh.is _ hm).live
    have da := hl.drop hp nk.1 (nk.2 a (by simp [Cont.kids]))
    have db := hr.drop hp nk.1 (nk.2 b (by simp [Cont.kids]))
    have sz : size (.node k l r) = size l + size r + 1 := rfl
    -- the first child
    have left : ∃ (s2 : ExecState) (a' : Ptr) (m1 : ByteMem) (L2 : List Slot), Done A s.mem L1 (b :: H) a (l.map w.g) (R + 56 * size r) m1 L2 a' ∧
        Touch [p] m1 s2.mem ∧ Hdr m1 s2.mem ∧ WF s2.mem ∧ A.Room (R + 56 * size r) s2.mem ∧ NodeC s2.mem p 1#32 k a' b ∧ evalOperand s2 (reg 1) = .ptr p ∧
        ∀ res, Ends M A.oracle w.ownFn s2 w.ownRight res → Ends M A.oracle w.ownFn s (Walk.ownLoop []) res := by
      obtain ⟨_, _, ca, oa, ca1, ca2, ca3⟩ := da.look hh1
      obtain ⟨s1, f1, q1, a1, b1⟩ := kidCount_ok (n := 2) (i := 8) hh.wf r1 hc (c := a) (by simp) (by decide) oa ca1
      let t1 : ExecState := { s1 with prevBlock := some "loop" }
      have m1 : t1.mem = s.mem := f1.mem
      have c1 : evalOperand t1 (reg 1) = .ptr p := frame_reg (s' := s1) f1.frame (by omega) r1
      have rm : A.Room (R + 56 * size r + 56 * size l) s.mem := A.room_mono room (by omega)
      by_cases ho : ca = 1#32
      · subst ho
        obtain ⟨s2, f2, _, b2⟩ := leafTest_ok (n := 6) (s := t1) (j := 3) (m1 ▸ hh.wf) a1 (m1 ▸ oa) ca2
        let t2 : ExecState := { s2 with prevBlock := some "left1" }
        have m2 : t2.mem = s.mem := f2.mem.trans m1
        have c2 : evalOperand t2 (reg 1) = .ptr p := frame_reg (s' := s2) f2.frame (by omega) c1
        have a2 : evalOperand t2 (reg 3) = .ptr a := frame_reg (s' := s2) f2.frame (by omega) a1
        cases l with
        | leaf v =>
          obtain ⟨s3, L2, e3, fr3, dn⟩ := leafKid_ok (w := w) (M := M) (A := A) (R := R + 56 * size r) (n := 9) (s := t2) (m2 ▸ hh1) da ca3
            (by rw [m2]; exact A.room_mono rm (by omega)) a2
          rw [m2] at dn
          exact ⟨{ s3 with prevBlock := some "leaf" }, a, s3.mem, L2, dn, Touch.refl _ _, Hdr.refl _, dn.heap.wf, dn.room, hc.congr hh.wf dn.touch hq,
            frame_reg (s' := s3) fr3 (by omega) c2, fun res h =>
              Ends.cond (b' := Walk.ownLeft1) rfl (.of_all f1.run) b1 rfl rfl
                (Ends.cond (b' := w.ownLeaf) rfl (.of_all f2.run) b2 rfl rfl (Ends.jump rfl e3 rfl rfl h))⟩
        | node k' l' r' =>
          have hk' : k' ≠ 0#8 := by cases da; assumption
          obtain ⟨m3, L2, cl, dn⟩ := own_call hL il (st := t2) (R := R + 56 * size r) (m2 ▸ hh1) da hk' ca3 (m2 ▸ rm)
          rw [m2] at dn
          exact ⟨{ t2 with mem := m3, prevBlock := some "node" }, a, m3, L2, dn, Touch.refl _ _, Hdr.refl _, dn.heap.wf, dn.room, hc.congr hh.wf dn.touch hq,
            c2, fun res h =>
              Ends.cond (b' := Walk.ownLeft1) rfl (.of_all f1.run) b1 rfl rfl
                (Ends.cond (b' := w.ownNode) rfl (.of_all f2.run) (not_eq hk' b2) rfl rfl
                  (Ends.jump (st' := { t2 with mem := m3 }) rfl (Steps.call (st := t2) (args := [(ptrTy, reg 3)]) (vs := [.ptr a])
                    (congrArg (fun x => [x]) a2) cl) rfl rfl h))⟩
      · obtain ⟨a', s3, m3, L2, e3, fr3, dn, t3, wf3, rm3, o3, z3⟩ := other_ok mk hL (n := w.a) (j := 3) (l := 2) (i := 8) (s := t1) (R := R + 56 * size r) (m1 ▸ hh1) da
          (m1 ▸ rm) a1 q1 (by omega) (m1 ▸ hc) hq (by decide) (by decide)
          (gs := fun a' => [(0, .int .i32, .bits .i32 1#32), (6, .int .i8, .bits .i8 2#8), (7, .int .i8, .bits .i8 k), (8, ptrTy, .ptr a'), (16, ptrTy, .ptr b)])
          (by simp [LLVMType.byteSize, IntWidth.byteSize, ptrTy])
        rw [m1] at dn
        exact ⟨{ s3 with prevBlock := some "left2" }, a', m3, L2, dn, t3, z3, wf3, rm3, o3, frame_reg (s' := s3) fr3 (by omega) c1, fun res h =>
          Ends.cond (b' := w.ownLeft2) rfl (.of_all f1.run) (not_one ho b1) rfl rfl (Ends.jump rfl e3 rfl rfl h)⟩
    obtain ⟨s2, a', m1, L2, d1, t1, z1, wf2, rm2, hc2, c2, go⟩ := left
    -- the last child
    have hq2 : p ∉ keys L2 := fun h => (d1.new p h).elim hq fun h => h lp
    have hh2 : Heap s2.mem L2 (b :: a' :: H) := (d1.heap.move t1 wf2 fun x hx => List.mem_singleton.mp hx ▸ hq2).perm (.refl _) (.swap ..)
    have db2 := d1.keep b (List.mem_cons_self ..) _ _ db
    have lp2 : Live s2.mem p := (lp.touch d1.touch).touch t1
    obtain ⟨_, _, cb, ob, cb1, cb2, cb3⟩ := db2.look hh2
    obtain ⟨s3, f3, q3, a3, b3⟩ := kidCount_ok (n := w.a + 1) (i := 16) wf2 c2 hc2 (c := b) (by simp) (by decide) ob cb1
    let t3 : ExecState := { s3 with prevBlock := some "right" }
    have m3 : t3.mem = s2.mem := f3.mem
    -- with the last child in place
    have done : ∀ {m' L3}, Done A s2.mem L2 (a' :: H) b (r.map w.g) R m' L3 b →
        ∃ L', Done A s.mem L H p ((Tree.node k l r).map w.g) R m' L' p := fun {m' L3} d2 =>
      ⟨_, Done.node hm hp hq h0 hk d1 t1 z1 wf2 d2 (Touch.refl _ _) (Hdr.refl _) d2.heap.wf (hc2.congr wf2 d2.touch hq2) d2.room lp⟩
    by_cases ho : cb = 1#32
    · subst ho
      obtain ⟨s4, f4, _, b4⟩ := leafTest_ok (n := w.a + 5) (s := t3) (j := w.a + 2) (m3 ▸ wf2) a3 (m3 ▸ ob) cb2
      let t4 : ExecState := { s4 with prevBlock := some "right1" }
      have m4 : t4.mem = s2.mem := f4.mem.trans m3
      have a4 : evalOperand t4 (reg (w.a + 2)) = .ptr b := frame_reg (s' := s4) f4.frame (by omega) a3
      cases r with
      | leaf v =>
        obtain ⟨s5, L3, e5, _, d2⟩ := leafKid_ok (w := w) (M := M) (A := A) (R := R) (n := w.a + 8) (s := t4) (m4 ▸ hh2) db2 cb3
          (by rw [m4]; exact A.room_mono rm2 (by omega)) a4
        rw [m4] at d2
        obtain ⟨L', dn⟩ := done d2
        exact ⟨s5.mem, L', go _ (Ends.cond (b' := w.ownRight1) rfl (.of_all f3.run) b3 rfl rfl
          (Ends.cond (b' := w.ownLast) rfl (.of_all f4.run) b4 rfl rfl (Ends.ret rfl e5 fun _ _ => rfl))), dn⟩
      | node k' l' r' =>
        have hk' : k' ≠ 0#8 := by cases db; assumption
        let t5 : ExecState := bindReg t4 (rn 1) (.ptr b)
        have m5 : t5.mem = s2.mem := m4
        have ph : commitPhis t4 (evalPhis t4 t4.prevBlock w.ownPhis) = t5 := by
          show bindReg t4 (rn 1) (evalOperand t4 (reg (w.a + 2))) = _
          rw [a4]
        obtain ⟨m6, L3, en, d2⟩ := ir (s := t5) (R := R) (m5 ▸ hh2) db2 hk' cb3 (m5 ▸ rm2) (eval_reg_bind _ _ _)
        rw [m5] at d2
        obtain ⟨L', dn⟩ := done d2
        exact ⟨m6, L', go _ (Ends.cond (b' := w.ownRight1) rfl (.of_all f3.run) b3 rfl rfl
          (Ends.cond (b' := Walk.ownLoop w.ownPhis) rfl (.of_all f4.run) (not_eq hk' b4) rfl rfl (Ends.phis (ph.symm ▸ en)))), dn⟩
    · obtain ⟨b', s5, m5, L3, e5, _, d2, t5, wf5, rm5, o5, z5⟩ := other_ok mk hL (n := (w.code (w.a + 8)).n) (j := w.a + 2) (l := w.a + 1) (i := 16) (s := t3) (R := R) (m3 ▸ hh2) db2
        (m3 ▸ rm2) a3 q3 (by have := code_le w (w.a + 8); omega) (m3 ▸ hc2) hq2 (by decide) (by decide)
        (gs := fun b' => [(0, .int .i32, .bits .i32 1#32), (6, .int .i8, .bits .i8 2#8), (7, .int .i8, .bits .i8 k), (8, ptrTy, .ptr a'), (16, ptrTy, .ptr b')])
        (by simp [LLVMType.byteSize, IntWidth.byteSize, ptrTy])
      rw [m3] at d2
      exact ⟨s5.mem, _, go _ (Ends.cond (b' := w.ownRight2) rfl (.of_all f3.run) (not_one ho b3) rfl rfl (Ends.ret rfl e5 fun _ _ => rfl)),
        Done.node hm hp hq h0 hk d1 t1 z1 wf2 d2 t5 z5 wf5 o5 rm5 lp⟩

/-! ## The check -/

/-- No count of the object at `p` is negative. -/
def Pos (L : List Slot) (p : Ptr) : Prop := ∀ e ∈ L, e.ptr = p → nonneg e.count = true

theorem Den.pos {L t p} (h : Den true L t p) (hn : (keys L).Nodup) : Pos L p := fun e he hp => by
  obtain ⟨c, x, h1, h2⟩ := h.root
  rw [slot_eq hn he h1 hp]; exact h2 rfl

theorem Den.kids {n : Bool} {L k l r p c k' a b} (h : Den n L (.node k l r) p) (hn : (keys L).Nodup) (hm : ⟨p, c, .node k' a b⟩ ∈ L) :
    Den n L l a ∧ Den n L r b := by
  cases h with
  | node h1 _ _ hl hr =>
    have := slot_eq hn h1 hm rfl
    injection this with _ _ e
    injection e with _ e1 e2
    exact ⟨e1 ▸ hl, e2 ▸ hr⟩

theorem Den.leaf_pos {L v p} (h : Den false L (.leaf v) p) (hp : Pos L p) : Den true L (.leaf v) p := by
  cases h with
  | leaf h => exact .leaf h fun _ => hp _ h rfl

/-- `b` says whether no count below `p` is negative. -/
def Says (L : List Slot) (t : Tree) (p : Ptr) (b : Bool) : Prop :=
  (b = true → Pos L p → Den true L t p) ∧ (b = false → ¬ Den true L t p)

/-- `check`, entered at the loop with a node. -/
def CheckOk (w : Walk) (M : LLVMModule) (O : Oracle) (t : Tree) : Prop :=
  ∀ {L : List Slot} {H : List Ptr} {p : Ptr} {s : ExecState}, Heap s.mem L H → Den false L t p → tagOf t ≠ 0#8 →
    evalOperand s (reg 1) = .ptr p →
    ∃ b, Ends M O w.checkFn s (Walk.checkLoop []) (.returned (some (.bits .i1 (BitVec.ofBool b))) s.mem) ∧ Says L t p b

theorem check_call (hL : w.Linked M) {t : Tree} (h : CheckOk w M O t) {L : List Slot} {H : List Ptr} {p : Ptr} {st : ExecState}
    (hh : Heap st.mem L H) (hd : Den false L t p) (ht : tagOf t ≠ 0#8) (d : Nat) :
    ∃ b, Calls M O st (some (rn d)) (.int .i1) w.check [.ptr p] (bindReg st (rn d) (.bits .i1 (BitVec.ofBool b))) ∧ Says L t p b := by
  let s1 : ExecState := { start st p with prevBlock := some "entry" }
  have ph : commitPhis s1 (evalPhis s1 s1.prevBlock Walk.checkPhis) = bindReg s1 (rn 1) (.ptr p) := by
    show bindReg s1 (rn 1) (evalOperand s1 (reg 0)) = _
    rw [show evalOperand s1 (reg 0) = .ptr p from eval_reg_bind _ _ _]
  obtain ⟨b, en, sy⟩ := h (s := bindReg s1 (rn 1) (.ptr p)) hh hd ht (eval_reg_bind _ _ _)
  refine ⟨b, Calls.fn (st := st) (dst := some (rn d)) (ty := .int .i1) (args := [.ptr p]) (fn := w.checkFn) (entry := Walk.entry)
    (s := start st p) (rv := some _) (m := st.mem) hL.checkName hL.check rfl rfl rfl ?_, sy⟩
  exact Ends.jump (b' := Walk.checkLoop Walk.checkPhis) rfl (.nil _) rfl rfl (Ends.phis (ph.symm ▸ en))

theorem and_ok (rc : RunCall) (s : ExecState) (d : Nat) {a b : Operand} {x y : Bool} (ha : evalOperand s a = .bits .i1 (BitVec.ofBool x))
    (hb : evalOperand s b = .bits .i1 (BitVec.ofBool y)) :
    stepInstrBy rc s (.and_ (rn d) .i1 a b) = .inr (bindReg s (rn d) (.bits .i1 (BitVec.ofBool (x && y)))) := by
  simp only [stepInstrBy, ha, hb]
  cases x <;> cases y <;> rfl

theorem check_ok (hL : w.Linked M) (t : Tree) : CheckOk w M O t := by
  induction t with
  | leaf v => intro L H p s _ _ h; exact absurd rfl h
  | node k l r il ir =>
    intro L H p s hh hd0 _ h1
    have hd := hd0
    cases hd with
    | @node _ _ _ _ c a b hm _ hk hl hr =>
    have hc : NodeC s.mem p c k a b := hh.is _ hm
    obtain ⟨_, _, ca, oa, ca1, ca2, ca3⟩ := hl.look hh
    obtain ⟨_, _, cb, ob, cb1, cb2, cb3⟩ := hr.look hh
    have kid : Den true L (.node k l r) p → Den true L l a ∧ Den true L r b := fun h => h.kids hh.dist hm
    have mk : Den true L l a → Den true L r b → Pos L p → Den true L (.node k l r) p := fun h h' hp => .node hm (fun _ => hp _ hm rfl) hk h h'
    have pa : Den true L l a → nonneg ca = true := fun h => by
      obtain ⟨x, _, h2, h3⟩ := h.root
      exact ca3 _ h2 rfl ▸ h3 rfl
    have pb : Den true L r b → nonneg cb = true := fun h => by
      obtain ⟨x, _, h2, h3⟩ := h.root
      exact cb3 _ h2 rfl ▸ h3 rfl
    obtain ⟨s1, f1, _, a1⟩ := field_ok (n := 2) hh.wf h1 hc (f := (8, ptrTy, .ptr a)) (by simp) (show 8 < 2 ^ 63 by decide)
    obtain ⟨s2, f2, a2⟩ := signTest_ok (n := 4) (f1.mem ▸ hh.wf) a1 (f1.mem ▸ oa) ca1
    have g2 := f1.append f2 (by omega)
    obtain ⟨s3, f3, _, a3⟩ := field_ok (n := 6) (g2.mem ▸ hh.wf) (frame_reg g2.frame (by omega) h1) (g2.mem ▸ hc)
      (f := (16, ptrTy, .ptr b)) (by simp) (show 16 < 2 ^ 63 by decide)
    have g3 := g2.append f3 (by omega)
    obtain ⟨s4, f4, a4⟩ := signTest_ok (n := 8) (g3.mem ▸ hh.wf) a3 (g3.mem ▸ ob) cb1
    have f34 := f3.append f4 (by omega)
    let s5 := bindReg s4 (rn 10) (.bits .i1 (BitVec.ofBool (nonneg ca && nonneg cb)))
    have f5 : Fresh' 10 s4 [.and_ (rn 10) .i1 (reg 5) (reg 9)] s5 :=
      .one (Nat.le_refl _) fun rc => and_ok rc s4 10 (frame_reg f34.frame (by omega) a2) a4
    have run := f1.append (f2.append (f3.append (f4.append f5 (by omega)) (by omega)) (by omega)) (by omega)
    have a5 : evalOperand s5 (reg 10) = .bits .i1 (BitVec.ofBool (nonneg ca && nonneg cb)) := eval_reg_bind _ _ _
    have b3 : evalOperand s5 (reg 3) = .ptr a := frame_reg (n := 4) (s := s1) ((f2.append (f34.append f5 (by omega)) (by omega)).frame) (by omega) a1
    have b7 : evalOperand s5 (reg 7) = .ptr b := frame_reg (n := 8) (s := s3) ((f4.append f5 (by omega)).frame) (by omega) a3
    have m5 : s5.mem = s.mem := run.mem
    generalize s5 = s5 at *
    have no : ∀ s' : ExecState, s'.mem = s.mem → Ends M O w.checkFn s' Walk.checkNo (.returned (some (.bits .i1 (BitVec.ofBool false))) s.mem) :=
      fun s' e => e ▸ Ends.ret rfl (.nil s') fun _ _ => rfl
    -- the last child
    have right : ∀ s6 : ExecState, s6.mem = s.mem → evalOperand s6 (reg 7) = .ptr b →
        ∃ x, Ends M O w.checkFn s6 Walk.checkRight (.returned (some (.bits .i1 (BitVec.ofBool x))) s.mem) ∧ Says L r b x := by
      intro s6 m6 b6
      obtain ⟨s7, f7, _, a7⟩ := leafTest_ok (n := 15) (m6 ▸ hh.wf) b6 (m6 ▸ ob) cb2
      have m7 : s7.mem = s.mem := f7.mem.trans m6
      cases r with
      | leaf v =>
        refine ⟨true, Ends.cond (b' := Walk.checkYes) rfl (.of_all f7.run) a7 rfl rfl ?_, fun _ => hr.leaf_pos, nofun⟩
        rw [← m7]
        exact Ends.ret (st' := { s7 with prevBlock := some "right" }) rfl (.nil _) fun _ _ => rfl
      | node k' l' r' =>
        have hk' : k' ≠ 0#8 := by cases hr; assumption
        let t7 : ExecState := { s7 with prevBlock := some "right" }
        let t8 : ExecState := bindReg t7 (rn 1) (.ptr b)
        have ph : commitPhis t7 (evalPhis t7 t7.prevBlock Walk.checkPhis) = t8 := by
          show bindReg t7 (rn 1) (evalOperand t7 (reg 7)) = _
          rw [show evalOperand t7 (reg 7) = .ptr b from frame_reg (s' := s7) f7.frame (by omega) b6]
        have m8 : t8.mem = s.mem := m7
        obtain ⟨x, en, sy⟩ := ir (s := t8) (m8 ▸ hh) hr hk' (eval_reg_bind _ _ _)
        rw [m8] at en
        exact ⟨x, Ends.cond (b' := Walk.checkLoop Walk.checkPhis) rfl (.of_all f7.run) (not_eq hk' a7) rfl rfl (Ends.phis (ph.symm ▸ en)), sy⟩
    cases h2 : nonneg ca && nonneg cb with
    | false =>
      rw [h2] at a5
      refine ⟨false, Ends.cond (b' := Walk.checkNo) rfl (.of_all run.run) a5 rfl rfl (no _ m5), nofun, fun _ h => ?_⟩
      rw [pa (kid h).1, pb (kid h).2] at h2
      cases h2
    | true =>
      rw [h2] at a5
      obtain ⟨h3, h4⟩ := Bool.and_eq_true_iff.mp h2
      have qa : Pos L a := fun e he hp => ca3 e he hp ▸ h3
      have qb : Pos L b := fun e he hp => cb3 e he hp ▸ h4
      have both : ∀ {x}, Den true L l a → Says L r b x → Says L (.node k l r) p x := fun h sy =>
        ⟨fun hx => mk h (sy.1 hx qb), fun hx h' => sy.2 hx (kid h').2⟩
      obtain ⟨s6, f6, _, a6⟩ := leafTest_ok (s := { s5 with prevBlock := some "loop" }) (n := 11) (m5 ▸ hh.wf) b3 (m5 ▸ oa) ca2
      have m6 : s6.mem = s.mem := f6.mem.trans m5
      have b6 : evalOperand s6 (reg 7) = .ptr b := frame_reg f6.frame (by omega) b7
      have en : ∀ {x}, Ends M O w.checkFn { s5 with prevBlock := some "loop" } Walk.checkKind (.returned (some (.bits .i1 (BitVec.ofBool x))) s.mem) →
          Ends M O w.checkFn s (Walk.checkLoop []) (.returned (some (.bits .i1 (BitVec.ofBool x))) s.mem) := fun h =>
        Ends.cond (b' := Walk.checkKind) rfl (.of_all run.run) a5 rfl rfl h
      cases l with
      | leaf v =>
        obtain ⟨x, e, sy⟩ := right { s6 with prevBlock := some "kind" } m6 b6
        exact ⟨x, en (Ends.cond (b' := Walk.checkRight) rfl (.of_all f6.run) a6 rfl rfl e), both (hl.leaf_pos qa) sy⟩
      | node k' l' r' =>
        have hk' : k' ≠ 0#8 := by cases hl; assumption
        let t6 : ExecState := { s6 with prevBlock := some "kind" }
        have m6' : t6.mem = s.mem := m6
        obtain ⟨y, cl, sy⟩ := check_call hL il (st := t6) (m6' ▸ hh) hl hk' 14
        have st := Steps.call (st := t6) (args := [(ptrTy, reg 3)]) (vs := [.ptr a])
          (congrArg (fun x => [x]) (frame_reg (s' := s6) f6.frame (by omega) b3)) cl
        have b8 := past (t := t6) (v := .bits .i1 (BitVec.ofBool y)) (n := 14) b6 (by omega)
        have a8 := eval_reg_bind t6 14 (.bits .i1 (BitVec.ofBool y))
        have go : ∀ {x}, Ends M O w.checkFn t6 w.checkLeft (.returned (some (.bits .i1 (BitVec.ofBool x))) s.mem) →
            Ends M O w.checkFn s (Walk.checkLoop []) (.returned (some (.bits .i1 (BitVec.ofBool x))) s.mem) := fun h =>
          en (Ends.cond (b' := w.checkLeft) rfl (.of_all f6.run) (not_eq hk' a6) rfl rfl h)
        cases y with
        | true =>
          obtain ⟨x, e, sy'⟩ := right { bindReg t6 (rn 14) (.bits .i1 (BitVec.ofBool true)) with prevBlock := some "left" } m6 b8
          exact ⟨x, go (Ends.cond (b' := Walk.checkRight) rfl st a8 rfl rfl e), both (sy.1 rfl qa) sy'⟩
        | false =>
          exact ⟨false, go (Ends.cond (b' := Walk.checkNo) rfl st a8 rfl rfl (no _ m6)), nofun, fun _ h => sy.2 rfl (kid h).1⟩

/-! ## The function in front -/

theorem ends_of {fn : LLVMFn} {n s b s' b' res} (h : Arrives M O fn n s b s' b') (h' : Ends M O fn s' b' res) :
    Ends M O fn s b res := by
  obtain ⟨F, h⟩ := h
  obtain ⟨F', h'⟩ := h'
  refine ⟨max F F' + n, fun f k h1 h2 => ?_⟩
  obtain ⟨j, rfl⟩ : ∃ j, k = j + n := ⟨k - n, by omega⟩
  exact (h f (by omega) j).trans (h' f j (by omega) (by omega))

/-- `top` after the check. -/
theorem test_ok (mk : Makes A mkBytes 1 248 1) (hL : w.Linked M) {t : Tree} {L : List Slot} {H : List Ptr} {R : Nat} {p : Ptr} {s : ExecState}
    (hh : Heap s.mem L (p :: H)) (hd : Den true L t p) (room : A.Room (R + 56 * size t) s.mem) (h0 : evalOperand s (reg 0) = .ptr p) :
    ∃ r m' L', Ends M A.oracle w.topFn s Walk.topTest (.returned (some (.ptr r)) m') ∧ Done A s.mem L H p (t.map w.g) R m' L' r := by
  obtain ⟨_, _, c, o, o1, o2, o3⟩ := hd.look hh
  obtain ⟨s1, f1, b1⟩ := oneTest_ok (n := 7) (s := s) (j := 0) hh.wf h0 o o1
  let t1 : ExecState := { s1 with prevBlock := some "test" }
  have m1 : t1.mem = s.mem := f1.mem
  have a1 : evalOperand t1 (reg 0) = .ptr p := frame_reg (s' := s1) f1.frame (by omega) h0
  by_cases h1 : c = 1#32
  · subst h1
    obtain ⟨s2, f2, _, b2⟩ := leafTest_ok (n := 9) (s := t1) (m1 ▸ hh.wf) a1 (m1 ▸ o) o2
    let t2 : ExecState := { s2 with prevBlock := some "one" }
    have m2 : t2.mem = s.mem := f2.mem.trans m1
    have a2 : evalOperand t2 (reg 0) = .ptr p := frame_reg (s' := s2) f2.frame (by omega) a1
    cases t with
    | leaf v =>
      obtain ⟨s3, L', e3, fr, dn⟩ := leafKid_ok (w := w) (M := M) (A := A) (R := R) (n := 12) (s := t2) (m2 ▸ hh) hd o3
        (by rw [m2]; exact A.room_mono room (by omega)) a2
      rw [m2] at dn
      exact ⟨p, s3.mem, L', Ends.cond (b' := Walk.topOne) rfl (.of_all f1.run) b1 rfl rfl (Ends.cond (b' := w.topLeaf) rfl (.of_all f2.run) b2 rfl rfl
        (Ends.ret rfl e3 fun _ _ => congrArg (fun x => CalleeRes.returned (some x) s3.mem) (frame_reg fr (by omega) a2))), dn⟩
    | node k l r =>
      have hk : k ≠ 0#8 := by cases hd; assumption
      obtain ⟨m', L', cl, dn⟩ := own_call hL (own_ok mk hL (.node k l r)) (st := t2) (R := R) (m2 ▸ hh) hd hk o3 (m2 ▸ room)
      rw [m2] at dn
      exact ⟨p, m', L', Ends.cond (b' := Walk.topOne) rfl (.of_all f1.run) b1 rfl rfl
        (Ends.cond (b' := w.topOwn) rfl (.of_all f2.run) (not_eq hk b2) rfl rfl
          (Ends.ret (st' := { t2 with mem := m' }) rfl
            (Steps.call (st := t2) (args := [(ptrTy, reg 0)]) (vs := [.ptr p]) (congrArg (fun x => [x]) a2) cl)
            fun _ _ => congrArg (fun x => CalleeRes.returned (some x) m') a2)), dn⟩
  · obtain ⟨r, m', L', cl, dn⟩ := share_ok mk hL (st := t1) (R := R) (m1 ▸ hh) hd (m1 ▸ room) w.z
    rw [m1] at dn
    exact ⟨r, m', L', Ends.cond (b' := w.topTwo) rfl (.of_all f1.run) (not_one h1 b1) rfl rfl
      (Ends.ret (st' := bindReg { t1 with mem := m' } (rn w.z) (.ptr r)) rfl
        (Steps.call (st := t1) (args := [(ptrTy, reg 0)]) (vs := [.ptr p]) (congrArg (fun x => [x]) a1) cl)
        fun _ _ => congrArg (fun x => CalleeRes.returned (some x) m') (eval_reg_bind _ _ _)), dn⟩

/-- **The emitted functions**, called with one reference to any tree, whose objects may be shared.
* If no count in the tree is negative, `top` returns a reference to the rewritten tree, and `Done` holds: every other reference
  in the program stands for the tree it stood for, and nothing outside the objects `L` has changed.
* Else the call of `top` is the call of `old` with the same argument in the same state. -/
theorem walk_ok (mk : Makes A mkBytes 1 248 1) (hL : w.Linked M) {t : Tree} {L : List Slot} {H : List Ptr} {R : Nat} {p : Ptr} (st : ExecState)
    (hh : Heap st.mem L (p :: H)) (hd : Den false L t p) (room : A.Room (R + 56 * size t) st.mem) :
    (Den true L t p → ∃ r m' L', (∀ dst, Calls M A.oracle st (some dst) ptrTy w.top [.ptr p] (bindReg { st with mem := m' } dst (.ptr r))) ∧
      Done A st.mem L H p (t.map w.g) R m' L' r) ∧
    (¬ Den true L t p → Leads M A.oracle st w.top [.ptr p] w.old [.ptr p]) := by
  have a0 : evalOperand (start st p) (reg 0) = .ptr p := eval_reg_bind _ _ _
  obtain ⟨_, _, c, o, o1, o2, o3⟩ := hd.look hh
  -- the original function
  have old : ∀ {n s'}, Arrives M A.oracle w.topFn n (start st p) Walk.topEntry s' w.topOld → s'.mem = st.mem → s'.globals = st.globals →
      evalOperand s' (reg 0) = .ptr p → Leads M A.oracle st w.top [.ptr p] w.old [.ptr p] := fun h1 h2 h3 h4 =>
    Arrives.leads (s := start st p) hL.topName hL.top rfl rfl rfl h1 (fun _ => rfl) h2 h3 (congrArg (fun x => [x]) h4)
  -- the walk
  have fin : ∀ {n s'}, Arrives M A.oracle w.topFn n (start st p) Walk.topEntry s' Walk.topTest → s'.mem = st.mem →
      evalOperand s' (reg 0) = .ptr p → Den true L t p →
      ∃ r m' L', (∀ dst, Calls M A.oracle st (some dst) ptrTy w.top [.ptr p] (bindReg { st with mem := m' } dst (.ptr r))) ∧
        Done A st.mem L H p (t.map w.g) R m' L' r := fun {n s'} h1 h2 h3 h4 => by
    obtain ⟨r, m', L', en, dn⟩ := test_ok mk hL (s := s') (R := R) (h2 ▸ hh) h4 (h2 ▸ room) h3
    rw [h2] at dn
    exact ⟨r, m', L', fun dst => Calls.fn (st := st) (dst := some dst) (ty := ptrTy) (args := [.ptr p]) (fn := w.topFn) (entry := Walk.topEntry)
      (s := start st p) (rv := some (.ptr r)) (m := m') hL.topName hL.top rfl rfl rfl (ends_of h1 en), dn⟩
  obtain ⟨s1, f1, b1⟩ := signTest_ok (n := 1) (s := start st p) (j := 0) hh.wf a0 o o1
  let t1 : ExecState := { s1 with prevBlock := some "entry" }
  have m1 : t1.mem = st.mem := f1.mem
  have a1 : evalOperand t1 (reg 0) = .ptr p := frame_reg (s' := s1) f1.frame (by omega) a0
  cases h1 : nonneg c with
  | false =>
    rw [h1] at b1
    refine ⟨fun h => ?_, fun _ => old (Arrives.cond (.of_all f1.run) b1 rfl) m1 f1.globals a1⟩
    obtain ⟨x, _, h2, h3⟩ := h.root
    rw [show x = c from o3 _ h2 rfl, h1] at h3
    exact absurd (h3 rfl) nofun
  | true =>
  rw [h1] at b1
  have hp : Pos L p := fun e he hp => o3 e he hp ▸ h1
  have r1 : Arrives M A.oracle w.topFn 1 (start st p) Walk.topEntry t1 Walk.topKind := Arrives.cond (.of_all f1.run) b1 rfl
  obtain ⟨s2, f2, _, b2⟩ := leafTest_ok (n := 3) (s := t1) (m1 ▸ hh.wf) a1 (m1 ▸ o) o2
  let t2 : ExecState := { s2 with prevBlock := some "kind" }
  have m2 : t2.mem = st.mem := f2.mem.trans m1
  have a2 : evalOperand t2 (reg 0) = .ptr p := frame_reg (s' := s2) f2.frame (by omega) a1
  cases t with
  | leaf v =>
    exact ⟨fin (r1.trans (Arrives.cond (.of_all f2.run) b2 rfl)) m2 a2, fun h => absurd (hd.leaf_pos hp) h⟩
  | node k l r =>
    have hk : k ≠ 0#8 := by cases hd; assumption
    have r2 : Arrives M A.oracle w.topFn 1 t1 Walk.topKind t2 w.topNode := Arrives.cond (.of_all f2.run) (not_eq hk b2) rfl
    obtain ⟨y, cl, sy⟩ := check_call hL (check_ok hL (.node k l r)) (st := t2) (O := A.oracle) (m2 ▸ hh) hd hk 6
    have e3 : Steps M A.oracle t2 [.call (some (rn 6)) (.int .i1) w.check [(ptrTy, reg 0)] .ccc (some .zeroext)]
        (bindReg t2 (rn 6) (.bits .i1 (BitVec.ofBool y))) :=
      Steps.call (st := t2) (args := [(ptrTy, reg 0)]) (vs := [.ptr p]) (congrArg (fun x => [x]) a2) cl
    let t3 : ExecState := { bindReg t2 (rn 6) (.bits .i1 (BitVec.ofBool y)) with prevBlock := some "node" }
    have a3 : evalOperand t3 (reg 0) = .ptr p := past (t := t2) a2 (by omega)
    have b3 := eval_reg_bind t2 6 (.bits .i1 (BitVec.ofBool y))
    cases y with
    | true => exact ⟨fin ((r1.trans r2).trans (Arrives.cond e3 b3 rfl)) m2 a3, fun h => absurd (sy.1 rfl hp) h⟩
    | false => exact ⟨fun h => absurd h (sy.2 rfl), fun _ => old ((r1.trans r2).trans (Arrives.cond e3 b3 rfl)) m2 (f2.globals.trans f1.globals) a3⟩

end LeanNative.Loop.Tree.Two.Checked
