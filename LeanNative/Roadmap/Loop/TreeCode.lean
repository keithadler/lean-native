import LeanNative.Roadmap.Loop.TreeDesc
import LeanNative.Roadmap.Loop.TreeHeap
import LeanNative.Roadmap.Loop.WrapFill
import LeanNative.Roadmap.Loop.CheckCall

/-! # The pieces of code of `TreeDesc.lean` -/

set_option linter.unusedSimpArgs false

namespace LeanNative.Loop.Tree.Two.Checked

open LeanNative.Backend.TargetIR LeanNative.Backend.LLVMAst
open LeanNative.LoopABI (Ptr offset)

variable {M : LLVMModule} {O : Oracle}

theorem offset_zero (p : Ptr) : offset p 0 = p := by simp [LoopABI.offset]

/-! ## Reading -/

theorem leafTest_ok {s : ExecState} {n j : Nat} {p sz fs} {k : BitVec 8} (hm : WF s.mem) (h : evalOperand s (reg j) = .ptr p)
    (hc : Obj s.mem p sz fs) (hf : (7, .int .i8, .bits .i8 k) ∈ fs) :
    ∃ s', Fresh' n s (leafTest n j) s' ∧ evalOperand s' (reg (n + 1)) = .bits .i8 k ∧
      evalOperand s' (reg (n + 2)) = .bits .i1 (BitVec.ofBool (k == 0#8)) := by
  obtain ⟨s1, f1, _, a2⟩ := field_ok (n := n) hm h hc hf (show 7 < 2 ^ 63 by decide)
  exact ⟨_, f1.append (.one (Nat.le_refl _) fun rc => step_icmp rc s1 _ .eq .i8 a2 rfl) (by omega), past a2 (by omega), eval_reg_bind _ _ _⟩

/-- Load the count and compare it. -/
theorem countTest_ok {s : ExecState} {n j : Nat} {p sz fs} {c : BitVec 32} (hm : WF s.mem) (h : evalOperand s (reg j) = .ptr p)
    (hc : Obj s.mem p sz fs) (hf : (0, .int .i32, .bits .i32 c) ∈ fs) (op : CmpOp) {o : Operand} {x : BitVec 32}
    (ho : ∀ s, evalOperand s o = .bits .i32 x) :
    ∃ s', Fresh' n s [.load (rn n) false (.int .i32) (reg j) 1, .icmp (rn (n + 1)) (cmpPred op) (.int .i32) (reg n) o] s' ∧
      evalOperand s' (reg (n + 1)) = .bits .i1 (BitVec.ofBool (op.eval c x)) := by
  obtain ⟨f1, f2, f3⟩ := hc.fld _ hf
  have acc := hc.acc hm f2 f1 false
  rw [offset_zero] at acc f3
  let s1 := bindReg s (rn n) (.bits .i32 c)
  have c1 : ∀ rc, stepInstrBy rc s (.load (rn n) false (.int .i32) (reg j) 1) = .inr s1 := fun rc => by
    rw [step_loadT rc s _ (.int .i32) h acc]; exact congrArg (fun v => Sum.inr (bindReg s (rn n) v)) f3
  exact ⟨_, (Fresh'.one (Nat.le_refl _) c1).append
    (.one (Nat.le_refl _) fun rc => step_icmp rc s1 _ op .i32 (eval_reg_bind _ _ _) (ho _)) (by omega), eval_reg_bind _ _ _⟩

theorem oneTest_ok {s : ExecState} {n j : Nat} {p sz fs} {c : BitVec 32} (hm : WF s.mem) (h : evalOperand s (reg j) = .ptr p)
    (hc : Obj s.mem p sz fs) (hf : (0, .int .i32, .bits .i32 c) ∈ fs) :
    ∃ s', Fresh' n s (oneTest n j) s' ∧ evalOperand s' (reg (n + 1)) = .bits .i1 (BitVec.ofBool (c == 1#32)) :=
  countTest_ok hm h hc hf .eq fun _ => rfl

theorem signTest_ok {s : ExecState} {n j : Nat} {p sz fs} {c : BitVec 32} (hm : WF s.mem) (h : evalOperand s (reg j) = .ptr p)
    (hc : Obj s.mem p sz fs) (hf : (0, .int .i32, .bits .i32 c) ∈ fs) :
    ∃ s', Fresh' n s (signTest n j) s' ∧ evalOperand s' (reg (n + 1)) = .bits .i1 (BitVec.ofBool (nonneg c)) :=
  countTest_ok hm h hc hf .ult fun _ => rfl

/-! ## The data -/

/-- What a list of expressions computes. -/
def evalL (es : List (Exp .i32)) (v : BitVec 32) : BitVec 32 := es.foldl (fun v e => e.eval (Env.set [] (.i32, 0) v)) v

def Walk.g (w : Walk) (v : BitVec 32) : BitVec 32 := evalL w.data v

theorem chain_ok (es : List (Exp .i32)) : ∀ {o : Operand} {n : Nat} {s : ExecState} {v : BitVec 32},
    Op n o → evalOperand s o = .bits .i32 v → ERuns n s (chain es o n) (.bits .i32 (evalL es v)) := by
  induction es with
  | nil => intro o n s v ho h; exact ⟨⟨s, fun _ => rfl, h, .refl _ _, rfl⟩, Nat.le_refl _, ho⟩
  | cons e es ih =>
    intro o n s v ho h
    have hc := lowerE_ok e (vm := one1 o) ((zero_bound n).set (.i32, 0) (ho.int _))
      ((zero_rel s).set (.i32, 0) (b := v) h)
    exact hc.append (d := chain es _ _) (fun s1 _ e1 => ih hc.op e1) rfl rfl rfl

/-- Where the registers of the code end. -/
theorem code_le (w : Walk) (n : Nat) : n + 2 ≤ (w.code n).n :=
  (chain_ok w.data (o := reg (n + 1)) (n := n + 2) (s := bindReg {} (rn (n + 1)) (.bits .i32 0#32)) (.reg _ (by omega)) (eval_reg_bind _ _ _)).le

/-! ## Writing -/

/-- Code that writes into the object at `p` and into no other block. -/
structure Writes (M : LLVMModule) (O : Oracle) (n : Nat) (s : ExecState) (is : List LLVMInstr) (s' : ExecState) (p : Ptr) : Prop where
  steps : Steps M O s is s'
  frame : Frame n s s'
  touch : Touch [p] s.mem s'.mem
  allocs : s'.mem.allocs = s.mem.allocs
  next : s'.mem.nextAlloc = s.mem.nextAlloc

theorem Writes.append {n k s t u is js p} (h : Writes M O n s is t p) (h' : Writes M O k t js u p) (hle : n ≤ k) :
    Writes M O n s (is ++ js) u p :=
  ⟨h.steps.append h'.steps, h.frame.trans h'.frame hle, h.touch.trans h'.touch (fun _ => id) (fun _ => id),
    h'.allocs.trans h.allocs, h'.next.trans h.next⟩

theorem Touch.refl (X : List Ptr) (m : ByteMem) : Touch X m m := ⟨fun _ h => h, fun _ _ _ _ _ => rfl⟩

theorem Writes.of_fresh {n s is s'} (p : Ptr) (h : Fresh' n s is s') : Writes M O n s is s' p :=
  ⟨.of_all h.run, h.frame, h.mem ▸ Touch.refl _ _, by rw [h.mem], by rw [h.mem]⟩

theorem Writes.wf {n s is s' p} (h : Writes M O n s is s' p) (hm : WF s.mem) : WF s'.mem := hm.same h.allocs

/-- Write one field. -/
theorem store_hdr {s : ExecState} {p sz fs i t v} {o a : Operand} {n : Nat} (hm : WF s.mem) (hc : Obj s.mem p sz fs) (ha : evalOperand s a = .ptr (offset p i))
    (hv : evalTypedOperand s t o = v) (hu : Fit t v) (h0 : 0 < t.byteSize) (hi : i + t.byteSize ≤ sz) {gs : List Field}
    (hg : ∀ g ∈ gs, g = (i, t, v) ∨ g ∈ fs ∧ (g.1 + g.2.1.byteSize ≤ i ∨ i + t.byteSize ≤ g.1)) :
    ∃ s', Writes M O n s [.store false t o a 1] s' p ∧ Obj s'.mem p sz gs ∧ (i + t.byteSize ≤ 4 ∨ 8 ≤ i → Hdr s.mem s'.mem) := by
  have al := store_allocs s.mem (offset p i) t v
  refine ⟨{ s with mem := storeTypedVal s.mem (offset p i) t v }, ⟨.one fun rc => ?_, .refl _ _, hc.touch hm hu h0 hi, al.1, al.2⟩,
    hc.set hm hu h0 hi hg, hc.hdr hm hu h0 hi⟩
  rw [step_storeT rc s t ha (hc.acc hm h0 hi true), hv]

theorem put_hdr {s : ExecState} {n j : Nat} {p sz fs i t v} {o : Operand} (hm : WF s.mem) (h : evalOperand s (reg j) = .ptr p)
    (hc : Obj s.mem p sz fs) (hv : ∀ s', Frame n s s' → evalTypedOperand s' t o = v) (hu : Fit t v) (hs : i < 2 ^ 63)
    (h0 : 0 < t.byteSize) (hi : i + t.byteSize ≤ sz) {gs : List Field}
    (hg : ∀ g ∈ gs, g = (i, t, v) ∨ g ∈ fs ∧ (g.1 + g.2.1.byteSize ≤ i ∨ i + t.byteSize ≤ g.1)) :
    ∃ s', Writes M O n s (put n j i t o) s' p ∧ Obj s'.mem p sz gs ∧ (i + t.byteSize ≤ 4 ∨ 8 ≤ i → Hdr s.mem s'.mem) := by
  have f1 : Fresh' n s [gep n (reg j) (c64 i)] (bindReg s (rn n) (.ptr (offset p i))) := .one (Nat.le_refl _) fun rc => gep_const rc s n hs h
  obtain ⟨s', w, ob⟩ := store_hdr (M := M) (O := O) (n := n) (s := bindReg s (rn n) (.ptr (offset p i))) hm hc (eval_reg_bind _ _ _) (hv _ f1.frame) hu h0 hi hg
  exact ⟨s', (Writes.of_fresh p f1).append w (Nat.le_refl _), ob⟩

theorem put_ok {s : ExecState} {n j : Nat} {p sz fs i t v} {o : Operand} (hm : WF s.mem) (h : evalOperand s (reg j) = .ptr p)
    (hc : Obj s.mem p sz fs) (hv : ∀ s', Frame n s s' → evalTypedOperand s' t o = v) (hu : Fit t v) (hs : i < 2 ^ 63)
    (h0 : 0 < t.byteSize) (hi : i + t.byteSize ≤ sz) {gs : List Field}
    (hg : ∀ g ∈ gs, g = (i, t, v) ∨ g ∈ fs ∧ (g.1 + g.2.1.byteSize ≤ i ∨ i + t.byteSize ≤ g.1)) :
    ∃ s', Writes M O n s (put n j i t o) s' p ∧ Obj s'.mem p sz gs := by
  obtain ⟨s', w, ob, _⟩ := put_hdr (M := M) (O := O) hm h hc hv hu hs h0 hi hg
  exact ⟨s', w, ob⟩

theorem rewrite_ok (w : Walk) {s : ExecState} {n j : Nat} {p : Ptr} {c v : BitVec 32} (hm : WF s.mem)
    (hc : LeafC s.mem p c v) (h1 : evalOperand s (reg j) = .ptr p) :
    ∃ s', Writes M O n s (w.rewrite n j) s' p ∧ LeafC s'.mem p c (w.g v) ∧ Hdr s.mem s'.mem := by
  obtain ⟨s1, f1, a1, a2⟩ := field_ok (n := n) hm h1 hc (f := (8, .int .i32, .bits .i32 v)) (by simp) (show 8 < 2 ^ 63 by decide)
  have er := chain_ok w.data (n := n + 2) (.reg _ (by omega)) a2
  obtain ⟨s2, f2, b2⟩ := er.fresh
  have g := f1.append f2 (by omega)
  obtain ⟨s3, w3, o3, z3⟩ := store_hdr (M := M) (O := O) (n := n + 2) (s := s2) (i := 8) (g.mem ▸ hm) (g.mem ▸ hc) (frame_reg f2.frame (by omega) a1)
    ((er.op.typed s2 .i32).trans b2) (.int .i32 _) (by decide) (by decide)
    (gs := [(0, .int .i32, .bits .i32 c), (6, .int .i8, .bits .i8 0#8), (7, .int .i8, .bits .i8 0#8), (8, .int .i32, .bits .i32 (w.g v))]) (fun g hg => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
      rcases hg with rfl | rfl | rfl | rfl <;> simp [LLVMType.byteSize, IntWidth.byteSize]; rfl)
  exact ⟨s3, (Writes.of_fresh p f1).append ((Writes.of_fresh p f2).append w3 (Nat.le_refl _)) (by omega), o3, g.mem ▸ z3 (.inr (by decide))⟩

/-! ## A new object -/

theorem count_one {m : ByteMem} {p : Ptr} (h : ByteMem.bytesToNat? (m.readBytesAt p.toNat 4) = some 1) :
    loadVal m p (.int .i32) = .bits .i32 1#32 := by
  have hl : (m.readBytesAt p.toNat 4).take 4 = m.readBytesAt p.toNat 4 := rfl
  simp [loadVal, deserializeVal, deserializeValAux, LLVMType.byteSize, IntWidth.byteSize, ByteMem.bytesToBv?, hl, h, IntWidth.bits]

/-- **What is used of `mkBytes`**: `Makes`, for the capacity 0. -/
theorem make_ok {A : Allocator} (mk : Makes A mkBytes 1 248 1) (hf : fnOf M mkBytes = none) {s : ExecState} {n R : Nat} (hm : WF s.mem)
    (room : A.Room (R + 56) s.mem) :
    ∃ s' q, Steps M A.oracle s (make n) s' ∧ Frame n s s' ∧ evalOperand s' (reg (n + 1)) = .ptr q ∧ ¬ Live s.mem q ∧
      Touch [] s.mem s'.mem ∧ WF s'.mem ∧ A.Room R s'.mem ∧ Obj s'.mem q 24 [(0, .int .i32, .bits .i32 1#32)] := by
  let s1 := bindReg s (rn n) (.ptr 1#64)
  have f1 : Fresh' n s [.inttoptr (rn n) .i64 (c64 1) 0] s1 := .one (Nat.le_refl _) fun rc => step_inttoptr rc s _ rfl
  obtain ⟨k, m2, c1, c2, _, c4, c5, c6, c7, c8, c9, c10⟩ := mk.make s.mem 0 R hm (by decide) room
  obtain ⟨q, eq⟩ : ∃ q, q = BitVec.ofNat 64 k.base := ⟨_, rfl⟩
  have hb := base_toNat c2
  rw [← eq] at c1 hb
  obtain ⟨i1, i2⟩ := intrinsic_none (show reserved.contains mkBytes = false by decide) [.ptr 1#64]
  have st : Steps M A.oracle s1 [.call (some (rn (n + 1))) ptrTy mkBytes [(ptrTy, reg n)]] (bindReg { s1 with mem := m2 } (rn (n + 1)) (.ptr q)) :=
    Steps.call (vs := [.ptr 1#64]) (congrArg (· :: []) (eval_reg_bind s n _)) (Calls.ext i1 i2 hf (v := .ptr q) c1)
  refine ⟨_, q, (Steps.of_all f1.run).append st, f1.frame.trans (Frame.bind { s1 with mem := m2 } _ (by omega)) (Nat.le_refl _),
    eval_reg_bind _ _ _, ?_, ⟨fun k' h => by show k' ∈ m2.allocs; rw [c7]; exact List.mem_cons_of_mem _ h, fun k' h _ a ha => c9 k' h trivial a ha⟩, ?_, c10, ?_⟩
  · rintro ⟨k', h1, h2⟩
    have := c6 k' h1
    have h3 := (hm.sane k' h1).1
    have h4 := c2.1
    unfold Apart at this; omega
  · refine ⟨fun k' h => ?_, ?_⟩
    · rcases List.mem_cons.mp (c7 ▸ h) with rfl | h
      · exact c2
      · exact hm.sane k' h
    · show m2.allocs.Pairwise Apart
      rw [c7]; exact List.pairwise_cons.mpr ⟨c6, hm.apart⟩
  · refine ⟨⟨k, by show k ∈ m2.allocs; rw [c7]; exact List.mem_cons_self .., hb.symm, c5, c4⟩, fun f hf => ?_⟩
    obtain rfl := List.mem_singleton.mp hf
    refine ⟨by decide, by decide, ?_⟩
    show loadVal m2 (offset q 0) _ = _
    rw [offset_zero]
    exact count_one (hb ▸ c8.rc)

theorem _root_.LeanNative.Loop.Tree.Two.Obj.sub {m p sz fs gs} (h : Obj m p sz fs) (hg : ∀ g ∈ gs, g ∈ fs) : Obj m p sz gs := ⟨h.live, fun g h' => h.fld g (hg g h')⟩

theorem Obj.less {m p sz sz' fs} (h : Obj m p sz fs) (hs : sz' ≤ sz) (hf : ∀ f ∈ fs, f.1 + f.2.1.byteSize ≤ sz') : Obj m p sz' fs := by
  obtain ⟨k, k1, k2, k3, k4⟩ := h.live
  exact ⟨⟨k, k1, k2, by omega, k4⟩, fun f h' => ⟨hf f h', (h.fld f h').2⟩⟩

end LeanNative.Loop.Tree.Two.Checked
