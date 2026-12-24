import LeanNative.Roadmap.Loop.WrapArgs

/-! # The fast block: a new object, filled by the kernel -/

set_option linter.unusedSimpArgs false

namespace LeanNative.Loop

open LeanNative.Backend.TargetIR LeanNative.Backend.LLVMAst
open LeanNative.LoopABI (Ptr offset Object)

-- K1 ParArgs and ParParent facts needed by the sequential wrapper.
theorem WF.same {m m' : ByteMem} (h : WF m) (e : m'.allocs = m.allocs) : WF m' :=
  ⟨fun k hk => h.sane k (e ▸ hk), e ▸ h.apart⟩

theorem ArgsRep.kept {m m' : ByteMem} {ps xs vs} (h : ArgsRep m ps xs vs)
    (hk : ∀ k ∈ m.allocs, k ∈ m'.allocs) (hb : Keeps (fun _ => True) m m') : ArgsRep m' ps xs vs := by
  induction h with
  | nil => exact .nil
  | word w v _ ih => exact .word w v ih
  | bytes b p hbo _ ih =>
    refine .bytes b p ⟨hbo.small, fun h0 => ?_, fun i hi => ?_⟩ ih
    · obtain ⟨k, h1, h2⟩ := hbo.live h0; exact ⟨k,hk k h1,h2⟩
    · obtain ⟨k,h1,h2,h3⟩ := hbo.live (by omega)
      rw [hb k h1 trivial _ ⟨by omega,by omega⟩]; exact hbo.bytes i hi

theorem ArgsRep.ptr {m : ByteMem} {ps xs vs} (h : ArgsRep m ps xs vs) {q : BitVec 64}
    (hq : q ∈ inputPtrs xs vs) : ∃ b ∈ m.allocs, In q.toNat b := by
  induction h with
  | nil => cases hq
  | word w v _ ih => exact ih hq
  | bytes b p hbo _ ih =>
    simp only [inputPtrs] at hq
    split at hq
    · exact ih hq
    · rename_i h0
      rcases List.mem_cons.mp hq with rfl | hq
      · obtain ⟨k,h1,h2,h3⟩ := hbo.live h0; exact ⟨k,h1,h2,by omega⟩
      · exact ih hq

theorem readBytes_congr {m m' : ByteMem} {n : Nat} : ∀ {p : Nat},
    (∀ a, p ≤ a → a < p + n → m'.readByte a = m.readByte a) →
    m'.readBytesAt p n = m.readBytesAt p n := by
  induction n with
  | zero => intro p _; rfl
  | succ n ih =>
    intro p h
    simp only [ByteMem.readBytesAt]
    rw [h p (Nat.le_refl _) (by omega), ih fun a h1 h2 => h a (by omega) (by omega)]

def noCalls : RunCall := fun _ _ _ _ _ _ => .inl .outOfFuel
set_option maxHeartbeats 2000000 in
theorem step_globals {i : LLVMInstr} {st st' : ExecState} (e : stepInstrBy noCalls st i = .inr st') :
    st'.globals = st.globals := by
  cases i <;>
    (simp only [stepInstrBy, noCalls, binResult, divOrRem, shiftResult, floatResult, gepResult] at e
     repeat' split at e
     all_goals first | (cases e; done) | (cases e; rfl))

theorem exec_globals {is : List LLVMInstr} : ∀ {st st' : ExecState},
    execInstrsBy noCalls st is = .inr st' → st'.globals = st.globals := by
  induction is with
  | nil => intro st st' e; cases e; rfl
  | cons i r ih =>
    intro st st' e
    simp only [execInstrsBy] at e
    split at e
    · cases e
    · rename_i h; exact (ih e).trans (step_globals h)

structure Fresh' (n : Nat) (st : ExecState) (is : List LLVMInstr) (st' : ExecState) : Prop where
  run : ∀ rc, execInstrsBy rc st is = .inr st'
  frame : Frame n st st'
  mem : st'.mem = st.mem
  globals : st'.globals = st.globals

theorem Fresh'.append {n k : Nat} {a b : List LLVMInstr} {s t u : ExecState} (h : Fresh' n s a t)
    (h' : Fresh' k t b u) (hle : n ≤ k) : Fresh' n s (a ++ b) u :=
  ⟨fun rc => by rw [execInstrs_append _ _ _ _ _ (h.run rc)]; exact h'.run rc,
    h.frame.trans h'.frame hle, h'.mem.trans h.mem, h'.globals.trans h.globals⟩

theorem Fresh'.one {n d : Nat} {i : LLVMInstr} {s : ExecState} {v : LLVMVal} (hd : n ≤ d)
    (h : ∀ rc, stepInstrBy rc s i = .inr (bindReg s (rn d) v)) :
    Fresh' n s [i] (bindReg s (rn d) v) :=
  ⟨fun rc => by simp only [execInstrsBy, h], .bind _ _ hd, rfl, rfl⟩

theorem ERuns.fresh {n : Nat} {st : ExecState} {c : ECode} {v : LLVMVal} (h : ERuns n st c v) :
    ∃ st', Fresh' n st c.is st' ∧ evalOperand st' c.op = v := by
  obtain ⟨st', h1, h2, h3, h4⟩ := h.run
  exact ⟨st', ⟨h1, h3, h4, exec_globals (h1 noCalls)⟩, h2⟩

/-- `m'` holds a new object at `q`, in a block apart from all blocks of `m`, with reference count 1,
capacity and size `n`, and the elements `b`. -/
structure New (m m' : ByteMem) (q : Ptr) (stride tag elem n : Nat) (b : ByteArray) : Prop where
  object : Object m' q stride n b
  head : Head m' q.toNat tag elem n
  block : ∃ k ∈ m'.allocs, k.base = q.toNat ∧ k.writable = true ∧ ∀ k' ∈ m.allocs, Apart k k'

/-- **What the wrapper needs of a kernel that fills a buffer**: called with arguments for `xs` in any
memory with room `need`, and `z` lent bytes, it puts `r` there. -/
def FillsBuf (A : Allocator) (M : LLVMModule) (gl : List (GlobalSym × BitVec 64)) (g : GlobalSym)
    (ps : List PTy) (xs : List Arg) (r : Res) (z : BitVec 64) (need : Nat) : Prop :=
  ∀ (st : ExecState) (us : List LLVMVal) (p : BitVec 64) (dst : RegName), WF st.mem → st.globals = gl →
    ArgsRep st.mem ps xs us → A.Room need st.mem → Lent st.mem xs us p z →
    ∃ m', Fills st.mem r p z m' ∧
      Calls M A.oracle st (some dst) ptrTy g (us ++ [.ptr p, .bits .i64 z])
        (bindReg { st with mem := m' } dst (.ptr p))

/-- The eight bytes just written. -/
theorem read_count (m : ByteMem) (a c : Nat) (hc : c < 2 ^ 64) :
    ByteMem.bytesToNat? ((m.writeBytesAt a (ByteMem.initBytes (ByteMem.natToLEBytes 8 c))).readBytesAt a 8) =
      some c := by
  have hl : (ByteMem.initBytes (ByteMem.natToLEBytes 8 c)).length = 8 := by
    rw [ByteMem.initBytes_length]; exact ByteMem.natToLEBytes_length _ _
  have := ByteMem.readBytesAt_writeBytesAt_same m a (ByteMem.initBytes (ByteMem.natToLEBytes 8 c))
  rw [hl] at this
  rw [this, ByteMem.bytesToNat?_initBytes, ByteMem.natFromLEBytes_natToLEBytes_general, Nat.mod_eq_of_lt hc]

theorem Head.congr {m m' : ByteMem} {p t e c : Nat} (h : Head m p t e c)
    (h1 : ∀ a, p ≤ a → a < p + 8 → m'.readByte a = m.readByte a)
    (h2 : ∀ a, p + 16 ≤ a → a < p + 24 → m'.readByte a = m.readByte a) : Head m' p t e c := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [readBytes_congr fun a x y => h1 a x (by omega)]; exact h.rc
  · rw [h1 _ (by omega) (by omega)]; exact h.elem
  · rw [h1 _ (by omega) (by omega)]; exact h.tag
  · rw [readBytes_congr fun a x y => h2 a x (by omega)]; exact h.cap

theorem boxE_eval {e : Exp .i64} {env : Env} {c : Nat} (h : e.eval env = BitVec.ofNat 64 c) :
    (boxE e).eval env = BitVec.ofNat 64 (2 * c + 1) := by
  show BitVec.add (BitVec.mul (e.eval env) 2#64) 1#64 = _
  rw [h]
  show BitVec.ofNat 64 c * BitVec.ofNat 64 2 + BitVec.ofNat 64 1 = _
  rw [← BitVec.ofNat_mul, ← BitVec.ofNat_add, Nat.mul_comm]

theorem step_inttoptr (rc : RunCall) (st : ExecState) (d : RegName) {o : Operand} {x : BitVec 64}
    (h : evalOperand st o = .bits .i64 x) :
    stepInstrBy rc st (.inttoptr d .i64 o 0) = .inr (bindReg st d (.ptr x)) := by
  simp only [stepInstrBy, h, ↓reduceDIte]
  have : BitVec.zeroExtend 64 x = x := BitVec.setWidth_eq x
  exact congrArg (fun y : BitVec 64 => Sum.inr (bindReg st d (.ptr y))) this

theorem Steps.fresh {M : LLVMModule} {O : Oracle} {n : Nat} {s t : ExecState} {is : List LLVMInstr}
    (h : Fresh' n s is t) : Steps M O s is t := .of_all h.run

theorem typedArgs {n k : Nat} {ops : List (LLVMType × Operand)} {st : ExecState} {z : BitVec 64}
    {s : Operand} {p : Ptr} (ho : OpsOK n ops) (hp : evalOperand st (reg k) = .ptr p) {n' : Nat}
    (os : Op n' s) (hs : evalOperand st s = .bits .i64 z) :
    (ops ++ [(ptrTy, reg k), (.int .i64, s)]).map (fun a => evalTypedOperand st a.1 a.2) =
      evals st ops ++ [.ptr p, .bits .i64 z] := by
  rw [List.map_append, ho.typed]
  have : evalTypedOperand st (.int .i64) s = .bits .i64 z := (os.typed st .i64).trans hs
  simp only [List.map_cons, List.map_nil, this]
  exact congrArg (fun v => evals st ops ++ [v, .bits .i64 z]) hp

theorem fill_ok {A : Allocator} {M : LLVMModule} {st : ExecState} {n : Nat} {vm : VMap} {env : Env}
    {ops : List (LLVMType × Operand)} {ps : List PTy} {xs : List Arg} {r : Res} {need : Nat}
    {g make : GlobalSym} {stride tag elem z c : Nat} {size count : Exp .i64}
    (hb : VBound n vm) (hv : VRel vm env st) (ho : OpsOK n ops)
    (hz : size.eval env = BitVec.ofNat 64 z) (hc : count.eval env = BitVec.ofNat 64 c)
    (hzc : z = c * stride) (hs : 0 < stride) (small : z < 2 ^ 63) (mk : Makes A make stride tag elem)
    (hr : reserved.contains make = false) (hf : M.fns.find? (fun f => f.name == make) = none)
    (room : A.Room (need + allocCost (24 + z)) st.mem) (hm : WF st.mem)
    (ha : ArgsRep st.mem ps xs (evals st ops))
    (hk : FillsBuf A M st.globals g ps xs r (BitVec.ofNat 64 z) need) :
    ∃ st' q b, r = .buf b ∧ Steps M A.oracle st (fillCode vm ops g make size count n).1 st' ∧
      Frame n st st' ∧ evalOperand st' (reg (fillCode vm ops g make size count n).2) = .ptr q ∧
      New st.mem st'.mem q stride tag elem c b ∧ WF st'.mem ∧ (∀ k ∈ st.mem.allocs, k ∈ st'.mem.allocs) ∧
      Keeps (fun _ => True) st.mem st'.mem := by
  -- the three expressions
  obtain ⟨n1, en1⟩ : ∃ n1, n1 = (lowerE vm size n).n := ⟨_, rfl⟩
  obtain ⟨n2, en2⟩ : ∃ n2, n2 = (lowerE vm count n1).n := ⟨_, rfl⟩
  obtain ⟨q, eq⟩ : ∃ q, q = (lowerE vm (boxE count) n2).n := ⟨_, rfl⟩
  have r1 := lowerE_ok size hb hv
  rw [hz] at r1
  obtain ⟨s1, f1, e1⟩ := r1.fresh
  have l1 := r1.le; have o1 := r1.op
  rw [← en1] at l1 o1
  have hv1 := hv.frame hb f1.frame
  have r2 := lowerE_ok count (hb.mono l1) hv1
  rw [hc] at r2
  obtain ⟨s2, f2, e2⟩ := r2.fresh
  have l2 := r2.le; have o2 := r2.op
  rw [← en2] at l2 o2
  have hv2 := hv1.frame (hb.mono l1) f2.frame
  have r3 := lowerE_ok (boxE count) (hb.mono (Nat.le_trans l1 l2)) hv2
  rw [boxE_eval hc] at r3
  obtain ⟨s3, f3, e3⟩ := r3.fresh
  have l3 := r3.le
  rw [← eq] at l3
  -- the capacity as an object
  let s4 := bindReg s3 (rn q) (.ptr (BitVec.ofNat 64 (2 * c + 1)))
  have f4 : Fresh' q s3 [.inttoptr (rn q) .i64 (lowerE vm (boxE count) n2).op 0] s4 :=
    .one (Nat.le_refl _) fun rc => step_inttoptr rc s3 _ e3
  have fr4 : Frame n st s4 := ((f1.append (f2.append (f3.append f4 l3) l2) l1)).frame
  have m4 : s4.mem = st.mem := ((f1.append (f2.append (f3.append f4 l3) l2) l1)).mem
  have g4 : s4.globals = st.globals := ((f1.append (f2.append (f3.append f4 l3) l2) l1)).globals
  have fr14 : Frame n1 s1 s4 := ((f2.append (f3.append f4 l3) l2)).frame
  have fr24 : Frame n2 s2 s4 := (f3.append f4 l3).frame
  -- the new object
  have hcs : stride * c = z := by rw [hzc, Nat.mul_comm]
  obtain ⟨k, m5, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10⟩ := mk.make st.mem c need hm (by omega) (by rw [hcs]; exact room)
  rw [hcs] at c5
  have hkb := base_toNat c2
  have hks := c2.2.2
  have hk0 := c2.2.1
  obtain ⟨qv, eqv⟩ : ∃ qv, qv = BitVec.ofNat 64 k.base := ⟨_, rfl⟩
  rw [← eqv] at c1 hkb
  let s5 := bindReg { s4 with mem := m5 } (rn (q + 1)) (.ptr qv)
  obtain ⟨i1, i2⟩ := intrinsic_none hr [.ptr (BitVec.ofNat 64 (2 * c + 1))]
  have st5 : Steps M A.oracle s4 [.call (some (rn (q + 1))) ptrTy make [(ptrTy, reg q)]] s5 := by
    refine Steps.call (vs := [.ptr (BitVec.ofNat 64 (2 * c + 1))]) (by decide) ?_
      (Calls.ext i1 i2 hf (v := .ptr qv) (by rw [m4]; exact c1))
    exact congrArg (· :: []) (eval_reg_bind s3 q _)
  have wf5 : WF m5 := by
    refine ⟨fun k' h => ?_, ?_⟩
    · rw [c7] at h
      rcases List.mem_cons.mp h with rfl | h
      · exact c2
      · exact hm.sane k' h
    · rw [c7]; exact List.pairwise_cons.mpr ⟨c6, hm.apart⟩
  have hkm : k ∈ m5.allocs := by rw [c7]; exact List.mem_cons_self ..
  -- the buffer in it
  let s6 := bindReg s5 (rn (q + 2)) (.ptr (offset qv 24))
  have st6 : Steps M A.oracle s5 [gep (q + 2) (reg (q + 1)) (c64 24)] s6 :=
    .one fun rc => gep_const rc s5 (q + 2) (by decide) (eval_reg_bind _ _ _)
  have fr45 : Frame (q + 1) s4 s5 := Frame.bind { s4 with mem := m5 } (.ptr qv) (Nat.le_refl _)
  have fr46 : Frame (q + 1) s4 s6 := fr45.trans (Frame.bind s5 _ (by omega)) (Nat.le_refl _)
  have hp : z ≠ 0 → (offset qv 24).toNat = k.base + 24 := fun h => by
    rw [offset, hkb, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hz64 : (BitVec.ofNat 64 z).toNat = z := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hops : evals s6 ops = evals st ops :=
    ho.frame (fr4.trans fr46 (by omega))
  have ha6 : ArgsRep s6.mem ps xs (evals st ops) :=
    ha.kept (m' := m5) (fun k' h => by rw [c7]; exact List.mem_cons_of_mem _ h) c9
  obtain ⟨m7, ⟨d1, d2, b, d3, d4, d5⟩, d6⟩ := hk s6 (evals st ops) (offset qv 24) (rn (q + 3)) wf5 g4 ha6 c10
    fun h => by
      rw [hz64] at h ⊢
      refine ⟨k, hkm, c4, by rw [hp h]; omega, by rw [hp h]; omega, fun p' h' h2 => ?_⟩
      obtain ⟨k', h3, h4⟩ := ha.ptr h'
      exact (c6 k' h3).not_in h2 h4
  rw [hz64] at d2 d4
  let s7 := bindReg { s6 with mem := m7 } (rn (q + 3)) (.ptr (offset qv 24))
  have st7 : Steps M A.oracle s6
      [.call (some (rn (q + 3))) ptrTy g (ops ++ [(ptrTy, reg (q + 2)), (.int .i64, (lowerE vm size n).op)])] s7 := by
    refine Steps.call (by decide) ?_ d6
    rw [typedArgs (n := n) (z := BitVec.ofNat 64 z) ho (eval_reg_bind _ _ _) o1, hops]
    exact (o1.eval (fr14.trans fr46 (by omega))).trans e1
  -- the size
  have fr57 : Frame (q + 2) s5 s7 := (Frame.bind s5 (.ptr (offset qv 24)) (Nat.le_refl _)).trans
    (Frame.bind { s6 with mem := m7 } (.ptr (offset qv 24)) (by omega)) (Nat.le_refl _)
  have hq7 : evalOperand s7 (reg (q + 1)) = .ptr qv :=
    ((Op.reg (n := q + 2) (q + 1) (by omega)).eval fr57).trans (eval_reg_bind _ _ _)
  let s8 := bindReg s7 (rn (q + 4)) (.ptr (offset qv 8))
  have st8 : Steps M A.oracle s7 [gep (q + 4) (reg (q + 1)) (c64 8)] s8 :=
    .one fun rc => gep_const rc s7 (q + 4) (by decide) hq7
  have fr58 : Frame (q + 2) s5 s8 := fr57.trans (Frame.bind s7 _ (by omega)) (Nat.le_refl _)
  have fr48 : Frame (q + 1) s4 s8 := fr45.trans fr58 (by omega)
  have ho8 : (offset qv 8).toNat = k.base + 8 := by
    rw [offset, hkb, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have wf7 : WF m7 := wf5.same d1
  have hkm7 : k ∈ m7.allocs := by rw [show m7.allocs = m5.allocs from d1]; exact hkm
  have hcl : c < 2 ^ 64 := by have := Nat.le_mul_of_pos_right c hs; omega
  have hc64 : (BitVec.ofNat 64 c).toNat = c := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hcl]
  let bs := ByteMem.initBytes (ByteMem.natToLEBytes 8 c)
  let m9 := m7.writeBytesAt (k.base + 8) bs
  let s9 : ExecState := { s8 with mem := m9 }
  have st9 : Steps M A.oracle s8 [.store false (.int .i64) (lowerE vm count n1).op (reg (q + 4)) 1] s9 := by
    refine .one fun rc => ?_
    have := step_store rc s8 .i64 (p := reg (q + 4)) (a := offset qv 8) (eval_reg_bind _ _ _) o2
      (v := BitVec.ofNat 64 c) ((o2.eval (fr24.trans fr48 (by omega))).trans e2)
      (access_ok wf7 hkm7 (n := 8) (by decide) (by omega) (by omega) true fun _ => c4)
    rw [this, ho8]
    show Sum.inr { s8 with mem := m7.writeBytesAt (k.base + 8) (ByteMem.initBytes (ByteMem.natToLEBytes 8 (BitVec.ofNat 64 c).toNat)) } = _
    rw [hc64]
  have hbl : bs.length = 8 := by
    rw [ByteMem.initBytes_length]; exact ByteMem.natToLEBytes_length _ _
  have out9 : ∀ a, a < k.base + 8 ∨ k.base + 16 ≤ a → m9.readByte a = m7.readByte a := fun a h =>
    readByte_writeBytes_outside _ _ _ _ (by rw [hbl]; omega)
  have a9 : m9.allocs = k :: st.mem.allocs := (writeBytes_allocs _ _ _).1.trans (d1.trans c7)
  have old : Keeps (fun _ => True) st.mem m9 := fun k' h _ a ha' => by
    have hn := fun h' => (c6 k' h).not_in h' ha'
    have hn' : ¬ (k.base ≤ a ∧ a < k.base + k.size) := hn
    refine (out9 a (by omega)).trans ((d2 k' ?_ a ha' fun h2 => ?_).trans (c9 k' h trivial a ha'))
    · show k' ∈ m5.allocs
      rw [c7]; exact List.mem_cons_of_mem _ h
    · have := hp (by omega); omega
  have hd : ∀ a, k.base ≤ a → a < k.base + 24 → a < k.base + 8 ∨ k.base + 16 ≤ a →
      m9.readByte a = m5.readByte a := fun a h1 h2 h3 =>
    (out9 a h3).trans (d2 k hkm a ⟨h1, by omega⟩ fun h4 => by have := hp (by omega); omega)
  refine ⟨s9, qv, b, d3, ?_, fr4.trans fr48 (by omega), ?_, ⟨⟨?_, by rw [hkb]; exact c3, ?_, hs, by omega, fun i hi => ?_⟩, ?_, ?_⟩,
    wf7.same (writeBytes_allocs _ _ _).1, fun k' h => ?_, old⟩
  · unfold fillCode
    simp only [← en1, ← en2, ← eq]
    refine (Steps.fresh f1).append ((Steps.fresh f2).append ((Steps.fresh f3).append ?_))
    exact (Steps.fresh f4).append (st5.append (st6.append (st7.append (st8.append st9))))
  · unfold fillCode
    simp only [← en1, ← en2, ← eq]
    exact ((Op.reg (n := q + 2) (q + 1) (by omega)).eval fr58).trans (eval_reg_bind _ _ _)
  · exact ⟨k, by rw [show s9.mem.allocs = _ from a9]; exact List.mem_cons_self .., hkb.symm, by omega⟩
  · rw [hkb]; exact read_count m7 (k.base + 8) c hcl
  · have h1 := hp (by omega)
    have h2 := d5 i hi
    rw [h1] at h2
    rw [hkb]; exact (out9 _ (by omega)).trans h2
  · rw [hkb]
    exact c8.congr (fun a h1 h2 => hd a h1 (by omega) (by omega)) fun a h1 h2 => hd a (by omega) h2 (by omega)
  · exact ⟨k, by rw [show s9.mem.allocs = _ from a9]; exact List.mem_cons_self .., hkb.symm, c4, c6⟩
  · rw [show s9.mem.allocs = _ from a9]; exact List.mem_cons_of_mem _ h

end LeanNative.Loop
