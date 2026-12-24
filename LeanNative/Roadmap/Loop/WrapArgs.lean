import LeanNative.Roadmap.Loop.WrapRuntime

/-! # The entry block: from objects to the arguments of a kernel -/

set_option linter.unusedSimpArgs false

namespace LeanNative.Loop

open LeanNative.Backend.TargetIR LeanNative.Backend.LLVMAst
open LeanNative.LoopABI (Ptr offset Object)
open LeanNative.Loop.Walsh (slots)

/-- `vs` are the values with which Lean code calls the wrapper, and they stand for the kernel arguments
`xs`: a word for itself, extended; a pointer to a `ByteArray` for its bytes; a pointer to an
`Array UInt32` for its slots. -/
inductive ObjRep (m : ByteMem) : List PKind → List Arg → List LLVMVal → Prop where
  | nil : ObjRep m [] [] []
  | word (w to : IntWidth) (v : BitVec w.bits) {ps xs vs} (h : ObjRep m ps xs vs) :
      ObjRep m (.word w to :: ps) (.word to (v.setWidth to.bits) :: xs) (.bits w v :: vs)
  | bytes (o : Bool) (b : ByteArray) (p : Ptr) {ps xs vs} (ho : Object m p 1 b.size b)
      (h : ObjRep m ps xs vs) : ObjRep m (.bytes o :: ps) (.bytes b :: xs) (.ptr p :: vs)
  | words (o : Bool) (a : Array UInt32) (p : Ptr) {ps xs vs} (ho : Object m p 8 a.size (slots a))
      (h : ObjRep m ps xs vs) : ObjRep m (.words o :: ps) (.bytes (slots a) :: xs) (.ptr p :: vs)

theorem ObjRep.length {m ps xs vs} (h : ObjRep m ps xs vs) : vs.length = ps.length := by
  induction h <;> simp_all

/-- The values `vs` are in the registers from `j` on. -/
def Regs (st : ExecState) (j : Nat) (vs : List LLVMVal) : Prop :=
  ∀ i v, vs[i]? = some v → evalOperand st (reg (j + i)) = v

theorem Regs.head {st j v vs} (h : Regs st j (v :: vs)) : evalOperand st (reg j) = v := h 0 v rfl

theorem Regs.tail {st j v vs} (h : Regs st j (v :: vs)) : Regs st (j + 1) vs := fun i u hu => by
  have := h (i + 1) u (by simpa using hu)
  rwa [show j + (i + 1) = j + 1 + i from by omega] at this

theorem Regs.frame {st st' : ExecState} {j n vs} (h : Regs st j vs) (hf : Frame n st st')
    (hn : j + vs.length ≤ n) : Regs st' j vs := fun i v hv => by
  have hi : i < vs.length := by
    obtain ⟨hi, _⟩ := List.getElem?_eq_some_iff.mp hv; exact hi
  exact ((Op.reg (n := n) (j + i) (by omega)).eval hf).trans (h i v hv)

theorem bind_regs {ps : List PKind} : ∀ {vs : List LLVMVal} {j : Nat} {st : ExecState},
    vs.length = ps.length → ∃ st', bindArgs st (wrapParams j ps) vs = some st' ∧
      st'.mem = st.mem ∧ st'.globals = st.globals ∧ Frame j st st' ∧ Regs st' j vs := by
  induction ps with
  | nil =>
    intro vs j st h
    obtain rfl : vs = [] := by cases vs <;> simp_all
    exact ⟨st, rfl, rfl, rfl, .refl _ _, fun i v h => by simp at h⟩
  | cons p ps ih =>
    intro vs j st h
    cases vs with
    | nil => simp at h
    | cons v vs =>
      obtain ⟨st', h1, h2, h2', h3, h4⟩ := ih (vs := vs) (j := j + 1) (st := bindReg st (rn j) v)
        (by simpa using h)
      refine ⟨st', h1, h2, h2', (Frame.bind st v (Nat.le_refl j)).trans h3 (by omega), fun i u hu => ?_⟩
      cases i with
      | zero =>
        obtain rfl : v = u := by simpa using hu
        exact ((Op.reg (n := j + 1) j (by omega)).eval h3).trans (eval_reg_bind _ _ _)
      | succ i =>
        have := h4 i u (by simpa using hu)
        rwa [show j + 1 + i = j + (i + 1) from by omega] at this

/-! ## Reading an array argument -/

theorem offset_toNat {m : ByteMem} {p : Ptr} {s n : Nat} {b : ByteArray} (o : Object m p s n b)
    (hm : WF m) {i : Nat} (hi : i < 24) : (offset p i).toNat = p.toNat + i := by
  have := o.end_le hm
  rw [offset, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]

theorem gep_const (rc : RunCall) (st : ExecState) (d : Nat) {o : Operand} {p : Ptr} {i : Nat}
    (hi : i < 2 ^ 63) (hp : evalOperand st o = .ptr p) :
    stepInstrBy rc st (gep d o (c64 i)) = .inr (bindReg st (rn d) (.ptr (offset p i))) := by
  have e : (BitVec.ofNat 64 i).toNat = i := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have := step_gep rc st d (o := c64 i) (v := BitVec.ofNat 64 i) hp rfl (by rw [e]; exact hi)
  rw [e] at this; exact this

theorem view_ok {st : ExecState} {j n : Nat} {p : Ptr} {s c : Nat} {b : ByteArray} (hm : WF st.mem)
    (o : Object st.mem p s c b) (hj : j < n) (hp : evalOperand st (reg j) = .ptr p) :
    ∃ st', (∀ rc, execInstrsBy rc st [gep n (reg j) (c64 8),
        .load (rn (n + 1)) false (.int .i64) (reg n) 1, gep (n + 2) (reg j) (c64 24)] = .inr st') ∧
      st'.mem = st.mem ∧ Frame n st st' ∧
      evalOperand st' (reg (n + 1)) = .bits .i64 (BitVec.ofNat 64 c) ∧
      evalOperand st' (reg (n + 2)) = .ptr (offset p 24) := by
  let s1 := bindReg st (rn n) (.ptr (offset p 8))
  let s2 := bindReg s1 (rn (n + 1)) (.bits .i64 (BitVec.ofNat 64 c))
  let s3 := bindReg s2 (rn (n + 2)) (.ptr (offset p 24))
  have h1 : ∀ rc, stepInstrBy rc st (gep n (reg j) (c64 8)) = .inr s1 := fun rc =>
    gep_const rc st n (by decide) hp
  have ho := offset_toNat o hm (i := 8) (by decide)
  have h2 : ∀ rc, stepInstrBy rc s1 (.load (rn (n + 1)) false (.int .i64) (reg n) 1) = .inr s2 := fun rc => by
    obtain ⟨k, hk, hb, hs⟩ := o.live
    refine step_load rc s1 (n + 1) .i64 (eval_reg_bind _ _ _) ?_ (x := c) ?_
    · exact access_ok hm hk (n := 8) (by decide) (by omega) (by omega) false (fun h => by cases h)
    · rw [ho]; exact o.header
  have f1 : Frame n st s1 := .bind _ _ (Nat.le_refl _)
  have f2 : Frame n st s2 := f1.trans (.bind _ _ (Nat.le_succ n)) (Nat.le_refl _)
  have h3 : ∀ rc, stepInstrBy rc s2 (gep (n + 2) (reg j) (c64 24)) = .inr s3 := fun rc =>
    gep_const rc s2 (n + 2) (by decide) (((Op.reg (n := n) j hj).eval f2).trans hp)
  refine ⟨s3, fun rc => ?_, rfl, f2.trans (.bind _ _ (by omega)) (Nat.le_refl _), ?_,
    eval_reg_bind _ _ _⟩
  · simp only [execInstrsBy, h1, h2, h3]
  · exact (eval_reg_bind_ne _ _ (by omega)).trans (eval_reg_bind _ _ _)

/-! ## All arguments -/

/-- The operands exist below `n` and can be read at their type. -/
def OpsOK (n : Nat) (ops : List (LLVMType × Operand)) : Prop :=
  ∀ o ∈ ops, Op n o.2 ∧ ∀ st, evalTypedOperand st o.1 o.2 = evalOperand st o.2

def evals (st : ExecState) (ops : List (LLVMType × Operand)) : List LLVMVal :=
  ops.map fun o => evalOperand st o.2

theorem OpsOK.mono {n m ops} (h : OpsOK n ops) (hle : n ≤ m) : OpsOK m ops :=
  fun o ho => ⟨(h o ho).1.mono hle, (h o ho).2⟩

theorem OpsOK.frame {n ops} (h : OpsOK n ops) {st st' : ExecState} (hf : Frame n st st') :
    evals st' ops = evals st ops :=
  List.map_congr_left fun o ho => (h o ho).1.eval hf

theorem OpsOK.typed {n ops} (h : OpsOK n ops) (st : ExecState) :
    ops.map (fun o => evalTypedOperand st o.1 o.2) = evals st ops :=
  List.map_congr_left fun o ho => (h o ho).2 st

theorem OpsOK.cons {n ops o} (h : Op n o.2 ∧ ∀ st, evalTypedOperand st o.1 o.2 = evalOperand st o.2)
    (h' : OpsOK n ops) : OpsOK n (o :: ops) := fun x hx => by
  rcases List.mem_cons.mp hx with rfl | hx
  · exact h
  · exact h' x hx

theorem okPtr {n i : Nat} (h : i < n) : Op n ((ptrTy, reg i) : LLVMType × Operand).2 ∧
    ∀ st, evalTypedOperand st ptrTy (reg i) = evalOperand st (reg i) := ⟨.reg i h, fun _ => rfl⟩

theorem okInt {n : Nat} {o : Operand} (w : IntWidth) (h : Op n o) :
    Op n ((LLVMType.int w, o) : LLVMType × Operand).2 ∧
    ∀ st, evalTypedOperand st (.int w) o = evalOperand st o := ⟨h, fun st => h.typed st w⟩

/-- Every array among the arguments has less than `2^63` bytes. -/
def Small (xs : List Arg) : Prop := ∀ b, Arg.bytes b ∈ xs → b.size < 2 ^ 63

theorem args_ok {m : ByteMem} {ps : List PKind} {xs : List Arg} {vs : List LLVMVal}
    (h : ObjRep m ps xs vs) (hm : WF m) : ∀ {j n : Nat} {vm : VMap} {env : Env} {st : ExecState},
    j + ps.length ≤ n → VBound n vm → VRel vm env st → st.mem = m → Regs st j vs →
    ∃ st', (∀ rc, execInstrsBy rc st (argCode j ps vm n).is = .inr st') ∧ st'.mem = st.mem ∧
      Frame n st st' ∧ n ≤ (argCode j ps vm n).n ∧ VBound (argCode j ps vm n).n (argCode j ps vm n).vm ∧
      VRel (argCode j ps vm n).vm (initVars j (ps.map PKind.pty) xs env).1 st' ∧
      OpsOK (argCode j ps vm n).n (argCode j ps vm n).ops ∧
      (Small xs → ArgsRep m (ps.map PKind.pty) xs (evals st' (argCode j ps vm n).ops)) := by
  induction h with
  | nil =>
    intro j n vm env st _ hb hv _ _
    exact ⟨st, fun _ => rfl, rfl, .refl _ _, Nat.le_refl _, hb, hv, (fun _ h => nomatch h), fun _ => ArgsRep.nil⟩
  | @word w to v ps xs vs h ih =>
    intro j n vm env st hn hb hv he hr
    simp only [List.length_cons] at hn
    have hc := lowerConv_ok false w to (.reg (n := n) j (by omega)) hr.head
    obtain ⟨⟨s1, r1, e1, f1, m1⟩, l1, o1⟩ := hc
    obtain ⟨st', a1, a2, a3, a4, a5, a6, a7, a8⟩ := ih (j := j + 1)
      (n := (lowerConv false w to (reg j) n).n)
      (vm := vm.set (.int to, j) (lowerConv false w to (reg j) n).op)
      (env := env.set (.int to, j) (v.setWidth to.bits)) (st := s1) (by omega)
      ((hb.mono l1).set (.int to, j) (o1.int to)) ((hv.frame hb f1).set (.int to, j) e1) (m1.trans he)
      (hr.tail.frame f1 (by have := h.length; omega))
    have hi : initVars j (.word to :: ps.map PKind.pty) (.word to (v.setWidth to.bits) :: xs) env =
        initVars (j + 1) (ps.map PKind.pty) xs (env.set (.int to, j) (v.setWidth to.bits)) :=
      dite_eq_left rfl
    refine ⟨st', fun rc => ?_, a2.trans m1, f1.trans a3 l1, Nat.le_trans l1 a4, a5, ?_,
      .cons (okInt to (o1.mono a4)) a7, fun hs => ?_⟩
    · simp only [argCode]; rw [execInstrs_append _ _ _ _ _ (r1 rc)]; exact a1 rc
    · simp only [List.map_cons, PKind.pty]; rw [hi]; exact a6
    · have e : evalOperand st' (lowerConv false w to (reg j) n).op = .bits to (v.setWidth to.bits) :=
        (o1.eval a3).trans e1
      simp only [argCode, evals, List.map_cons, PKind.pty]; rw [e]
      exact .word to _ (a8 fun b hb => hs b (List.mem_cons_of_mem _ hb))
  | @bytes o b p ps xs vs ho h ih =>
    intro j n vm env st hn hb hv he hr
    subst he
    simp only [List.length_cons] at hn
    obtain ⟨s1, r1, m1, f1, e1, e2⟩ := view_ok hm ho (n := n) (by omega) hr.head
    obtain ⟨st', a1, a2, a3, a4, a5, a6, a7, a8⟩ := ih (j := j + 1) (n := n + 3)
      (vm := vm.set (.i64, j) (reg (n + 1)))
      (env := env.set (.i64, j) (BitVec.ofNat 64 b.size)) (st := s1) (by omega)
      ((hb.mono (by omega)).set (.i64, j) (.reg _ _ (by omega)))
      ((hv.frame hb f1).set (.i64, j) (b := BitVec.ofNat 64 b.size) e1) m1
      (hr.tail.frame f1 (by have := h.length; omega))
    refine ⟨st', fun rc => ?_, a2.trans m1, f1.trans a3 (by omega), Nat.le_trans (by omega) a4, a5, a6,
      .cons (okPtr (by simp only [argCode]; omega)) (.cons (okInt .i64 (.reg _ (by simp only [argCode]; omega))) a7),
      fun hs => ?_⟩
    · simp only [argCode]; rw [execInstrs_append _ _ _ _ _ (r1 rc)]; exact a1 rc
    · have g1 := ((Op.reg (n := n + 3) (n + 1) (by omega)).eval a3).trans e1
      have g2 := ((Op.reg (n := n + 3) (n + 2) (by omega)).eval a3).trans e2
      simp only [argCode, evals, List.map_cons, PKind.pty]; rw [g1, g2]
      have hsm := hs b (List.mem_cons_self ..)
      exact .bytes b _ (ho.borrow hm (by omega)) (a8 fun b hb => hs b (List.mem_cons_of_mem _ hb))
  | @words o a p ps xs vs ho h ih =>
    intro j n vm env st hn hb hv he hr
    subst he
    simp only [List.length_cons] at hn
    obtain ⟨s1, r1, m1, f1, e1, e2⟩ := view_ok hm ho (n := n) (by omega) hr.head
    let s2 := bindReg s1 (rn (n + 3)) (.bits .i64 (BitVec.ofNat 64 (slots a).size))
    have r2 : ∀ rc, stepInstrBy rc s1 (.mul (rn (n + 3)) .none .i64 (reg (n + 1)) (c64 8)) = .inr s2 := fun rc => by
      have := (step_arith rc s1 (rn (n + 3)) (b := c64 8) e1 rfl).2.2.1
      rw [this]
      show Sum.inr (bindReg s1 _ (.bits .i64 _)) = _
      have e : BitVec.ofNat 64 a.size * BitVec.ofNat 64 8 = BitVec.ofNat 64 (slots a).size := by
        rw [Walsh.size_slots, BitVec.ofNat_mul]
      exact congrArg (fun x : BitVec 64 => Sum.inr (bindReg s1 (rn (n + 3)) (.bits .i64 x))) e
    have f2 : Frame n st s2 := f1.trans (.bind _ _ (by omega)) (Nat.le_refl _)
    obtain ⟨st', a1, a2, a3, a4, a5, a6, a7, a8⟩ := ih (j := j + 1) (n := n + 4)
      (vm := vm.set (.i64, j) (reg (n + 3)))
      (env := env.set (.i64, j) (BitVec.ofNat 64 (slots a).size)) (st := s2) (by omega)
      ((hb.mono (by omega)).set (.i64, j) (.reg _ _ (by omega)))
      ((hv.frame hb f2).set (.i64, j) (b := BitVec.ofNat 64 (slots a).size) (eval_reg_bind _ _ _)) m1
      (hr.tail.frame f2 (by have := h.length; omega))
    refine ⟨st', fun rc => ?_, a2.trans m1, f2.trans a3 (by omega), Nat.le_trans (by omega) a4, a5, a6,
      .cons (okPtr (by simp only [argCode]; omega)) (.cons (okInt .i64 (.reg _ (by simp only [argCode]; omega))) a7),
      fun hs => ?_⟩
    · have r12 : execInstrsBy rc st ([gep n (reg j) (c64 8),
          .load (rn (n + 1)) false (.int .i64) (reg n) 1, gep (n + 2) (reg j) (c64 24)] ++
          [.mul (rn (n + 3)) .none .i64 (reg (n + 1)) (c64 8)]) = .inr s2 := by
        rw [execInstrs_append _ _ _ _ _ (r1 rc)]; simp only [execInstrsBy, r2]
      simp only [argCode]
      rw [execInstrs_append _ _ _ _ _ (show execInstrsBy rc st [_, _, _, _] = _ from r12)]; exact a1 rc
    · have g1 := ((Op.reg (n := n + 4) (n + 3) (by omega)).eval a3).trans (eval_reg_bind s1 (n + 3) _)
      have g2 := ((Op.reg (n := n + 4) (n + 2) (by omega)).eval a3).trans
        ((eval_reg_bind_ne s1 _ (by omega)).trans e2)
      simp only [argCode, evals, List.map_cons, PKind.pty]; rw [g1, g2]
      have hsm := hs (slots a) (List.mem_cons_self ..)
      exact .bytes (slots a) _ (ho.borrow hm (by have := ho.size; omega))
        (a8 fun b hb => hs b (List.mem_cons_of_mem _ hb))

/-! ## The guard -/

theorem initVars_keep {ps : List PTy} : ∀ {xs : List Arg} {j : Nat} {env : Env} {v : Var}, v.2 < j →
    (initVars j ps xs env).1.get v = env.get v := by
  induction ps with
  | nil => intro xs j env v _; cases xs <;> rfl
  | cons p ps ih =>
    intro xs j env v hv
    have hne : ∀ t, v ≠ (t, j) := fun t e => by rw [e] at hv; exact Nat.lt_irrefl _ hv
    cases p with
    | word w =>
      cases xs with
      | nil => rfl
      | cons x xs =>
        cases x with
        | bytes b => rfl
        | word w' y =>
          simp only [initVars]
          split
          · exact (ih (by omega)).trans (Env.get_set_ne _ _ (hne _))
          · rfl
    | bytes =>
      cases xs with
      | nil => rfl
      | cons x xs =>
        cases x with
        | word w' y => rfl
        | bytes b => exact (ih (by omega)).trans (Env.get_set_ne _ _ (hne _))

theorem truth_and (a b : BitVec 1) : truth (a &&& b) = (truth a && truth b) := by
  revert a b; decide

theorem truth_andE (a b : Exp .i1) (e : Env) :
    truth ((Exp.bin .and_ a b).eval e) = (truth (a.eval e) && truth (b.eval e)) := truth_and _ _

theorem ObjRep.lt {m ps xs vs} (h : ObjRep m ps xs vs) (hm : WF m) :
    ∀ b, Arg.bytes b ∈ xs → b.size < 2 ^ 64 := by
  induction h with
  | nil => intro b h; cases h
  | word w to v _ ih => intro b h; exact ih b (by simpa using h)
  | bytes o c p ho _ ih =>
    intro b h
    rcases List.mem_cons.mp h with e | h
    · cases e; have := ho.end_le hm; omega
    · exact ih b h
  | words o c p ho _ ih =>
    intro b h
    rcases List.mem_cons.mp h with e | h
    · cases e; have := ho.end_le hm; omega
    · exact ih b h

theorem small_ok {m ps xs vs} (h : ObjRep m ps xs vs) (hm : WF m) : ∀ {j : Nat} {env : Env},
    truth ((smallE j ps).eval (initVars j (ps.map PKind.pty) xs env).1) = true → Small xs := by
  have key : ∀ (b : ByteArray) (e : Env) (j : Nat), b.size < 2 ^ 64 →
      e.get (.i64, j) = BitVec.ofNat 64 b.size →
      truth ((Exp.cmp .ult (.var (w := .i64) j) (.lit (BitVec.ofNat 64 (2 ^ 63)))).eval e) = true →
      b.size < 2 ^ 63 := by
    intro b e j hb he ht
    have : CmpOp.eval .ult (e.get (.i64, j)) (BitVec.ofNat 64 (2 ^ 63)) = true :=
      (truth_ofBool _).symm.trans ht
    rw [he] at this
    have h2 : (BitVec.ofNat 64 b.size).toNat < (BitVec.ofNat 64 (2 ^ 63)).toNat := of_decide_eq_true this
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hb] at h2
    exact h2
  have hl := h.lt hm
  induction h with
  | nil => intro j env _ b h; cases h
  | @word w to v ps xs vs _ ih =>
    intro j env ht b hb
    refine ih (fun b hb => hl b (List.mem_cons_of_mem _ hb)) (j := j + 1)
      (env := env.set (.int to, j) (v.setWidth to.bits)) ?_ b (by simpa using hb)
    have e : initVars j ((PKind.word w to :: ps).map PKind.pty) (.word to (v.setWidth to.bits) :: xs) env =
        initVars (j + 1) (ps.map PKind.pty) xs (env.set (.int to, j) (v.setWidth to.bits)) := dite_eq_left rfl
    rw [e] at ht; exact ht
  | bytes o c p ho _ ih =>
    intro j env ht b hb
    have ht' := (truth_andE _ _ _).symm.trans ht
    rw [Bool.and_eq_true] at ht'
    rcases List.mem_cons.mp hb with e | hb
    · cases e
      refine key c _ j (hl c (List.mem_cons_self ..)) ?_ ht'.1
      exact (initVars_keep (j := j + 1) (v := (.i64, j)) (Nat.lt_succ_self j)).trans (Env.get_set_same ..)
    · exact ih (fun b hb => hl b (List.mem_cons_of_mem _ hb)) ht'.2 b hb
  | words o c p ho _ ih =>
    intro j env ht b hb
    have ht' := (truth_andE _ _ _).symm.trans ht
    rw [Bool.and_eq_true] at ht'
    rcases List.mem_cons.mp hb with e | hb
    · cases e
      refine key (slots c) _ j (hl _ (List.mem_cons_self ..)) ?_ ht'.1
      exact (initVars_keep (j := j + 1) (v := (.i64, j)) (Nat.lt_succ_self j)).trans (Env.get_set_same ..)
    · exact ih (fun b hb => hl b (List.mem_cons_of_mem _ hb)) ht'.2 b hb

end LeanNative.Loop
