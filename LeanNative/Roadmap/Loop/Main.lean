import LeanNative.Roadmap.Loop.Into

/-! # The interpreter, run on `lower k`, returns `K.denote k` -/

set_option linter.unusedSimpArgs false

namespace LeanNative.Loop

open LeanNative.Backend.TargetIR LeanNative.Backend.LLVMAst

/-! ## Statement -/

/-- The bytes of `b` lie at `p`, inside one live block of `m` if there are any. -/
structure Borrowed (m : ByteMem) (p : BitVec 64) (b : ByteArray) : Prop where
  small : b.size < 2 ^ 63
  live : b.size ≠ 0 → ∃ k ∈ m.allocs, k.base ≤ p.toNat ∧ p.toNat + b.size ≤ k.base + k.size
  bytes : Holds m p.toNat b

/-- `vals` are LLVM arguments for `xs`: a word is itself, a byte array is a pointer and a size.
Borrowed arrays may overlap each other. -/
inductive ArgsRep (m : ByteMem) : List PTy → List Arg → List LLVMVal → Prop where
  | nil : ArgsRep m [] [] []
  | word (w : IntWidth) (v : BitVec w.bits) {ps xs vs} (h : ArgsRep m ps xs vs) :
      ArgsRep m (.word w :: ps) (.word w v :: xs) (.bits w v :: vs)
  | bytes (b : ByteArray) (p : BitVec 64) {ps xs vs} (hb : Borrowed m p b)
      (h : ArgsRep m ps xs vs) :
      ArgsRep m (.bytes :: ps) (.bytes b :: xs) (.ptr p :: .bits .i64 (BitVec.ofNat 64 b.size) :: vs)

/-- The pointers of the byte arrays that are not empty. -/
def inputPtrs : List Arg → List LLVMVal → List (BitVec 64)
  | .word _ _ :: xs, _ :: vs => inputPtrs xs vs
  | .bytes b :: xs, .ptr p :: _ :: vs =>
    if b.size = 0 then inputPtrs xs vs else p :: inputPtrs xs vs
  | _, _ => []

/-- The value of the size of the caller's buffer, for `Out.into`. -/
def K.outSize (k : K) (xs : List Arg) : BitVec 64 :=
  match k.out with
  | .into size => size.eval (initVars 0 k.params xs []).1
  | _ => 0

/-- The caller lends the `z` bytes at `p`: they lie in one live writable block, in which no byte
array of the arguments lies. Nothing is asked for `z = 0`, and nothing about the old content. -/
def Lent (m : ByteMem) (xs : List Arg) (vals : List LLVMVal) (p z : BitVec 64) : Prop :=
  z.toNat ≠ 0 → ∃ k ∈ m.allocs, k.writable = true ∧ k.base ≤ p.toNat ∧
    p.toNat + z.toNat ≤ k.base + k.size ∧ ∀ q ∈ inputPtrs xs vals, ¬ In q.toNat k

/-- A call made in memory `m` has put the result `r` into the `z` bytes at `p`. The live blocks are
those of `m`, and all their other bytes are unchanged. -/
def Fills (m : ByteMem) (r : Res) (p z : BitVec 64) (m' : ByteMem) : Prop :=
  m'.allocs = m.allocs ∧
  (∀ k ∈ m.allocs, ∀ a, In a k → ¬ (p.toNat ≤ a ∧ a < p.toNat + z.toNat) →
    m'.readByte a = m.readByte a) ∧
  ∃ b, r = .buf b ∧ b.size = z.toNat ∧ Holds m' p.toNat b

/-- The value `v` and the memory `m'` give the result `r` of a call made in memory `m`.
No live block of `m` has changed, and the only new block is the returned buffer. -/
def Returns (A : Allocator) (m : ByteMem) (r : Res) (v : LLVMVal) (m' : ByteMem) : Prop :=
  Keeps (fun _ => True) m m' ∧
  match r with
  | .word w x => v = .bits w x ∧ m'.allocs = m.allocs
  | .buf b => ∃ k, v = .ptr (BitVec.ofNat 64 k.base) ∧ m'.allocs = k :: m.allocs ∧ Sane k ∧
      (∀ k' ∈ m.allocs, Apart k k') ∧ A.Heap k ∧ b.size ≤ k.size ∧ Holds m' k.base b

/-! ## Arguments -/

theorem VRel.set {vm : VMap} {env : Env} {st : ExecState} (h : VRel vm env st) (v : Var)
    {b : v.1.Val} {o : Operand} (he : evalOperand st o = v.1.toVal b) :
    VRel (vm.set v o) (env.set v b) st := by
  intro u
  simp only [VMap.set]
  split
  · rename_i e; subst e; rw [Env.get_set_same]; exact he
  · rename_i e; rw [Env.get_set_ne _ _ e]; exact h u

theorem bind_ok {m : ByteMem} {ps : List PTy} {xs : List Arg} {vs : List LLVMVal}
    (h : ArgsRep m ps xs vs) : ∀ {j : Nat} {vm : VMap} {env : Env} {st : ExecState},
    VBound (2 * j) vm → VRel vm env st →
    ∃ st', bindArgs st (lowerParams j ps) vs = some st' ∧ st'.mem = st.mem ∧
      Frame (2 * j) st st' ∧ VBound (2 * (j + ps.length)) (paramVars j ps vm) ∧
      VRel (paramVars j ps vm) (initVars j ps xs env).1 st' ∧ (initVars j ps xs env).2 = true ∧
      ∀ i b, xs[i]? = some (.bytes b) → i < ps.length ∧
        ∃ p, evalOperand st' (reg (2 * (j + i))) = .ptr p ∧ Borrowed m p b ∧
          (b.size ≠ 0 → p ∈ inputPtrs xs vs) := by
  induction h with
  | nil =>
    intro j vm env st hb hv
    exact ⟨st, rfl, rfl, fun _ _ => rfl, hb, hv, rfl, fun i b h => by simp at h⟩
  | @word w v ps xs vs _ ih =>
    intro j vm env st hb hv
    have f : Frame (2 * j) st (bindReg st (rn (2 * j)) (.bits w v)) := .bind _ _ (Nat.le_refl _)
    obtain ⟨st', h1, h2, h3, h4, h5, h6, h7⟩ := ih (j := j + 1)
      ((hb.mono (by omega)).set (.int w, j) (.reg _ (2 * j) (by omega)))
      ((hv.frame hb f).set (.int w, j) (eval_reg_bind _ _ _))
    have hi : initVars j (.word w :: ps) (.word w v :: xs) env =
        initVars (j + 1) ps xs (env.set (.int w, j) v) := dite_eq_left rfl
    refine ⟨st', h1, h2, f.trans h3 (by omega), ?_, hi ▸ h5, hi ▸ h6, fun i b h => ?_⟩
    · exact h4.mono (by simp only [List.length_cons]; omega)
    · cases i with
      | zero => simp at h
      | succ i =>
        obtain ⟨h8, p, h9, h10, h11⟩ := h7 i b (by simpa using h)
        exact ⟨by simp only [List.length_cons]; omega, p,
          by rw [show 2 * (j + (i + 1)) = 2 * (j + 1 + i) from by omega]; exact h9, h10, h11⟩
  | @bytes b p ps xs vs hbo _ ih =>
    intro j vm env st hb hv
    let st1 := bindReg st (rn (2 * j)) (.ptr p)
    let st2 := bindReg st1 (rn (2 * j + 1)) (.bits .i64 (BitVec.ofNat 64 b.size))
    have f1 : Frame (2 * j) st st1 := .bind _ _ (Nat.le_refl _)
    have f2 : Frame (2 * j + 1) st1 st2 := .bind _ _ (Nat.le_refl _)
    have f : Frame (2 * j) st st2 := f1.trans f2 (Nat.le_succ _)
    obtain ⟨st', h1, h2, h3, h4, h5, h6, h7⟩ := ih (j := j + 1)
      ((hb.mono (by omega)).set (.i64, j) (.reg _ (2 * j + 1) (by omega)))
      ((hv.frame hb f).set (.i64, j) (b := BitVec.ofNat 64 b.size) (eval_reg_bind _ _ _))
    refine ⟨st', h1, h2, f.trans h3 (by omega), ?_, h5, h6, fun i b' h => ?_⟩
    · exact h4.mono (by simp only [List.length_cons]; omega)
    · cases i with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq, Arg.bytes.injEq] at h
        subst h
        refine ⟨by simp only [List.length_cons]; omega, p, ?_, hbo, fun h0 => by
          simp only [inputPtrs, h0, ite_false]; exact List.mem_cons_self ..⟩
        rw [(Op.reg (n := 2 * (j + 1)) (2 * (j + 0)) (by omega)).eval h3]
        exact ((Op.reg (n := 2 * j + 1) (2 * j) (by omega)).eval f2).trans (eval_reg_bind _ _ _)
      | succ i =>
        obtain ⟨h8, q, h9, h10, h11⟩ := h7 i b' (by simpa using h)
        refine ⟨by simp only [List.length_cons]; omega, q,
          by rw [show 2 * (j + (i + 1)) = 2 * (j + 1 + i) from by omega]; exact h9, h10, fun h0 => ?_⟩
        simp only [inputPtrs]
        split
        · exact h11 h0
        · exact List.mem_cons_of_mem _ (h11 h0)

/-- The state after the binding of the arguments. -/
def argSt (ps : List PTy) (xs : List Arg) : St :=
  { vars := (initVars 0 ps xs []).1, ok := (initVars 0 ps xs []).2 }

theorem zero_bound (n : Nat) : VBound n fun v => v.1.zeroOp := fun v => by
  obtain ⟨t, i⟩ := v
  cases t with
  | int w => exact (Op.const w 0).int w
  | vec n w => exact .lanes w 0 n

theorem zero_rel (st : ExecState) : VRel (fun v => v.1.zeroOp) [] st := fun v => by
  obtain ⟨t, i⟩ := v
  cases t with
  | int w => rfl
  | vec n w =>
    show evalOperand st (constLanes w 0 n) = .ofList ((Vector.replicate n _).toList.map _)
    rw [eval_lanes]; simp

theorem enter_ok {A : Allocator} {m : ByteMem} {ps : List PTy} {xs : List Arg} {vs : List LLVMVal}
    (hm : WF m) (h : ArgsRep m ps xs vs) {R : Nat} (hr : A.Room R m) {st : ExecState}
    (hst : st.mem = m) :
    ∃ st' ik ip, bindArgs st (lowerParams 0 ps) vs = some st' ∧
      Geo.OK ⟨A, inputBuf xs, R, m, fun _ => none, ik, ip, none⟩ ∧
      SRel ⟨A, inputBuf xs, R, m, fun _ => none, ik, ip, none⟩ (fun _ => .constNull)
        (paramVars 0 ps fun v => v.1.zeroOp) (2 * ps.length) st' (argSt ps xs) ∧
      ∀ j, (inputBuf xs j).size ≠ 0 → ip j ∈ inputPtrs xs vs := by
  obtain ⟨st', h1, h2, _, h4, h5, h6, h7⟩ := bind_ok h (j := 0)
    (vm := fun v => v.1.zeroOp) (env := []) (st := st) (zero_bound _) (zero_rel st)
  have hin : ∀ j, ∃ q : AllocBlock × BitVec 64, (inputBuf xs j).size ≠ 0 →
      q.1 ∈ m.allocs ∧ q.1.base ≤ q.2.toNat ∧
      q.2.toNat + (inputBuf xs j).size ≤ q.1.base + q.1.size ∧
      Holds m q.2.toNat (inputBuf xs j) ∧ (inputBuf xs j).size < 2 ^ 63 ∧
      2 * j < 2 * ps.length ∧ evalOperand st' (reg (2 * j)) = .ptr q.2 ∧
      q.2 ∈ inputPtrs xs vs := by
    intro j
    by_cases hz : (inputBuf xs j).size = 0
    · exact ⟨⟨⟨0, 0, 1, false⟩, 0⟩, fun h => absurd hz h⟩
    · have : ∃ b, xs[j]? = some (.bytes b) ∧ inputBuf xs j = b := by
        unfold inputBuf at hz ⊢
        split at hz
        · rename_i b e; exact ⟨b, e, by simp [e]⟩
        · exact absurd rfl hz
      obtain ⟨b, e, e'⟩ := this
      obtain ⟨h8, p, h9, h10, h13⟩ := h7 j b e
      rw [e'] at hz ⊢
      obtain ⟨k, hk, h11, h12⟩ := h10.live hz
      exact ⟨⟨k, p⟩, fun _ => ⟨hk, h11, h12, h10.bytes, h10.small, by omega, by simpa using h9, h13 hz⟩⟩
  obtain ⟨q, hq⟩ := Classical.axiomOfChoice hin
  refine ⟨st', fun j => (q j).1, fun j => (q j).2, h1, ?_, ?_,
    fun j hj => (hq j hj).2.2.2.2.2.2.2⟩
  · refine ⟨hm, fun h => by simp at h, fun h _ _ => by simp at h, fun {j} hj => ?_⟩
    obtain ⟨a1, a2, a3, a4, a5, _⟩ := hq j hj
    exact ⟨a1, fun _ _ h => by simp at h, a2, a3, a4, a5⟩
  · refine ⟨by simpa using h4, h5, fun h => by simp at h, fun {j} hj => ?_, ?_⟩
    · obtain ⟨_, _, _, _, _, a6, a7, _⟩ := hq j hj
      exact ⟨a6, a7⟩
    · have he : st'.mem = m := h2.trans hst
      rw [he]
      exact ⟨rfl, fun h => by simp at h, fun _ => rfl, fun _ _ _ _ _ => rfl, hr⟩

/-! ## Functions -/

/-- The return at the end of `lower k`. -/
def retT (k : K) : Terminator := .ret (some (k.out.ty, (lowerItems k).op))

theorem here_lower (k : K) {l' : Nat} (h : Fresh 1 l' (labs (lowerItems k).items)) :
    Here (lower k) (retT k) (lowerItems k).items := by
  intro pre t l ph r' e
  have hl : bn l ∈ labs (lowerItems k).items := by rw [e]; simp [labs]
  have h0 : (bn 0 == bn l) = false := by
    rw [beq_eq_false_iff_ne]; intro e'
    obtain ⟨i, e1, h1, _⟩ := h.2 _ hl
    have := bn_inj (e'.trans e1); omega
  have hf := find_block (T := retT k) pre r' t (bn l) ph (e ▸ h.1)
  rw [← e] at hf
  unfold Target findBlock lower
  simp only []
  rw [List.find?_cons_of_neg (by simpa using beq_eq_false_iff_ne.mp h0)]
  exact hf

theorem Runs.start {O : Oracle} {k : K} {st : ExecState} {res : CalleeRes}
    (h : Runs O (lower k) (retT k) (lowerItems k).items st 0 res) :
    ∃ entry rest, (lower k).blocks = entry :: rest ∧ ∃ F, ∀ f, F ≤ f → ∀ rc, CallOk O rc →
      execBlockBy rc (lower k) f st entry = res := by
  obtain ⟨f0, h⟩ := h
  refine ⟨_, _, rfl, f0 + 1, fun f hf rc ok => ?_⟩
  obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by omega⟩
  obtain ⟨s, e, t⟩ := h g (by omega) rc ok
  rw [execBlock_eq (st' := s) (by exact e)]
  exact t

theorem Runs.ret {O : Oracle} {fn : LLVMFn} {st : ExecState} {cur : Nat} {ty : LLVMType}
    {o : Operand} (oo : ∀ st, evalTypedOperand st ty o = evalOperand st o) :
    Runs O fn (.ret (some (ty, o))) [] st cur (.returned (some (evalOperand st o)) st.mem) :=
  ⟨0, fun _ _ _ _ => ⟨st, rfl, by simp only [split, stepTerm, oo]⟩⟩

/-- The body of `lower k` returns the result, for all large fuels. -/
theorem lower_runs (A : Allocator) (k : K) {xs : List Arg} {vals : List LLVMVal} {m : ByteMem}
    (hm : WF m) (ha : ArgsRep m k.params xs vals) (hb : k.inBounds xs = true)
    (hr : A.Room (k.used xs) m) {st : ExecState} (hst : st.mem = m)
    (ho : k.out.isInto = false) (hpl : k.body.check = true) :
    ∃ st' v m', bindArgs st (lower k).params vals = some st' ∧ Returns A m (k.denote xs) v m' ∧
      Runs A.oracle (lower k) (retT k) (lowerItems k).items st' 0 (.returned (some v) m') := by
  obtain ⟨name, params, body, out⟩ := k
  obtain ⟨st0, ik, ip, h1, hG, hs, _⟩ := enter_ok hm ha hr hst
  have h1 : bindArgs st (lower ⟨name, params, body, out⟩).params vals = some st0 := by
    have e : out.params params.length = [] := by cases out <;> first | rfl | cases ho
    simp only [lower, e, List.append_nil]; exact h1
  let vm0 : VMap := paramVars 0 params fun v => v.1.zeroOp
  let n0 := 2 * params.length
  cases out with
  | into size => cases ho
  | word w e =>
    let k : K := ⟨name, params, body, .word w e⟩
    let c := lowerS body (fun _ => .constNull) vm0 n0 1 0
    have sb := lowerS_static body (pm := fun _ => .constNull) 1 0 hs.vb
    have hitems : (lowerItems k).items = c.items ++ ((lowerExp c.vm e c.n).is.map .ins ++ []) := by
      rw [List.append_nil]; rfl
    have here := here_lower k (l' := c.l) (by
      rw [hitems, labs_append, List.append_nil, labs_ins, List.append_nil]; exact sb.fresh)
    rw [hitems] at here
    obtain ⟨st1, hs1, f1, run1⟩ := lowerS_ok body hpl hG (.inl rfl) hs (by omega : 0 < 1) hb (Nat.le_refl _) here
    obtain ⟨⟨st2, r2, e2, f2, m2⟩, le2, op2⟩ := lowerE_ok e hs1.vb hs1.vr
    refine ⟨st0, evalOperand st2 (lowerExp c.vm e c.n).op, st2.mem, h1, And.symm ⟨?_, ?_⟩⟩
    · rw [hitems]
      exact run1 _ (.instrs r2 (.ret fun st => op2.typed st w))
    · rw [e2, m2]
      exact ⟨fun k' hk' _ a ha => hs1.mi.kept k' hk' a ha (fun _ _ h => by cases h), rfl, hs1.mi.allocs⟩
  | buf size =>
    let k : K := ⟨name, params, body, .buf size⟩
    obtain ⟨⟨st1, r1, e1, f1, m1⟩, le1, op1⟩ := lowerE_ok size hs.vb hs.vr
    have hs1 := hs.regs f1 m1 le1
    obtain ⟨z, hz⟩ : ∃ z : BitVec 64, z = size.eval (argSt params xs).vars := ⟨_, rfl⟩
    have e1' : evalOperand st1 (lowerExp vm0 size n0).op = .bits .i64 z := by rw [hz]; exact e1
    let r := lowerExp vm0 size n0
    let s1 := (argSt params xs).push 0 z.toNat
    have hrun : k.run xs = body.exec (inputBuf xs) s1 := by subst hz; rfl
    have hlat := exec_later (inputBuf xs) body s1
    have hok : (body.exec (inputBuf xs) s1).ok = true := hrun ▸ hb
    have huse : (body.exec (inputBuf xs) s1).used ≤ k.used xs := by
      rw [← hrun]; exact Nat.le_refl _
    obtain ⟨kb, m', hcall, hheap, hsane, hold, hal, hkeep, hG', hs2⟩ := alloc_enter hG hs1 0 z
      (of_decide_eq_true (Bool.and_eq_true_iff.mp (hlat.1 hok)).2) (Nat.le_trans hlat.2 huse)
    let pm := pushPtr (fun _ => .constNull) 0 (reg r.n)
    let c := lowerS body pm vm0 (r.n + 1) 1 0
    have sb := lowerS_static body (pm := pm) 1 0 hs2.vb
    have hitems : (lowerItems k).items =
        r.is.map .ins ++ (.ins (callocI r.n r.op) :: (c.items ++ [])) := by
      simp only [lowerItems, k, List.map_append, List.append_assoc, List.map_cons, List.map_nil,
        List.cons_append, List.nil_append, List.append_nil]
      rfl
    have here := here_lower k (l' := c.l) (by
      rw [hitems, labs_append, labs_ins]
      simp only [labs, List.append_nil, List.nil_append]; exact sb.fresh)
    rw [hitems] at here
    obtain ⟨st3, hs3, f3, run3⟩ := lowerS_ok body hpl hG' (.inl rfl) hs2 (by omega : 0 < 1) hok huse
      here.right.tail
    have hlay : (Geo.push ⟨A, inputBuf xs, k.used xs, m, fun _ => none, ik, ip, none⟩ 0 (whole kb) m').lay 0 =
        some (whole kb) := rfl
    have hp : Op c.n (reg r.n) ∧ evalOperand st3 (reg r.n) = .ptr (BitVec.ofNat 64 kb.base) :=
      hs3.pb hlay
    refine ⟨st0, evalOperand st3 (reg r.n), st3.mem, h1, And.symm ⟨?_, ?_⟩⟩
    · rw [hitems]
      exact .instrs r1 (.ins (fun rc ok => step_calloc ok st1 r.n op1 e1' hcall)
        (run3 _ (.ret hp.1.typedPtr)))
    · obtain ⟨p1, _, p3⟩ := hs3.mi.priv hlay
      have hd : k.denote xs = .buf ((body.exec (inputBuf xs) s1).bufs.get 0) := by
        rw [← hrun]; rfl
      rw [hp.2, hd]
      refine ⟨fun k' hk' _ a ha => ?_, kb, rfl, hs3.mi.allocs.trans hal, hsane, hold, hheap, p1, p3.hard rfl⟩
      have hne : ∀ b r, (if b = 0 then some (whole kb) else none) = some r → ¬ r.Has a :=
        fun b r h => by
          split at h
          · obtain rfl := Option.some.inj h
            exact (hold _ hk').symm.not_in ha
          · cases h
      refine (hs3.mi.kept k' ?_ a ha hne).trans ((hkeep k' hk' a ha).trans ?_)
      · show k' ∈ m'.allocs
        rw [hal]; exact List.mem_cons_of_mem _ hk'
      · exact hs1.mi.kept k' hk' a ha (fun _ _ h => by cases h)

theorem bindArgs_append {ps qs : List LLVMParam} {vs us : List LLVMVal} {st st' : ExecState}
    (h : bindArgs st ps vs = some st') :
    bindArgs st (ps ++ qs) (vs ++ us) = bindArgs st' qs us := by
  induction ps generalizing st vs with
  | nil =>
    cases vs with
    | nil => simp only [bindArgs, Option.some.injEq] at h; subst h; rfl
    | cons v vs => simp [bindArgs] at h
  | cons p ps ih =>
    cases vs with
    | nil => simp [bindArgs] at h
    | cons v vs =>
      simp only [bindArgs, List.cons_append] at h ⊢
      exact ih h

/-- The same for a program that writes its result into the caller's buffer. -/
theorem lower_into_runs (A : Allocator) (k : K) {xs : List Arg} {vals : List LLVMVal} {m : ByteMem}
    (hm : WF m) (ha : ArgsRep m k.params xs vals) (hb : k.inBounds xs = true)
    (hr : A.Room (k.used xs) m) {st : ExecState} (hst : st.mem = m) (ho : k.out.isInto = true)
    {p : BitVec 64} (hl : Lent m xs vals p (k.outSize xs)) (hpl : k.body.check = true) :
    ∃ st' m', bindArgs st (lower k).params (vals ++ [.ptr p, .bits .i64 (k.outSize xs)]) =
        some st' ∧ Fills m (k.denote xs) p (k.outSize xs) m' ∧
      Runs A.oracle (lower k) (retT k) (lowerItems k).items st' 0 (.returned (some (.ptr p)) m') := by
  obtain ⟨name, params, body, out⟩ := k
  cases out with
  | word w e => cases ho
  | buf size => cases ho
  | into size =>
  obtain ⟨st0, ik, ip, h1, hG, hs, hip⟩ := enter_ok hm ha hr hst
  let vm0 : VMap := paramVars 0 params fun v => v.1.zeroOp
  let n0 := 2 * params.length
  let k : K := ⟨name, params, body, .into size⟩
  obtain ⟨z, hz⟩ : ∃ z : BitVec 64, z = k.outSize xs := ⟨_, rfl⟩
  have hl : Lent m xs vals p z := by rw [hz]; exact hl
  show ∃ st' m', bindArgs st (lower k).params (vals ++ [.ptr p, .bits .i64 (k.outSize xs)]) =
    some st' ∧ Fills m (k.denote xs) p (k.outSize xs) m' ∧ _
  rw [← hz]
  let st1 := bindReg st0 (rn n0) (.ptr p)
  let st2 := bindReg st1 (rn (n0 + 1)) (.bits .i64 z)
  have f2 : Frame n0 st0 st2 := Frame.trans (.bind st0 _ (Nat.le_refl _))
    (.bind st1 _ (Nat.le_succ _)) (Nat.le_refl _)
  have e2 : evalOperand st2 (reg n0) = .ptr p :=
    (eval_reg_bind_ne st1 _ (by omega)).trans (eval_reg_bind _ _ _)
  have hm0 : st0.mem = m := by
    obtain ⟨st', h, h', _⟩ := bind_ok ha (j := 0) (st := st) (zero_bound _) (zero_rel st)
    obtain rfl := Option.some.inj (h.symm.trans h1)
    exact h'.trans hst
  let s1 := (argSt params xs).lend 0 z.toNat
  have hrun : k.run xs = body.exec (inputBuf xs) s1 := by subst hz; rfl
  have hlat := exec_later (inputBuf xs) body s1
  have hok : (body.exec (inputBuf xs) s1).ok = true := hrun ▸ hb
  have huse : (body.exec (inputBuf xs) s1).used ≤ k.used xs := by
    rw [← hrun]; exact Nat.le_refl _
  have hz63 : z.toNat < 2 ^ 63 := of_decide_eq_true (Bool.and_eq_true_iff.mp (hlat.1 hok)).2
  obtain ⟨kb, hkb⟩ : ∃ kb : AllocBlock, z.toNat ≠ 0 → kb ∈ m.allocs ∧ kb.writable = true ∧
      kb.base ≤ p.toNat ∧ p.toNat + z.toNat ≤ kb.base + kb.size ∧
      ∀ q ∈ inputPtrs xs vals, ¬ In q.toNat kb := by
    by_cases h0 : z.toNat = 0
    · exact ⟨⟨0, 0, 1, false⟩, fun h => absurd h0 h⟩
    · obtain ⟨kb, h⟩ := hl h0
      exact ⟨kb, fun _ => h⟩
  let pm := pushPtr (fun _ => .constNull) 0 (reg n0)
  let c := lowerS body pm vm0 (n0 + 6) 4 3
  have hitems : (lowerItems k).items =
      clearItems (reg n0) (reg (n0 + 1)) (n0 + 2) ++ (c.items ++ []) := by
    rw [List.append_nil]; rfl
  have sb := lowerS_static body (pm := pm) (n := n0 + 6) (vm := vm0) 4 3 (hs.vb.mono (Nat.le_add_right _ 6))
  have here := here_lower k (l' := (lowerS body pm vm0 (n0 + 6) 4 3).l) (by
    rw [hitems, labs_append, List.append_nil]
    show Fresh 1 (lowerS body pm vm0 (n0 + 6) 4 3).l (bn 1 :: bn 2 :: bn 3 :: labs c.items)
    have h4 : 4 ≤ (lowerS body pm vm0 (n0 + 6) 4 3).l := sb.hl
    exact ((sb.fresh.cons (i := 3) (m := 3) (.inl (by omega)) (by omega) (by omega) (by omega)
      (Nat.le_refl _)).cons (i := 2) (m := 2) (.inl (by omega)) (by omega) (by omega) (by omega)
      (Nat.le_refl _)).cons (i := 1) (m := 1) (.inl (by omega)) (by omega) (by omega) (by omega)
      (Nat.le_refl _))
  rw [hitems] at here
  obtain ⟨st3, f3, hc, run3⟩ := clear_ok (A := A) (p := p) (z := z) (st0 := st2) (n := n0 + 2)
    (.reg n0 (by omega)) (.reg (n0 + 1) (by omega)) e2 (eval_reg_bind _ _ _) hz63
    (fun h0 => by
      obtain ⟨g1, _, _, g4, _⟩ := hkb h0
      have := (hm.sane _ g1).2.2; omega)
    (fun m' h a h2 h3 => by
      obtain ⟨g1, g2, g3, g4, _⟩ := hkb (by omega)
      have h : m'.allocs = m.allocs := h.trans (congrArg ByteMem.allocs hm0)
      exact access_ok (m := m') ⟨fun k hk => hm.sane k (h ▸ hk), h ▸ hm.apart⟩ (h ▸ g1)
        (by omega) (by omega) (by omega) _ fun _ => g2) here
  have hc : Cleared m p.toNat z.toNat st3.mem := by rw [← hm0]; exact hc
  obtain ⟨hG', hs3⟩ := lend_enter hG (n' := n0 + 6) hs hm0 (f2.trans f3 (by omega))
    (by omega : n0 ≤ n0 + 6) (k := kb) hz63 (fun h0 => by
      obtain ⟨g1, g2, g3, g4, g5⟩ := hkb h0
      refine ⟨g1, g2, g3, g4, fun j hj e => ?_⟩
      obtain ⟨_, _, i3, i4, _⟩ := hG.inp hj
      have hj : (inputBuf xs j).size ≠ 0 := hj
      have i4 : (ip j).toNat + (inputBuf xs j).size ≤ (ik j).base + (ik j).size := i4
      have i3 : (ik j).base ≤ (ip j).toNat := i3
      exact g5 _ (hip j hj) (e ▸ ⟨i3, by omega⟩)) hc
    (o := reg n0) (.reg n0 (by omega))
    (((Op.reg (n := n0 + 2) n0 (by omega)).eval f3).trans e2)
  obtain ⟨st4, hs4, f4, run4⟩ := lowerS_ok body hpl hG' (.inl rfl) hs3 (by omega : 3 < 4) hok huse here.right
  have op : Op (n0 + 6) (reg n0) := .reg n0 (by omega)
  have e4 : evalOperand st4 (reg n0) = .ptr p :=
    (op.eval f4).trans (((Op.reg (n := n0 + 2) n0 (by omega)).eval f3).trans e2)
  have hret : Runs A.oracle (lower k) (retT k) (lowerItems k).items st2 0
      (.returned (some (evalOperand st4 (reg n0))) st4.mem) := by
    rw [hitems]
    exact run3 _ (run4 _ (.ret op.typedPtr))
  rw [e4] at hret
  refine ⟨st2, st4.mem, ?_, ?_, hret⟩
  · show bindArgs st (lowerParams 0 params ++ _) _ = _
    rw [bindArgs_append h1]; rfl
  · refine ⟨hs4.mi.allocs.trans hc.allocs, fun k' hk' a ha hn => ?_, _, rfl, ?_, ?_⟩
    · refine (hs4.mi.kept k' (hc.allocs ▸ hk') a ha fun b r h => ?_).trans (hc.other a hn)
      have h : lentLay kb p.toNat z.toNat b = some r := h
      unfold lentLay at h
      split at h
      · obtain rfl := Option.some.inj h; exact hn
      · cases h
    · rw [hrun, exec_size]
      simp only [s1, St.lend, Bufs.get_put_same, size_zeros]
    · rw [hrun]
      by_cases h0 : z.toNat = 0
      · intro i hi
        rw [exec_size] at hi
        simp only [s1, St.lend, Bufs.get_put_same, size_zeros] at hi
        omega
      · exact (hs4.mi.priv (b := 0) (k := ⟨kb, p.toNat, z.toNat⟩)
          (ite_eq_left ⟨rfl, h0⟩)).2.2.hard rfl

/-- A module that contains `lower k` and leaves the allocator external. -/
structure Hosts (M : LLVMModule) (k : K) : Prop where
  self : M.fns.find? (fun f => f.name == k.name) = some (lower k)
  calloc : M.fns.find? (fun f => f.name == "calloc") = none
  free : M.fns.find? (fun f => f.name == "free") = none

theorem callOk_run (A : Allocator) {M : LLVMModule} {k : K} (h : Hosts M k) (f : Nat) :
    CallOk A.oracle ⟨fun s d c r g a => runCallWith M (f + 1) s d c r g a A.oracle,
      runCallWith_intrinsic M (f + 1) A.oracle⟩ := by
  intro st d cc ty g args hg
  rcases hg with rfl | rfl
  · have h1 : ("calloc" == "llvm.trap") = false := by decide
    have h2 : intrinsicResult "calloc" args = none := by unfold intrinsicResult; rfl
    simp only [runCallWith, h1, h2, h.calloc, Bool.false_eq_true, ite_false, extCall]
    cases A.oracle _ args st.mem <;> rfl
  · have h1 : ("free" == "llvm.trap") = false := by decide
    have h2 : intrinsicResult "free" args = none := by unfold intrinsicResult; rfl
    simp only [runCallWith, h1, h2, h.free, Bool.false_eq_true, ite_false, extCall]
    cases A.oracle _ args st.mem <;> rfl

theorem intrinsic_none {g : GlobalSym} (h : reserved.contains g = false) (args : List LLVMVal) :
    (g == "llvm.trap") = false ∧ intrinsicResult g args = none := by
  simp only [reserved, List.contains_cons, List.contains_nil, Bool.or_false, Bool.or_eq_false_iff,
    beq_eq_false_iff_ne] at h
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, _⟩ := h
  refine ⟨beq_eq_false_iff_ne.mpr h1, ?_⟩
  unfold intrinsicResult
  split <;> first | rfl | exact absurd rfl ‹_›

theorem K.check_body {k : K} (h : k.check = true) : k.body.check = true := by
  simp only [K.check, Bool.and_eq_true] at h; exact h.1.1.1

/-- From the body of `lower k` to a call of it. -/
theorem Runs.call {A : Allocator} {k : K} {M : LLVMModule} (hc : k.check = true) (hM : Hosts M k)
    {vals : List LLVMVal} {st st' : ExecState} {v : LLVMVal} {m' : ByteMem}
    (h1 : bindArgs { mem := st.mem, globals := st.globals } (lower k).params vals = some st')
    (h3 : Runs A.oracle (lower k) (retT k) (lowerItems k).items st' 0 (.returned (some v) m')) :
    ∃ F, ∀ f, F ≤ f → ∀ dst, runCallWith M f st (some dst) .ccc k.out.ty k.name vals A.oracle =
      .inr (bindReg { st with mem := m' } dst v) := by
  obtain ⟨entry, rest, h4, F, h5⟩ := h3.start
  refine ⟨F + 2, fun f hf dst => ?_⟩
  obtain ⟨g, rfl⟩ : ∃ g, f = g + 2 := ⟨f - 2, by omega⟩
  have hn : reserved.contains k.name = false := by
    simp only [K.check, Bool.and_eq_true, Bool.not_eq_true'] at hc; exact hc.1.2
  obtain ⟨n1, n2⟩ := intrinsic_none hn vals
  have h6 := h5 (g + 2) (by omega) _ (callOk_run A hM g)
  have hcc : ((lower k).cc != .ccc) = false := rfl
  simp only [runCallWith, n1, n2, hM.self, Bool.false_eq_true, ite_false, hcc, h4, h1]
  simp only [runCallWith] at h6
  rw [h6]

/-- **Correctness of the lowering.** A call of `lower k` returns `K.denote k`, for every
allocator that keeps the contract, whenever the run of `k` stays in bounds. For `Out.into` see
`lower_into_correct`. -/
theorem lower_correct (A : Allocator) (k : K) (M : LLVMModule) (hc : k.check = true)
    (hM : Hosts M k) {xs : List Arg} {vals : List LLVMVal} (st : ExecState) (hm : WF st.mem)
    (ha : ArgsRep st.mem k.params xs vals) (hb : k.inBounds xs = true)
    (hr : A.Room (k.used xs) st.mem) (ho : k.out.isInto = false := by rfl) :
    ∃ F v m', Returns A st.mem (k.denote xs) v m' ∧ ∀ f, F ≤ f → ∀ dst,
      runCallWith M f st (some dst) .ccc k.out.ty k.name vals A.oracle =
        .inr (bindReg { st with mem := m' } dst v) := by
  obtain ⟨st', v, m', h1, h2, h3⟩ := lower_runs A k hm ha hb hr
    (st := { mem := st.mem, globals := st.globals }) rfl ho (K.check_body hc)
  obtain ⟨F, h⟩ := Runs.call hc hM h1 h3
  exact ⟨F, v, m', h2, h⟩

/-- **Correctness for a caller's buffer.** With the pointer `p` and the size of a lent buffer as
two more arguments, a call of `lower k` returns `p`, puts `K.denote k` into the buffer, and changes
nothing else: no block is left over, and all other live bytes are as before. -/
theorem lower_into_correct (A : Allocator) (k : K) (M : LLVMModule) (hc : k.check = true)
    (hM : Hosts M k) {xs : List Arg} {vals : List LLVMVal} (st : ExecState) (hm : WF st.mem)
    (ha : ArgsRep st.mem k.params xs vals) (hb : k.inBounds xs = true)
    (hr : A.Room (k.used xs) st.mem) (ho : k.out.isInto = true) {p : BitVec 64}
    (hl : Lent st.mem xs vals p (k.outSize xs)) :
    ∃ F m', Fills st.mem (k.denote xs) p (k.outSize xs) m' ∧ ∀ f, F ≤ f → ∀ dst,
      runCallWith M f st (some dst) .ccc k.out.ty k.name
        (vals ++ [.ptr p, .bits .i64 (k.outSize xs)]) A.oracle =
        .inr (bindReg { st with mem := m' } dst (.ptr p)) := by
  obtain ⟨st', m', h1, h2, h3⟩ := lower_into_runs A k hm ha hb hr
    (st := { mem := st.mem, globals := st.globals }) rfl ho hl (K.check_body hc)
  obtain ⟨F, h⟩ := Runs.call hc hM h1 h3
  exact ⟨F, m', h2, h⟩

theorem lowerModule_hosts {k : K} (hc : k.check = true) : Hosts (lowerModule k) k := by
  have hn : reserved.contains k.name = false := by
    simp only [K.check, Bool.and_eq_true, Bool.not_eq_true'] at hc; exact hc.1.2
  simp only [reserved, List.contains_cons, List.contains_nil, Bool.or_false, Bool.or_eq_false_iff]
    at hn
  obtain ⟨_, _, _, _, _, _, _, _, _, _, h1, h2⟩ := hn
  refine ⟨?_, ?_, ?_⟩
  · simp [lowerModule, lower]
  · simpa [lowerModule, lower] using h1
  · simpa [lowerModule, lower] using h2

/-- The same for a whole program: `execFn` on the module `lowerModule k`, in empty memory. -/
theorem lower_exec (A : Allocator) (k : K) (hc : k.check = true) {xs : List Arg}
    {vals : List LLVMVal} (ha : ArgsRep {} k.params xs vals) (hb : k.inBounds xs = true)
    (hr : A.Room (k.used xs) {}) (ho : k.out.isInto = false := by rfl) :
    ∃ F v m', Returns A {} (k.denote xs) v m' ∧ ∀ f, F ≤ f →
      execFn (lowerModule k) (lower k) vals f A.oracle = .returned (some v) := by
  have hm : WF ({} : ByteMem) := ⟨fun _ h => (List.not_mem_nil h).elim, List.Pairwise.nil⟩
  obtain ⟨st', v, m', h1, h2, h3⟩ := lower_runs A k hm ha hb hr
    (st := { mem := {}, globals := [] }) rfl ho (K.check_body hc)
  obtain ⟨entry, rest, h4, F, h5⟩ := h3.start
  refine ⟨F + 1, v, m', h2, fun f hf => ?_⟩
  obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by omega⟩
  have hi : initGlobals (lowerModule k) = some ({}, []) := rfl
  have h6 := h5 (g + 1) (by omega) _ (callOk_run A (lowerModule_hosts hc) g)
  simp only [execFn, hi, h4, h1, execBlock, h6, calleeResToOutcome]

end LeanNative.Loop
