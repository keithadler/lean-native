import LeanNative.Proofs.Par.LL.Model

/-!
# Running code with calls; blocks of memory

The rules of `Steps`, `Calls` and `Ends`, and what a well-formed memory gives for an access.
-/

set_option linter.unusedSimpArgs false

namespace ThreadRules.LL

open LeanNative.Backend.TargetIR LeanNative.Backend.LLVMAst

theorem intrinsic_none {g : GlobalSym} (h : g ∉ intrinsics) (args : List LLVMVal) :
    (g == "llvm.trap") = false ∧ intrinsicResult g args = none := by
  simp only [intrinsics, List.mem_cons, List.not_mem_nil, or_false, not_or] at h
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h
  refine ⟨beq_eq_false_iff_ne.mpr h1, ?_⟩
  unfold intrinsicResult
  split <;> first | rfl | exact absurd rfl ‹_›

/-- The end of a block, as in `execBlockBy`. -/
def stepTerm (rc : RunCall) (fn : LLVMFn) (k : Nat) (cur : BlockLabel) (t : Terminator)
    (st' : ExecState) : CalleeRes :=
  match t with
  | .br lbl | .brNoUnroll lbl =>
    match findBlock fn lbl with
    | none => .ub "branch to missing block"
    | some next => execBlockBy rc fn k { st' with prevBlock := some cur } next
  | .condBr condOp tLbl eLbl =>
    match evalOperand st' condOp with
    | .poison => .ub "conditional branch on poison"
    | .bits .i1 c =>
      let lbl := if c == 1#1 then tLbl else eLbl
      match findBlock fn lbl with
      | none => .ub "branch to missing block"
      | some next => execBlockBy rc fn k { st' with prevBlock := some cur } next
    | _ => .ub "conditional branch on non-i1"
  | .switch w scrutOp defLbl cases =>
    match evalOperand st' scrutOp with
    | .poison => .ub "switch on poison"
    | .bits ws sv =>
      if h : ws = w then
        let key : BitVec w.bits := h ▸ sv
        let lbl := (cases.find? (fun pair => pair.fst == key)).map (·.snd) |>.getD defLbl
        match findBlock fn lbl with
        | none => .ub "switch to missing block"
        | some next => execBlockBy rc fn k { st' with prevBlock := some cur } next
      else .ub "switch width mismatch"
    | _ => .ub "switch on non-integer"
  | .ret none => .returned none st'.mem
  | .ret (some (ty, op)) => .returned (some (evalTypedOperand st' ty op)) st'.mem
  | .unreachable => .ub "unreachable"

theorem execBlock_eq {rc : RunCall} {fn : LLVMFn} {k : Nat} {st st' : ExecState} {blk : LLVMBlock}
    (h : execInstrsBy rc (commitPhis st (evalPhis st st.prevBlock blk.phis)) blk.body = .inr st') :
    execBlockBy rc fn (k + 1) st blk = stepTerm rc fn k blk.label blk.term st' := by
  simp only [execBlockBy, h]
  cases blk.term <;> rfl

theorem execInstrs_append (rc : RunCall) (a b : List LLVMInstr) (st st' : ExecState)
    (h : execInstrsBy rc st a = .inr st') :
    execInstrsBy rc st (a ++ b) = execInstrsBy rc st' b := by
  induction a generalizing st with
  | nil => simp only [execInstrsBy, Sum.inr.injEq] at h; subst h; rfl
  | cons i r ih =>
    simp only [List.cons_append, execInstrsBy] at h ⊢
    split at h
    · cases h
    · exact ih _ h


variable {M : LLVMModule} {O : Oracle}

theorem Steps.nil (st : ExecState) : Steps M O st [] st := ⟨0, fun _ _ => rfl⟩

theorem Steps.append {a b : List LLVMInstr} {s t u : ExecState} (h : Steps M O s a t)
    (h' : Steps M O t b u) : Steps M O s (a ++ b) u := by
  obtain ⟨F, h⟩ := h
  obtain ⟨F', h'⟩ := h'
  exact ⟨max F F', fun f hf => by
    rw [execInstrs_append _ _ _ _ _ (h f (by omega))]; exact h' f (by omega)⟩

theorem Steps.of_all {is : List LLVMInstr} {s t : ExecState}
    (h : ∀ rc, execInstrsBy rc s is = .inr t) : Steps M O s is t := ⟨0, fun _ _ => h _⟩

theorem Steps.one {i : LLVMInstr} {s t : ExecState} (h : ∀ rc, stepInstrBy rc s i = .inr t) :
    Steps M O s [i] t := .of_all fun rc => by simp only [execInstrsBy, h]

theorem Steps.cons {i : LLVMInstr} {r : List LLVMInstr} {s t u : ExecState}
    (h : ∀ rc, stepInstrBy rc s i = .inr t) (h' : Steps M O t r u) : Steps M O s (i :: r) u :=
  (Steps.one h).append h'

theorem Steps.call {st st' : ExecState} {dst : Option RegName} {ty : LLVMType} {g : GlobalSym}
    {args : List (LLVMType × Operand)} {vs : List LLVMVal}
    (ha : args.map (fun a => evalTypedOperand st a.1 a.2) = vs) (h : Calls M O st dst ty g vs st')
    -- the evaluator runs the carry-less multiply itself
    (ht : (ty == pclTy) = false := by first | rfl | simp [pclTy] | decide)
    (hu : (ty == cmpTy) = false := by first | rfl | simp [cmpTy] | decide) :
    Steps M O st [.call dst ty g args] st' := by
  obtain ⟨F, h⟩ := h
  refine ⟨F, fun f hf => ?_⟩
  simp only [execInstrsBy, stepInstrBy, ha, RC, ht, hu, Bool.and_false, Bool.false_and, Bool.false_eq_true, ite_false, h f hf]

theorem Calls.fn {fn : LLVMFn} {st s : ExecState} {dst : Option RegName} {ty : LLVMType}
    {args : List LLVMVal} {entry : LLVMBlock} {rest : List LLVMBlock} {rv : Option LLVMVal}
    {m : ByteMem} (hn : fn.name ∉ intrinsics)
    (hf : M.fns.find? (fun f => f.name == fn.name) = some fn) (hc : fn.cc = .ccc)
    (hb : fn.blocks = entry :: rest)
    (ha : bindArgs { mem := st.mem, globals := st.globals } fn.params args = some s)
    (h : Ends M O fn s entry (.returned rv m)) :
    Calls M O st dst ty fn.name args (back st dst ty rv m) := by
  obtain ⟨F, h⟩ := h
  refine ⟨F + 1, fun f hf' => ?_⟩
  obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by omega⟩
  obtain ⟨n1, n2⟩ := intrinsic_none hn args
  have h6 := h g (g + 1) (by omega) (by omega)
  have hcc : (fn.cc != CallingConv.ccc) = false := by rw [hc]; rfl
  simp only [runCallWith, n1, n2, hf, Bool.false_eq_true, ite_false, hcc, hb, ha]
  rw [h6]
  unfold back
  cases dst with
  | none => rfl
  | some d =>
    cases rv with
    | some v => rfl
    | none => simp only []; split <;> rfl

theorem Calls.ext {g : GlobalSym} {st : ExecState} {dst : Option RegName} {ty : LLVMType}
    {args : List LLVMVal} {v : LLVMVal} {m : ByteMem} (h1 : (g == "llvm.trap") = false)
    (h2 : intrinsicResult g args = none) (hf : M.fns.find? (fun f => f.name == g) = none)
    (h : O g args st.mem = some ⟨some v, m⟩) :
    Calls M O st dst ty g args (back st dst ty (some v) m) := by
  refine ⟨1, fun f hf' => ?_⟩
  obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by omega⟩
  simp only [runCallWith, h1, h2, hf, h, Bool.false_eq_true, ite_false]
  cases dst <;> rfl

theorem Calls.void {g : GlobalSym} {st : ExecState} {ty : LLVMType}
    {args : List LLVMVal} {v : Option LLVMVal} {m : ByteMem} (h1 : (g == "llvm.trap") = false)
    (h2 : intrinsicResult g args = none) (hf : M.fns.find? (fun f => f.name == g) = none)
    (h : O g args st.mem = some ⟨v, m⟩) :
    Calls M O st none ty g args { st with mem := m } := by
  refine ⟨1, fun f hf' => ?_⟩
  obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by omega⟩
  simp only [runCallWith, h1, h2, hf, h, Bool.false_eq_true, ite_false]

theorem Ends.ret {fn : LLVMFn} {st st' : ExecState} {b : LLVMBlock} {rv : Option LLVMVal}
    (hp : b.phis = []) (h : Steps M O st b.body st')
    (ht : ∀ rc f, stepTerm rc fn f b.label b.term st' = .returned rv st'.mem) :
    Ends M O fn st b (.returned rv st'.mem) := by
  obtain ⟨F, h⟩ := h
  obtain ⟨l, ph, body, t⟩ := b
  obtain rfl : ph = [] := hp
  refine ⟨F + 1, fun f k h1 h2 => ?_⟩
  obtain ⟨k, rfl⟩ : ∃ g, k = g + 1 := ⟨k - 1, by omega⟩
  rw [execBlock_eq (st' := st') (h f (by omega))]
  exact ht _ _

theorem Ends.cond {fn : LLVMFn} {st st' : ExecState} {b b' : LLVMBlock} {res : CalleeRes}
    {c : Operand} {x : BitVec 1} {t e : BlockLabel}
    (hp : b.phis = []) (h : Steps M O st b.body st') (hc : evalOperand st' c = .bits .i1 x)
    (ht : b.term = .condBr c t e) (hf : findBlock fn (if x == 1#1 then t else e) = some b')
    (h' : Ends M O fn { st' with prevBlock := some b.label } b' res) : Ends M O fn st b res := by
  obtain ⟨F, h⟩ := h
  obtain ⟨F', h'⟩ := h'
  obtain ⟨l, ph, body, tt⟩ := b
  obtain rfl : ph = [] := hp
  obtain rfl : tt = _ := ht
  refine ⟨max F F' + 1, fun f k h1 h2 => ?_⟩
  obtain ⟨k, rfl⟩ : ∃ g, k = g + 1 := ⟨k - 1, by omega⟩
  rw [execBlock_eq (st' := st') (h f (by omega))]
  simp only [stepTerm, hc]
  have go : ∀ o : Option LLVMBlock, o = some b' → (match o with
      | none => CalleeRes.ub "branch to missing block"
      | some next => execBlockBy (RC M O f) fn k { st' with prevBlock := some l } next) = res :=
    fun _ e => e ▸ h' f k (by omega) (by omega)
  exact go _ hf

/-! ## Memory -/

theorem two_pow_bits (w : IntWidth) : 2 ^ w.bits = 2 * 2 ^ (w.bits - 1) := by
  have := w.bits_pos
  rw [← Nat.pow_succ', Nat.succ_eq_add_one, Nat.sub_add_cancel this]

theorem bvSigned_eq (w : IntWidth) (v : BitVec w.bits) : bvSigned w v = v.toInt := by
  unfold bvSigned
  rw [BitVec.toInt_eq_toNat_cond]
  have h := two_pow_bits w
  have h1 : (2 : Int) ^ w.bits = ((2 ^ w.bits : Nat) : Int) := by simp
  have h2 : (2 : Int) ^ (w.bits - 1) = ((2 ^ (w.bits - 1) : Nat) : Int) := by simp
  simp only [h1, h2, Int.ofNat_eq_natCast]
  generalize 2 ^ w.bits = P at *
  generalize 2 ^ (w.bits - 1) = Q at *
  split <;> split <;> omega

theorem readByte_writeAt (m : ByteMem) (a a' : Nat) (c : MemByte) :
    (m.writeAt a c).readByte a' = if a' = a then c else m.readByte a' := by
  unfold ByteMem.readByte
  by_cases e : a' = a
  · rw [e, ByteMem.readAt_writeAt_same, ite_eq_left rfl]
  · rw [ByteMem.readAt_writeAt_ne _ _ _ _ (Ne.symm e), ite_eq_right e]

theorem writeBytes_allocs (m : ByteMem) (a : Nat) (bs : List MemByte) :
    (m.writeBytesAt a bs).allocs = m.allocs ∧ (m.writeBytesAt a bs).nextAlloc = m.nextAlloc := by
  induction bs generalizing m a with
  | nil => exact ⟨rfl, rfl⟩
  | cons b bs ih => exact ih (m.writeAt a b) (a + 1)

theorem readByte_writeBytes_outside (m : ByteMem) (a : Nat) (bs : List MemByte) (q : Nat)
    (h : q < a ∨ a + bs.length ≤ q) : (m.writeBytesAt a bs).readByte q = m.readByte q := by
  unfold ByteMem.readByte
  rw [ByteMem.readAt_writeBytesAt_outside m a bs q h]

theorem Apart.symm {k k' : AllocBlock} (h : Apart k k') : Apart k' k := Or.symm h

theorem Apart.disj {k k' : AllocBlock} (h : Apart k k') : Disj k k' := by
  unfold Apart Disj at *; omega

theorem Apart.not_in {k k' : AllocBlock} (h : Apart k k') {a : Nat} (ha : In a k) : ¬ In a k' :=
  h.disj.not_in ha

theorem WF.heap {m : ByteMem} (h : WF m) : Heap m := ⟨h.sane, h.apart.imp Apart.disj⟩

theorem WF.eq_of_in {m : ByteMem} (h : WF m) {k k' : AllocBlock} (hk : k ∈ m.allocs)
    (hk' : k' ∈ m.allocs) {a : Nat} (ha : In a k) (ha' : In a k') : k = k' :=
  h.heap.eq_of_in hk hk' ha ha'

/-- No block ends where `k` starts. -/
def Lone (m : ByteMem) (k : AllocBlock) : Prop := ∀ k' ∈ m.allocs, k'.base + k'.size ≠ k.base

theorem WF.lone {m : ByteMem} (h : WF m) {k : AllocBlock} (hk : k ∈ m.allocs) : Lone m k := by
  intro k' hk' e
  have s := h.sane k hk
  have hp := h.apart
  generalize m.allocs = l at *
  induction l with
  | nil => cases hk
  | cons x xs ih =>
    rw [List.pairwise_cons] at hp
    rcases List.mem_cons.mp hk with e1 | hk <;> rcases List.mem_cons.mp hk' with e' | hk'
    · subst e1; subst e'; have := s.1; omega
    · have := hp.1 _ hk'; subst e1; unfold Apart at this; omega
    · have := hp.1 _ hk; subst e'; unfold Apart at this; omega
    · exact ih hk hk' hp.2

theorem WF.eq_of_base {m : ByteMem} (h : WF m) {k k' : AllocBlock} (hk : k ∈ m.allocs)
    (hk' : k' ∈ m.allocs) (e : k.base = k'.base) : k = k' :=
  have s := h.sane k hk
  have s' := h.sane k' hk'
  h.eq_of_in hk hk' (a := k.base) ⟨Nat.le_refl _, by have := s.1; omega⟩
    ⟨by omega, by have := s'.1; omega⟩

theorem base_toNat {k : AllocBlock} (h : Sane k) : (BitVec.ofNat 64 k.base).toNat = k.base := by
  have h1 := h.1; have h2 := h.2.2
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]

theorem access_ok {m : ByteMem} (h : Heap m) {k : AllocBlock} (hk : k ∈ m.allocs) {a : BitVec 64}
    {n : Nat} (hn : 0 < n) (h1 : k.base ≤ a.toNat) (h2 : a.toNat + n ≤ k.base + k.size) (wr : Bool)
    (hw : wr = true → k.writable = true) : accessCheck m a n 1 wr = none := by
  have hs := h.sane k hk
  have hin : In a.toNat k := ⟨h1, by omega⟩
  have hf : m.findAlloc a.toNat = some k := by
    unfold ByteMem.findAlloc
    cases e : m.allocs.find? (fun b => b.base ≤ a.toNat && a.toNat < b.base + b.size) with
    | none =>
      have := List.find?_eq_none.mp e k hk
      exact absurd (by simpa [In] using hin) this
    | some k' =>
      have hp := List.find?_some e
      have hm := List.mem_of_find?_eq_some e
      rw [h.eq_of_in hm hk (a := a.toNat) (by simpa [In] using hp) hin]
  have h0 : (a == 0#64) = false := by
    rw [beq_eq_false_iff_ne]; intro e; subst e
    have := hs.2.1; simp at h1; omega
  have hi : m.accessInAlloc a.toNat n wr = true := by
    simp only [ByteMem.accessInAlloc, hf]
    cases wr
    · simp [h1, h2]
    · simp [h1, h2, hw rfl]
  simp only [accessCheck, h0, isAligned_one, hi, Bool.false_eq_true, ite_false, Bool.not_true]
  rfl

theorem toInt_small {v : BitVec 64} (h : v.toNat < 2 ^ 63) : v.toInt = (v.toNat : Int) := by
  rw [BitVec.toInt_eq_toNat_cond]; split <;> omega

theorem step_gepi (rc : RunCall) (st : ExecState) (d : RegName) {p o : Operand} {a v : BitVec 64}
    (hp : evalOperand st p = .ptr a) (ho : evalOperand st o = .bits .i64 v) (hv : v.toNat < 2 ^ 63)
    (hin : st.mem.inboundsInAlloc a.toNat ((a.toNat + v.toNat : Nat) : Int) = true) :
    stepInstrBy rc st (.getelementptr d true (.int .i8) p [(.i64, o)]) =
      .inr (bindReg st d (.ptr (BitVec.ofNat 64 (a.toNat + v.toNat)))) := by
  have hi : bvSigned .i64 v = (v.toNat : Int) := (bvSigned_eq .i64 v).trans (toInt_small hv)
  simp only [stepInstrBy, hp, gepResult, List.any_cons, List.any_nil, ho, isPoison,
    Bool.or_false, Bool.false_eq_true, ite_false, List.mapM_cons, List.mapM_nil, ↓reduceDIte,
    Option.pure_def, Option.bind_eq_bind, Option.bind_some, gepOffset, gepIndexSigned, hi,
    LLVMType.byteSize, IntWidth.byteSize]
  have e : (Int.ofNat a.toNat + Int.ofNat 1 * (v.toNat : Int)) = ((a.toNat + v.toNat : Nat) : Int) := by
    simp
  rw [e, hin, ite_eq_right (by simp), ite_eq_right (by omega)]
  rfl

theorem ofNat_toNat {n : Nat} (h : n < 2 ^ 64) : (BitVec.ofNat 64 n).toNat = n := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h]

theorem Heap.lt {m : ByteMem} (h : Heap m) {p : Nat} (hp : Cell m p) : p + 8 ≤ 2 ^ 64 := by
  obtain ⟨_, k, hk, _, h1, h2⟩ := hp
  have := (h.sane k hk).2.2
  omega

/-- An address inside the block of the base pointer: no poison. -/
theorem step_at (rc : RunCall) {st : ExecState} {r obj : String} {c n : Nat} {k : AllocBlock}
    (h : evalOperand st (.reg obj) = .ptr (BitVec.ofNat 64 c)) (hm : Heap st.mem)
    (hk : k ∈ st.mem.allocs) (hl : Lone st.mem k) (h1 : k.base ≤ c) (h2 : c + n < k.base + k.size) (hn : n < 2 ^ 63) :
    stepInstrBy rc st (at_ r obj n) = .inr (bindReg st r (.ptr (BitVec.ofNat 64 (c + n)))) := by
  have h3 := (hm.sane k hk).2.2
  have hv : (BitVec.ofNat 64 n).toNat = n := ofNat_toNat (by omega)
  have hin : st.mem.inboundsInAlloc c ((c + n : Nat) : Int) = true := by
    unfold ByteMem.inboundsInAlloc
    rw [ite_eq_right (by omega)]
    cases e : st.mem.allocs.find? (fun b => b.base ≤ c && c ≤ b.base + b.size) with
    | none =>
      have := List.find?_eq_none.mp e k hk
      simp at this; omega
    | some k' =>
      have hp := List.find?_some e
      have hp : k'.base ≤ c ∧ c ≤ k'.base + k'.size := by simpa using hp
      have hk' := List.mem_of_find?_eq_some e
      have h0 := hl k' hk'
      have : k' = k := by
        by_cases hc : c < k'.base + k'.size
        · exact hm.eq_of_in hk' hk (a := c) ⟨hp.1, hc⟩ ⟨h1, by omega⟩
        · have := (hm.sane k' hk').1
          exact hm.eq_of_in hk' hk (a := c - 1) ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
      subst this
      simp; omega
  have := step_gepi rc st r h (o := .constInt .i64 (BitVec.ofNat 64 n)) (v := BitVec.ofNat 64 n) rfl
    (by rw [hv]; exact hn) (by rw [hv, ofNat_toNat (by omega)]; exact hin)
  rw [hv, ofNat_toNat (by omega)] at this
  exact this

theorem load8 (rc : RunCall) {st : ExecState} (d : RegName) {o : Operand} {p : Nat}
    (hm : Heap st.mem) (hp : evalOperand st o = .ptr (BitVec.ofNat 64 p)) (h : p % 8 = 0)
    {k : AllocBlock} (hk : k ∈ st.mem.allocs) (h1 : k.base ≤ p) (h2 : p + 8 ≤ k.base + k.size) :
    stepInstrBy rc st (.load d false (.int .i64) o 8) = .inr (bindReg st d (word st.mem p)) := by
  have h3 := (hm.sane k hk).2.2
  have e : (BitVec.ofNat 64 p).toNat = p := ofNat_toNat (by omega)
  have he : effectiveAlign (.int .i64) 8 = 8 := rfl
  have h0 := access_ok hm hk (n := 8) (a := BitVec.ofNat 64 p) (by omega) (by omega) (by omega) false
    (fun h => by cases h)
  have hc : accessCheck st.mem (BitVec.ofNat 64 p) 8 8 false = none := by
    have ha : isAligned (BitVec.ofNat 64 p) 8 = true := by
      have : isPow2 8 = true := by decide
      simp only [isAligned, this, e, h]; rfl
    unfold accessCheck at h0 ⊢
    rw [show isPow2 8 = true by decide, ha]
    rw [show isPow2 1 = true by decide, isAligned_one] at h0
    exact h0
  simp only [stepInstrBy, hp, he, show (LLVMType.int IntWidth.i64).byteSize = 8 from rfl, hc]

/-- A word depends on its eight bytes only. -/
theorem word_congr {m m' : ByteMem} {p : Nat} (hp : p + 8 ≤ 2 ^ 64)
    (h : ∀ a, Word8 p a → m'.readByte a = m.readByte a) : word m' p = word m p := by
  have e : (BitVec.ofNat 64 p).toNat = p := ofNat_toNat (by omega)
  have hb : ∀ n a, p ≤ a → a + n ≤ p + 8 → m'.readBytesAt a n = m.readBytesAt a n := by
    intro n
    induction n with
    | zero => intros; rfl
    | succ n ih =>
      intro a h1 h2
      simp only [ByteMem.readBytesAt, ih (a + 1) (by omega) (by omega)]
      have := h a ⟨h1, by omega⟩
      rw [this]
  have h8 := hb 8 p (Nat.le_refl _) (Nat.le_refl _)
  unfold word loadVal
  rw [e]
  exact congrArg (deserializeVal _) h8

end ThreadRules.LL
