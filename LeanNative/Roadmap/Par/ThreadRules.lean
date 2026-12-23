import LeanNative.Semantics.Equiv
import LeanNative.Roadmap.Replace.LowerSpec
/-! Start and join rules as an instance of `ProgEnv.extCall`; `OmniEval` is not changed.
Evidence for the trust assessment. Not product code. -/
namespace ThreadRules
open LeanNative.IR LeanNative.IR.LNIR0 LeanNative.Semantics

/-! ## Workers do not depend on the rest of the heap -/

/-- Every live object of `h` is live in `h'` with the same content. Counts may differ. -/
def Extends (h h' : Heap) : Prop :=
  ∀ a o, h.lookup? a = some o →
    ∃ o', h'.lookup? a = some o' ∧ o'.tag = o.tag ∧ o'.objs = o.objs ∧ o'.scalars = o.scalars

/-- Operations a worker may use: arithmetic and field reads. -/
def okOp : PrimOp → Bool
  | .isShared | .fnAddr _ => false
  | _ => true

/-- Conditions on words only. -/
def okCond : GuardCond → Bool
  | .varTrue _ | .wordEq .. | .wordUlt .. => true
  | _ => false

theorem cond_transfer {c env} {h h' : Heap} (hc : okCond c = true) : evalGuard c env h' = evalGuard c env h := by
  cases c <;> first | rfl | cases hc

/-- Worker body: no allocation, count, reuse or call; `cases` on literals only, `guard` on words only.
    This is what the proofs need. What a rule accepts is `workerOk`, which is narrower. -/
inductive RO : Code → Prop
  | letLit {d t l k} : RO k → RO (.letLit d t l k)
  | letOp {d t op a k} : okOp op = true → RO k → RO (.letOp d t op a k)
  | cases {s alts d} : (∀ al ∈ alts, ∃ l b, al = Alt.litAlt l b) →
      (∀ l b, Alt.litAlt l b ∈ alts → RO b) → (∀ b, d = some b → RO b) → RO (.cases s alts d)
  | jp {i ps b k} : RO b → RO k → RO (.jp i ps b k)
  | jmp {i a} : RO (.jmp i a)
  | ret {x} : RO (.ret x)
  | guard {c a b} : okCond c = true → RO a → RO b → RO (.guard c a b)

inductive ROJ : JPEntry → Prop
  | mk {i ps ce cj b} : RO b → (∀ e ∈ cj, ROJ e) → ROJ (.mk i ps ce cj b)

theorem Extends.wf {h h' : Heap} (e : Extends h h') {v} (hv : valWellFormed h v = true) :
    valWellFormed h' v = true := by
  cases v <;> simp_all [valWellFormed, Heap.isLive]
  rename_i a
  obtain ⟨o, ho⟩ := Option.isSome_iff_exists.mp hv
  obtain ⟨o', ho', _⟩ := e a o ho
  simp [ho']

theorem op_transfer {h h' : Heap} (e : Extends h h') {op vs v} (hop : okOp op = true)
    (hv : evalPrimOp op vs h = some v) : evalPrimOp op vs h' = some v := by
  cases op
  case copy =>
    match vs, hv with
    | [w], hv =>
      simp only [evalPrimOp] at hv ⊢
      split at hv
      · rename_i hw; simpa [e.wf hw] using hv
      · cases hv
    | [], hv => simp [evalPrimOp] at hv
    | _ :: _ :: _, hv => simp [evalPrimOp] at hv
  case isShared => cases hop
  case fnAddr => cases hop
  case projObj i =>
    match vs, hv with
    | [.ptr a], hv =>
      simp only [evalPrimOp, Option.bind_eq_some_iff] at hv ⊢
      obtain ⟨o, ho, hi⟩ := hv
      obtain ⟨o', ho', _, h2, _⟩ := e a o ho
      exact ⟨o', ho', by rw [h2]; exact hi⟩
    | [], hv => simp [evalPrimOp] at hv
    | [.word _ _], hv => simp [evalPrimOp] at hv
    | [.imm _], hv => simp [evalPrimOp] at hv
    | [.unit], hv => simp [evalPrimOp] at hv
    | _ :: _ :: _, hv => simp [evalPrimOp] at hv
  case projScalar i s =>
    match vs, hv with
    | [.ptr a], hv =>
      cases ho : h.lookup? a with
      | none => simp [evalPrimOp, ho] at hv
      | some o =>
        obtain ⟨o', ho', _, h2, h3⟩ := e a o ho
        simpa [evalPrimOp, ho, ho', h2, h3] using hv
    | [], hv => simp [evalPrimOp] at hv
    | [.word _ _], hv => simp [evalPrimOp] at hv
    | [.imm _], hv => simp [evalPrimOp] at hv
    | [.unit], hv => simp [evalPrimOp] at hv
    | _ :: _ :: _, hv => simp [evalPrimOp] at hv
  case ctorTag =>
    match vs, hv with
    | [.ptr a], hv =>
      cases ho : h.lookup? a with
      | none => simp [evalPrimOp, ho] at hv
      | some o =>
        obtain ⟨o', ho', h1, _⟩ := e a o ho
        simpa [evalPrimOp, ho, ho', h1] using hv
    | [.imm _], hv => simpa [evalPrimOp] using hv
    | [], hv => simp [evalPrimOp] at hv
    | [.word _ _], hv => simp [evalPrimOp] at hv
    | [.unit], hv => simp [evalPrimOp] at hv
    | _ :: _ :: _, hv => simp [evalPrimOp] at hv
  all_goals
    rcases vs with _ | ⟨_ | _ | _ | _, _ | ⟨_ | _ | _ | _, _ | ⟨_ | _ | _ | _, _ | _⟩⟩⟩ <;> exact hv

theorem matchCases_lit {s : Val} {h h' : Heap} {env : VarEnv} {d : Option Code} :
    ∀ {alts : List (Alt Code)} {env' b}, (∀ al ∈ alts, ∃ l b, al = Alt.litAlt l b) →
      matchCases s h env alts d = some (env', b) →
      matchCases s h' env alts d = some (env', b) ∧ ((∃ l, Alt.litAlt l b ∈ alts) ∨ d = some b)
  | [], env', b, _, hm => by
    simp only [matchCases, Option.map_eq_some_iff] at hm ⊢
    obtain ⟨c, hc, he⟩ := hm
    cases he
    exact ⟨⟨_, hc, rfl⟩, .inr hc⟩
  | al :: rest, env', b, hl, hm => by
    obtain ⟨l, c, rfl⟩ := hl al (by simp)
    simp only [matchCases] at hm ⊢
    split at hm
    · rename_i hc; cases hm; simp [hc]
    · rename_i hc
      obtain ⟨h1, h2⟩ := matchCases_lit (h' := h') (fun a ha => hl a (by simp [ha])) hm
      refine ⟨by simp [hc, h1], ?_⟩
      rcases h2 with ⟨l', h2⟩ | h2
      · exact .inl ⟨l', by simp [h2]⟩
      · exact .inr h2

/-- A worker body that finishes in one heap finishes in every extension of it, with the same
    result, and leaves that heap unchanged. -/
theorem transfer {p p' : ProgEnv} {env jps h c Q} (hE : OmniEval p env jps h c Q) :
    RO c → (∀ e ∈ jps, ROJ e) → ∀ h', Extends h h' →
      OmniEval p' env jps h' c (fun v k => k = h' ∧ Q v h) := by
  induction hE with
  | ret hx hw hQ => intro _ _ h' e; exact .ret hx (e.wf hw) ⟨rfl, hQ⟩
  | letLit _ ih => intro hr hj h' e; cases hr with | letLit hk => exact .letLit (ih hk hj h' e)
  | letOp ha hv _ ih =>
    intro hr hj h' e; cases hr with
    | letOp ho hk => exact .letOp ha (op_transfer e ho hv) (ih hk hj h' e)
  | cases hs hm _ ih =>
    intro hr hj h' e; cases hr with
    | cases hl hb hd =>
      obtain ⟨h1, h2⟩ := matchCases_lit (h' := h') hl hm
      refine .cases hs h1 (ih ?_ hj h' e)
      rcases h2 with ⟨l, h2⟩ | h2
      · exact hb _ _ h2
      · exact hd _ h2
  | jp _ ih =>
    intro hr hj h' e; cases hr with
    | jp hb hk =>
      refine .jp (ih hk ?_ h' e)
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact .mk hb hj
      · exact hj x ((List.mem_filter.mp hx).1)
  | jmp ha hf hb _ ih =>
    intro hr hj h' e
    have hJ := hj _ (List.mem_of_find?_eq_some hf)
    cases hJ with
    | mk hB hC =>
      refine .jmp ha hf hb (ih hB ?_ h' e)
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact .mk hB hC
      · exact hC x ((List.mem_filter.mp hx).1)
  | alloc => intro hr; cases hr
  | reuse => intro hr; cases hr
  | rcInc => intro hr; cases hr
  | rcDec => intro hr; cases hr
  | callInternal => intro hr; cases hr
  | callExtern => intro hr; cases hr
  | guardTrue hg _ ih =>
    intro hr hj h' e; cases hr with
    | guard hc ha _ => exact .guardTrue ((cond_transfer hc).trans hg) (ih ha hj h' e)
  | guardFalse hg _ ih =>
    intro hr hj h' e; cases hr with
    | guard hc _ hb => exact .guardFalse ((cond_transfer hc).trans hg) (ih hb hj h' e)

/-! ## The Boolean check of a worker -/

/-- Loads of the words of `args`, then word-only code (`wordCode`): literals of type `i64`, a fixed list
    of operations on `i64`, every type, variable and join point checked. No immediate, box, pointer
    operation, `cases`, call, count or allocation. `args` is no word variable, so nothing else can use it. -/
def workerCode (args : VarId) (words : Nat) (vars : List (VarId × ScalarTy)) : Code → Bool
  | .letOp x ty (.projScalar off .i64) [b] k =>
      b == args && ty == .scalar .i64 && off % 8 == 0 && decide (off / 8 < words) &&
        workerCode args words ((x, .i64) :: vars) k
  | c => LeanNative.Replace.wordCode vars [] c

/-- The whole declaration, for an argument object with `words` words. -/
def workerOk (words : Nat) (d : Decl) : Bool :=
  match d.params with
  | [p] => p.ty == .obj && p.borrow && d.retTy == .scalar .i64 && !d.recursive &&
      workerCode p.id words [] d.body && decide (p.id :: (LeanNative.Replace.binders d.body).1).Nodup &&
      decide (LeanNative.Replace.binders d.body).2.Nodup
  | _ => false

theorem wordCond_ok {vars c} (h : LeanNative.Replace.wordCond vars c = true) : okCond c = true := by
  unfold LeanNative.Replace.wordCond at h; split at h <;> first | rfl | cases h

theorem wordOp_ok {op r} (h : LeanNative.Replace.wordOp op = some r) : okOp op = true := by
  unfold LeanNative.Replace.wordOp at h; split at h <;> first | rfl | cases h

theorem wordCode_ro : ∀ (c : Code) {vars jps}, LeanNative.Replace.wordCode vars jps c = true → RO c
  | .letLit _ _ (.word .i64 _) k, vars, jps, h => by
    simp only [LeanNative.Replace.wordCode, Bool.and_eq_true] at h; exact .letLit (wordCode_ro k h.2)
  | .letOp _ _ op _ k, vars, jps, h => by
    simp only [LeanNative.Replace.wordCode] at h
    split at h
    · rename_i ho; simp only [Bool.and_eq_true] at h; exact .letOp (wordOp_ok ho) (wordCode_ro k h.2)
    · cases h
  | .jp _ _ b k, vars, jps, h => by
    simp only [LeanNative.Replace.wordCode, Bool.and_eq_true] at h; exact .jp (wordCode_ro b h.1.2) (wordCode_ro k h.2)
  | .jmp .., _, _, _ => .jmp
  | .ret _, _, _, _ => .ret
  | .guard _ a b, vars, jps, h => by
    simp only [LeanNative.Replace.wordCode, Bool.and_eq_true] at h
    exact .guard (wordCond_ok h.1.1) (wordCode_ro a h.1.2) (wordCode_ro b h.2)
  | .letLit _ _ (.word .i1 _) _, _, _, h | .letLit _ _ (.word .i8 _) _, _, _, h
  | .letLit _ _ (.word .i16 _) _, _, _, h | .letLit _ _ (.word .i32 _) _, _, _, h
  | .letLit _ _ (.word .usize _) _, _, _, h | .letLit _ _ (.imm _) _, _, _, h
  | .letLit _ _ .unit _, _, _, h | .alloc .., _, _, h | .reuse .., _, _, h | .rcInc .., _, _, h
  | .rcDec .., _, _, h | .call .., _, _, h | .cases .., _, _, h | .unreachable, _, _, h => by
    simp [LeanNative.Replace.wordCode] at h

theorem workerCode_ro {a w} {c : Code} {vars} (h : workerCode a w vars c = true) : RO c := by
  fun_induction workerCode a w vars c with
  | case1 vars x ty off b k ih => simp only [Bool.and_eq_true] at h; exact .letOp rfl (ih h.2)
  | case2 => exact wordCode_ro _ h

theorem workerOk_ro {w d} (h : workerOk w d = true) : RO d.body := by
  unfold workerOk at h
  split at h
  · simp only [Bool.and_eq_true] at h; exact workerCode_ro h.1.1.2
  · cases h

/-! ## The rules -/

def one (a : Addr) (o : HeapObj) : Heap := { cells := [(a, o)], nextAddr := a + 1 }

/-- `r` is the result of worker `d` on argument object `o`, in the heap that holds only `o`. -/
def Yields (d : Decl) (a : Addr) (o : HeapObj) (r : BitVec 64) : Prop :=
  workerOk o.scalars.length d = true ∧ ∃ env, bindParamList d.params [.ptr a] [] = some env ∧
    OmniEval {} env [] (one a o) d.body (fun v _ => v = .word .i64 r)

/-- Record of a running thread; only the model has it. Its count is 0, so `lookup?` never finds it
    and no program operation can read, count, free or reuse it. -/
def rec (c a : Addr) (sc : List (ScalarTy × BitVec 64)) (r : BitVec 64) : HeapObj :=
  { rc := 0, tag := 0, objs := [.ptr c, .ptr a], scalars := (.i64, r) :: sc }

def cellObj (t r : BitVec 64) : HeapObj := { rc := 1, tag := 0, objs := [], scalars := [(.i64, t), (.i64, r)] }
def argsObj (sc : List (ScalarTy × BitVec 64)) : HeapObj := { rc := 1, tag := 0, objs := [], scalars := sc }

def ptrOf : Val → Option Addr
  | .ptr a => some a
  | _ => none
def isRec (x : Addr × HeapObj) : Bool := x.2.rc == 0
/-- Running threads. -/
def recs (h : Heap) : List (Addr × HeapObj) := h.cells.filter isRec
/-- Addresses that running threads will give back. -/
def heldBy (x : Addr × HeapObj) : List Addr := x.2.objs.filterMap ptrOf
def held (h : Heap) : List Addr := (recs h).flatMap heldBy
def addrs (h : Heap) : List Addr := h.cells.map (·.1)

/-- Every address is used once: by an object, or by one running thread; new ones are fresh. -/
structure Inv (h : Heap) : Prop where
  cellsOnce : (addrs h).Nodup
  heldOnce : (held h).Nodup
  apart : ∀ a ∈ held h, a ∉ addrs h
  freshC : ∀ a ∈ addrs h, a < h.nextAddr
  freshH : ∀ a ∈ held h, a < h.nextAddr

/-- No thread is running. -/
def NoRec (h : Heap) : Prop := recs h = []

/-- Heap after an accepted start: both objects are gone, the record is at a fresh address. -/
def started (h : Heap) (c a : Addr) (sc : List (ScalarTy × BitVec 64)) (r : BitVec 64) : Heap :=
  { (((h.eraseCell c).eraseCell a).writeCell h.nextAddr (rec c a sc r)) with nextAddr := h.nextAddr + 1 }

def joined (h : Heap) (p c a : Addr) (sc : List (ScalarTy × BitVec 64)) (t r : BitVec 64) : Heap :=
  ((h.eraseCell p).writeCell c (cellObj t r)).writeCell a (argsObj sc)

/-- Start of worker `d`. The worker is part of the operation, not an argument. -/
def startRule (d : Decl) (args : List Val) (h : Heap) (Q : Val → Heap → Prop) : Prop :=
  ∃ c a t0 r0 sc r, args = [.ptr c, .ptr a] ∧ c ≠ a ∧ Inv h ∧
    h.lookup? c = some (cellObj t0 r0) ∧ h.lookup? a = some (argsObj sc) ∧ Yields d a (argsObj sc) r ∧
    -- refused: any error code; POSIX leaves the thread id word undefined
    (∀ e t, ScalarTy.i32.clamp e = e → e ≠ 0#64 → Q (.word .i32 e) (h.writeCell c (cellObj t r0))) ∧
    -- accepted
    Q (.word .i32 0#64) (started h c a sc r)

/-- A worker is only ever started on an object without pointer fields, and it passed the check for
    exactly the words of that object. So a load at byte `8 * i` with `i` below the number of words is a
    load of scalar field `i` (scalar fields are numbered in 8-byte steps): there is no pointer field
    in front that would shift them. -/
theorem started_args {d v a h Q} (hs : startRule d [v, .ptr a] h Q) :
    ∃ o, h.lookup? a = some o ∧ o.rc = 1 ∧ o.objs = [] ∧ workerOk o.scalars.length d = true := by
  obtain ⟨c, a', t0, r0, sc, r, ha, _, _, _, hl, hy, _⟩ := hs
  cases ha
  exact ⟨_, hl, rfl, rfl, hy.1⟩

def joinRule (args : List Val) (h : Heap) (Q : Val → Heap → Prop) : Prop :=
  ∃ c p a sc r, args = [.ptr c] ∧ Inv h ∧ (p, rec c a sc r) ∈ h.cells ∧
    -- the thread id word has any value afterwards, so no result can depend on it
    ∀ t, Q (.word .i32 0#64) (joined h p c a sc t r)

def startOf (d : Decl) : String := "thread_start:" ++ d.name

def ext (ds : List Decl) (fn : String) (args : List Val) (h : Heap) (Q : Val → Heap → Prop) : Prop :=
  (fn = "thread_join" ∧ joinRule args h Q) ∨
  (fn ≠ "thread_join" ∧ ∃ d ∈ ds, fn = startOf d ∧ (∀ d' ∈ ds, fn = startOf d' → d' = d) ∧ startRule d args h Q)

/-! ## Heap facts -/

theorem mem_write {h : Heap} {a o x} : x ∈ (h.writeCell a o).cells ↔ x = (a, o) ∨ (x ∈ h.cells ∧ x.1 ≠ a) := by
  simp [Heap.writeCell]
theorem mem_erase {h : Heap} {a x} : x ∈ (h.eraseCell a).cells ↔ x ∈ h.cells ∧ x.1 ≠ a := by
  simp [Heap.eraseCell]
theorem mem_addrs {h : Heap} {a} : a ∈ addrs h ↔ ∃ o, (a, o) ∈ h.cells := by simp [addrs]
theorem mem_recs {h : Heap} {x} : x ∈ recs h ↔ x ∈ h.cells ∧ x.2.rc = 0 := by simp [recs, isRec]

theorem lookup_mem {h : Heap} {a o} (hl : h.lookup? a = some o) : (a, o) ∈ h.cells ∧ o.rc ≥ 1 := by
  simp only [Heap.lookup?] at hl
  split at hl
  · rename_i b o' hf
    split at hl
    · cases hl
      have h1 := List.mem_of_find?_eq_some hf
      have h2 := List.find?_some hf
      simp at h2; subst h2; exact ⟨h1, by assumption⟩
    · cases hl
  · cases hl

theorem once {h : Heap} (hn : (addrs h).Nodup) {a o o'} (h1 : (a, o) ∈ h.cells) (h2 : (a, o') ∈ h.cells) : o = o' := by
  unfold addrs at hn
  generalize h.cells = l at *
  induction l with
  | nil => cases h1
  | cons x l ih =>
    simp only [List.map_cons, List.nodup_cons, List.mem_map] at hn
    rcases List.mem_cons.mp h1 with e1 | h1 <;> rcases List.mem_cons.mp h2 with e2 | h2
    · rw [← e1] at e2; cases e2; rfl
    · exact (hn.1 ⟨_, h2, by rw [← e1]⟩).elim
    · exact (hn.1 ⟨_, h1, by rw [← e2]⟩).elim
    · exact ih hn.2 h1 h2

theorem addrs_erase (h : Heap) (a) : addrs (h.eraseCell a) = (addrs h).filter (· != a) := by
  simp only [addrs, Heap.eraseCell, List.filter_map]; rfl
theorem addrs_write (h : Heap) (a o) : addrs (h.writeCell a o) = a :: (addrs h).filter (· != a) := by
  simp only [addrs, Heap.writeCell, List.map_cons, List.filter_map]; rfl

theorem recs_filter {h : Heap} {a} (hx : ∀ o, (a, o) ∈ h.cells → o.rc ≥ 1) :
    (h.cells.filter (·.1 != a)).filter isRec = recs h := by
  rw [List.filter_filter]; unfold recs
  apply List.filter_congr
  rintro ⟨b, o⟩ hb
  by_cases hab : b = a
  · subst hab; have := hx o hb; simp [isRec]; omega
  · simp [hab]

theorem recs_erase {h : Heap} {a} (hx : ∀ o, (a, o) ∈ h.cells → o.rc ≥ 1) : recs (h.eraseCell a) = recs h :=
  recs_filter hx
theorem recs_write {h : Heap} {a o} (ho : o.rc ≥ 1) (hx : ∀ o, (a, o) ∈ h.cells → o.rc ≥ 1) :
    recs (h.writeCell a o) = recs h := by
  have : isRec (a, o) = false := by simp [isRec]; omega
  show ((a, o) :: h.cells.filter (·.1 != a)).filter isRec = _
  rw [List.filter_cons, this]; exact recs_filter hx

/-- An operation that keeps the invariant, the running threads and the next address. -/
structure Keeps (h h' : Heap) : Prop where
  inv : Inv h'
  same : recs h' = recs h
  next : h'.nextAddr = h.nextAddr
  sub : ∀ a ∈ addrs h', a ∈ addrs h

theorem Keeps.refl {h} (hi : Inv h) : Keeps h h := ⟨hi, rfl, rfl, fun _ h => h⟩
theorem Keeps.trans {h1 h2 h3} (a : Keeps h1 h2) (b : Keeps h2 h3) : Keeps h1 h3 :=
  ⟨b.inv, b.same.trans a.same, b.next.trans a.next, fun x hx => a.sub x (b.sub x hx)⟩

theorem live_rc {h : Heap} (hi : Inv h) {a o} (hl : h.lookup? a = some o) : ∀ o', (a, o') ∈ h.cells → o'.rc ≥ 1 := by
  intro o' h'
  obtain ⟨h1, h2⟩ := lookup_mem hl
  cases once hi.cellsOnce h1 h'; exact h2

theorem keeps_erase {h : Heap} (hi : Inv h) {a} (hx : ∀ o, (a, o) ∈ h.cells → o.rc ≥ 1) : Keeps h (h.eraseCell a) := by
  have hr := recs_erase hx
  have hh : held (h.eraseCell a) = held h := by simp only [held, hr]
  have hs : ∀ b ∈ addrs (h.eraseCell a), b ∈ addrs h := by
    intro b hb; rw [addrs_erase] at hb; exact (List.mem_filter.mp hb).1
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, hr, rfl, hs⟩
  · rw [addrs_erase]; exact hi.cellsOnce.filter _
  · rw [hh]; exact hi.heldOnce
  · intro b hb hb'; rw [hh] at hb; exact hi.apart b hb (hs b hb')
  · intro b hb; exact hi.freshC b (hs b hb)
  · intro b hb; rw [hh] at hb; exact hi.freshH b hb

/-- Writing a live object at an address that no running thread uses. -/
theorem inv_write {h : Heap} (hi : Inv h) {a o} (ho : o.rc ≥ 1) (hx : ∀ o, (a, o) ∈ h.cells → o.rc ≥ 1)
    (hh : a ∉ held h) (hf : a < h.nextAddr) : Inv (h.writeCell a o) ∧ recs (h.writeCell a o) = recs h := by
  have hr := recs_write ho hx
  have he : held (h.writeCell a o) = held h := by simp only [held, hr]
  have hs : ∀ b ∈ addrs (h.writeCell a o), b = a ∨ b ∈ addrs h := by
    intro b hb; rw [addrs_write] at hb
    rcases List.mem_cons.mp hb with rfl | hb
    · exact .inl rfl
    · exact .inr (List.mem_filter.mp hb).1
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, hr⟩
  · rw [addrs_write, List.nodup_cons]; exact ⟨by simp, hi.cellsOnce.filter _⟩
  · rw [he]; exact hi.heldOnce
  · intro b hb hb'; rw [he] at hb
    rcases hs b hb' with rfl | hb'
    · exact hh hb
    · exact hi.apart b hb hb'
  · intro b hb
    rcases hs b hb with rfl | hb
    · exact hf
    · exact hi.freshC b hb
  · intro b hb; rw [he] at hb; exact hi.freshH b hb

theorem keeps_write {h : Heap} (hi : Inv h) {a o o'} (hl : h.lookup? a = some o) (ho : o'.rc ≥ 1) :
    Keeps h (h.writeCell a o') := by
  have hm := mem_addrs.mpr ⟨_, (lookup_mem hl).1⟩
  obtain ⟨h1, h2⟩ := inv_write hi ho (live_rc hi hl) (fun hh => hi.apart a hh hm) (hi.freshC a hm)
  refine ⟨h1, h2, rfl, ?_⟩
  intro b hb; rw [addrs_write] at hb
  rcases List.mem_cons.mp hb with rfl | hb
  · exact hm
  · exact (List.mem_filter.mp hb).1

theorem keeps_dec : ∀ fuel,
    (∀ h v n h', heapRcDecAux fuel h v n = some h' → Inv h → Keeps h h') ∧
    (∀ vs h h', heapRcDecList fuel h vs = some h' → Inv h → Keeps h h') := by
  have lst : ∀ fuel, (∀ h v n h', heapRcDecAux fuel h v n = some h' → Inv h → Keeps h h') →
      ∀ vs h h', heapRcDecList fuel h vs = some h' → Inv h → Keeps h h' := by
    intro fuel ha vs
    induction vs with
    | nil => intro h h' he hi; simp [heapRcDecList] at he; subst he; exact .refl hi
    | cons v vs ih =>
      intro h h' he hi
      simp only [heapRcDecList, Option.bind_eq_bind, Option.bind_eq_some_iff] at he
      obtain ⟨h1, e1, e2⟩ := he
      have k1 := ha _ _ _ _ e1 hi
      exact k1.trans (ih _ _ e2 k1.inv)
  have aux : ∀ fuel, (∀ f', fuel = f' + 1 → ∀ vs h h', heapRcDecList f' h vs = some h' → Inv h → Keeps h h') →
      ∀ h v n h', heapRcDecAux fuel h v n = some h' → Inv h → Keeps h h' := by
    intro fuel ih h v n h' he hi
    match n, v with
    | 0, v => simp [heapRcDecAux] at he; obtain ⟨_, rfl⟩ := he; exact .refl hi
    | n + 1, .word _ _ => simp [heapRcDecAux] at he; subst he; exact .refl hi
    | n + 1, .imm _ => simp [heapRcDecAux] at he; subst he; exact .refl hi
    | n + 1, .unit => simp [heapRcDecAux] at he; subst he; exact .refl hi
    | n + 1, .ptr a =>
      simp only [heapRcDecAux, Option.bind_eq_bind, Option.bind_eq_some_iff] at he
      obtain ⟨o, hl, he⟩ := he
      split at he
      · cases he
      · split at he
        · cases he; exact keeps_write hi hl (by simp; omega)
        · cases fuel with
          | zero => cases he
          | succ f' =>
            have k1 := keeps_erase hi (live_rc hi hl)
            exact k1.trans (ih f' rfl _ _ _ he k1.inv)
  intro fuel
  induction fuel with
  | zero => have := aux 0 (by simp); exact ⟨this, lst 0 this⟩
  | succ f ih =>
    have := aux (f + 1) (by intro f' e; cases e; exact ih.2)
    exact ⟨this, lst _ this⟩

theorem keeps_inc {h v n h'} (he : heapRcInc h v n = some h') (hi : Inv h) : Keeps h h' := by
  simp only [heapRcInc] at he
  split at he
  · split at he <;> cases he; exact .refl hi
  · split at he
    · cases he; exact .refl hi
    · cases he; exact .refl hi
    · cases he; exact .refl hi
    · split at he
      · cases he
      · rename_i o hl
        cases he; exact keeps_write hi hl (by have := (lookup_mem hl).2; simp; omega)

theorem inv_next {h : Heap} (hi : Inv h) : Inv { h with nextAddr := h.nextAddr + 1 } :=
  ⟨hi.cellsOnce, hi.heldOnce, hi.apart, fun a ha => Nat.lt_succ_of_lt (hi.freshC a ha),
    fun a ha => Nat.lt_succ_of_lt (hi.freshH a ha)⟩

theorem inv_alloc {h tag objs sc v h'} (he : heapAlloc h tag objs sc = some (v, h')) (hi : Inv h) :
    Inv h' ∧ recs h' = recs h := by
  simp only [heapAlloc] at he
  split at he
  · cases he
  · cases he
    have hf : ∀ o, (h.nextAddr, o) ∉ h.cells := fun o ho =>
      Nat.lt_irrefl _ (hi.freshC _ (mem_addrs.mpr ⟨o, ho⟩))
    exact inv_write (inv_next hi) (a := h.nextAddr) (Nat.le_refl 1) (fun o ho => (hf o ho).elim)
      (fun hh => Nat.lt_irrefl _ (hi.freshH _ hh)) (Nat.lt_succ_self _)

theorem inv_reuse {h s tag objs sc v h'} (he : heapReuse h s tag objs sc = some (v, h')) (hi : Inv h) :
    Inv h' ∧ recs h' = recs h := by
  simp only [heapReuse] at he
  split at he
  · exact inv_alloc he hi
  · rename_i a
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at he
    obtain ⟨o, hl, he⟩ := he
    have hm := mem_addrs.mpr ⟨_, (lookup_mem hl).1⟩
    split at he
    · simp only [Option.bind_eq_some_iff] at he
      obtain ⟨h1, e1, he⟩ := he
      have k0 := keeps_erase hi (live_rc hi hl)
      have k := k0.trans ((keeps_dec _).2 _ _ _ e1 k0.inv)
      have hna : a ∉ addrs h1 := by
        intro hx
        have := ((keeps_dec _).2 _ _ _ e1 k0.inv).sub a hx
        rw [addrs_erase] at this; simp at this
      split at he
      · cases he
      · split at he
        · cases he
          have := inv_write k.inv (a := a) (o := { rc := 1, tag := tag, objs := objs, scalars := sc }) (Nat.le_refl 1)
            (fun o ho => (hna (mem_addrs.mpr ⟨o, ho⟩)).elim)
            (fun hh => hi.apart a (by simpa only [held, k.same] using hh) hm) (by rw [k.next]; exact hi.freshC a hm)
          exact ⟨this.1, this.2.trans k.same⟩
        · have := inv_alloc he k.inv; exact ⟨this.1, this.2.trans k.same⟩
    · simp only [Option.bind_eq_some_iff] at he
      obtain ⟨h1, e1, he⟩ := he
      have k := (keeps_dec _).1 _ _ _ _ e1 hi
      have := inv_alloc he k.inv; exact ⟨this.1, this.2.trans k.same⟩
  · cases he

/-! ## What holds at every step of every program -/

/-- `S` is any relation between the heap before and after that holds when the running threads are
    the same. If the external calls keep it and the invariant, whole programs do. -/
theorem through {p : ProgEnv} {S : Heap → Heap → Prop} (hS : ∀ h h', recs h' = recs h → S h h')
    (hT : ∀ h1 h2 h3, S h1 h2 → S h2 h3 → S h1 h3)
    (hX : ∀ fn args h Q, p.extCall fn args h Q → Inv h → p.extCall fn args h (fun v h' => Q v h' ∧ Inv h' ∧ S h h'))
    {env jps h c Q} (he : OmniEval p env jps h c Q) :
    Inv h → OmniEval p env jps h c (fun v h' => Q v h' ∧ Inv h' ∧ S h h') := by
  have weak : ∀ {env jps h c h0} {Q : Val → Heap → Prop}, S h0 h → OmniEval p env jps h c (fun v h' => Q v h' ∧ Inv h' ∧ S h h') →
      OmniEval p env jps h c (fun v h' => Q v h' ∧ Inv h' ∧ S h0 h') := fun hs he =>
    he.mono (fun v h' ⟨a, b, c⟩ => ⟨a, b, hT _ _ _ hs c⟩)
  induction he with
  | ret a b c => intro hi; exact .ret a b ⟨c, hi, hS _ _ rfl⟩
  | letLit _ ih => intro hi; exact .letLit (ih hi)
  | letOp a b _ ih => intro hi; exact .letOp a b (ih hi)
  | alloc a b c _ ih =>
    intro hi; obtain ⟨h1, h2⟩ := inv_alloc c hi; exact .alloc a b c (weak (hS _ _ h2) (ih h1))
  | reuse a b c d _ ih =>
    intro hi; obtain ⟨h1, h2⟩ := inv_reuse d hi; exact .reuse a b c d (weak (hS _ _ h2) (ih h1))
  | rcInc a b _ ih => intro hi; have k := keeps_inc b hi; exact .rcInc a b (weak (hS _ _ k.same) (ih k.inv))
  | rcDec a b _ ih =>
    intro hi; have k := (keeps_dec _).1 _ _ _ _ b hi; exact .rcDec a b (weak (hS _ _ k.same) (ih k.inv))
  | callInternal a b c _ _ ih1 ih2 =>
    intro hi; exact .callInternal a b c (ih1 hi) (fun v hm ⟨q, i, s⟩ => weak s (ih2 v hm q i))
  | callExtern a b c _ ih =>
    intro hi; exact .callExtern a b (hX _ _ _ _ c hi) (fun v hm ⟨q, i, s⟩ => weak s (ih v hm q i))
  | cases a b _ ih => intro hi; exact .cases a b (ih hi)
  | jp _ ih => intro hi; exact .jp (ih hi)
  | jmp a b c _ ih => intro hi; exact .jmp a b c (ih hi)
  | guardTrue a _ ih => intro hi; exact .guardTrue a (ih hi)
  | guardFalse a _ ih => intro hi; exact .guardFalse a (ih hi)

/-! ## Start and join keep the invariant -/

theorem lookup_none {h : Heap} {a} (hn : a ∉ addrs h) : h.lookup? a = none := by
  cases hl : h.lookup? a with
  | none => rfl
  | some o => exact (hn (mem_addrs.mpr ⟨_, (lookup_mem hl).1⟩)).elim

/-- While a thread runs, neither of its two objects is live. With `through` this holds at every step. -/
theorem held_dead {h : Heap} (hi : Inv h) {a} (hh : a ∈ held h) : h.lookup? a = none :=
  lookup_none (hi.apart a hh)

theorem rec_held {h : Heap} {p c a sc r} (hp : (p, rec c a sc r) ∈ h.cells) : c ∈ held h ∧ a ∈ held h := by
  have : (p, rec c a sc r) ∈ recs h := mem_recs.mpr ⟨hp, rfl⟩
  constructor <;> exact List.mem_flatMap.mpr ⟨_, this, by simp [heldBy, rec, ptrOf]⟩

theorem lookup_erase_ne (h : Heap) {a b} (hab : a ≠ b) : (h.eraseCell a).lookup? b = h.lookup? b := by
  simp only [Heap.lookup?, Heap.eraseCell, List.find?_filter]
  congr 2; funext x; by_cases hx : x.1 = b <;> simp [hx, Ne.symm hab]

theorem inv_started {h : Heap} (hi : Inv h) {c a oc oa} (sc r) (hca : c ≠ a)
    (hc : h.lookup? c = some oc) (ha : h.lookup? a = some oa) :
    Inv (started h c a sc r) ∧ recs (started h c a sc r) = (h.nextAddr, rec c a sc r) :: recs h := by
  have mc := mem_addrs.mpr ⟨_, (lookup_mem hc).1⟩
  have ma := mem_addrs.mpr ⟨_, (lookup_mem ha).1⟩
  have k1 := keeps_erase hi (live_rc hi hc)
  have k := k1.trans (keeps_erase k1.inv (live_rc k1.inv ((lookup_erase_ne h hca).trans ha)))
  have nn : ∀ x ∈ ((h.eraseCell c).eraseCell a).cells, (x.1 != h.nextAddr) = true := by
    intro x hx
    have := hi.freshC _ (k.sub x.1 (mem_addrs.mpr ⟨x.2, hx⟩))
    simpa using Nat.ne_of_lt this
  have hr : recs (started h c a sc r) = (h.nextAddr, rec c a sc r) :: recs h := by
    show ((h.nextAddr, rec c a sc r) :: ((h.eraseCell c).eraseCell a).cells.filter (·.1 != h.nextAddr)).filter isRec = _
    rw [List.filter_eq_self.mpr nn, List.filter_cons_of_pos (by rfl)]
    exact congrArg _ k.same
  have hh : held (started h c a sc r) = c :: a :: held h := by
    simp only [held, hr, List.flatMap_cons]; rfl
  have hs : ∀ b ∈ addrs (started h c a sc r), b = h.nextAddr ∨ (b ∈ addrs h ∧ b ≠ c ∧ b ≠ a) := by
    intro b hb
    change b ∈ addrs (((h.eraseCell c).eraseCell a).writeCell h.nextAddr (rec c a sc r)) at hb
    rw [addrs_write, addrs_erase, addrs_erase] at hb
    rcases List.mem_cons.mp hb with rfl | hb
    · exact .inl rfl
    · obtain ⟨hb, _⟩ := List.mem_filter.mp hb
      obtain ⟨hb, h3⟩ := List.mem_filter.mp hb
      obtain ⟨hb, h2⟩ := List.mem_filter.mp hb
      exact .inr ⟨hb, by simpa using h2, by simpa using h3⟩
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, hr⟩
  · change (addrs (((h.eraseCell c).eraseCell a).writeCell h.nextAddr (rec c a sc r))).Nodup
    rw [addrs_write, List.nodup_cons]; exact ⟨by simp, k.inv.cellsOnce.filter _⟩
  · rw [hh, List.nodup_cons, List.nodup_cons]
    refine ⟨?_, fun x => hi.apart a x ma, hi.heldOnce⟩
    intro x; rcases List.mem_cons.mp x with x | x
    · exact hca x
    · exact hi.apart c x mc
  · intro b hb hb'
    rw [hh] at hb
    have lt : b < h.nextAddr := by
      rcases List.mem_cons.mp hb with rfl | hb
      · exact hi.freshC _ mc
      · rcases List.mem_cons.mp hb with rfl | hb
        · exact hi.freshC _ ma
        · exact hi.freshH _ hb
    rcases hs b hb' with e | ⟨h1, h2, h3⟩
    · exact Nat.ne_of_lt lt e
    · rcases List.mem_cons.mp hb with e | hb
      · exact h2 e
      · rcases List.mem_cons.mp hb with e | hb
        · exact h3 e
        · exact hi.apart b hb h1
  · intro b hb
    show b < h.nextAddr + 1
    rcases hs b hb with e | ⟨h1, _⟩
    · rw [e]; exact Nat.lt_succ_self _
    · exact Nat.lt_succ_of_lt (hi.freshC b h1)
  · intro b hb
    show b < h.nextAddr + 1
    rw [hh] at hb
    rcases List.mem_cons.mp hb with rfl | hb
    · exact Nat.lt_succ_of_lt (hi.freshC _ mc)
    · rcases List.mem_cons.mp hb with rfl | hb
      · exact Nat.lt_succ_of_lt (hi.freshC _ ma)
      · exact Nat.lt_succ_of_lt (hi.freshH _ hb)

theorem one_owner {l : List (Addr × HeapObj)} (hn : (l.flatMap heldBy).Nodup) {x y b}
    (hx : x ∈ l) (hy : y ∈ l) (bx : b ∈ heldBy x) (by' : b ∈ heldBy y) : x = y := by
  induction l with
  | nil => cases hx
  | cons z l ih =>
    rw [List.flatMap_cons, List.nodup_append] at hn
    obtain ⟨_, n2, n3⟩ := hn
    rcases List.mem_cons.mp hx with e1 | hx1 <;> rcases List.mem_cons.mp hy with e2 | hy1
    · rw [e1, e2]
    · rw [e1] at bx; exact (n3 b bx b (List.mem_flatMap.mpr ⟨_, hy1, by'⟩) rfl).elim
    · rw [e2] at by'; exact (n3 b by' b (List.mem_flatMap.mpr ⟨_, hx1, bx⟩) rfl).elim
    · exact ih n2 hx1 hy1

theorem inv_joined {h : Heap} (hi : Inv h) {p c a sc r} (t) (hp : (p, rec c a sc r) ∈ h.cells) :
    Inv (joined h p c a sc t r) ∧ recs (joined h p c a sc t r) = (recs h).filter (·.1 != p) := by
  obtain ⟨hc, ha⟩ := rec_held hp
  have hpr : (p, rec c a sc r) ∈ recs h := mem_recs.mpr ⟨hp, rfl⟩
  have hr : recs (h.eraseCell p) = (recs h).filter (·.1 != p) := by
    simp only [recs, Heap.eraseCell, List.filter_filter]
    apply List.filter_congr; intro x _; exact Bool.and_comm _ _
  have hhs : ∀ b ∈ held (h.eraseCell p), b ∈ held h ∧ b ≠ c ∧ b ≠ a := by
    intro b hb
    obtain ⟨y, hy, hby⟩ := List.mem_flatMap.mp hb
    rw [hr] at hy
    obtain ⟨hy, hyp⟩ := List.mem_filter.mp hy
    have ne : ∀ b', b' ∈ heldBy (p, rec c a sc r) → b ≠ b' := by
      intro b' hb' e; subst e
      have := one_owner hi.heldOnce hy hpr hby hb'
      subst this; simp at hyp
    exact ⟨List.mem_flatMap.mpr ⟨y, hy, hby⟩, ne c (by simp [heldBy, rec, ptrOf]), ne a (by simp [heldBy, rec, ptrOf])⟩
  have hso : (held (h.eraseCell p)).Nodup := by
    have : (held (h.eraseCell p)).Sublist (held h) := by
      simp only [held, hr]
      generalize recs h = l
      induction l with
      | nil => exact .slnil
      | cons x l ih =>
        rw [List.filter_cons]; split
        · rw [List.flatMap_cons, List.flatMap_cons]; exact (List.Sublist.refl _).append ih
        · rw [List.flatMap_cons]; exact ih.trans (List.sublist_append_right _ _)
    exact this.nodup hi.heldOnce
  have hsub : ∀ b ∈ addrs (h.eraseCell p), b ∈ addrs h := by
    intro b hb; rw [addrs_erase] at hb; exact (List.mem_filter.mp hb).1
  have i1 : Inv (h.eraseCell p) :=
    ⟨by rw [addrs_erase]; exact hi.cellsOnce.filter _, hso, fun b hb hb' => hi.apart b (hhs b hb).1 (hsub b hb'),
      fun b hb => hi.freshC b (hsub b hb), fun b hb => hi.freshH b (hhs b hb).1⟩
  obtain ⟨i2, r2⟩ := inv_write i1 (a := c) (o := cellObj t r) (Nat.le_refl 1)
    (fun o ho => (hi.apart c hc (hsub c (mem_addrs.mpr ⟨o, ho⟩))).elim) (fun x => (hhs c x).2.1 rfl) (hi.freshH c hc)
  have hac : a ≠ c := by
    intro e; subst e
    have n := hi.heldOnce
    obtain ⟨l1, l2, e⟩ := List.append_of_mem hpr
    simp only [held, e, List.flatMap_append, List.flatMap_cons] at n
    have n := (List.nodup_append.mp (List.nodup_append.mp n).2.1).1
    simp [heldBy, rec, ptrOf] at n
  obtain ⟨i3, r3⟩ := inv_write i2 (a := a) (o := argsObj sc) (Nat.le_refl 1)
    (fun o ho => by
      rcases mem_write.mp ho with e | ⟨ho, _⟩
      · exact (hac (congrArg (·.1) e)).elim
      · exact (hi.apart a ha (hsub a (mem_addrs.mpr ⟨o, ho⟩))).elim)
    (fun x => (hhs a (by simpa only [held, r2] using x)).2.2 rfl) (hi.freshH a ha)
  exact ⟨i3, r3.trans (r2.trans hr)⟩

/-- A thread cannot be joined twice. -/
theorem no_second_join {h : Heap} (hi : Inv h) {p c a sc r t Q} (hp : (p, rec c a sc r) ∈ h.cells) :
    ¬ joinRule [.ptr c] (joined h p c a sc t r) Q := by
  rintro ⟨c', p', a', sc', r', e, i, hp', _⟩
  cases e
  refine i.apart c (rec_held hp').1 ?_
  have hca : c ≠ a := by
    intro e; subst e
    have n := i.heldOnce
    obtain ⟨l1, l2, e⟩ := List.append_of_mem (mem_recs.mpr ⟨hp, rfl⟩ : (p, rec c c sc r) ∈ recs h)
    have n := hi.heldOnce
    simp only [held, e, List.flatMap_append, List.flatMap_cons] at n
    have n := (List.nodup_append.mp (List.nodup_append.mp n).2.1).1
    simp [heldBy, rec, ptrOf] at n
  simp only [joined, addrs_write]
  exact List.mem_cons_of_mem _ (List.mem_filter.mpr ⟨List.mem_cons_self, by simpa using hca⟩)

/-- Neither object can be started again while its thread runs, nor joined without a thread. -/
theorem no_restart {d c y h Q} (hc : h.lookup? c = none) : ¬ startRule d [.ptr c, y] h Q := by
  rintro ⟨_, _, _, _, _, _, ha, _, _, h1, _⟩
  cases ha; rw [hc] at h1; cases h1

/-! ## The rules are consistent -/

theorem startOf_ne (d : Decl) : startOf d ≠ "thread_join" := by
  intro h
  have := congrArg String.toList h
  simp only [startOf, String.toList_append] at this
  have h2 : ("thread_start:".toList ++ d.name.toList).take 8 = "thread_join".toList.take 8 := by rw [this]
  rw [List.take_append_of_le_length (by decide)] at h2
  exact absurd h2 (by decide)

theorem ext_serial (ds ds') : ExternSerial { decls := ds', extCall := ext ds } := by
  rintro fn args h Q (⟨_, c, p, a, sc, r, _, _, _, hq⟩ | ⟨_, d, _, _, _, c, a, t0, r0, sc, r, _, _, _, _, _, _, _, hq⟩)
  · exact ⟨_, _, hq 0⟩
  · exact ⟨_, _, hq⟩

theorem Yields.unique {d a o r r'} (h1 : Yields d a o r) (h2 : Yields d a o r') : r = r' := by
  obtain ⟨_, e1, b1, x1⟩ := h1
  obtain ⟨_, e2, b2, x2⟩ := h2
  rw [b1] at b2; cases b2
  obtain ⟨v, _, hv, hw⟩ := OmniEval.nonempty (ExternSerial.empty []) (OmniEval.conj (ExternDet.empty []) x1 x2)
  rw [hv] at hw; injection hw

theorem ext_det (ds ds') : ExternDet { decls := ds', extCall := ext ds } := by
  intro fn args h Q1 Q2 h1 h2
  rcases h1 with ⟨f1, h1⟩ | ⟨f1, d, hd, fd, ud, h1⟩ <;> rcases h2 with ⟨f2, h2⟩ | ⟨f2, d2, hd2, fd2, _, h2⟩
  · obtain ⟨c, p, a, sc, r, ha, hi, hp, q1⟩ := h1
    obtain ⟨c2, p2, a2, sc2, r2, ha2, _, hp2, q2⟩ := h2
    rw [ha] at ha2; cases ha2
    have := one_owner hi.heldOnce (mem_recs.mpr ⟨hp, rfl⟩) (mem_recs.mpr ⟨hp2, rfl⟩) (b := c)
      (by simp [heldBy, rec, ptrOf]) (by simp [heldBy, rec, ptrOf])
    simp only [rec, Prod.mk.injEq, HeapObj.mk.injEq, List.cons.injEq, Val.ptr.injEq] at this
    obtain ⟨rfl, _, _, ⟨_, rfl, _⟩, ⟨_, rfl⟩, rfl⟩ := this
    exact .inl ⟨f1, c, p, a, sc, r, ha, hi, hp, fun t => ⟨q1 t, q2 t⟩⟩
  · exact (f2 f1).elim
  · exact (f1 f2).elim
  · cases ud d2 hd2 fd2
    obtain ⟨c, a, t0, r0, sc, r, ha, hca, hi, hc, hh, hy, q1, q1'⟩ := h1
    obtain ⟨c2, a2, t2, r2, sc2, r2', ha2, _, _, hc2, hh2, hy2, q2, q2'⟩ := h2
    rw [ha] at ha2; cases ha2
    rw [hc] at hc2; cases hc2
    rw [hh] at hh2; cases hh2
    cases hy.unique hy2
    exact .inr ⟨f1, d, hd, fd, ud, c, a, t0, r0, sc, r, ha, hca, hi, hc, hh, hy,
      fun e t x y => ⟨q1 e t x y, q2 e t x y⟩, q1', q2'⟩

/-- The premise of start covers whatever else the heap holds while the thread runs. -/
theorem Yields.anyHeap {d a o r} (hy : Yields d a o r) (ho : o.rc ≥ 1) {p : ProgEnv} {h' : Heap} {o'}
    (hl : h'.lookup? a = some o') (h1 : o'.tag = o.tag) (h2 : o'.objs = o.objs) (h3 : o'.scalars = o.scalars) :
    ∃ env, bindParamList d.params [.ptr a] [] = some env ∧
      OmniEval p env [] h' d.body (fun v k => k = h' ∧ v = .word .i64 r) := by
  obtain ⟨hr, env, hb, he⟩ := hy
  refine ⟨env, hb, transfer he (workerOk_ro hr) (by simp) h' ?_⟩
  intro b x hx
  by_cases hab : a = b
  · subst hab
    simp [one, Heap.lookup?, ho] at hx
    subst hx; exact ⟨o', hl, h1, h2, h3⟩
  · simp [one, Heap.lookup?, List.find?, hab] at hx

/-! ## Whole programs -/

theorem start_keeps {ds fn args h Q} (hf : fn ≠ "thread_join") (hx : ext ds fn args h Q) :
    ext ds fn args h (fun v h' => Q v h' ∧ Inv h' ∧ ∀ x ∈ recs h, x ∈ recs h') := by
  rcases hx with ⟨f, _⟩ | ⟨f, d, hd, fd, ud, c, a, t0, r0, sc, r, ha, hca, hi, hc, hh, hy, q1, q2⟩
  · exact (hf f).elim
  refine .inr ⟨f, d, hd, fd, ud, c, a, t0, r0, sc, r, ha, hca, hi, hc, hh, hy, ?_, ?_⟩
  · intro e t h1 h2
    have k := keeps_write hi hc (o' := cellObj t r0) (Nat.le_refl 1)
    exact ⟨q1 e t h1 h2, k.inv, fun x hx => by rw [k.same]; exact hx⟩
  · obtain ⟨i, s⟩ := inv_started hi sc r hca hc hh
    exact ⟨q2, i, fun x hx => by rw [s]; exact List.mem_cons_of_mem _ hx⟩

/-- Every program that starts in a heap with the invariant keeps it to the end, threads included. -/
theorem inv_always {ds ds' env jps h c Q} (he : OmniEval { decls := ds', extCall := ext ds } env jps h c Q)
    (hi : Inv h) : OmniEval { decls := ds', extCall := ext ds } env jps h c (fun v h' => Q v h' ∧ Inv h') := by
  refine (through (S := fun _ _ => True) (by simp) (by simp) ?_ he hi).mono (fun v h' ⟨a, b, _⟩ => ⟨a, b⟩)
  intro fn args h Q hx hi
  by_cases hf : fn = "thread_join"
  · rcases hx with ⟨f, c, p, a, sc, r, ha, hi, hp, q⟩ | ⟨f, _⟩
    · exact .inl ⟨f, c, p, a, sc, r, ha, hi, hp, fun t => ⟨q t, (inv_joined hi t hp).1, trivial⟩⟩
    · exact (f hf).elim
  · have hx := start_keeps hf hx
    rcases hx with ⟨f, _⟩ | ⟨f, d, hd, fd, ud, c, a, t0, r0, sc, r, ha, hca, hi, hc, hh, hy, q1, q2⟩
    · exact (hf f).elim
    · exact .inr ⟨f, d, hd, fd, ud, c, a, t0, r0, sc, r, ha, hca, hi, hc, hh, hy,
        fun e t x y => ⟨(q1 e t x y).1, (q1 e t x y).2.1, trivial⟩, q2.1, q2.2.1, trivial⟩

/-- All of `ext` except the join. -/
def noJoin (ds : List Decl) (fn : String) (args : List Val) (h : Heap) (Q : Val → Heap → Prop) : Prop :=
  fn ≠ "thread_join" ∧ ext ds fn args h Q

/-- With a thread running, a program that does not join cannot promise to end without one. -/
theorem must_join {ds ds' env jps h c Q} (hi : Inv h) (hr : ¬ NoRec h)
    (he : OmniEval { decls := ds', extCall := noJoin ds } env jps h c Q) : ¬ ∀ v h', Q v h' → NoRec h' := by
  intro hq
  obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil _ hr
  have ht := through (p := { decls := ds', extCall := noJoin ds }) (S := fun h h' => ∀ x ∈ recs h, x ∈ recs h') (fun h h' e x hx => by rw [e]; exact hx)
    (fun _ _ _ a b x hx => b x (a x hx)) (fun fn args h Q hx _ => ⟨hx.1, start_keeps hx.1 hx.2⟩) he hi
  have hs : ExternSerial { decls := ds', extCall := noJoin ds } := fun fn args h Q hx => ext_serial ds ds' fn args h Q hx.2
  obtain ⟨v, h', q, _, k⟩ := OmniEval.nonempty hs ht
  have := k x hx
  rw [hq v h' q] at this; cases this
/-! ## One chunk, whole parent: both start outcomes give the same value -/

abbrev i64 : LNIRType := .scalar .i64
abbrev i32 : LNIRType := .scalar .i32

/-- Worker: reads its word and squares it. -/
def sqBody : Code :=
  .letOp 1 i64 (.projScalar 0 .i64) [0] <| .letOp 2 i64 (.mul .i64) [1, 1] <| .ret 2
def sq : Decl := { name := "sq", params := [{ id := 0, ty := .obj, borrow := true }], retTy := i64, body := sqBody }

/-- Start; joined or run by the caller; free both objects; return. -/
def parent : Code :=
  .letLit 1 i64 (.word .i64 0) <| .alloc 2 0 [] [(1, .i64), (1, .i64)] <| .alloc 3 0 [] [(0, .i64)] <|
  .call 5 i32 "thread_start:sq" [2, 3] <|
  .jp 1 [{ id := 9, ty := i64 }] (.rcDec 2 1 <| .rcDec 3 1 <| .ret 9) <|
  .cases 5 [.litAlt (.word .i32 0)
      (.call 6 i32 "thread_join" [2] <| .letOp 7 i64 (.projScalar 8 .i64) [2] <| .jmp 1 [7])]
    (some (.call 8 i64 "sq" [3] <| .jmp 1 [8]))

def prog : ProgEnv := { decls := [sq], extCall := ext [sq] }

theorem sq_accepted : workerOk 1 sq = true := by decide

theorem clamp64 (x : BitVec 64) : ScalarTy.i64.clamp x = x := by
  have h : ScalarTy.i64.mask64 = BitVec.allOnes 64 := by decide
  rw [ScalarTy.clamp, h, BitVec.and_allOnes]

theorem beq64 : (ScalarTy.i64 == ScalarTy.i64) = true := by decide

theorem sq_yields (a : Addr) (x : BitVec 64) : Yields sq a (argsObj [(.i64, x)]) (x * x) := by
  refine ⟨sq_accepted, [(0, .ptr a)], rfl, ?_⟩
  refine .letOp (argVals := [.ptr a]) (v := .word .i64 x) rfl ?_ ?_
  · simp [evalPrimOp, one, Heap.lookup?, argsObj, lookupScalarAtByte?, clamp64, beq64]
  refine .letOp (argVals := [.word .i64 x, .word .i64 x]) (v := .word .i64 (x * x)) rfl ?_ ?_
  · simp [evalPrimOp, clamp64, beq64]
  exact .ret rfl rfl rfl

theorem dec_last {n nx : Nat} {a o rest} (hl : ({ cells := rest, nextAddr := nx } : Heap).lookup? a = some o)
    (hr : o.rc = 1) (ho : o.objs = []) (hn : rest.length = n + 1) :
    heapRcDec { cells := rest, nextAddr := nx } (.ptr a) 1 =
      some (({ cells := rest, nextAddr := nx } : Heap).eraseCell a) := by
  simp [heapRcDec, hn, heapRcDecAux, hl, hr, ho, heapRcDecList]

/-- For every input, every outcome of the start gives `x * x`, an empty heap and no running thread. -/
theorem parent_ok (x : BitVec 64) :
    OmniEval prog [(0, .word .i64 x)] [] {} parent
      (fun v h => v = .word .i64 (x * x) ∧ h.cells = [] ∧ NoRec h) := by
  have fin : ∀ n, NoRec { cells := [], nextAddr := n } := by
    intro n; rfl
  refine .letLit ?_
  refine .alloc (objVals := []) (scPairs := [(.i64, 0), (.i64, 0)]) rfl rfl rfl ?_
  refine .alloc (objVals := []) (scPairs := [(.i64, x)]) rfl (by simp [VarEnv.lookup?, VarEnv.bind, evalLit, clamp64, beq64]) rfl ?_
  refine .callExtern (argVals := [.ptr 0, .ptr 1])
    (Qmid := fun v h => (∃ e t, ScalarTy.i32.clamp e = e ∧ e ≠ 0#64 ∧ v = .word .i32 e ∧
        h.cells = [(0, cellObj t 0), (1, argsObj [(.i64, x)])]) ∨
      (v = .word .i32 0#64 ∧ h = { cells := [(2, rec 0 1 [(.i64, x)] (x * x))], nextAddr := 3 }))
    rfl rfl ?_ ?_
  · refine .inr ⟨by decide, sq, by simp, rfl, by simp, 0, 1, 0, 0, [(.i64, x)], x * x, rfl, by decide,
      ?_, rfl, rfl, sq_yields _ _, ?_, ?_⟩
    · constructor <;> simp [addrs, held, recs, isRec, Heap.writeCell]
    · intro e t h1 h2; exact .inl ⟨e, t, h1, h2, rfl, rfl⟩
    · exact .inr ⟨rfl, rfl⟩
  rintro v h (⟨e, t, h1, h2, rfl, hc⟩ | ⟨rfl, rfl⟩)
  · obtain ⟨cells, n⟩ := h; cases hc
    have hbr : ∀ (h : Heap) (env : VarEnv) (b c : Code),
        matchCases (.word .i32 e) h env [.litAlt (.word .i32 0) b] (some c) = some (env, c) := by
      intro h env b c
      have hz : ScalarTy.i32.clamp (ScalarTy.i32.clamp 0#64) = 0#64 := by decide
      have : (Val.word .i32 0#64 == Val.word .i32 e) = false :=
        by
          have h0 : (0#64 == e) = false := beq_eq_false_iff_ne.mpr (Ne.symm h2)
          show (ScalarTy.i32 == ScalarTy.i32 && 0#64 == e) = false
          rw [h0, Bool.and_false]
      simp [matchCases, evalLit, Lit.normalized, hz, this]
    refine .jp (.cases (branch := .call 8 i64 "sq" [3] (.jmp 1 [8])) rfl (hbr _ _ _ _) ?_)
    · refine .callInternal (argVals := [.ptr 1]) (d := sq) (Qmid := fun v k => k = { cells := [(0, cellObj t 0), (1, argsObj [(.i64, x)])], nextAddr := n } ∧ v = .word .i64 (x * x))
        rfl rfl rfl ?_ ?_
      · obtain ⟨env, hb, he⟩ := (sq_yields 1 x).anyHeap (p := prog) (o' := argsObj [(.i64, x)])
          (h' := { cells := [(0, cellObj t 0), (1, argsObj [(.i64, x)])], nextAddr := n }) (Nat.le_refl 1) rfl rfl rfl rfl
        cases hb; exact he
      · rintro _ _ ⟨rfl, rfl⟩
        exact .jmp rfl rfl rfl (.rcDec (h' := { cells := [(1, argsObj [(.i64, x)])], nextAddr := n }) rfl (dec_last (n := 1) rfl rfl rfl rfl)
          (.rcDec (h' := { cells := [], nextAddr := n }) rfl (dec_last (n := 0) rfl rfl rfl rfl) (.ret rfl rfl ⟨rfl, rfl, fin _⟩)))
  · refine .jp (.cases rfl rfl ?_)
    refine .callExtern (argVals := [.ptr 0])
      (Qmid := fun v h => ∃ t, v = .word .i32 0#64 ∧
        h = { cells := [(1, argsObj [(.i64, x)]), (0, cellObj t (x * x))], nextAddr := 3 }) rfl rfl ?_ ?_
    · refine .inl ⟨rfl, 0, 2, 1, [(.i64, x)], x * x, rfl, ?_, by simp, fun t => ⟨t, rfl, rfl⟩⟩
      constructor <;> simp [addrs, held, recs, isRec, heldBy, rec, ptrOf, List.filterMap]
    rintro _ _ ⟨t, rfl, rfl⟩
    refine .letOp (argVals := [.ptr 0]) (v := .word .i64 (x * x)) rfl ?_ ?_
    · simp [evalPrimOp, Heap.lookup?, cellObj, lookupScalarAtByte?, clamp64, ScalarTy.byteSize, beq64]
    exact .jmp rfl rfl rfl (.rcDec (h' := { cells := [(1, argsObj [(.i64, x)])], nextAddr := 3 }) rfl (dec_last (n := 1) rfl rfl rfl rfl)
          (.rcDec (h' := { cells := [], nextAddr := 3 }) rfl (dec_last (n := 0) rfl rfl rfl rfl) (.ret rfl rfl ⟨rfl, rfl, fin _⟩)))


/-! ## The two parents that passed under draft 3 (found by the reviewer Astra) -/

/-- An immediate instead of the worker: there is nowhere left to put one. -/
theorem no_forged_worker {d x y z h Q} : ¬ startRule d [x, .imm y, z] h Q ∧ ¬ startRule d [x, .imm y] h Q := by
  constructor <;> rintro ⟨_, _, _, _, _, _, ha, _⟩ <;> cases ha

/-- Start, raise the count of an object, return without a join. -/
def skipJoin : Code :=
  .call 5 i32 "thread_start:sq" [2, 3] <| .rcInc 3 1 <| .letLit 9 i64 (.word .i64 9) <| .ret 9

/-- Under draft 3 it ended without a private object from a heap whose next address was in use.
    Now it has no derivation from any heap, whatever is promised about the result. -/
theorem skipJoin_none {env jps h Q} : ¬ OmniEval prog env jps h skipJoin Q := by
  intro he
  cases he with
  | callInternal _ hd _ _ _ => simp [prog, sq] at hd
  | callExtern ha _ hx hk =>
    rcases hx with ⟨f, _⟩ | ⟨_, d, _, _, _, c, a, t0, r0, sc, r, hv, hca, hi, hc, ho, _, _, q⟩
    · exact absurd f (by decide)
    · subst hv
      have hl : (started h c a sc r).lookup? a = none :=
        have i := inv_started hi sc r hca hc ho
        held_dead i.1 (by simp only [held, i.2, List.flatMap_cons]; simp [heldBy, rec, ptrOf])
      have h3 : VarEnv.lookup? env 3 = some (.ptr a) := by
        cases e2 : VarEnv.lookup? env 2 <;> cases e3 : VarEnv.lookup? env 3 <;> simp [e2, e3] at ha
        rw [ha.2]
      have := hk _ _ q
      cases this with
      | rcInc hs hr _ =>
        have : VarEnv.lookup? (VarEnv.bind env 5 (.word .i32 0#64)) 3 = VarEnv.lookup? env 3 := by
          simp only [VarEnv.lookup?, VarEnv.bind, List.find?_cons, List.find?_filter]
          have : ((5 : Nat) == 3) = false := rfl
          simp only [this]; congr 2; funext y; by_cases hy : y.1 = 3 <;> simp [hy]
        rw [this, h3] at hs; cases hs
        simp [heapRcInc, hl] at hr

#print axioms started_args
#print axioms transfer
#print axioms Yields.anyHeap
#print axioms ext_serial
#print axioms ext_det
#print axioms held_dead
#print axioms no_restart
#print axioms no_second_join
#print axioms inv_always
#print axioms must_join
#print axioms parent_ok
#print axioms no_forged_worker
#print axioms skipJoin_none
end ThreadRules
