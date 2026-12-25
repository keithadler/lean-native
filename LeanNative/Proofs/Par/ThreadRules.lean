import LeanNative.Semantics.Equiv
import LeanNative.Proofs.Replace.LowerSpec
/-! Start and join rules as an instance of `ProgEnv.extCall`; `OmniEval` is not changed. -/
namespace ThreadRules
open LeanNative.IR LeanNative.IR.LNIR0 LeanNative.Semantics

/-! ## Borrowed byte arrays

The heap of `LNIR0` has no byte arrays. `Arrays` says what the arrays hold that live and do not change while
the code runs: the callers of a function keep its borrowed arguments. The three operations below read them. -/

structure Arrays where
  /-- Content of the array object at this address. -/
  data : Addr → Option ByteArray
  /-- Address of its first byte. -/
  base : Addr → UInt64
  /-- The byte at an index from an address; none outside of the arrays. -/
  byte : UInt64 → Nat → Option UInt8
  inside : ∀ a d i, data a = some d → i < d.size → byte (base a) i = some (d.data.getD i 0)

/-- No arrays. -/
def Arrays.none : Arrays := ⟨fun _ => Option.none, fun _ => 0, fun _ _ => Option.none, nofun⟩

open LeanNative.Replace (word readByte)

/-- A byte at an index inside of an array. There is no rule for any other index. -/
def byteRule (A : Arrays) (args : List Val) (h : Heap) (Q : Val → Heap → Prop) : Prop :=
  ∃ (b i : UInt64) (x : UInt8), args = [word b, word i] ∧ A.byte b i.toNat = some x ∧ Q (word x.toUInt64) h

/-- Size of a live array object. -/
def sizeRule (A : Arrays) (args : List Val) (h : Heap) (Q : Val → Heap → Prop) : Prop :=
  ∃ a d, args = [.ptr a] ∧ h.isLive a = true ∧ A.data a = some d ∧ Q (word (UInt64.ofNat d.size)) h

/-- Address of the first byte of a live array object. -/
def viewRule (A : Arrays) (args : List Val) (h : Heap) (Q : Val → Heap → Prop) : Prop :=
  ∃ a d, args = [.ptr a] ∧ h.isLive a = true ∧ A.data a = some d ∧ Q (word (A.base a)) h

/-- A program that can read bytes and nothing else. -/
def readEnv (A : Arrays) : ProgEnv := { extCall := fun fn args h Q => fn = readByte ∧ byteRule A args h Q }

/-- `p` reads bytes as `A` says. -/
def ReadsBytes (A : Arrays) (p : ProgEnv) : Prop :=
  p.decls.find? (·.name == readByte) = none ∧ ∀ args h Q, byteRule A args h Q → p.extCall readByte args h Q

theorem readEnv_ok (A : Arrays) : ReadsBytes A (readEnv A) := ⟨rfl, fun _ _ _ h => ⟨rfl, h⟩⟩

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

mutual
/-- Worker body: no allocation, count, reuse or call other than `readByte`; `cases` on literals only, `guard` on words only.
    This is what the proofs need. What a rule accepts is `workerOk`, which is narrower. -/
def RO : Code → Bool
  | .letLit _ _ _ k => RO k
  | .letOp _ _ op _ k => okOp op && RO k
  | .cases _ alts d => ROAlts alts && ROOpt d
  | .jp _ _ b k => RO b && RO k
  | .jmp .. | .ret _ => true
  | .guard c a b => okCond c && RO a && RO b
  | .call _ _ fn _ k => fn == readByte && RO k
  | .alloc .. | .reuse .. | .rcInc .. | .rcDec .. | .unreachable => false
def ROAlts : List (Alt Code) → Bool
  | [] => true
  | .litAlt _ b :: r => RO b && ROAlts r
  | .ctorAlt .. :: _ => false
def ROOpt : Option Code → Bool
  | none => true
  | some b => RO b
end

mutual
/-- A join point entry whose body and captured join points are all worker code. -/
def ROJ : JPEntry → Bool
  | .mk _ _ _ cj b => RO b && ROJs cj
def ROJs : List JPEntry → Bool
  | [] => true
  | e :: r => ROJ e && ROJs r
end

theorem ROAlts_iff : ∀ {alts : List (Alt Code)}, ROAlts alts = true ↔
    (∀ al ∈ alts, ∃ l b, al = Alt.litAlt l b) ∧ ∀ l b, Alt.litAlt l b ∈ alts → RO b = true
  | [] => by simp [ROAlts]
  | .litAlt l b :: r => by
    simp only [ROAlts, Bool.and_eq_true, ROAlts_iff (alts := r), List.mem_cons]
    constructor
    · rintro ⟨hb, hl, hr⟩
      refine ⟨?_, ?_⟩
      · rintro al (rfl | h)
        · exact ⟨_, _, rfl⟩
        · exact hl al h
      · rintro l' b' (h | h)
        · cases h; exact hb
        · exact hr _ _ h
    · rintro ⟨hl, hr⟩
      exact ⟨hr l b (.inl rfl), fun al h => hl al (.inr h), fun l' b' h => hr l' b' (.inr h)⟩
  | .ctorAlt .. :: _ => by simp [ROAlts]

theorem ROOpt_iff {d : Option Code} : ROOpt d = true ↔ ∀ b, d = some b → RO b = true := by
  cases d <;> simp [ROOpt]

theorem ROJs_iff : ∀ {es : List JPEntry}, ROJs es = true ↔ ∀ e ∈ es, ROJ e = true
  | [] => by simp [ROJs]
  | e :: r => by simp [ROJs, ROJs_iff (es := r)]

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
theorem transfer {A : Arrays} {p' : ProgEnv} (hp : ReadsBytes A p') {env jps h c Q} (hE : OmniEval (readEnv A) env jps h c Q) :
    RO c → (∀ e ∈ jps, ROJ e) → ∀ h', Extends h h' →
      OmniEval p' env jps h' c (fun v k => k = h' ∧ Q v h) := by
  induction hE with
  | ret hx hw hQ => intro _ _ h' e; exact .ret hx (e.wf hw) ⟨rfl, hQ⟩
  | letLit _ ih => intro hr hj h' e; simp only [RO] at hr; exact .letLit (ih hr hj h' e)
  | letOp ha hv _ ih =>
    intro hr hj h' e
    simp only [RO, Bool.and_eq_true] at hr
    exact .letOp ha (op_transfer e hr.1 hv) (ih hr.2 hj h' e)
  | cases hs hm _ ih =>
    intro hr hj h' e
    simp only [RO, Bool.and_eq_true, ROAlts_iff, ROOpt_iff] at hr
    obtain ⟨⟨hl, hb⟩, hd⟩ := hr
    obtain ⟨h1, h2⟩ := matchCases_lit (h' := h') hl hm
    refine .cases hs h1 (ih ?_ hj h' e)
    rcases h2 with ⟨l, h2⟩ | h2
    · exact hb _ _ h2
    · exact hd _ h2
  | jp _ ih =>
    intro hr hj h' e
    simp only [RO, Bool.and_eq_true] at hr
    refine .jp (ih hr.2 ?_ h' e)
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · simp only [ROJ, Bool.and_eq_true]; exact ⟨hr.1, ROJs_iff.mpr hj⟩
    · exact hj x ((List.mem_filter.mp hx).1)
  | jmp ha hf hb _ ih =>
    intro hr hj h' e
    have hJ := hj _ (List.mem_of_find?_eq_some hf)
    have hJ' := hJ
    simp only [ROJ, Bool.and_eq_true, ROJs_iff] at hJ'
    refine .jmp ha hf hb (ih hJ'.1 ?_ h' e)
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact hJ
    · exact hJ'.2 x ((List.mem_filter.mp hx).1)
  | alloc => intro hr; simp [RO] at hr
  | reuse => intro hr; simp [RO] at hr
  | rcInc => intro hr; simp [RO] at hr
  | rcDec => intro hr; simp [RO] at hr
  | callInternal _ hf => cases hf
  | callExtern ha _ hx _ ih =>
    intro hr hj h' e
    simp only [RO, Bool.and_eq_true] at hr
    obtain ⟨rfl, b, i, x, rfl, hb, hq⟩ := hx
    refine .callExtern (Qmid := fun v k => v = word x.toUInt64 ∧ k = h') ha hp.1 (hp.2 _ _ _ ⟨b, i, x, rfl, hb, rfl, rfl⟩) ?_
    rintro _ _ ⟨rfl, rfl⟩
    exact ih _ _ hq hr.2 hj _ e
  | guardTrue hg _ ih =>
    intro hr hj h' e
    simp only [RO, Bool.and_eq_true] at hr
    exact .guardTrue ((cond_transfer hr.1.1).trans hg) (ih hr.1.2 hj h' e)
  | guardFalse hg _ ih =>
    intro hr hj h' e
    simp only [RO, Bool.and_eq_true] at hr
    exact .guardFalse ((cond_transfer hr.1.1).trans hg) (ih hr.2 hj h' e)

/-! ## The Boolean check of a worker -/

/-- Loads of the words of `args`, then word-only code (`wordCode`): literals of type `i64`, a fixed list
    of operations on `i64`, every type, variable and join point checked. No immediate, box, pointer
    operation, `cases`, count or allocation, and no call other than `readByte`. `args` is no word variable, so
    nothing else can use it. -/
def workerCode (args : VarId) (words : Nat) (vars : List (VarId × ScalarTy)) : Code → Bool
  | .letOp x ty (.projScalar off .i64) [b] k =>
      b == args && ty == .scalar .i64 && off % 8 == 0 && decide (off / 8 < words) &&
        workerCode args words ((x, .i64) :: vars) k
  | c => LeanNative.Replace.wordCode true vars [] c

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

theorem wordCode_ro {b} : ∀ (c : Code) {vars jps}, LeanNative.Replace.wordCode b vars jps c = true → RO c
  | .letLit _ _ (.word .i64 _) k, vars, jps, h => by
    simp only [LeanNative.Replace.wordCode, Bool.and_eq_true] at h; simpa only [RO] using wordCode_ro k h.2
  | .letOp _ _ op _ k, vars, jps, h => by
    simp only [LeanNative.Replace.wordCode] at h
    split at h
    · rename_i ho; simp only [Bool.and_eq_true] at h; simp only [RO, Bool.and_eq_true]; exact ⟨wordOp_ok ho, wordCode_ro k h.2⟩
    · cases h
  | .jp _ _ b k, vars, jps, h => by
    simp only [LeanNative.Replace.wordCode, Bool.and_eq_true] at h; simp only [RO, Bool.and_eq_true]; exact ⟨wordCode_ro b h.1.2, wordCode_ro k h.2⟩
  | .call _ _ _ _ k, vars, jps, h => by
    simp only [LeanNative.Replace.wordCode, Bool.and_eq_true] at h
    simp only [RO, Bool.and_eq_true]; exact ⟨h.1.1.1.2, wordCode_ro k h.2⟩
  | .jmp .., _, _, _ => by simp [RO]
  | .ret _, _, _, _ => by simp [RO]
  | .guard _ a b, vars, jps, h => by
    simp only [LeanNative.Replace.wordCode, Bool.and_eq_true] at h
    simp only [RO, Bool.and_eq_true]; exact ⟨⟨wordCond_ok h.1.1, wordCode_ro a h.1.2⟩, wordCode_ro b h.2⟩
  | .letLit _ _ (.word .i1 _) _, _, _, h | .letLit _ _ (.word .i8 _) _, _, _, h
  | .letLit _ _ (.word .i16 _) _, _, _, h | .letLit _ _ (.word .i32 _) _, _, _, h
  | .letLit _ _ (.word .usize _) _, _, _, h | .letLit _ _ (.imm _) _, _, _, h
  | .letLit _ _ .unit _, _, _, h | .alloc .., _, _, h | .reuse .., _, _, h | .rcInc .., _, _, h
  | .rcDec .., _, _, h | .cases .., _, _, h | .unreachable, _, _, h => by
    simp [LeanNative.Replace.wordCode] at h

theorem workerCode_ro {a w} {c : Code} {vars} (h : workerCode a w vars c = true) : RO c := by
  fun_induction workerCode a w vars c with
  | case1 vars x ty off b k ih => simp only [Bool.and_eq_true] at h; simpa only [RO, okOp, Bool.true_and] using ih h.2
  | case2 => exact wordCode_ro _ h

theorem workerOk_ro {w d} (h : workerOk w d = true) : RO d.body := by
  unfold workerOk at h
  split at h
  · simp only [Bool.and_eq_true] at h; exact workerCode_ro h.1.1.2
  · cases h

/-! ## The rules -/

def one (a : Addr) (o : HeapObj) : Heap := { cells := [(a, o)], nextAddr := a + 1 }

/-- `r` is the result of worker `d` on argument object `o`, in the heap that holds only `o`,
    beside the borrowed arrays. -/
def Yields (A : Arrays) (d : Decl) (a : Addr) (o : HeapObj) (r : BitVec 64) : Prop :=
  workerOk o.scalars.length d = true ∧ ∃ env, bindParamList d.params [.ptr a] [] = some env ∧
    OmniEval (readEnv A) env [] (one a o) d.body (fun v _ => v = .word .i64 r)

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

/-- Start of worker `d`. The worker is part of the operation, not an argument.
    First branch, refused: any error code; POSIX leaves the thread id word undefined.
    Second branch: accepted. -/
def startRule (A : Arrays) (d : Decl) (args : List Val) (h : Heap) (Q : Val → Heap → Prop) : Prop :=
  ∃ c a t0 r0 sc r, args = [.ptr c, .ptr a] ∧ c ≠ a ∧ Inv h ∧
    h.lookup? c = some (cellObj t0 r0) ∧ h.lookup? a = some (argsObj sc) ∧ Yields A d a (argsObj sc) r ∧
    (∀ e t, ScalarTy.i32.clamp e = e → e ≠ 0#64 → Q (.word .i32 e) (h.writeCell c (cellObj t r0))) ∧
    Q (.word .i32 0#64) (started h c a sc r)

/-- Join of a running thread. The thread id word has any value afterwards, so no result can depend on it. -/
def joinRule (args : List Val) (h : Heap) (Q : Val → Heap → Prop) : Prop :=
  ∃ c p a sc r, args = [.ptr c] ∧ Inv h ∧ (p, rec c a sc r) ∈ h.cells ∧
    ∀ t, Q (.word .i32 0#64) (joined h p c a sc t r)

def ext (A : Arrays) (ds : List Decl) (fn : String) (args : List Val) (h : Heap) (Q : Val → Heap → Prop) : Prop :=
  (fn = "thread_join" ∧ joinRule args h Q) ∨
  (fn ≠ "thread_join" ∧ ∃ d ∈ ds, fn = startOf d ∧ (∀ d' ∈ ds, fn = startOf d' → d' = d) ∧ startRule A d args h Q) ∨
  (fn = sizeOp ∧ sizeRule A args h Q) ∨ (fn = viewOp ∧ viewRule A args h Q) ∨ (fn = readByte ∧ byteRule A args h Q)

/-! ## Heap facts -/

theorem mem_write {h : Heap} {a o x} : x ∈ (h.writeCell a o).cells ↔ x = (a, o) ∨ (x ∈ h.cells ∧ x.1 ≠ a) := by
  simp [Heap.writeCell]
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

/-! ## Start and join keep the invariant -/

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

/-! ## The rules are consistent -/

theorem startOf_ne (d : Decl) : startOf d ≠ "thread_join" := by
  intro h
  have := congrArg String.toList h
  simp only [startOf, String.toList_append] at this
  have h2 : ("thread_start:".toList ++ d.name.toList).take 8 = "thread_join".toList.take 8 := by rw [this]
  rw [List.take_append_of_le_length (by decide)] at h2
  exact absurd h2 (by decide)

/-- The premise of start covers whatever else the heap holds while the thread runs. -/
theorem Yields.anyHeap {A d a o r} (hy : Yields A d a o r) (ho : o.rc ≥ 1) {p : ProgEnv} (hp : ReadsBytes A p) {h' : Heap} {o'}
    (hl : h'.lookup? a = some o') (h1 : o'.tag = o.tag) (h2 : o'.objs = o.objs) (h3 : o'.scalars = o.scalars) :
    ∃ env, bindParamList d.params [.ptr a] [] = some env ∧
      OmniEval p env [] h' d.body (fun v k => k = h' ∧ v = .word .i64 r) := by
  obtain ⟨hr, env, hb, he⟩ := hy
  refine ⟨env, hb, transfer hp he (workerOk_ro hr) (by simp) h' ?_⟩
  intro b x hx
  by_cases hab : a = b
  · subst hab
    simp [one, Heap.lookup?, ho] at hx
    subst hx; exact ⟨o', hl, h1, h2, h3⟩
  · simp [one, Heap.lookup?, List.find?, hab] at hx

/-! ## One chunk, whole parent: both start outcomes give the same value -/

theorem clamp64 (x : BitVec 64) : ScalarTy.i64.clamp x = x := by
  have h : ScalarTy.i64.mask64 = BitVec.allOnes 64 := by decide
  rw [ScalarTy.clamp, h, BitVec.and_allOnes]

theorem beq64 : (ScalarTy.i64 == ScalarTy.i64) = true := by decide

end ThreadRules
