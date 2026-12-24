import LeanNative.Roadmap.Par.LoopChunks
import LeanNative.Roadmap.Replace.Install
/-! # P1: installing the parallel loop, and a check of the finished module

`parallelParts` are the three declarations for `f`: the sequential loop, the worker and the parent.
`parOk` compares them, as exact code, with what a module really contains, so it can run on the last
module before LLVM code is made. `par_call` states what an accepted module promises about every call
of `f`: the value of the loop, no thread left, and a heap with the same cells.
Campaign file, not product code yet. -/
namespace LeanNative.IR.LNIR0
open LeanNative.IR

/-! ## Exact equality is equality -/

deriving instance ReflBEq, LawfulBEq for ScalarTy
deriving instance ReflBEq, LawfulBEq for LNIRType
deriving instance ReflBEq, LawfulBEq for Lit
deriving instance ReflBEq, LawfulBEq for PrimOp
deriving instance ReflBEq, LawfulBEq for GuardCond
deriving instance ReflBEq, LawfulBEq for Param

mutual
theorem Code.exactEqAlt_sound : ∀ a b : Alt Code, Code.exactEqAlt a b = true → a = b
  | .ctorAlt .., .ctorAlt .., h => by
    simp only [Code.exactEqAlt, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨⟨rfl, rfl⟩, rfl⟩, h⟩ := h; rw [Code.exactEq_sound _ _ h]
  | .litAlt .., .litAlt .., h => by
    simp only [Code.exactEqAlt, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨rfl, h⟩ := h; rw [Code.exactEq_sound _ _ h]
  | .ctorAlt .., .litAlt .., h => by simp [Code.exactEqAlt] at h
  | .litAlt .., .ctorAlt .., h => by simp [Code.exactEqAlt] at h
theorem Code.exactEqAltList_sound : ∀ a b : List (Alt Code), Code.exactEqAltList a b = true → a = b
  | [], [], _ => rfl
  | _ :: _, _ :: _, h => by
    simp only [Code.exactEqAltList, Bool.and_eq_true] at h
    rw [Code.exactEqAlt_sound _ _ h.1, Code.exactEqAltList_sound _ _ h.2]
  | [], _ :: _, h => by simp [Code.exactEqAltList] at h
  | _ :: _, [], h => by simp [Code.exactEqAltList] at h
theorem Code.exactEqOpt_sound : ∀ a b : Option Code, Code.exactEqOpt a b = true → a = b
  | none, none, _ => rfl
  | some _, some _, h => by
    simp only [Code.exactEqOpt] at h; rw [Code.exactEq_sound _ _ h]
  | none, some _, h => by simp [Code.exactEqOpt] at h
  | some _, none, h => by simp [Code.exactEqOpt] at h
theorem Code.exactEq_sound : ∀ a b : Code, Code.exactEq a b = true → a = b := by
  intro a b h
  cases a <;> cases b <;> simp only [Code.exactEq, Bool.and_eq_true, beq_iff_eq, Bool.false_eq_true] at h
  case letLit.letLit => obtain ⟨⟨⟨rfl, rfl⟩, rfl⟩, h⟩ := h; rw [Code.exactEq_sound _ _ h]
  case letOp.letOp => obtain ⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, h⟩ := h; rw [Code.exactEq_sound _ _ h]
  case alloc.alloc => obtain ⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, h⟩ := h; rw [Code.exactEq_sound _ _ h]
  case reuse.reuse => obtain ⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩, h⟩ := h; rw [Code.exactEq_sound _ _ h]
  case rcInc.rcInc => obtain ⟨⟨rfl, rfl⟩, h⟩ := h; rw [Code.exactEq_sound _ _ h]
  case rcDec.rcDec => obtain ⟨⟨rfl, rfl⟩, h⟩ := h; rw [Code.exactEq_sound _ _ h]
  case call.call => obtain ⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, h⟩ := h; rw [Code.exactEq_sound _ _ h]
  case cases.cases => obtain ⟨⟨rfl, h⟩, h'⟩ := h; rw [Code.exactEqAltList_sound _ _ h, Code.exactEqOpt_sound _ _ h']
  case jp.jp => obtain ⟨⟨⟨rfl, rfl⟩, h⟩, h'⟩ := h; rw [Code.exactEq_sound _ _ h, Code.exactEq_sound _ _ h']
  case jmp.jmp => obtain ⟨rfl, rfl⟩ := h; rfl
  case guard.guard => obtain ⟨⟨rfl, h⟩, h'⟩ := h; rw [Code.exactEq_sound _ _ h, Code.exactEq_sound _ _ h']
  case ret.ret => rw [h]
  case unreachable.unreachable => rfl
end

theorem Decl.exactEq_sound {a b : Decl} (h : Decl.exactEq a b = true) : a = b := by
  cases a; cases b
  simp only [Decl.exactEq, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, h⟩ := h
  rw [Code.exactEq_sound _ _ h]

end LeanNative.IR.LNIR0

namespace ThreadRules
open LeanNative.IR LeanNative.IR.LNIR0 LeanNative.Semantics
open LeanNative.Replace (K Exp Ty lower word)

/-! ## Names -/

def reserved (s : String) : Bool := s == "thread_join" || "thread_start:".toList.isPrefixOf s.toList

theorem reserved_iff (s : String) : reserved s = true ↔ Reserved s := by
  simp only [reserved, Reserved, Bool.or_eq_true, beq_iff_eq, List.isPrefixOf_iff_prefix]
  constructor
  · rintro (h | ⟨t, h⟩)
    · exact .inl h
    · exact .inr ⟨String.ofList t, String.toList_inj.mp (by simp only [String.toList_append, String.toList_ofList, h])⟩
  · rintro (h | ⟨t, h⟩)
    · exact .inl h
    · exact .inr ⟨t.toList, by rw [h, String.toList_append]⟩

def namesOk (m : Module) : Bool :=
  decide (m.decls.map (·.name)).Nodup && m.decls.all (!reserved ·.name) &&
  m.externSigs.all (!reserved ·.1) && m.constReads.all (!reserved ·.1)

theorem namesOk_iff (m : Module) : namesOk m = true ↔ Names m := by
  have r : ∀ s, (!reserved s) = true ↔ ¬ Reserved s := fun s => by rw [← reserved_iff]; simp
  simp only [namesOk, Bool.and_eq_true, decide_eq_true_iff, List.all_eq_true, r]
  exact ⟨fun ⟨⟨⟨a, b⟩, c⟩, d⟩ => ⟨a, b, c, d⟩, fun ⟨a, b, c, d⟩ => ⟨⟨⟨a, b⟩, c⟩, d⟩⟩

/-! ## The three declarations -/

def seqName (f : String) : String := f ++ "__seq"
def workerName (f : String) : String := f ++ "__par_worker"

/-- Below `minN` the sequential loop, else `W` chunks. The chunks use the variables 0, 1, 2 and those from 10 on. -/
def parDecl (f : String) (e : Exp) (W minN : Nat) : Decl :=
  { name := f, params := [{ id := 0, ty := i64 }], retTy := i64,
    body := .letLit 3 i64 (.word .i64 (BitVec.ofNat 64 minN)) <|
      .guard (.wordUlt .i64 0 3)
        (.call 4 i64 (seqName f) [0] (.ret 4))
        (.letLit 1 i64 (.word .i64 (BitVec.ofNat 64 W)) <| chunks (loopWorker (workerName f) (chunkK e)) W) }

def parallelParts (f : String) (e : Exp) (W minN : Nat) : List Decl :=
  [lower (seqName f) (seqK e), loopWorker (workerName f) (chunkK e), parDecl f e W minN]

mutual
def takenAddrsAlt : Alt Code → List String
  | .ctorAlt _ _ _ body => takenAddrs body
  | .litAlt _ body => takenAddrs body
def takenAddrsAlts : List (Alt Code) → List String
  | [] => []
  | a :: rest => takenAddrsAlt a ++ takenAddrsAlts rest
/-- Every function whose address the code takes (`Code.callees` has only the called ones). -/
def takenAddrs : Code → List String
  | .letOp _ _ op _ k => (match op with | .fnAddr s => [s] | _ => []) ++ takenAddrs k
  | .letLit _ _ _ k | .alloc _ _ _ _ k | .reuse _ _ _ _ _ k | .rcInc _ _ k | .rcDec _ _ k | .call _ _ _ _ k => takenAddrs k
  | .cases _ alts d => takenAddrsAlts alts ++ (match d with | some d => takenAddrs d | none => [])
  | .jp _ _ body k => takenAddrs body ++ takenAddrs k
  | .guard _ a b => takenAddrs a ++ takenAddrs b
  | .jmp _ _ | .ret _ | .unreachable => []
end

/-- The C identifiers in a piece of C text. -/
def cWords (s : String) : List String :=
  (s.toList.foldr (fun c ws =>
    if c.isAlphanum || c == '_' then (match ws with | w :: r => (c :: w) :: r | [] => [[c]]) else [] :: ws)
    ([[]] : List (List Char))).map String.ofList

/-- The names of a module outside its declarations. An `LNIR0.Module` holds symbol names in: declaration
    names (`namesOk`: unique), called names and `fnAddr` (checked per declaration), and here `externSigs`, the wrapper
    names of `constReads`, and the C type and C expression of `constReads`. -/
def outsideNames (m : Module) : List String :=
  m.externSigs.map (·.1) ++ m.constReads.flatMap fun r => r.1 :: (cWords r.2.1 ++ cWords r.2.2)

/-- Only `f` may name the helpers and the thread operations, in a call or as an address, and nothing outside
    the declarations names `f`, a helper or a thread operation. The code of `f` itself is compared exactly. -/
def sitesOk (m : Module) (f : String) : Bool :=
  (m.decls.all fun d => d.name == f ||
    (d.body.callees ++ takenAddrs d.body).all fun c => !reserved c && c != seqName f && c != workerName f) &&
  (outsideNames m).all fun c => !reserved c && c != f && c != seqName f && c != workerName f

theorem sitesOk_iff (m : Module) (f : String) : sitesOk m f = true ↔
    (∀ d ∈ m.decls, d.name ≠ f → ∀ c ∈ d.body.callees ++ takenAddrs d.body, ¬ Reserved c ∧ c ≠ seqName f ∧ c ≠ workerName f) ∧
    ∀ c ∈ outsideNames m, ¬ Reserved c ∧ c ≠ f ∧ c ≠ seqName f ∧ c ≠ workerName f := by
  have r : ∀ s, reserved s = false ↔ ¬ Reserved s := fun s => by rw [← reserved_iff]; simp
  simp only [sitesOk, List.all_eq_true, Bool.or_eq_true, beq_iff_eq, Bool.and_eq_true, Bool.not_eq_true', bne_iff_ne, r]
  refine and_congr ⟨fun h d hd hn c hc => and_assoc.mp ((h d hd).resolve_left hn c hc),
    fun h d hd => (Classical.em (d.name = f)).imp id fun hn c hc => and_assoc.mpr (h d hd hn c hc)⟩ ?_
  exact ⟨fun h c hc => by have := h c hc; exact ⟨this.1.1.1, this.1.1.2, this.1.2, this.2⟩,
    fun h c hc => by have := h c hc; exact ⟨⟨⟨this.1, this.2.1⟩, this.2.2.1⟩, this.2.2.2⟩⟩

/-- The check of a finished module. -/
def parOk (m : Module) (f : String) (e : Exp) (W minN : Nat) : Bool :=
  ownE e && decide (0 < W) && decide (W < 2 ^ 64) && decide (minN < 2 ^ 64) && namesOk m && sitesOk m f &&
  (parallelParts f e W minN).all fun d => m.decls.any (Decl.exactEq d)

/-! ## What an accepted module promises -/

/-- A heap between two operations: no thread runs, every address is used once, every reference is live. -/
structure Calm (h : Heap) : Prop where
  inv : Inv h
  quiet : NoRec h

theorem lookup_iff {h : Heap} (hi : Inv h) {a o} : h.lookup? a = some o ↔ (a, o) ∈ h.cells ∧ o.rc ≥ 1 := by
  refine ⟨fun e => ?_, fun ⟨x, y⟩ => mem_lookup hi x y⟩
  unfold Heap.lookup? at e
  split at e
  · next x o' hf =>
    split at e
    · next hr =>
      cases e
      have := List.find?_some hf
      simp only [beq_iff_eq] at this
      exact ⟨this ▸ List.mem_of_find?_eq_some hf, hr⟩
    · cases e
  · cases e

theorem lookup_perm {h h' : Heap} (hi : Inv h) (hi' : Inv h') (hp : h'.cells.Perm h.cells) (a : Addr) :
    h'.lookup? a = h.lookup? a := by
  apply Option.ext; intro o
  rw [lookup_iff hi, lookup_iff hi', hp.mem_iff]

/-- Any call of `f` with a word, from a calm heap: the result is `k`'s value, and what follows runs in
    a calm heap with the same cells. So the promise also covers the next call. -/
def ParCallOK (P : ProgEnv) (f : String) (k : K) : Prop :=
  ∀ (env : VarEnv) (jps : JPEnv) (h : Heap) (x : VarId) (n : UInt64) (dst : VarId) (rest : Code) (Q : Val → Heap → Prop),
    Calm h → env.lookup? x = some (word n) →
    (∀ h', Calm h' → h'.cells.Perm h.cells → OmniEval P (env.bind dst (word (k.value [n]))) jps h' rest Q) →
    OmniEval P env jps h (.call dst i64 f [x] rest) Q

theorem par_call {m : Module} {f e W minN} (hk : parOk m f e W minN = true) : ParCallOK (progOf m) f (seqK e) := by
  simp only [parOk, Bool.and_eq_true, decide_eq_true_iff, List.all_eq_true, List.any_eq_true] at hk
  obtain ⟨⟨⟨⟨⟨⟨he, h0⟩, hW⟩, hN⟩, hn⟩, _⟩, hp⟩ := hk
  have hm := (namesOk_iff m).mp hn
  have mem : ∀ d ∈ parallelParts f e W minN, d ∈ m.decls := fun d hd => by
    obtain ⟨d', h1, h2⟩ := hp d hd
    rw [Decl.exactEq_sound h2]; exact h1
  have hs := mem _ (List.mem_cons_self ..)
  have hw := mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
  have hf := mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
  have wfs : (seqK e).wf = true := by
    have : e.wf [.u64] true true = true := by
      have := he; unfold ownE at this
      clear hs hw hf mem hp
      induction e with
      | acc => rfl
      | bin op a b iha ihb => simp only [Exp.wf, Bool.and_eq_true] at this ⊢; exact ⟨iha this.1 this.1, ihb this.2 this.2⟩
      | ite c a b t e iha ihb iht ihe =>
        simp only [Exp.wf, Bool.and_eq_true] at this ⊢
        exact ⟨⟨⟨iha this.1.1.1 this.1.1.1, ihb this.1.1.2 this.1.1.2⟩, iht this.1.2 this.1.2⟩, ihe this.2 this.2⟩
      | read p j ih => simp only [Exp.wf, Bool.and_eq_true] at this ⊢; exact ⟨this.1, ih this.2 this.2⟩
      | _ => exact this
    simp only [K.wf, seqK, Exp.wf, this]; rfl
  have callSeq := (LeanNative.Replace.lower_ok (seqName f) (seqK e) wfs rfl).2 (progOf m) (find_decl hm.once hs)
  intro env jps h x n dst rest Q hc hx hr
  refine .callInternal (argVals := [word n]) (by simp [hx]) (find_decl hm.once hf) rfl
    (Qmid := fun v h' => v = word ((seqK e).value [n]) ∧ Calm h' ∧ h'.cells.Perm h.cells) ?_ ?_
  · let E0 : VarEnv := VarEnv.bind [] 0 (word n)
    let E : VarEnv := E0.bind 3 (word (UInt64.ofNat minN))
    have l0 : E.lookup? 0 = some (word n) := by rw [look_other (by decide)]; exact look_same _ _ _
    have l3 : E.lookup? 3 = some (word (UInt64.ofNat minN)) := look_same _ _ _
    refine .letLit ?_
    have ev : ∀ N : Nat, evalLit (.word .i64 (BitVec.ofNat 64 N)) = word (UInt64.ofNat N) := fun N => by
      simp [evalLit, word]; rfl
    rw [ev]
    have hg := LeanNative.Replace.guard_ult (h := h) l0 l3
    cases hb : LeanNative.Replace.Cmp.lt.eval n (UInt64.ofNat minN) with
    | true =>
      refine .guardTrue (hg.trans (by rw [hb])) ?_
      refine callSeq _ _ _ _ [n] _ _ _ rfl (by simp only [List.mapM_cons, List.mapM_nil]; rw [show VarEnv.lookup? _ 0 = _ from l0]; rfl) ?_
      exact .ret (look_same _ _ _) rfl ⟨rfl, hc, .refl _⟩
    | false =>
      refine .guardFalse (hg.trans (by rw [hb])) (.letLit ?_)
      rw [ev]
      have l0' : (E.bind 1 (word (UInt64.ofNat W))).lookup? 0 = some (word n) := by rw [look_other (by decide)]; exact l0
      have en : Entry (E.bind 1 (word (UInt64.ofNat W))) h := by
        refine ⟨hc.inv, hc.quiet, ?_⟩
        intro y hy
        simp only [E, E0, VarEnv.bind, List.filter_cons, List.filter_nil] at hy
        simp at hy
        rcases hy with rfl | rfl | ⟨rfl, _⟩ <;> rfl
      refine (parallel_ok he hm hw n W h0 hW en l0' (look_same _ _ _)).mono ?_
      rintro v h' ⟨⟨rfl, p⟩, i, q⟩
      exact ⟨rfl, ⟨i, q⟩, p⟩
  · rintro v h' ⟨rfl, c, p⟩
    exact hr h' c p

/-! ## Installing -/

/-- Ingestion lists called functions of the same module in `externSigs` too. Entries of the target are
    dropped, because the call now goes to the new declaration. -/
def without (f : String) (s : List (String × List LNIRType × LNIRType)) := s.filter fun s => decide (s.1 ≠ f)

/-- Replaces the declaration `f` by the parent and adds the two helpers. The replaced declaration must be,
    as exact code, the sequential loop for the same `f` and `e`. Entries of `f` in `externSigs`
    must have the type of `f`; a helper name may not occur there. The answer is checked by `parOk`,
    which also refuses a helper name that is already taken by a declaration. -/
def installPar (m : Module) (f : String) (e : Exp) (W minN : Nat) : Option Module :=
  match LeanNative.Replace.splitAtName f m.decls with
  | none => none
  | some (pre, d, post) =>
    let m' := { m with decls := pre ++ parallelParts f e W minN ++ post, externSigs := without f m.externSigs }
    let new := [seqName f, workerName f]
    if Decl.exactEq d (lower f (seqK e)) = true ∧ (∀ s ∈ m.externSigs, (s.1 = f → s.2 = ([i64], i64)) ∧ s.1 ∉ new) ∧
        (∀ c ∈ m.constReads, c.1 ∉ f :: new) ∧ parOk m' f e W minN = true then some m' else none

theorem installPar_ok {m m' : Module} {f e W minN} (h : installPar m f e W minN = some m') :
    ParCallOK (progOf m') f (seqK e) ∧ ∃ pre post, m.decls = pre ++ lower f (seqK e) :: post ∧ parOk m' f e W minN = true ∧
      (∀ s ∈ m.externSigs, (s.1 = f → s.2 = ([i64], i64)) ∧ s.1 ∉ [seqName f, workerName f]) ∧
      m' = { m with decls := pre ++ parallelParts f e W minN ++ post, externSigs := without f m.externSigs } := by
  unfold installPar at h
  split at h
  · cases h
  · next pre d post hs =>
    have a := (LeanNative.Replace.splitAtName_some hs).1
    dsimp only at h
    split at h
    · next hc => cases h; exact ⟨par_call hc.2.2.2, pre, post, by rw [a, Decl.exactEq_sound hc.1], hc.2.2.2, hc.2.1, rfl⟩
    · cases h

/-! ## The unchanged program -/

/-- The demo program as written. -/
def sumSquares (n : UInt64) : UInt64 :=
  (List.range n.toNat).foldl (fun acc i =>
    let x := UInt64.ofNat i
    acc + x * x) 0

theorem range_fold {α} (f : α → Nat → α) (z : α) (n : Nat) :
    (List.range n).foldl f z = n.fold (fun i _ a => f a i) z := by
  induction n with
  | zero => rfl
  | succ n ih => rw [List.range_succ, List.foldl_append, ih, Nat.fold_succ]; rfl

theorem sumSquares_eq : sumSquares = (seqK sqE).denote := by
  funext n; exact range_fold _ _ _

/-- In an accepted module every call of the function returns what the source function returns. -/
theorem sumSquares_parallel {m m' : Module} {f W minN} (h : installPar m f sqE W minN = some m')
    {env : VarEnv} {jps heap x n dst rest Q} (hc : Calm heap) (hx : env.lookup? x = some (word n))
    (hr : ∀ h', Calm h' → h'.cells.Perm heap.cells → OmniEval (progOf m') (env.bind dst (word (sumSquares n))) jps h' rest Q) :
    OmniEval (progOf m') env jps heap (.call dst i64 f [x] rest) Q :=
  (installPar_ok h).1 _ _ _ _ _ _ _ _ hc hx (by rw [sumSquares_eq] at hr; exact hr)

/-! ## The check answers both ways -/

def beforeE (e : Exp) : Module := { moduleName := "Main", decls := [
  { name := "g", params := [{ id := 0, ty := i64 }], retTy := i64, body := .ret 0 }, lower "f" (seqK e)] }
def before : Module := beforeE sqE

def after (W minN : Nat) : Module := (installPar before "f" sqE W minN).getD before
def spoil (g : Decl → Decl) (m : Module) (name : String) : Module :=
  { m with decls := m.decls.map fun d => if d.name = name then g d else d }

#eval [1, 2, 3, 4, 8, 16].map fun W => (installPar before "f" sqE W 65536).isSome
/-- `h` calls `f`, listed as ingestion does it. -/
def called (t : List LNIRType × LNIRType) : Module :=
  { before with
    decls := before.decls ++ [{ name := "h", params := [{ id := 0, ty := i64 }], retTy := i64, body := .call 1 i64 "f" [0] (.ret 1) }]
    externSigs := [("f", t), ("lean_other", [.obj], .obj)] }
#eval (installPar (called ([i64], i64)) "f" sqE 4 65536).map fun m => (m.externSigs.map (·.1), m.decls.map (·.name))
#eval -- both false: an entry with another type
  [(installPar (called ([.obj], i64)) "f" sqE 4 65536).isSome, (installPar (called ([i64], .obj)) "f" sqE 4 65536).isSome]
#eval -- first true, then false: another declaration calls a helper, a thread operation, or both in one branch
  let m := after 4 65536
  let g (c : Code) := parOk (spoil (fun d => { d with body := c }) m "g") "f" sqE 4 65536
  [ g (.call 1 i64 "f" [0] (.ret 1)), g (.call 1 i64 "f__seq" [0] (.ret 1)), g (.call 1 i64 "f__par_worker" [0] (.ret 1)),
    g (.call 1 i64 "thread_start:f__par_worker" [0, 0] (.ret 0)), g (.call 1 i64 "thread_start:x" [0, 0] (.ret 0)),
    g (.call 1 i64 "thread_join" [0] (.ret 0)),
    g (.guard (.wordUlt .i64 0 0) (.ret 0) (.call 1 i64 "thread_join" [0] (.ret 0))) ]
#eval -- every line must be false
  let m := after 4 65536
  [ parOk before "f" sqE 4 65536, parOk m "f" sqE 3 65536, parOk m "f" sqE 4 65535,
    parOk m "f" (.bin .add .idx .idx) 4 65536, parOk m "g" sqE 4 65536,
    parOk (spoil (fun d => { d with body := .ret 0 }) m "f") "f" sqE 4 65536,
    parOk (spoil (fun d => lower d.name (chunkK sqE)) m "f__seq") "f" sqE 4 65536,
    parOk (spoil (fun d => loopWorker d.name (shortK sqE)) m "f__par_worker") "f" sqE 4 65536,
    parOk (spoil (fun d => { d with recursive := true }) m "f__par_worker") "f" sqE 4 65536,
    parOk { m with decls := m.decls ++ m.decls.take 1 } "f" sqE 4 65536,
    parOk { m with externSigs := [("thread_join", [], i64)] } "f" sqE 4 65536,
    parOk { m with constReads := [("thread_start:f__par_worker", "", "")] } "f" sqE 4 65536,
    (installPar before "f" sqE 0 65536).isSome, (installPar before "h" sqE 4 65536).isSome,
    (installPar (beforeE .acc) "f" .acc 4 65536).isSome, (installPar (beforeE (.bin .add .idx .idx)) "f" sqE 4 65536).isSome,
    (installPar (spoil (fun d => { d with body := .ret 0 }) before "f") "f" sqE 4 65536).isSome,
    (installPar (spoil (fun d => { d with recursive := true }) before "f") "f" sqE 4 65536).isSome,
    (installPar { before with externSigs := [("f__seq", [i64], i64)] } "f" sqE 4 65536).isSome,
    (installPar (after 4 65536) "f" sqE 4 65536).isSome ]

#print axioms installPar_ok
#print axioms sumSquares_parallel
#print axioms namesOk_iff
#print axioms sitesOk_iff
end ThreadRules
