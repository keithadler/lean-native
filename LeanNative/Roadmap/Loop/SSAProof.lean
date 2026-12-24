import LeanNative.Roadmap.Loop.SSA
import LeanNative.Roadmap.Loop.Static

/-! # The output of `lower` is valid SSA -/

set_option linter.unusedSimpArgs false

namespace LeanNative.Loop

open LeanNative.Backend.TargetIR LeanNative.Backend.LLVMAst

/-! ## Registers in the order of the counter -/

/-- The registers `n, ..., m - 1`. -/
def regs (n m : Nat) : List RegName := (List.range' n (m - n)).map rn

theorem regs_app {a b c : Nat} (h : a ≤ b) (h' : b ≤ c) : regs a b ++ regs b c = regs a c := by
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le h
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le h'
  simp only [regs, ← List.map_append]
  rw [show a + i - a = i by omega, show a + i + j - (a + i) = j by omega,
    show a + i + j - a = i + j by omega]
  congr 1
  simp

theorem regs_self (n : Nat) : regs n n = [] := by simp [regs]

theorem regs_succ (n : Nat) : regs n (n + 1) = [rn n] := by
  simp [regs, show n + 1 - n = 1 by omega]

theorem mem_regs {n m : Nat} {r : RegName} : r ∈ regs n m ↔ ∃ i, r = rn i ∧ n ≤ i ∧ i < m := by
  simp only [regs, List.mem_map, List.mem_range'_1]
  constructor
  · rintro ⟨i, h, rfl⟩; exact ⟨i, rfl, by omega, by omega⟩
  · rintro ⟨i, rfl, h, h'⟩; exact ⟨i, by omega, rfl⟩

theorem regs_sub {a b c d : Nat} (h : c ≤ a) (h' : b ≤ d) : regs a b ⊆ regs c d := fun r hr => by
  obtain ⟨i, e, h1, h2⟩ := mem_regs.mp hr
  exact mem_regs.mpr ⟨i, e, by omega, by omega⟩

theorem regs_nodup (n m : Nat) : (regs n m).Nodup :=
  List.Pairwise.map _ (fun _ _ h e => h (rn_inj e)) (List.nodup_range' (step := 1))

theorem subL {l S : List RegName} (h : l ⊆ S) (a : List RegName) : l ⊆ S ++ a :=
  h.trans (List.subset_append_left ..)

/-! ## Expressions -/

theorem dsts_append (a b : List LLVMInstr) : dsts (a ++ b) = dsts a ++ dsts b :=
  List.flatMap_append

theorem Line.append {a b : List LLVMInstr} : ∀ {S : List RegName}, Line S a → Line (S ++ dsts a) b →
    Line S (a ++ b) := by
  induction a with
  | nil => intro S _ h; simpa [dsts] using h
  | cons i a ih =>
    intro S h h'
    exact ⟨h.1, ih h.2 (by simpa [dsts, List.append_assoc] using h')⟩

@[simp] theorem opRegs_lanes (w : IntWidth) (v : BitVec w.bits) (k : Nat) :
    opRegs (constLanes w v k) = [] := by
  induction k with
  | zero => rfl
  | succ k ih => simp [constLanes, opRegs, ih]

@[simp] theorem opRegs_reg (n : Nat) : opRegs (reg n) = [rn n] := rfl

/-- Straight code that defines the registers from `n` to `n'`, in this order. -/
structure Code (S : List RegName) (n : Nat) (is : List LLVMInstr) (n' : Nat) : Prop where
  le : n ≤ n'
  line : Line S is
  defs : dsts is = regs n n'

theorem Code.nil (S : List RegName) (n : Nat) : Code S n [] n :=
  ⟨Nat.le_refl _, trivial, (regs_self n).symm⟩

theorem Code.append {S : List RegName} {n m k : Nat} {a b : List LLVMInstr} (h : Code S n a m)
    (h' : Code (S ++ regs n m) m b k) : Code S n (a ++ b) k :=
  ⟨Nat.le_trans h.le h'.le, h.line.append (h.defs ▸ h'.line),
    by rw [dsts_append, h.defs, h'.defs, regs_app h.le h'.le]⟩

/-- One instruction that defines register `n`. -/
theorem Code.cons {S : List RegName} {n m : Nat} {i : LLVMInstr} {b : List LLVMInstr}
    (hu : Have S (insOps i)) (hd : insDst i = [rn n]) (h : Code (S ++ [rn n]) (n + 1) b m) :
    Code S n (i :: b) m :=
  ⟨Nat.le_of_succ_le h.le, ⟨hu, hd ▸ h.line⟩, by
    show insDst i ++ dsts b = _
    rw [hd, h.defs, ← regs_succ, regs_app (Nat.le_succ n) h.le]⟩

/-- One instruction that defines nothing. -/
theorem Code.eff {S : List RegName} {n m : Nat} {i : LLVMInstr} {b : List LLVMInstr}
    (hu : Have S (insOps i)) (hd : insDst i = []) (h : Code S n b m) : Code S n (i :: b) m :=
  ⟨h.le, ⟨hu, by rw [hd, List.append_nil]; exact h.line⟩, by
    show insDst i ++ dsts b = _
    rw [hd, h.defs]; rfl⟩

structure EOk (S : List RegName) (n : Nat) (c : ECode) : Prop extends Code S n c.is c.n where
  op : opRegs c.op ⊆ S ++ regs n c.n

/-- What the later code sees of an operand. -/
theorem app_sub {S : List RegName} {l : List RegName} {n m k : Nat} (h : l ⊆ S ++ regs n m)
    (h1 : n ≤ m) (h2 : m ≤ k) : l ⊆ S ++ regs n k := by
  rw [← regs_app h1 h2, ← List.append_assoc]; exact subL h _

/-- `a`, then code that uses it. -/
theorem EOk.then {S : List RegName} {n : Nat} {a : ECode} {is : List LLVMInstr} {o : Operand}
    {m : Nat} (ha : EOk S n a) (h : EOk (S ++ regs n a.n) a.n ⟨is, o, m⟩) :
    EOk S n ⟨a.is ++ is, o, m⟩ :=
  ⟨ha.toCode.append h.toCode, by
    have := h.op; rwa [List.append_assoc, regs_app ha.le h.le] at this⟩

theorem last_op (S : List RegName) {n m : Nat} (h : n ≤ m) :
    opRegs (reg m) ⊆ S ++ regs n (m + 1) := fun r hr =>
  List.mem_append_right _ (mem_regs.mpr ⟨m, by simpa using hr, h, Nat.lt_succ_self m⟩)

theorem lowerBin_ssa (op : BinOp) (w : IntWidth) {a b : Operand} {S : List RegName}
    (ha : opRegs a ⊆ S) (hb : opRegs b ⊆ S) (n : Nat) : EOk S n (lowerBin op w a b n) := by
  have ha' := subL ha
  have hb' := subL hb
  cases op <;> refine ⟨?_, last_op S (by simp)⟩ <;>
    repeat first
      | exact Code.nil _ _
      | refine Code.cons (by simp [Have, insOps, opRegs, ha, hb, ha', hb']) rfl ?_

theorem lowerConv_ssa (s : Bool) (w w' : IntWidth) {a : Operand} {S : List RegName}
    (ha : opRegs a ⊆ S) (n : Nat) : EOk S n (lowerConv s w w' a n) := by
  have hh : ∀ i, insOps i = [a] → insDst i = [rn n] → EOk S n ⟨[i], reg n, n + 1⟩ := fun i h1 h2 =>
    ⟨.cons (by simp [h1, Have, ha]) h2 (.nil _ _), last_op S (Nat.le_refl _)⟩
  unfold lowerConv
  split
  · exact ⟨.nil _ _, subL ha _⟩
  · split
    · exact hh _ rfl rfl
    · split <;> exact hh _ rfl rfl

theorem lowerPop_ssa {a : Operand} {S : List RegName} (ha : opRegs a ⊆ S) (n : Nat) :
    EOk S n (lowerPop a n) := by
  have ha' := subL ha
  refine ⟨?_, last_op S (by omega)⟩
  repeat first
    | exact Code.nil _ _
    | refine Code.cons (by simp [Have, insOps, opRegs, ha, ha']) rfl ?_

/-- All variables are in registers of `S`. -/
def VIn (S : List RegName) (vm : VMap) : Prop := ∀ v, opRegs (vm v) ⊆ S

theorem VIn.mono {S T : List RegName} {vm : VMap} (h : VIn S vm) (hs : S ⊆ T) : VIn T vm :=
  fun v => (h v).trans hs

theorem VIn.app {S : List RegName} {vm : VMap} (h : VIn S vm) (a : List RegName) : VIn (S ++ a) vm :=
  fun v => subL (h v) a

theorem lowerE_ssa {w : IntWidth} (e : Exp w) {vm : VMap} {S : List RegName} (n : Nat)
    (hv : VIn S vm) : EOk S n (lowerE vm e n) := by
  induction e generalizing n S with
  | lit v => exact ⟨.nil _ _, by simp [lowerE, opRegs]⟩
  | var i => exact ⟨.nil _ _, subL (hv _) _⟩
  | bin op a b iha ihb =>
    have ha := iha n hv
    have hb := ihb (lowerE vm a n).n (hv.app (regs n (lowerE vm a n).n))
    exact ha.then (hb.then (lowerBin_ssa op _ (subL ha.op _) hb.op _))
  | cmp op a b iha ihb =>
    have ha := iha n hv
    have hb := ihb (lowerE vm a n).n (hv.app (regs n (lowerE vm a n).n))
    refine ha.then (hb.then ⟨.cons ?_ rfl (.nil _ _), last_op _ (Nat.le_refl _)⟩)
    simp only [Have, insOps, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true,
      and_true]
    exact ⟨subL ha.op _, hb.op⟩
  | sel c a b ihc iha ihb =>
    have hc := ihc n hv
    have ha := iha (lowerE vm c n).n (hv.app (regs n (lowerE vm c n).n))
    have hb := ihb (lowerE vm a (lowerE vm c n).n).n ((hv.app (regs n (lowerE vm c n).n)).app
      (regs (lowerE vm c n).n (lowerE vm a (lowerE vm c n).n).n))
    refine hc.then (ha.then (hb.then ⟨.cons ?_ rfl (.nil _ _), last_op _ (Nat.le_refl _)⟩))
    simp only [Have, insOps, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true,
      and_true]
    exact ⟨subL ha.op _, hb.op, subL (subL hc.op _) _⟩
  | conv s w' a iha =>
    have ha := iha n hv
    exact ha.then (lowerConv_ssa s _ w' ha.op _)
  | popcount a iha =>
    have ha := iha n hv
    exact ha.then (lowerPop_ssa ha.op _)

/-! ## Vectors -/

theorem lowerSel_ssa (op : CmpOp) (w' w : IntWidth) (nl : Nat) {a b t e : Operand} (k : Nat) :
    ∀ {i : Nat} {r : Operand} {n : Nat} {S : List RegName}, opRegs a ⊆ S → opRegs b ⊆ S →
      opRegs t ⊆ S → opRegs e ⊆ S → opRegs r ⊆ S → EOk S n (lowerSel op w' w nl a b t e k i r n) := by
  induction k with
  | zero => intro i r n S _ _ _ _ h; exact ⟨.nil _ _, subL h _⟩
  | succ k ih =>
    intro i r n S ha hb ht he hr
    have ha' := subL ha
    have hb' := subL hb
    have ht' := subL ht
    have he' := subL he
    have hr' := subL hr
    refine EOk.then (a := ⟨[_, _, _, _, _, _, _], reg (n + 6), n + 7⟩) ⟨?_, last_op S (by omega)⟩
      (ih (ha' _) (hb' _) (ht' _) (he' _) (last_op S (by omega)))
    repeat first
      | exact Code.nil _ _
      | refine Code.cons (by simp [Have, lane, insOps, opRegs, ha, hb, ht, he, hr, ha', hb', ht', he', hr'])
          rfl ?_

theorem lowerVBin_ssa (op : VBin) (nl : Nat) (w : IntWidth) {a b : Operand} {S : List RegName}
    (ha : opRegs a ⊆ S) (hb : opRegs b ⊆ S) (n : Nat) : EOk S n (lowerVBin op nl w a b n) := by
  have ha' := subL ha
  have hb' := subL hb
  cases op
  case umin | umax | smin | smax =>
    refine lowerSel_ssa _ _ _ _ _ ?_ ?_ ?_ ?_ (by simp) <;> assumption
  all_goals
    refine ⟨?_, last_op S (by simp)⟩
    repeat first
      | exact Code.nil _ _
      | refine Code.cons (by simp [Have, insOps, opRegs, ha, hb, ha', hb']) rfl ?_

theorem lowerV_ssa {nl : Nat} {w : IntWidth} (e : VExp nl w) {vm : VMap} {S : List RegName} (n : Nat)
    (hv : VIn S vm) : EOk S n (lowerV vm e n) := by
  induction e generalizing n S with
  | splat e =>
    have he := lowerE_ssa e n hv
    refine he.then ⟨.cons ?_ rfl (.cons ?_ rfl (.nil _ _)), last_op _ (by omega)⟩
    · have := he.op; simp [Have, insOps, opRegs, this]
    · simp [Have, insOps, opRegs]
  | var i => exact ⟨.nil _ _, subL (hv _) _⟩
  | bin op a b iha ihb =>
    have ha := iha n hv
    have hb := ihb (lowerV vm a n).n (hv.app (regs n (lowerV vm a n).n))
    exact ha.then (hb.then (lowerVBin_ssa op _ _ (subL ha.op _) hb.op _))
  | sel op a b t e iha ihb iht ihe =>
    have ha := iha n hv
    have v1 := hv.app (regs n (lowerV vm a n).n)
    have hb := ihb (lowerV vm a n).n v1
    have v2 := v1.app (regs (lowerV vm a n).n (lowerV vm b (lowerV vm a n).n).n)
    have ht := iht (lowerV vm b (lowerV vm a n).n).n v2
    have v3 := v2.app (regs (lowerV vm b (lowerV vm a n).n).n
      (lowerV vm t (lowerV vm b (lowerV vm a n).n).n).n)
    have he := ihe (lowerV vm t (lowerV vm b (lowerV vm a n).n).n).n v3
    exact ha.then (hb.then (ht.then (he.then (lowerSel_ssa op _ _ _ _ (subL (subL (subL ha.op _) _) _)
      (subL (subL hb.op _) _) (subL ht.op _) he.op (by simp)))))
  | clmul high a b iha ihb =>
    have ha := iha n hv
    have hb := ihb (lowerV vm a n).n (hv.app (regs n (lowerV vm a n).n))
    refine ha.then (hb.then ⟨.cons ?_ rfl (.nil _ _), last_op _ (Nat.le_refl _)⟩)
    simp [Have, insOps, opRegs, ← List.append_assoc]
    exact ⟨subL ha.op _, hb.op⟩
  | compress a b iha ihb =>
    have ha := iha n hv
    have hb := ihb (lowerV vm a n).n (hv.app (regs n (lowerV vm a n).n))
    refine ha.then (hb.then ⟨.cons ?_ rfl (.nil _ _), last_op _ (Nat.le_refl _)⟩)
    simp [Have, insOps, opRegs, ← List.append_assoc]
    exact ⟨hb.op, subL ha.op _⟩
  | shuffle mask a b iha ihb =>
    have ha := iha n hv
    have hb := ihb (lowerV vm a n).n (hv.app (regs n (lowerV vm a n).n))
    unfold lowerV
    simp only []
    split
    · exact ⟨.nil _ _, by simp⟩
    · refine ha.then (hb.then ⟨.cons ?_ rfl (.nil _ _), last_op _ (Nat.le_refl _)⟩)
      simp only [Have, insOps, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true,
        and_true]
      exact ⟨subL ha.op _, hb.op⟩

/-! ## Streams -/

abbrev Note := List RegName × List PhiNode

/-- Defined on the way to a block, and its phis. -/
abbrev Notes := BlockLabel → Option Note

/-- The end of block `cur`, with the registers `S`. -/
def TermOk (G : Notes) (S : List RegName) (cur : BlockLabel) (t : Terminator) : Prop :=
  Have S (termOps t) ∧ (succs t).Nodup ∧ ∀ s ∈ succs t, ∃ a : Note, G s = some a ∧ a.1 ⊆ S ∧
    ∀ p ∈ a.2, cur ∈ p.incomings.map (·.2) ∧ ∀ q ∈ p.incomings, q.2 = cur → opRegs q.1 ⊆ S

/-- The labels of the phis: different, and `E` has a jump from each. -/
def PhiOk (E : List (BlockLabel × BlockLabel)) (l : BlockLabel) (ph : List PhiNode) : Prop :=
  ∀ p ∈ ph, (p.incomings.map (·.2)).Nodup ∧ ∀ q ∈ p.incomings.map (·.2), (q, l) ∈ E

/-- The stream `r` runs in block `cur` with the registers `S`; at its end the block is `cur'` and
all of `out` is defined. -/
def Seg (G : Notes) (E : List (BlockLabel × BlockLabel)) :
    List RegName → BlockLabel → List Item → List RegName → BlockLabel → Prop
  | S, cur, [], out, cur' => out ⊆ S ∧ cur = cur'
  | S, cur, .ins i :: r, out, cur' => Have S (insOps i) ∧ Seg G E (S ++ insDst i) cur r out cur'
  | S, cur, .blk t l ph :: r, out, cur' => TermOk G S cur t ∧ PhiOk E l ph ∧
      ∃ A, G l = some (A, ph) ∧ Seg G E (A ++ phiDsts ph) l r out cur'

def edges : BlockLabel → List Item → List (BlockLabel × BlockLabel)
  | _, [] => []
  | c, .ins _ :: r => edges c r
  | c, .blk t l _ :: r => (succs t).map (c, ·) ++ edges l r

/-- The block in which a stream ends. -/
def last : BlockLabel → List Item → BlockLabel
  | c, [] => c
  | c, .ins _ :: r => last c r
  | _, .blk _ l _ :: r => last l r

theorem last_append (a b : List Item) : ∀ c, last c (a ++ b) = last (last c a) b := by
  induction a with
  | nil => intro _; rfl
  | cons i a ih => intro _; cases i <;> exact ih _

theorem edges_append (a b : List Item) : ∀ c, edges c (a ++ b) = edges c a ++ edges (last c a) b := by
  induction a with
  | nil => intro _; rfl
  | cons i a ih => intro _; cases i <;> simp [edges, last, ih]

theorem last_ins (is : List LLVMInstr) (c : BlockLabel) : last c (is.map .ins) = c := by
  induction is with
  | nil => rfl
  | cons i is ih => exact ih

theorem edges_ins (is : List LLVMInstr) (c : BlockLabel) : edges c (is.map .ins) = [] := by
  induction is with
  | nil => rfl
  | cons i is ih => exact ih

def idsts : List Item → List RegName
  | [] => []
  | .ins i :: r => insDst i ++ idsts r
  | .blk _ _ ph :: r => phiDsts ph ++ idsts r

theorem idsts_append (a b : List Item) : idsts (a ++ b) = idsts a ++ idsts b := by
  induction a with
  | nil => rfl
  | cons i a ih => cases i <;> simp [idsts, ih]

theorem idsts_ins (is : List LLVMInstr) : idsts (is.map .ins) = dsts is := by
  induction is with
  | nil => rfl
  | cons i is ih => simp [idsts, dsts] at ih ⊢; rw [ih]

section

variable {G : Notes} {E : List (BlockLabel × BlockLabel)}

theorem TermOk.mono {S T : List RegName} {cur : BlockLabel} {t : Terminator}
    (h : TermOk G S cur t) (hs : S ⊆ T) : TermOk G T cur t := by
  refine ⟨h.1.mono hs, h.2.1, fun s hm => ?_⟩
  obtain ⟨a, e, h1, h2⟩ := h.2.2 s hm
  exact ⟨a, e, h1.trans hs, fun p hp => ⟨(h2 p hp).1, fun q hq e => ((h2 p hp).2 q hq e).trans hs⟩⟩

theorem Seg.mono {r : List Item} : ∀ {S T : List RegName} {cur cur' : BlockLabel}
    {out : List RegName}, Seg G E S cur r out cur' → S ⊆ T → Seg G E T cur r out cur' := by
  induction r with
  | nil => intro S T _ _ _ h hs; exact ⟨h.1.trans hs, h.2⟩
  | cons i r ih =>
    intro S T _ _ _ h hs
    cases i with
    | ins i => exact ⟨h.1.mono hs, ih h.2 (sub_app hs _)⟩
    | blk t l ph => exact ⟨h.1.mono hs, h.2⟩

theorem Seg.append {a b : List Item} : ∀ {S : List RegName} {cur c1 c2 : BlockLabel}
    {S1 S2 : List RegName}, Seg G E S cur a S1 c1 → Seg G E S1 c1 b S2 c2 →
    Seg G E S cur (a ++ b) S2 c2 := by
  induction a with
  | nil => intro S _ _ _ _ _ h h'; exact h.2 ▸ h'.mono h.1
  | cons i a ih =>
    intro S _ _ _ _ _ h h'
    cases i with
    | ins i => exact ⟨h.1, ih h.2 h'⟩
    | blk t l ph =>
      obtain ⟨h1, h2, A, h3, h4⟩ := h
      exact ⟨h1, h2, A, h3, ih h4 h'⟩

theorem Seg.code {is : List LLVMInstr} : ∀ {S : List RegName} (cur : BlockLabel), Line S is →
    Seg G E S cur (is.map .ins) (S ++ dsts is) cur := by
  induction is with
  | nil => intro S _ _; exact ⟨by simp [dsts], rfl⟩
  | cons i is ih =>
    intro S cur h
    refine ⟨h.1, ?_⟩
    have := ih cur h.2
    rwa [List.append_assoc] at this

/-- One jump, to a block whose notes are `(A, ph)`. -/
theorem TermOk.br {S A : List RegName} {cur l : BlockLabel} {ph : List PhiNode}
    (h : G l = some (A, ph)) (hA : A ⊆ S)
    (hp : ∀ p ∈ ph, cur ∈ p.incomings.map (·.2) ∧ ∀ q ∈ p.incomings, q.2 = cur → opRegs q.1 ⊆ S) :
    TermOk G S cur (.br l) := by
  refine ⟨fun _ h => (by cases h), by simp [succs], fun s hs => ?_⟩
  obtain rfl : s = l := by simpa [succs] using hs
  exact ⟨_, h, hA, hp⟩

theorem TermOk.condBr {S A B : List RegName} {cur : BlockLabel} {l l' : Nat} {c : Operand}
    (hc : opRegs c ⊆ S) (h : G (bn l) = some (A, [])) (hA : A ⊆ S)
    (h' : G (bn l') = some (B, [])) (hB : B ⊆ S) (hl : l ≠ l') :
    TermOk G S cur (.condBr c (bn l) (bn l')) := by
  refine ⟨by simpa [Have, termOps] using hc, by
    simpa [succs] using fun e => hl (bn_inj e), fun s hs => ?_⟩
  rcases List.mem_cons.mp hs with rfl | hs
  · exact ⟨_, h, hA, fun _ h => by cases h⟩
  · rw [show s = bn l' by simpa using hs]
    exact ⟨_, h', hB, fun _ h => by cases h⟩

end

theorem PhiOk.nil (E : List (BlockLabel × BlockLabel)) (l : BlockLabel) : PhiOk E l [] :=
  fun _ h => by cases h

theorem phiDsts_mk (f g : VMap) (a b : BlockLabel) (vs : List Var) (n : Nat) :
    phiDsts (mkPhis f g a b n vs) = regs n (n + vs.length) := by
  induction vs generalizing n with
  | nil => exact (regs_self n).symm
  | cons v vs ih =>
    have := ih (n + 1)
    simp only [phiDsts, mkPhis, List.map_cons, List.length_cons] at this ⊢
    rw [this, show n + (vs.length + 1) = n + 1 + vs.length by omega,
      ← regs_app (Nat.le_succ n) (show n + 1 ≤ n + 1 + vs.length by omega), regs_succ]; rfl

theorem mem_mk {f g : VMap} {a b : BlockLabel} {vs : List Var} {n : Nat} {p : PhiNode}
    (h : p ∈ mkPhis f g a b n vs) : ∃ v : Var, p.incomings = [(f v, a), (g v, b)] := by
  induction vs generalizing n with
  | nil => cases h
  | cons v vs ih =>
    rcases List.mem_cons.mp h with rfl | h
    · exact ⟨v, rfl⟩
    · exact ih h

/-- The phis of a join or a header have two labels. -/
def Two (a b : Nat) (S T : List RegName) (ph : List PhiNode) : Prop :=
  ∀ p ∈ ph, ∃ x y, p.incomings = [(x, bn a), (y, bn b)] ∧ opRegs x ⊆ S ∧ opRegs y ⊆ T

theorem two_mk {f g : VMap} {a b : Nat} {S T : List RegName} (hf : VIn S f) (hg : VIn T g)
    (n : Nat) (vs : List Var) : Two a b S T (mkPhis f g (bn a) (bn b) n vs) := fun p hp => by
  obtain ⟨v, e⟩ := mem_mk hp
  exact ⟨_, _, e, hf v, hg v⟩

theorem Two.ok {a b : Nat} {S T : List RegName} {ph : List PhiNode} (h : Two a b S T ph)
    (hne : a ≠ b) {E : List (BlockLabel × BlockLabel)} {l : BlockLabel} (ha : (bn a, l) ∈ E)
    (hb : (bn b, l) ∈ E) : PhiOk E l ph := fun p hp => by
  obtain ⟨x, y, e, _, _⟩ := h p hp
  rw [e]
  refine ⟨by simpa using fun e => hne (bn_inj e), fun q hq => ?_⟩
  rcases List.mem_cons.mp hq with rfl | hq
  · exact ha
  · rw [show q = bn b by simpa using hq]; exact hb

theorem Two.left {a b : Nat} {S T : List RegName} {ph : List PhiNode} (h : Two a b S T ph)
    (hne : a ≠ b) : ∀ p ∈ ph, bn a ∈ p.incomings.map (·.2) ∧
      ∀ q ∈ p.incomings, q.2 = bn a → opRegs q.1 ⊆ S := fun p hp => by
  obtain ⟨x, y, e, hx, _⟩ := h p hp
  rw [e]
  refine ⟨by simp, fun q hq hl => ?_⟩
  rcases List.mem_cons.mp hq with rfl | hq
  · exact hx
  · obtain rfl : q = (y, bn b) := by simpa using hq
    exact absurd (bn_inj hl).symm hne

theorem Two.right {a b : Nat} {S T : List RegName} {ph : List PhiNode} (h : Two a b S T ph)
    (hne : a ≠ b) : ∀ p ∈ ph, bn b ∈ p.incomings.map (·.2) ∧
      ∀ q ∈ p.incomings, q.2 = bn b → opRegs q.1 ⊆ T := fun p hp => by
  obtain ⟨x, y, e, _, hy⟩ := h p hp
  rw [e]
  refine ⟨by simp, fun q hq hl => ?_⟩
  rcases List.mem_cons.mp hq with rfl | hq
  · exact absurd (bn_inj hl) hne
  · obtain rfl : q = (y, bn b) := by simpa using hq
    exact hy

theorem setRegs_in {S : List RegName} {vm : VMap} (h : VIn S vm) (vs : List Var) (n : Nat) :
    VIn (S ++ regs n (n + vs.length)) (vm.setRegs n vs) := by
  induction vs generalizing n with
  | nil => exact h.app _
  | cons v vs ih =>
    intro u
    simp only [VMap.setRegs, VMap.set, List.length_cons]
    split
    · exact fun r hr => List.mem_append_right _
        (mem_regs.mpr ⟨n, by simpa using hr, Nat.le_refl _, by omega⟩)
    · exact (ih (n + 1) u).trans (List.append_subset.mpr ⟨List.subset_append_left ..,
        (regs_sub (by omega) (by omega)).trans (List.subset_append_right ..)⟩)

theorem VIn.set {S : List RegName} {vm : VMap} (h : VIn S vm) (v : Var) {o : Operand}
    (ho : opRegs o ⊆ S) : VIn S (vm.set v o) := fun u => by
  unfold VMap.set; split
  · exact ho
  · exact h u

/-! ## Statements -/

/-- What the lowering of a statement gives. -/
structure SOk (S : List RegName) (n l cur : Nat) (c : SCode) : Prop where
  hn : n ≤ c.n
  hl : l ≤ c.l
  hcur : c.cur = cur ∨ (l ≤ c.cur ∧ c.cur < c.l)
  defs : idsts c.items = regs n c.n
  last : last (bn cur) c.items = bn c.cur
  seg : ∃ (as : List (BlockLabel × Note)) (out : List RegName), as.map (·.1) = labs c.items ∧
    (∀ a ∈ as, a.2.1 ⊆ S ++ regs n c.n) ∧ out ⊆ S ++ regs n c.n ∧ S ⊆ out ∧ VIn out c.vm ∧
    ∀ G E, (∀ a ∈ as, G a.1 = some a.2) → edges (bn cur) c.items ⊆ E →
      Seg G E S (bn cur) c.items out (bn c.cur)

theorem idsts_ins_app (is : List LLVMInstr) (r : List Item) :
    idsts (is.map .ins ++ r) = dsts is ++ idsts r := by rw [idsts_append, idsts_ins]

theorem edges_ins_app (is : List LLVMInstr) (r : List Item) (c : BlockLabel) :
    edges c (is.map .ins ++ r) = edges c r := by rw [edges_append, edges_ins, last_ins]; rfl

theorem last_ins_app (is : List LLVMInstr) (r : List Item) (c : BlockLabel) :
    last c (is.map .ins ++ r) = last c r := by rw [last_append, last_ins]

/-- A statement of straight code. -/
theorem SOk.code {S : List RegName} {n m : Nat} {is : List LLVMInstr} {vm : VMap} (l cur : Nat)
    (h : Code S n is m) (hv : VIn (S ++ regs n m) vm) : SOk S n l cur ⟨is.map .ins, vm, m, l, cur⟩ where
  hn := h.le
  hl := Nat.le_refl _
  hcur := .inl rfl
  defs := by rw [idsts_ins, h.defs]
  last := last_ins _ _
  seg := ⟨[], S ++ regs n m, by simp, by simp, fun _ h => h, List.subset_append_left .., hv,
    fun G E _ _ => h.defs ▸ Seg.code _ h.line⟩

theorem gep_ok {S : List RegName} {n : Nat} {p o : Operand} (hp : opRegs p ⊆ S) (ho : opRegs o ⊆ S) :
    Have S (insOps (gep n p o)) := by simp [Have, gep, insOps, hp, ho]

/-- The pointers to the inputs that are read. -/
def InOk (S : List RegName) (ps : List PTy) : Prop := ∀ j, ps[j]? = some .bytes → rn (2 * j) ∈ S

theorem srcPtr_in {S : List RegName} {pm : Nat → Operand} (hp : ∀ b, opRegs (pm b) ⊆ S)
    {ps : List PTy} (hi : InOk S ps) {src : Src} (h : ∀ j, src = .inp j → ps[j]? = some .bytes) :
    opRegs (srcPtr pm src) ⊆ S := by
  cases src with
  | inp j => simpa [srcPtr] using hi j (h j rfl)
  | priv b => exact hp b

theorem bnd {S : List RegName} {n a b m : Nat} {l : List RegName} (h : l ⊆ S ++ regs n a ++ regs a b)
    (h1 : n ≤ a) (h2 : a ≤ b) (h3 : b ≤ m) : l ⊆ S ++ regs n m := by
  rw [List.append_assoc, regs_app h1 h2] at h
  exact app_sub h (Nat.le_trans h1 h2) h3

theorem from_eq {E : List (BlockLabel × BlockLabel)} {a b l : BlockLabel} (e : a = b)
    (h : (a, l) ∈ E) : (b, l) ∈ E := e ▸ h

theorem wide {S : List RegName} {n a b c m : Nat} {l : List RegName}
    (h : l ⊆ S ++ regs n a ++ regs b c) (h1 : a ≤ m) (h2 : n ≤ b) (h3 : c ≤ m) :
    l ⊆ S ++ regs n m :=
  h.trans (List.append_subset.mpr ⟨List.append_subset.mpr ⟨List.subset_append_left ..,
    (regs_sub (Nat.le_refl _) h1).trans (List.subset_append_right ..)⟩,
    (regs_sub h2 h3).trans (List.subset_append_right ..)⟩)

theorem lowerS_ssa (s : Stmt) {ps : List PTy} (hs : s.sources ps = true) {pm : Nat → Operand}
    {vm : VMap} {S : List RegName} (n l cur : Nat) (hc : cur < l) (hv : VIn S vm)
    (hp : ∀ b, opRegs (pm b) ⊆ S) (hi' : InOk S ps) : SOk S n l cur (lowerS s pm vm n l cur) := by
  induction s generalizing pm vm S n l cur with
  | skip => exact .code l cur (.nil S n) (hv.app _)
  | set w x e =>
    have he := lowerE_ssa e n hv
    exact .code l cur he.toCode ((hv.app _).set _ he.op)
  | prefetch src off loc =>
    have he := lowerE_ssa off n hv
    have h := srcPtr_in hp hi' (src := src) (fun j e => by subst e; simpa [Stmt.sources] using hs)
    exact .code l cur (he.toCode.append (.cons (gep_ok (subL h _) he.op) rfl
      (.eff (by simp [Have, insOps]) rfl (.nil _ _)))) (hv.app _)
  | vset nl w x e =>
    have he := lowerV_ssa e n hv
    exact .code l cur he.toCode ((hv.app _).set _ he.op)
  | load w x src off =>
    have he := lowerE_ssa off n hv
    have h := srcPtr_in hp hi' (src := src) (fun j e => by subst e; simpa [Stmt.sources] using hs)
    refine .code l cur (he.toCode.append (.cons (gep_ok (subL h _) he.op) rfl
      (.cons (by simp [Have, insOps]) rfl (.nil _ _)))) ((hv.app _).set _ (last_op S ?_))
    exact Nat.le_trans he.le (Nat.le_succ _)
  | vload nl w x src off =>
    have he := lowerE_ssa off n hv
    have h := srcPtr_in hp hi' (src := src) (fun j e => by subst e; simpa [Stmt.sources] using hs)
    refine .code l cur (he.toCode.append (.cons (gep_ok (subL h _) he.op) rfl
      (.cons (by simp [Have, insOps]) rfl (.nil _ _)))) ((hv.app _).set _ (last_op S ?_))
    exact Nat.le_trans he.le (Nat.le_succ _)
  | store w b off e =>
    have ho := lowerE_ssa off n hv
    have he := lowerE_ssa e (lowerE vm off n).n (hv.app (regs n (lowerE vm off n).n))
    exact .code l cur (ho.toCode.append (he.toCode.append (.cons
      (gep_ok (subL (subL (hp b) _) _) (subL ho.op _)) rfl
      (.eff (by have := subL he.op; simp only [List.append_assoc] at this; simp [Have, insOps, this]) rfl (.nil _ _))))) (hv.app _)
  | vstore nl w b off e =>
    have ho := lowerE_ssa off n hv
    have he := lowerV_ssa e (lowerE vm off n).n (hv.app (regs n (lowerE vm off n).n))
    exact .code l cur (ho.toCode.append (he.toCode.append (.cons
      (gep_ok (subL (subL (hp b) _) _) (subL ho.op _)) rfl
      (.eff (by have := subL he.op; simp only [List.append_assoc] at this; simp [Have, insOps, this]) rfl (.nil _ _))))) (hv.app _)
  | lane nl w x e i =>
    have he := lowerV_ssa e n hv
    unfold lowerS
    simp only []
    split
    · exact .code l cur (he.toCode.append (.cons (by have := he.op; simp [Have, lane, insOps, opRegs, this])
        rfl (.nil _ _))) ((hv.app _).set _ (last_op S he.le))
    · exact .code l cur (.nil S n) ((hv.app _).set _ (by simp [opRegs]))
  | seq a b iha ihb =>
    simp only [Stmt.sources, Bool.and_eq_true] at hs
    have ha := iha hs.1 (pm := pm) n l cur hc hv hp hi'
    obtain ⟨as, out, e1, b1, o1, s1, v1, g1⟩ := ha.seg
    have hb := ihb hs.2 (pm := pm) (lowerS a pm vm n l cur).n (lowerS a pm vm n l cur).l
      (lowerS a pm vm n l cur).cur (by have := ha.hcur; have := ha.hl; omega) v1
      (fun b => (hp b).trans s1) (fun j h => s1 (hi' j h))
    obtain ⟨bs, out', e2, b2, o2, s2, v2, g2⟩ := hb.seg
    refine ⟨Nat.le_trans ha.hn hb.hn, Nat.le_trans ha.hl hb.hl, ?_, ?_, ?_, as ++ bs, out', ?_, ?_, ?_,
      s1.trans s2, v2, fun G E hG hE => ?_⟩
    · have h1 := ha.hcur; have h2 := hb.hcur; have h3 := ha.hl; have h4 := hb.hl
      simp only [lowerS]; omega
    · simp only [lowerS, idsts_append, ha.defs, hb.defs, regs_app ha.hn hb.hn]
    · simp only [lowerS, last_append, ha.last, hb.last]
    · simp only [lowerS, labs_append, List.map_append, e1, e2]
    · intro x hx
      rcases List.mem_append.mp hx with hx | hx
      · exact app_sub (b1 x hx) ha.hn hb.hn
      · exact bnd ((b2 x hx).trans (sub_app o1 _)) ha.hn hb.hn (Nat.le_refl _)
    · exact bnd (o2.trans (sub_app o1 _)) ha.hn hb.hn (Nat.le_refl _)
    · simp only [lowerS, edges_append, ha.last] at hE
      have hE := List.append_subset.mp hE
      exact (g1 G E (fun x hx => hG x (List.mem_append_left _ hx)) hE.1).append
        (g2 G E (fun x hx => hG x (List.mem_append_right _ hx)) hE.2)
  | alloc b size body ih =>
    have h1 := lowerE_ssa size n hv
    let c := lowerE vm size n
    have hcode : Code S n (c.is ++ [callocI c.n c.op]) (c.n + 1) :=
      h1.toCode.append (.cons (by have := h1.op; simp [Have, callocI, insOps, opRegs, this, c]) rfl
        (.nil _ _))
    have hB := ih hs (pm := fun c' => if c' = b then reg c.n else pm c')
      (S := S ++ regs n (c.n + 1)) (c.n + 1) l cur hc (hv.app _)
      (fun b' => by
        show opRegs (if b' = b then _ else _) ⊆ _
        split
        · exact last_op S h1.le
        · exact subL (hp b') _) (fun j h => List.mem_append_left _ (hi' j h))
    obtain ⟨as, out, e1, b1, o1, s1, v1, g1⟩ := hB.seg
    refine ⟨Nat.le_trans hcode.le hB.hn, hB.hl, hB.hcur, ?_, ?_, as, out, ?_, fun x hx => ?_, ?_,
      (subL (fun _ h => h) _).trans s1, v1, fun G E hG hE => ?_⟩
    · simp only [lowerS, idsts_append, idsts_ins, idsts, freeI, insDst, Option.toList,
        List.append_nil]
      exact (congr (congrArg _ hcode.defs) hB.defs).trans (regs_app hcode.le hB.hn)
    · simp only [lowerS, last_append, last_ins]
      exact hB.last
    · simp only [lowerS, labs_append, labs_ins, labs, List.nil_append, List.append_nil]; exact e1
    · exact bnd (b1 x hx) hcode.le hB.hn (Nat.le_refl _)
    · exact bnd o1 hcode.le hB.hn (Nat.le_refl _)
    · simp only [lowerS, edges_ins_app] at hE
      rw [edges_append] at hE
      refine Seg.append (S1 := S ++ regs n (c.n + 1)) (hcode.defs ▸ Seg.code _ hcode.line)
        (Seg.append (g1 G E hG (List.append_subset.mp hE).1) ⟨?_, ?_, rfl⟩)
      · simp only [Have, freeI, insOps, List.map_cons, List.map_nil, List.forall_mem_cons,
          List.not_mem_nil, false_implies, implies_true, and_true]
        exact (last_op S h1.le).trans s1
      · simp [freeI, insDst]
  | ite c a b iha ihb =>
    simp only [Stmt.sources, Bool.and_eq_true] at hs
    have h1 := lowerE_ssa c n hv
    let cc := lowerE vm c n
    have hv' : VIn (S ++ regs n cc.n) vm := hv.app _
    have ha := iha hs.1 (pm := pm) cc.n (l + 3) l (by omega) hv' (fun b => subL (hp b) _)
      (fun j h => List.mem_append_left _ (hi' j h))
    let ca := lowerS a pm vm cc.n (l + 3) l
    have hb := ihb hs.2 (pm := pm) ca.n ca.l (l + 1) (Nat.lt_of_lt_of_le (by omega) ha.hl) hv'
      (fun b => subL (hp b) _) (fun j h => List.mem_append_left _ (hi' j h))
    let cb := lowerS b pm vm ca.n ca.l (l + 1)
    obtain ⟨as, o1, e1, b1, i1, s1, v1, g1⟩ := ha.seg
    obtain ⟨bs, o2, e2, b2, i2, s2, v2, g2⟩ := hb.seg
    let vs := (a.assigned ++ b.assigned).eraseDups
    let ph := mkPhis ca.vm cb.vm (bn ca.cur) (bn cb.cur) cb.n vs
    have hph : phiDsts ph = regs cb.n (cb.n + vs.length) := phiDsts_mk ..
    have htwo : Two ca.cur cb.cur o1 o2 ph := two_mk v1 v2 _ _
    have n1 : n ≤ cc.n := h1.le
    have n2 : cc.n ≤ ca.n := ha.hn
    have n3 : ca.n ≤ cb.n := hb.hn
    have l1 : l + 3 ≤ ca.l := ha.hl
    have l2 : ca.l ≤ cb.l := hb.hl
    have hne : ca.cur ≠ cb.cur := by
      have h2 : ca.cur = l ∨ (l + 3 ≤ ca.cur ∧ ca.cur < ca.l) := ha.hcur
      have h3 : cb.cur = l + 1 ∨ (ca.l ≤ cb.cur ∧ cb.cur < cb.l) := hb.hcur
      omega
    have hsc : S ++ regs n cc.n ⊆ S ++ regs n (cb.n + vs.length) :=
      app_sub (fun _ h => h) n1 (by omega)
    refine ⟨by show n ≤ cb.n + vs.length; omega, ?_, .inr ⟨Nat.le_add_right _ _, ?_⟩, ?_, ?_,
      (bn l, S ++ regs n cc.n, []) :: (as ++ (bn (l + 1), S ++ regs n cc.n, []) ::
        (bs ++ [(bn (l + 2), S ++ regs n cc.n, ph)])),
      S ++ regs n cc.n ++ regs cb.n (cb.n + vs.length), ?_, ?_, ?_, ?_, setRegs_in hv' _ _,
      fun G E hG hE => ?_⟩
    · show l ≤ cb.l; omega
    · show l + 2 < cb.l; omega
    · show idsts (cc.is.map .ins ++ _) = regs n (cb.n + vs.length)
      simp only [idsts_ins_app, idsts_ins, idsts, idsts_append, List.append_nil]
      show dsts cc.is ++ (phiDsts [] ++ (idsts ca.items ++ (phiDsts [] ++
        (idsts cb.items ++ phiDsts ph)))) = _
      rw [h1.defs, ha.defs, hb.defs, hph]
      show regs n cc.n ++ (regs cc.n ca.n ++ (regs ca.n cb.n ++ regs cb.n (cb.n + vs.length))) = _
      rw [regs_app n3 (by omega), regs_app n2 (by omega), regs_app n1 (by omega)]
    · simp only [lowerS, last_ins_app, last, last_append]
    · simp only [lowerS, labs_append, labs_ins, labs, List.nil_append, List.map_append, List.map_cons,
        List.map_nil, e1, e2]; rfl
    · intro x hx
      show x.2.1 ⊆ S ++ regs n (cb.n + vs.length)
      simp only [List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | hx | rfl | hx | rfl
      · exact hsc
      · exact wide (b1 x hx) (by omega) n1 (Nat.le_trans n3 (Nat.le_add_right _ _))
      · exact hsc
      · exact wide (b2 x hx) (by omega) (Nat.le_trans n1 n2) (Nat.le_add_right cb.n _)
      · exact hsc
    · show _ ⊆ S ++ regs n (cb.n + vs.length)
      exact wide (fun _ h => h) (by omega) (by omega) (Nat.le_refl _)
    · exact subL (subL (fun _ h => h) _) _
    · have k0 := hG _ List.mem_cons_self
      have k1 := hG (bn (l + 1), S ++ regs n cc.n, []) (by simp)
      have k2 := hG (bn (l + 2), S ++ regs n cc.n, ph) (by simp)
      simp only [lowerS, edges_ins_app, edges, edges_append, edges_ins, last_ins, List.nil_subset, true_and, and_true, succs, List.map_cons, List.map_nil,
        List.append_subset, List.cons_append, List.nil_append, List.cons_subset, ha.last, hb.last] at hE
      obtain ⟨_, _, q1, q2, q3, q4⟩ := hE
      refine Seg.append (S1 := S ++ regs n cc.n) (h1.defs ▸ Seg.code _ h1.line)
        ⟨.condBr h1.op k0 (fun _ h => h) k1 (fun _ h => h) (by omega), .nil _ _, _, k0,
        Seg.append ((g1 G E (fun x hx => hG x (by simp [hx])) q1).mono (subL (fun _ h => h) _))
        ⟨.br k2 s1 (htwo.left hne), .nil _ _, _, k1,
        Seg.append ((g2 G E (fun x hx => hG x (by simp [hx])) q3).mono (subL (fun _ h => h) _))
        ⟨.br k2 s2 (htwo.right hne), htwo.ok hne (from_eq ha.last q2) (from_eq hb.last q4), _, k2, ?_, rfl⟩⟩⟩
      rw [hph]; exact fun _ h => h
  | for_ x lo hi step body ih =>
    have h1 := lowerE_ssa lo n hv
    let cl := lowerE vm lo n
    have h2 := lowerE_ssa hi cl.n (hv.app (regs n cl.n))
    let ch := lowerE vm hi cl.n
    have h3 := lowerE_ssa step ch.n ((hv.app (regs n cl.n)).app (regs cl.n ch.n))
    let cd := lowerE vm step ch.n
    have h0 : Code S n (cl.is ++ (ch.is ++ cd.is)) cd.n :=
      h1.toCode.append (h2.toCode.append h3.toCode)
    have n1 : n ≤ cl.n := h1.le
    have n2 : cl.n ≤ ch.n := h2.le
    have n3 : ch.n ≤ cd.n := h3.le
    let vs := (body.assigned.filter (· ≠ (.i64, x))).eraseDups
    let iv := cd.n
    let t := iv + 1 + vs.length
    have ht : t = iv + 1 + vs.length := rfl
    have hiv0 : iv = cd.n := rfl
    let S0 := S ++ regs n iv
    let T := S0 ++ regs iv (t + 1)
    have hST : S0 ⊆ T := List.subset_append_left ..
    have hiv : opRegs (reg iv) ⊆ T := fun r hr =>
      List.mem_append_right _ (mem_regs.mpr ⟨iv, by simpa using hr, Nat.le_refl _, by omega⟩)
    let vmH := vm.setRegs (iv + 1) vs
    have hvH : VIn T vmH := (setRegs_in (hv.app (regs n iv)) vs (iv + 1)).mono
      (List.append_subset.mpr ⟨hST, (regs_sub (by omega) (by omega)).trans
        (List.subset_append_right ..)⟩)
    have hB := ih hs (pm := pm) (S := T) (vm := vmH.set (.i64, x) (reg iv)) (t + 1) (l + 3) (l + 1)
      (by omega) (hvH.set _ hiv) (fun b => subL (subL (hp b) _) _)
      (fun j h => List.mem_append_left _ (List.mem_append_left _ (hi' j h)))
    let cb := lowerS body pm (vmH.set (.i64, x) (reg iv)) (t + 1) (l + 3) (l + 1)
    obtain ⟨as, o1, e1, b1, i1, s1, v1, g1⟩ := hB.seg
    have n4 : t + 1 ≤ cb.n := hB.hn
    let ph : List PhiNode := ⟨rn iv, .int .i64, [(cl.op, bn cur), (reg cb.n, bn cb.cur)]⟩ ::
      mkPhis vm cb.vm (bn cur) (bn cb.cur) (iv + 1) vs
    have hph : phiDsts ph = regs iv t := by
      show rn iv :: phiDsts (mkPhis vm cb.vm (bn cur) (bn cb.cur) (iv + 1) vs) = _
      rw [phiDsts_mk, ← regs_app (Nat.le_succ iv) (show iv + 1 ≤ t by omega), regs_succ]; rfl
    have hT : S0 ++ phiDsts ph ++ [rn t] = T := by
      rw [hph, ← regs_succ, List.append_assoc, regs_app (by omega) (by omega)]
    have hne : cur ≠ cb.cur := by
      have h2 : cb.cur = l + 1 ∨ (l + 3 ≤ cb.cur ∧ cb.cur < cb.l) := hB.hcur
      omega
    have htwo : Two cur cb.cur S0 (o1 ++ [rn cb.n]) ph := fun p hp => by
      rcases List.mem_cons.mp hp with rfl | hp
      · exact ⟨_, _, rfl, app_sub h1.op n1 (Nat.le_trans n2 n3), by simp⟩
      · exact two_mk (hv.app _) (v1.app _) _ _ p hp
    have hTn : T ⊆ S ++ regs n (cb.n + 1) :=
      wide (fun _ h => h) (by omega) (by omega) (by omega)
    refine ⟨by show n ≤ cb.n + 1; omega, ?_, .inr ⟨Nat.le_add_right _ _, ?_⟩, ?_, ?_,
      (bn l, S0, ph) :: (bn (l + 1), T, []) :: (as ++ [(bn (l + 2), T, [])]),
      T, ?_, ?_, hTn, subL (subL (fun _ h => h) _) _, hvH, fun G E hG hE => ?_⟩
    · have l1 : l + 3 ≤ cb.l := hB.hl; show l ≤ cb.l; omega
    · have l1 : l + 3 ≤ cb.l := hB.hl; show l + 2 < cb.l; omega
    · show idsts ((cl.is ++ (ch.is ++ cd.is)).map .ins ++ _) = regs n (cb.n + 1)
      simp only [idsts_ins_app, idsts_ins, idsts, idsts_append, List.append_nil]
      show dsts _ ++ (phiDsts ph ++ ([rn t] ++ (phiDsts [] ++ (idsts cb.items ++ ([rn cb.n] ++
        phiDsts []))))) = _
      rw [h0.defs, hph, hB.defs, ← regs_succ t, ← regs_succ cb.n]
      show regs n iv ++ (regs iv t ++ (regs t (t + 1) ++ (regs (t + 1) cb.n ++ (regs cb.n (cb.n + 1)
        ++ [])))) = _
      rw [List.append_nil, regs_app n4 (by omega), regs_app (by omega) (by omega),
        regs_app (by omega) (by omega), regs_app (by omega) (by omega)]
    · simp only [lowerS, last_ins_app, last, last_append]
    · simp only [lowerS, labs_append, labs_ins, labs, List.nil_append, List.map_append, List.map_cons,
        List.map_nil, e1]; rfl
    · intro y hy
      show y.2.1 ⊆ S ++ regs n (cb.n + 1)
      simp only [List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hy
      rcases hy with rfl | rfl | hy | rfl
      · exact hST.trans hTn
      · exact hTn
      · refine (b1 y hy).trans (List.append_subset.mpr ⟨hTn, ?_⟩)
        exact (regs_sub (by omega) (Nat.le_succ cb.n)).trans (List.subset_append_right ..)
      · exact hTn
    · have k0 := hG _ List.mem_cons_self
      have k1 := hG (bn (l + 1), T, []) (by simp)
      have k2 := hG (bn (l + 2), T, []) (by simp)
      simp only [lowerS, edges_ins_app, edges, edges_append, edges_ins, last_ins, List.nil_subset, true_and, and_true, succs, List.map_cons, List.map_nil,
        List.append_subset, List.cons_append, List.nil_append, List.cons_subset, hB.last] at hE
      obtain ⟨q1, _, _, q2, q3⟩ := hE
      have g0 := Seg.code (G := G) (E := E) (bn cur) h0.line
      rw [h0.defs] at g0
      refine Seg.append (S1 := S0) g0
        ⟨.br k0 (fun _ h => h) (htwo.left hne), htwo.ok hne q1 (from_eq hB.last q3), _, k0, ?_, ?_⟩
      · simp only [Have, insOps, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true,
          and_true]
        refine ⟨?_, subL (app_sub (bnd h2.op n1 n2 (Nat.le_refl _)) (Nat.le_trans n1 n2) n3) _⟩
        rw [hph]
        exact fun r hr => List.mem_append_right _
          (mem_regs.mpr ⟨iv, by simpa using hr, Nat.le_refl _, by omega⟩)
      · refine Seg.mono (S := T) ?_ (hT ▸ fun _ h => h)
        refine ⟨.condBr (last_op S0 (show iv ≤ t by omega)) k1 (fun _ h => h) k2 (fun _ h => h) (by omega),
          .nil _ _, _, k1,
          Seg.append ((g1 G E (fun x hx => hG x (by simp [hx])) q2).mono (subL (fun _ h => h) _))
          ⟨?_, .br k0 (subL (hST.trans s1) _) (htwo.right hne), .nil _ _, _, k2,
            subL (fun _ h => h) _, rfl⟩⟩
        simp only [Have, insOps, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true,
          and_true]
        refine ⟨hiv.trans s1, (?_ : opRegs cd.op ⊆ S0).trans (hST.trans s1)⟩
        have := h3.op
        rw [List.append_assoc, List.append_assoc, regs_app n2 n3, regs_app n1 (by omega)] at this
        exact this
  | while_ fuel c body ih =>
    let vs := body.assigned.eraseDups
    let S0 := S ++ regs n (n + vs.length)
    let vmH := vm.setRegs n vs
    have hvH : VIn S0 vmH := setRegs_in hv vs n
    have h1 := lowerE_ssa c (n + vs.length) hvH
    let cc := lowerE vmH c (n + vs.length)
    let T := S0 ++ regs (n + vs.length) cc.n
    have n1 : n + vs.length ≤ cc.n := h1.le
    have hST : S ⊆ T := subL (subL (fun _ h => h) _) _
    have hB := ih hs (pm := pm) (S := T) (vm := vmH) cc.n (l + 3) (l + 1)
      (by omega) (hvH.app _) (fun b => (hp b).trans hST) (fun j h => hST (hi' j h))
    let cb := lowerS body pm vmH cc.n (l + 3) (l + 1)
    obtain ⟨as, o1, e1, b1, i1, s1, v1, g1⟩ := hB.seg
    have n2 : cc.n ≤ cb.n := hB.hn
    let ph := mkPhis vm cb.vm (bn cur) (bn cb.cur) n vs
    have hph : phiDsts ph = regs n (n + vs.length) := phiDsts_mk ..
    have hne : cur ≠ cb.cur := by
      have h2 : cb.cur = l + 1 ∨ (l + 3 ≤ cb.cur ∧ cb.cur < cb.l) := hB.hcur
      omega
    have htwo : Two cur cb.cur S o1 ph := two_mk hv v1 _ _
    have hTn : T ⊆ S ++ regs n cb.n := wide (fun _ h => h) (by omega) (by omega) n2
    refine ⟨by show n ≤ cb.n; omega, ?_, .inr ⟨Nat.le_add_right _ _, ?_⟩, ?_, ?_,
      (bn l, S, ph) :: (bn (l + 1), T, []) :: (as ++ [(bn (l + 2), T, [])]),
      T, ?_, ?_, hTn, hST, hvH.app _, fun G E hG hE => ?_⟩
    · have l1 : l + 3 ≤ cb.l := hB.hl; show l ≤ cb.l; omega
    · have l1 : l + 3 ≤ cb.l := hB.hl; show l + 2 < cb.l; omega
    · simp only [lowerS, idsts_ins_app, idsts_ins, idsts, idsts_append, List.append_nil]
      show phiDsts ph ++ (dsts cc.is ++ (phiDsts [] ++ (idsts cb.items ++ phiDsts []))) = _
      rw [h1.defs, hph, hB.defs]
      show regs n (n + vs.length) ++ (regs (n + vs.length) cc.n ++ (regs cc.n cb.n ++ [])) = regs n cb.n
      rw [List.append_nil, regs_app n1 n2, regs_app (by omega) (by omega)]
    · simp only [lowerS, last_ins_app, last, last_append]
    · simp only [lowerS, labs_append, labs_ins, labs, List.nil_append, List.map_append, List.map_cons,
        List.map_nil, e1]; rfl
    · intro y hy
      show y.2.1 ⊆ S ++ regs n cb.n
      simp only [List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hy
      rcases hy with rfl | rfl | hy | rfl
      · exact hST.trans hTn
      · exact hTn
      · refine (b1 y hy).trans (List.append_subset.mpr ⟨hTn, ?_⟩)
        exact (regs_sub (by omega) (Nat.le_refl cb.n)).trans (List.subset_append_right ..)
      · exact hTn
    · have k0 := hG _ List.mem_cons_self
      have k1 := hG (bn (l + 1), T, []) (by simp)
      have k2 := hG (bn (l + 2), T, []) (by simp)
      simp only [lowerS, edges_ins_app, edges, edges_append, edges_ins, last_ins, List.nil_subset, true_and, and_true, succs, List.map_cons, List.map_nil,
        List.append_subset, List.cons_append, List.nil_append, List.cons_subset, hB.last] at hE
      obtain ⟨q1, _, _, q2, q3⟩ := hE
      refine ⟨.br k0 (fun _ h => h) (htwo.left hne), htwo.ok hne q1 (from_eq hB.last q3), _, k0, ?_⟩
      rw [hph]
      exact Seg.append (S1 := T) (h1.defs ▸ Seg.code _ h1.line)
        ⟨.condBr h1.op k1 (fun _ h => h) k2 (fun _ h => h) (by omega), .nil _ _, _, k1,
          Seg.append ((g1 G E (fun x hx => hG x (by simp [hx])) q2).mono (subL (fun _ h => h) _))
          ⟨.br k0 (hST.trans s1) (htwo.right hne), .nil _ _, _, k2, subL (fun _ h => h) _, rfl⟩⟩

/-! ## Blocks -/

section

variable {ty : LLVMType} {op : Operand}

theorem split_labels (r : List Item) (T : Terminator) :
    (split r T).2.2.map (·.label) = labs r := by
  induction r with
  | nil => rfl
  | cons i r ih => cases i <;> simp [split, labs, ih]

theorem split_dsts (r : List Item) (T : Terminator) :
    dsts (split r T).1 ++ (split r T).2.2.flatMap blockDsts = idsts r := by
  induction r with
  | nil => rfl
  | cons i r ih =>
    cases i with
    | ins i => simp only [split, idsts, ← ih, dsts, List.flatMap_cons, List.append_assoc]
    | blk t l ph =>
      simp only [split, idsts, ← ih, blockDsts, List.flatMap_cons, List.append_assoc]; rfl

/-- A jump of the stream is a jump of a block. -/
theorem split_edges {r : List Item} {T : Terminator} : ∀ {cur q l : BlockLabel} (ph : List PhiNode)
    (pre : List LLVMInstr), (q, l) ∈ edges cur r →
    ∃ p ∈ (⟨cur, ph, pre ++ (split r T).1, (split r T).2.1⟩ : LLVMBlock) :: (split r T).2.2,
      p.label = q ∧ l ∈ succs p.term := by
  induction r with
  | nil => intro _ _ _ _ _ h; cases h
  | cons i r ih =>
    intro cur q l ph pre h
    cases i with
    | ins i =>
      have := ih (cur := cur) ph (pre ++ [i]) h
      simpa only [split, List.append_assoc, List.cons_append, List.nil_append] using this
    | blk t l' ph' =>
      rcases List.mem_append.mp h with h | h
      · obtain ⟨x, hx, e⟩ := List.mem_map.mp h
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
        exact ⟨_, List.mem_cons_self, rfl, hx⟩
      · obtain ⟨p, hp, h⟩ := ih (cur := l') ph' [] h
        exact ⟨p, List.mem_cons_of_mem _ hp, h⟩

theorem Seg.blocks {G : Notes} {E : List (BlockLabel × BlockLabel)} {r : List Item} :
    ∀ {S out : List RegName} {cur c' : BlockLabel}, Seg G E S cur r out c' → opRegs op ⊆ out →
      (Line S (split r (.ret (some (ty, op)))).1 ∧
        TermOk G (S ++ dsts (split r (.ret (some (ty, op)))).1) cur
          (split r (.ret (some (ty, op)))).2.1) ∧
      ∀ b ∈ (split r (.ret (some (ty, op)))).2.2, ∃ A, G b.label = some (A, b.phis) ∧
        PhiOk E b.label b.phis ∧ Line (A ++ phiDsts b.phis) b.body ∧
        TermOk G (A ++ blockDsts b) b.label b.term := by
  induction r with
  | nil =>
    intro S out _ _ h ho
    refine ⟨⟨trivial, ?_, by simp [split, succs], fun _ h => by cases h⟩, fun _ h => by cases h⟩
    simpa [split, termOps, Have, dsts] using ho.trans h.1
  | cons i r ih =>
    intro S out _ _ h ho
    cases i with
    | ins i =>
      have := ih h.2 ho
      refine ⟨⟨⟨h.1, this.1.1⟩, ?_⟩, this.2⟩
      have h2 := this.1.2
      rw [List.append_assoc] at h2
      exact h2
    | blk t l ph =>
      obtain ⟨h1, h2, A, h3, h4⟩ := h
      have := ih h4 ho
      refine ⟨⟨trivial, h1.mono (subL (fun _ h => h) _)⟩, fun b hb => ?_⟩
      rcases List.mem_cons.mp hb with rfl | hb
      · refine ⟨A, h3, h2, this.1.1, ?_⟩
        have h5 := this.1.2
        rw [List.append_assoc] at h5
        exact h5
      · exact this.2 b hb

theorem lookup_of_mem {as : List (BlockLabel × Note)} (h : (as.map (·.1)).Nodup)
    {a : BlockLabel × Note} (ha : a ∈ as) : as.lookup a.1 = some a.2 := by
  induction as with
  | nil => cases ha
  | cons x as ih =>
    simp only [List.map_cons, List.nodup_cons] at h
    rw [List.lookup_cons]
    rcases List.mem_cons.mp ha with rfl | ha
    · simp
    · have hne : (a.1 == x.1) = false :=
        beq_eq_false_iff_ne.mpr fun e => h.1 (e ▸ List.mem_map_of_mem ha)
      rw [hne]; exact ih h.2 ha

theorem mem_of_lookup {as : List (BlockLabel × Note)} {l : BlockLabel} {a : Note}
    (h : as.lookup l = some a) : (l, a) ∈ as := by
  induction as with
  | nil => cases h
  | cons x as ih =>
    rw [List.lookup_cons] at h
    split at h
    · rename_i e
      obtain rfl := beq_iff_eq.mp e
      obtain rfl := Option.some.inj h
      exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (ih h)

/-- A stream for a whole function whose parameters are `P`. -/
structure Whole (P : List RegName) (items : List Item) (op : Operand) : Prop where
  regs : (P ++ idsts items).Nodup
  labels : (bn 0 :: labs items).Nodup
  seg : ∃ (as : List (BlockLabel × Note)) (out : List RegName) (c' : BlockLabel),
    as.map (·.1) = labs items ∧ (∀ a ∈ as, a.2.1 ⊆ P ++ idsts items) ∧ opRegs op ⊆ out ∧
    ∀ G E, (∀ a ∈ as, G a.1 = some a.2) → edges (bn 0) items ⊆ E → Seg G E P (bn 0) items out c'

theorem Whole.check {P : List RegName} {items : List Item} (h : Whole P items op) {fn : LLVMFn}
    (hP : fn.params.map (·.name) = P)
    (hb : fn.blocks = ⟨bn 0, [], (split items (.ret (some (ty, op)))).1,
      (split items (.ret (some (ty, op)))).2.1⟩ :: (split items (.ret (some (ty, op)))).2.2) :
    ssaCheck fn = true := by
  obtain ⟨hr, hl, as, out, c', e1, b1, ho, g⟩ := h
  have hl' := List.nodup_cons.mp hl
  let G : Notes := fun l => as.lookup l
  let C : Cert := fun l => if l = bn 0 then P else ((G l).map (·.1)).getD []
  have hs := (g G (edges (bn 0) items) (fun a ha => lookup_of_mem (e1 ▸ hl'.2) ha)
    (fun _ h => h)).blocks (ty := ty) ho
  have hlab : ∀ {l a}, G l = some a → l ∈ labs items := fun {l a} h =>
    e1 ▸ List.mem_map_of_mem (f := (·.1)) (mem_of_lookup h)
  have hC : ∀ {l a}, G l = some a → C l = a.1 := fun {l a} h => by
    have hne : l ≠ bn 0 := fun e => hl'.1 (e ▸ hlab h)
    simp only [C, ite_eq_right hne, h, Option.map_some, Option.getD_some]
  have hC0 : C (bn 0) = P := ite_eq_left rfl
  have hd : fnDsts fn = P ++ idsts items := by
    rw [fnDsts, hP, hb, ← split_dsts items (.ret (some (ty, op))), List.flatMap_cons]; rfl
  have hL : fn.blocks.map (·.label) = bn 0 :: labs items := by
    rw [hb, List.map_cons, split_labels]
  -- each block, with the registers of the certificate
  have good : ∀ b ∈ fn.blocks, Line (C b.label ++ phiDsts b.phis) b.body ∧
      TermOk G (C b.label ++ blockDsts b) b.label b.term := by
    intro b hm
    rw [hb] at hm
    rcases List.mem_cons.mp hm with rfl | hm
    · show Line (C (bn 0) ++ []) _ ∧ TermOk G (C (bn 0) ++ ([] ++ _)) _ _
      rw [hC0, List.append_nil, List.nil_append]; exact hs.1
    · obtain ⟨A, h1, _, h3, h4⟩ := hs.2 b hm
      rw [hC h1]; exact ⟨h3, h4⟩
  have rest : ∀ b ∈ fn.blocks, ∀ a, G b.label = some a →
      ∃ A, G b.label = some (A, b.phis) ∧ PhiOk (edges (bn 0) items) b.label b.phis := by
    intro b hm a ha
    rw [hb] at hm
    rcases List.mem_cons.mp hm with rfl | hm
    · exact absurd (hlab ha) hl'.1
    · obtain ⟨A, h1, h2, _⟩ := hs.2 b hm
      exact ⟨A, h1, h2⟩
  have shape : Shape fn := by
    refine ⟨hd ▸ hr, hL ▸ hl, ⟨by rw [hb]; exact List.cons_ne_nil _ _, fun b h => ?_⟩,
      fun p hp => ⟨(good p hp).2.2.1, fun l h => ?_⟩, fun b hm ph hp => ?_⟩
    · rw [hb] at h
      obtain rfl := Option.some.inj h
      refine ⟨rfl, fun p hp hj => ?_⟩
      obtain ⟨a, ha, _⟩ := (good p hp).2.2.2 _ hj
      exact hl'.1 (hlab ha)
    · obtain ⟨a, ha, _⟩ := (good p hp).2.2.2 _ h
      rw [hL]; exact List.mem_cons_of_mem _ (hlab ha)
    · have hx : PhiOk (edges (bn 0) items) b.label b.phis := by
        rw [hb] at hm
        rcases List.mem_cons.mp hm with rfl | hm
        · cases hp
        · obtain ⟨_, _, h2, _⟩ := hs.2 b hm
          exact h2
      refine ⟨(hx ph hp).1, fun l h => ?_, fun p hp' hj => ?_⟩
      · rw [hb]
        exact split_edges [] [] ((hx ph hp).2 l h)
      · obtain ⟨a, ha, _, h3⟩ := (good p hp').2.2.2 _ hj
        obtain ⟨A, h4, _⟩ := rest b hm a ha
        obtain rfl := Option.some.inj (ha.symm.trans h4)
        exact (h3 ph hp).1
  refine ssaCheck_of_cert (C := C) shape ⟨fun b h => ?_, fun p hp c hc hj => ?_⟩
    (fun b hm => ⟨⟨(good b hm).1, (good b hm).2.1⟩, fun c hc hj ph hp q hq e => ?_⟩) fun b hm => ?_
  · rw [hb] at h
    obtain rfl := Option.some.inj h
    rw [hP]; show C (bn 0) ⊆ P; rw [hC0]; exact fun _ h => h
  · obtain ⟨a, ha, h2, _⟩ := (good p hp).2.2.2 _ hj
    rw [hC ha]; exact h2
  · obtain ⟨a, ha, _, h3⟩ := (good b hm).2.2.2 _ hj
    obtain ⟨A, h4, _⟩ := rest c hc a ha
    obtain rfl := Option.some.inj (ha.symm.trans h4)
    exact (h3 ph hp).2 q hq e
  · rw [hb] at hm
    rcases List.mem_cons.mp hm with rfl | hm
    · show C (bn 0) ⊆ _
      rw [hC0, hd]; exact subL (fun _ h => h) _
    · obtain ⟨A, h1, _⟩ := hs.2 b hm
      rw [hC h1, hd]; exact b1 _ (mem_of_lookup h1)

end

/-! ## Functions -/

def pnames (j : Nat) (ps : List PTy) : List RegName := (lowerParams j ps).map (·.name)

theorem pnames_sub (ps : List PTy) (j : Nat) : pnames j ps ⊆ regs (2 * j) (2 * (j + ps.length)) := by
  induction ps generalizing j with
  | nil => exact fun _ h => by cases h
  | cons p ps ih =>
    have h := (ih (j + 1)).trans (regs_sub (c := 2 * j) (d := 2 * (j + (ps.length + 1)))
      (by omega) (by omega))
    have h0 : rn (2 * j) ∈ regs (2 * j) (2 * (j + (ps.length + 1))) :=
      mem_regs.mpr ⟨_, rfl, by omega, by omega⟩
    have h1 : rn (2 * j + 1) ∈ regs (2 * j) (2 * (j + (ps.length + 1))) :=
      mem_regs.mpr ⟨_, rfl, by omega, by omega⟩
    cases p with
    | word w => exact List.cons_subset.mpr ⟨h0, h⟩
    | bytes => exact List.cons_subset.mpr ⟨h0, List.cons_subset.mpr ⟨h1, h⟩⟩

theorem pnames_nodup (ps : List PTy) (j : Nat) : (pnames j ps).Nodup := by
  induction ps generalizing j with
  | nil => exact List.nodup_nil
  | cons p ps ih =>
    have hn : ∀ i, i < 2 * (j + 1) → rn i ∉ pnames (j + 1) ps := fun i hi hm => by
      obtain ⟨k, e, h1, _⟩ := mem_regs.mp (pnames_sub ps (j + 1) hm)
      have := rn_inj e; omega
    cases p with
    | word w => exact List.nodup_cons.mpr ⟨hn _ (by omega), ih (j + 1)⟩
    | bytes =>
      refine List.nodup_cons.mpr ⟨fun hm => ?_, List.nodup_cons.mpr ⟨hn _ (by omega), ih (j + 1)⟩⟩
      rcases List.mem_cons.mp hm with e | hm
      · have := rn_inj e; omega
      · exact hn _ (by omega) hm

theorem pvars_in {T : List RegName} (ps : List PTy) : ∀ (j : Nat) {vm : VMap}, VIn T vm →
    pnames j ps ⊆ T → VIn T (paramVars j ps vm) := by
  induction ps with
  | nil => intro _ _ h _; exact h
  | cons p ps ih =>
    intro j vm h hs
    cases p with
    | word w =>
      have hs := List.cons_subset.mp hs
      exact ih (j + 1) (h.set _ (by simpa using hs.1)) hs.2
    | bytes =>
      have hs := List.cons_subset.mp hs
      have hs' := List.cons_subset.mp hs.2
      exact ih (j + 1) (h.set _ (by simpa using hs'.1)) hs'.2

theorem pvars_bound (ps : List PTy) : ∀ (j : Nat) {vm : VMap}, VBound (2 * j) vm →
    VBound (2 * (j + ps.length)) (paramVars j ps vm) := by
  induction ps with
  | nil => intro _ _ h; exact h
  | cons p ps ih =>
    intro j vm h
    rw [show j + (p :: ps).length = j + 1 + ps.length by simp only [List.length_cons]; omega]
    have h' : VBound (2 * (j + 1)) vm := h.mono (by omega)
    cases p with
    | word w => exact ih (j + 1) (h'.set _ (.reg _ _ (by omega)))
    | bytes => exact ih (j + 1) (h'.set _ (.reg _ _ (by omega)))

theorem pnames_bytes (ps : List PTy) : ∀ (j i : Nat), ps[i]? = some .bytes →
    rn (2 * (j + i)) ∈ pnames j ps := by
  induction ps with
  | nil => intro _ _ h; simp at h
  | cons p ps ih =>
    intro j i h
    cases i with
    | zero =>
      obtain rfl : p = .bytes := by simpa using h
      exact List.mem_cons_self
    | succ i =>
      have := ih (j + 1) i (by simpa using h)
      rw [show j + 1 + i = j + (i + 1) by omega] at this
      cases p with
      | word w => exact List.mem_cons_of_mem _ this
      | bytes => exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ this)

theorem zero_in (T : List RegName) : VIn T fun v => v.1.zeroOp := fun v => by
  obtain ⟨t, i⟩ := v
  cases t <;> simp [Ty.zeroOp, opRegs]

theorem zero_bnd (n : Nat) : VBound n fun v => v.1.zeroOp := fun v => by
  obtain ⟨t, i⟩ := v
  cases t with
  | int w => exact (Op.const w 0).int w
  | vec n w => exact .lanes ..

/-- Parameters below `n`, then the registers from `n` on. -/
theorem nodup_params {P : List RegName} {n m a : Nat} (h : P.Nodup) (hs : P ⊆ regs a n) :
    (P ++ regs n m).Nodup :=
  List.nodup_append.mpr ⟨h, regs_nodup n m, fun x hx y hy e => by
    obtain ⟨i, e1, _, h1⟩ := mem_regs.mp (hs hx)
    obtain ⟨j, e2, h2, _⟩ := mem_regs.mp hy
    have := rn_inj (e1.symm.trans (e.trans e2)); omega⟩

/-- The code of `lower k` as one stream. -/
theorem lowerItems_whole (k : K) (hk : k.body.sources k.params = true) :
    Whole ((lower k).params.map (·.name)) (lowerItems k).items (lowerItems k).op := by
  obtain ⟨name, ps, body, out⟩ := k
  have hk : body.sources ps = true := hk
  let vm0 : VMap := paramVars 0 ps fun v => v.1.zeroOp
  let n0 := 2 * ps.length
  have hsub : pnames 0 ps ⊆ regs 0 n0 := by simpa [n0] using pnames_sub ps 0
  have hbd : VBound n0 vm0 := by simpa [n0] using pvars_bound ps 0 (zero_bnd 0)
  have hin : ∀ {T}, pnames 0 ps ⊆ T → InOk T ps := fun h j e => h (by simpa using pnames_bytes ps 0 j e)
  have hvm : ∀ {T}, pnames 0 ps ⊆ T → VIn T vm0 := fun h => pvars_in ps 0 (zero_in _) h
  have h0 : ∀ {ls : List BlockLabel} {l l' : Nat}, Fresh l l' ls → 0 < l → (bn 0 :: ls).Nodup :=
    fun h hl => List.nodup_cons.mpr ⟨fun hm => by
      obtain ⟨i, e, h1, _⟩ := h.2 _ hm
      have := bn_inj e; omega, h.1⟩
  cases out with
  | word w e =>
    have hP : (lower ⟨name, ps, body, .word w e⟩).params.map (·.name) = pnames 0 ps := by
      simp [lower, Out.params, pnames]
    rw [hP]
    have hB := lowerS_ssa body hk (pm := fun _ => .constNull) n0 1 0 (by omega)
      (hvm fun _ h => h) (fun _ => by simp [opRegs]) (hin fun _ h => h)
    let c := lowerS body (fun _ => .constNull) vm0 n0 1 0
    obtain ⟨as, o1, e1, b1, i1, s1, v1, g1⟩ := hB.seg
    have hr := lowerE_ssa e c.n v1
    have hd : idsts (c.items ++ (lowerE c.vm e c.n).is.map .ins) =
        regs n0 (lowerE c.vm e c.n).n := by
      rw [idsts_append, idsts_ins, hB.defs, hr.defs]; exact regs_app hB.hn hr.le
    have hl : labs (c.items ++ (lowerE c.vm e c.n).is.map .ins) = labs c.items := by
      rw [labs_append, labs_ins, List.append_nil]
    refine ⟨?_, ?_, as, o1 ++ regs c.n (lowerE c.vm e c.n).n, bn c.cur, ?_, fun a ha => ?_, hr.op,
      fun G E hG hE => ?_⟩
    · show (_ ++ idsts (c.items ++ _)).Nodup
      rw [hd]; exact nodup_params (pnames_nodup ps 0) hsub
    · show (_ :: labs (c.items ++ _)).Nodup
      rw [hl]; exact h0 (lowerS_static body 1 0 hbd).fresh (by omega)
    · show _ = labs (c.items ++ _)
      rw [hl]; exact e1
    · show _ ⊆ _ ++ idsts (c.items ++ _)
      rw [hd]; exact app_sub (b1 a ha) hB.hn hr.le
    · have hE : edges (bn 0) (c.items ++ (lowerE c.vm e c.n).is.map .ins) ⊆ E := hE
      rw [edges_append] at hE
      exact (g1 G E hG (List.append_subset.mp hE).1).append (hr.defs ▸ Seg.code _ hr.line)
  | buf size =>
    have hP : (lower ⟨name, ps, body, .buf size⟩).params.map (·.name) = pnames 0 ps := by
      simp [lower, Out.params, pnames]
    rw [hP]
    have hr := lowerE_ssa size n0 (hvm fun _ h => h)
    let r := lowerE vm0 size n0
    have hcode : Code (pnames 0 ps) n0 (r.is ++ [callocI r.n r.op]) (r.n + 1) :=
      hr.toCode.append (.cons (by have := hr.op; simp [Have, callocI, insOps, opRegs, this, r]) rfl
        (.nil _ _))
    have hs1 : pnames 0 ps ⊆ pnames 0 ps ++ regs n0 (r.n + 1) := subL (fun _ h => h) _
    have hB := lowerS_ssa body hk (pm := fun b => if b = 0 then reg r.n else .constNull)
      (r.n + 1) 1 0 (by omega) (hvm hs1) (fun b => by
        show opRegs (if b = 0 then _ else _) ⊆ _
        split
        · exact last_op _ hr.le
        · simp [opRegs]) (hin hs1)
    let c := lowerS body (fun b => if b = 0 then reg r.n else .constNull) vm0 (r.n + 1) 1 0
    obtain ⟨as, o1, e1, b1, i1, s1, v1, g1⟩ := hB.seg
    have hd : idsts ((r.is ++ [callocI r.n r.op]).map .ins ++ c.items) = regs n0 c.n := by
      rw [idsts_ins_app, hcode.defs, hB.defs]; exact regs_app hcode.le hB.hn
    have hl : labs ((r.is ++ [callocI r.n r.op]).map .ins ++ c.items) = labs c.items := by
      rw [labs_append, labs_ins, List.nil_append]
    refine ⟨?_, ?_, as, o1, bn c.cur, ?_, fun a ha => ?_, (last_op _ hr.le).trans s1,
      fun G E hG hE => ?_⟩
    · show (_ ++ idsts ((r.is ++ [callocI r.n r.op]).map .ins ++ c.items)).Nodup
      rw [hd]; exact nodup_params (pnames_nodup ps 0) hsub
    · show (_ :: labs ((r.is ++ [callocI r.n r.op]).map .ins ++ c.items)).Nodup
      rw [hl]
      exact h0 (lowerS_static body 1 0 (hbd.mono (Nat.le_trans hr.le (Nat.le_succ _)))).fresh
        (by omega)
    · show _ = labs ((r.is ++ [callocI r.n r.op]).map .ins ++ c.items)
      rw [hl]; exact e1
    · show _ ⊆ _ ++ idsts ((r.is ++ [callocI r.n r.op]).map .ins ++ c.items)
      rw [hd]; exact bnd (b1 a ha) hcode.le hB.hn (Nat.le_refl _)
    · have hE : edges (bn 0) ((r.is ++ [callocI r.n r.op]).map .ins ++ c.items) ⊆ E := hE
      rw [edges_ins_app] at hE
      exact Seg.append (hcode.defs ▸ Seg.code _ hcode.line) (g1 G E hG hE)
  | into size =>
    let P := pnames 0 ps ++ regs n0 (n0 + 2)
    have hP : (lower ⟨name, ps, body, .into size⟩).params.map (·.name) = P := by
      have h2 : regs n0 (n0 + 2) = [rn n0, rn (n0 + 1)] := by
        rw [← regs_app (Nat.le_succ n0) (Nat.le_succ (n0 + 1)), regs_succ, regs_succ]; rfl
      simp only [P, h2]
      simp [lower, Out.params, pnames, n0]
    rw [hP]
    have hPn : P.Nodup := nodup_params (pnames_nodup ps 0) hsub
    have hPs : P ⊆ regs 0 (n0 + 2) := by
      rw [← regs_app (Nat.zero_le n0) (Nat.le_add_right n0 2)]; exact sub_app hsub _
    let Q := P ++ regs (n0 + 2) (n0 + 4)
    have hPQ : P ⊆ Q := subL (fun _ h => h) _
    have hpQ : pnames 0 ps ⊆ Q := subL (subL (fun _ h => h) _) _
    have r0 : rn n0 ∈ P := List.mem_append_right _ (mem_regs.mpr ⟨_, rfl, by omega, by omega⟩)
    have r1 : rn (n0 + 1) ∈ P := List.mem_append_right _ (mem_regs.mpr ⟨_, rfl, by omega, by omega⟩)
    have r2 : rn (n0 + 2) ∈ Q := List.mem_append_right _ (mem_regs.mpr ⟨_, rfl, by omega, by omega⟩)
    have r3 : rn (n0 + 3) ∈ Q := List.mem_append_right _ (mem_regs.mpr ⟨_, rfl, by omega, by omega⟩)
    have hB := lowerS_ssa body hk (pm := fun b => if b = 0 then reg n0 else .constNull)
      (n0 + 6) 4 3 (by omega) (hvm hpQ) (fun b => by
        show opRegs (if b = 0 then _ else _) ⊆ _
        split
        · simpa using hPQ r0
        · simp [opRegs]) (hin hpQ)
    let c := lowerS body (fun b => if b = 0 then reg n0 else .constNull) vm0 (n0 + 6) 4 3
    obtain ⟨as, o1, e1, b1, i1, s1, v1, g1⟩ := hB.seg
    let ph : List PhiNode :=
      [⟨rn (n0 + 2), .int .i64, [(.constInt .i64 0, bn 0), (reg (n0 + 5), bn 2)]⟩]
    have hrg : regs (n0 + 2) (n0 + 6) = [rn (n0 + 2), rn (n0 + 3), rn (n0 + 4), rn (n0 + 5)] := by
      simp [regs, show n0 + 6 - (n0 + 2) = 4 by omega, List.range']
    have hrq : regs (n0 + 2) (n0 + 4) = [rn (n0 + 2), rn (n0 + 3)] := by
      simp [regs, show n0 + 4 - (n0 + 2) = 2 by omega, List.range']
    have hd : idsts (clearItems (reg n0) (reg (n0 + 1)) (n0 + 2) ++ c.items) =
        regs (n0 + 2) c.n := by
      rw [idsts_append, hB.defs, ← regs_app (show n0 + 2 ≤ n0 + 6 by omega) hB.hn, hrg]; rfl
    have hl : labs (clearItems (reg n0) (reg (n0 + 1)) (n0 + 2) ++ c.items) =
        bn 1 :: bn 2 :: bn 3 :: labs c.items := rfl
    have hQn : Q ⊆ P ++ regs (n0 + 2) c.n :=
      app_sub (fun _ h => h) (by omega) (Nat.le_trans (by omega) hB.hn)
    refine ⟨?_, ?_, (bn 1, P, ph) :: (bn 2, Q, []) :: (bn 3, Q, []) :: as, o1, bn c.cur, ?_,
      fun a ha => ?_, (by simpa [lowerItems] using s1 (hPQ r0) : opRegs (reg n0) ⊆ o1),
      fun G E hG hE => ?_⟩
    · show (_ ++ idsts (clearItems (reg n0) (reg (n0 + 1)) (n0 + 2) ++ c.items)).Nodup
      rw [hd]; exact nodup_params hPn hPs
    · show (_ :: labs (clearItems (reg n0) (reg (n0 + 1)) (n0 + 2) ++ c.items)).Nodup
      rw [hl]
      have hf := (lowerS_static body (pm := fun b => if b = 0 then reg n0 else .constNull) 4 3
        (hbd.mono (Nat.le_add_right n0 6))).fresh
      have h3 := hf.cons (i := 3) (m := 3) (.inl (by omega)) (Nat.le_refl _)
        (Nat.lt_of_lt_of_le (by omega) hB.hl) (by omega) (Nat.le_refl _)
      have h2 := h3.cons (i := 2) (m := 2) (.inl (by omega)) (Nat.le_refl _)
        (Nat.lt_of_lt_of_le (by omega) hB.hl) (by omega) (Nat.le_refl _)
      have h1 := h2.cons (i := 1) (m := 1) (.inl (by omega)) (Nat.le_refl _)
        (Nat.lt_of_lt_of_le (by omega) hB.hl) (by omega) (Nat.le_refl _)
      exact h0 h1 (by omega)
    · show _ = labs (clearItems (reg n0) (reg (n0 + 1)) (n0 + 2) ++ c.items)
      rw [hl]; simp only [List.map_cons, e1]; rfl
    · show _ ⊆ _ ++ idsts (clearItems (reg n0) (reg (n0 + 1)) (n0 + 2) ++ c.items)
      rw [hd]
      rcases List.mem_cons.mp ha with rfl | ha
      · exact subL (fun _ h => h) _
      rcases List.mem_cons.mp ha with rfl | ha
      · exact hQn
      rcases List.mem_cons.mp ha with rfl | ha
      · exact hQn
      · exact (b1 a ha).trans (List.append_subset.mpr ⟨hQn,
          (regs_sub (by omega) (Nat.le_refl _)).trans (List.subset_append_right ..)⟩)
    · have hE : edges (bn 0) (clearItems (reg n0) (reg (n0 + 1)) (n0 + 2) ++ c.items) ⊆ E := hE
      have hE : (bn 0, bn 1) :: (bn 1, bn 2) :: (bn 1, bn 3) :: (bn 2, bn 1) ::
        edges (bn 3) c.items ⊆ E := hE
      simp only [List.cons_subset] at hE
      obtain ⟨q1, _, _, q2, q3⟩ := hE
      have k1 := hG (bn 1, P, ph) (by simp)
      have k2 := hG (bn 2, Q, []) (by simp)
      have k3 := hG (bn 3, Q, []) (by simp)
      let X := Q ++ [rn (n0 + 4)] ++ [rn (n0 + 5)]
      have htwo : Two 0 2 P X ph := fun p hp => by
        obtain rfl : p = _ := by simpa [ph] using hp
        exact ⟨_, _, rfl, by simp [opRegs], by simp [X]⟩
      have hQe : P ++ phiDsts ph ++ [rn (n0 + 3)] = Q := by
        simp only [Q, hrq, List.append_assoc]; rfl
      show Seg G E P (bn 0) (.blk (.br (bn 1)) (bn 1) ph ::
        .ins (.icmp (rn (n0 + 3)) .ult (.int .i64) (reg (n0 + 2)) (reg (n0 + 1))) ::
        .blk (.condBr (reg (n0 + 3)) (bn 2) (bn 3)) (bn 2) [] ::
        .ins (gep (n0 + 4) (reg n0) (reg (n0 + 2))) ::
        .ins (.store false (.int .i8) (.constInt .i8 0) (reg (n0 + 4)) 1) ::
        .ins (.add (rn (n0 + 5)) .nuw .i64 (reg (n0 + 2)) (.constInt .i64 1)) ::
        .blk (.br (bn 1)) (bn 3) [] :: c.items) o1 (bn c.cur)
      refine ⟨.br k1 (fun _ h => h) (htwo.left (by omega)), htwo.ok (by omega) q1 q2, _, k1,
        ?_, ?_⟩
      · simp [Have, insOps, ph, phiDsts, r1]
      · refine Seg.mono (S := Q) ?_ (hQe ▸ fun _ h => h)
        refine ⟨.condBr (by simpa using r3) k2 (fun _ h => h) k3 (fun _ h => h) (by omega),
          .nil _ _, _, k2, ?_⟩
        refine Seg.mono (S := Q) ?_ (subL (fun _ h => h) _)
        refine ⟨gep_ok (by simpa using hPQ r0) (by simpa using r2), ?_, ?_, ?_⟩
        · simp [Have, insOps, opRegs, insDst, gep]
        · simp [Have, insOps, opRegs, insDst, gep, r2]
        · refine Seg.mono (S := X) ?_ (fun _ h => by simpa [insDst, gep, X] using h)
          exact ⟨.br k1 (subL (subL hPQ _) _) (htwo.right (by omega)), .nil _ _, _, k3,
            (g1 G E (fun a ha => hG a (by simp [ha])) q3).mono (subL (fun _ h => h) _)⟩

/-- **The checker accepts every lowered program.** -/
theorem lower_ssaCheck (k : K) (hc : k.check = true) : ssaCheck (lower k) = true := by
  simp only [K.check, Bool.and_eq_true] at hc
  exact (lowerItems_whole k hc.2).check (ty := k.out.ty) rfl rfl

/-- **The output of `lower` is valid SSA**: each register is defined once, and each use comes after
the definition on every path. -/
theorem lower_ssa (k : K) (hc : k.check = true) : SSA (lower k) :=
  ssaCheck_sound (lower_ssaCheck k hc)

end LeanNative.Loop
