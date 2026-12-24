import LeanNative.Backend.LLVMAst.Syntax

/-!
# Static single assignment

`SSA fn` says it with paths: along EVERY path of jumps from the entry, a register is defined before
it is used. As each register is defined once, this is "each use is dominated by its definition".
`ssaCheck fn` decides it from a certificate that it computes itself; `ssaCheck_sound` and
`ssaCheck_of_cert` say that it is right and that it finds a certificate whenever there is one.
Types are not checked.
-/

namespace LeanNative.Loop

open LeanNative.Backend.TargetIR LeanNative.Backend.LLVMAst

/-! ## Definitions and uses -/

def opRegs : Operand → List RegName
  | .reg r => [r]
  | .aggCons a b => opRegs a ++ opRegs b
  | _ => []

def insDst : LLVMInstr → List RegName
  | .store .. | .prefetch .. => []
  | .call d _ _ _ _ _ _ => d.toList
  | .alloca d _ _ | .load d _ _ _ _ _ | .add d _ _ _ _ | .sub d _ _ _ _ | .mul d _ _ _ _
  | .udiv d _ _ _ _ | .sdiv d _ _ _ _ | .urem d _ _ _ | .srem d _ _ _ | .and_ d _ _ _
  | .or_ d _ _ _ | .xor d _ _ _ | .shl d _ _ _ _ | .lshr d _ _ _ _ | .ashr d _ _ _ _
  | .icmp d _ _ _ _ | .fadd d _ _ _ | .fsub d _ _ _ | .fmul d _ _ _ | .fdiv d _ _ _
  | .fcmp d _ _ _ _ | .zext d _ _ _ | .sext d _ _ _ | .trunc d _ _ _ | .bitcast d _ _ _
  | .inttoptr d _ _ _ | .ptrtoint d _ _ _ | .getelementptr d _ _ _ _ _ | .select d _ _ _ _
  | .atomicrmw d _ _ _ _ _ _ _ | .insertelement d _ _ _ _ _ _ | .extractelement d _ _ _ _ _
  | .shufflevector d _ _ _ _ _ _ | .insertvalue d _ _ _ _ _ | .extractvalue d _ _ _
  | .vbin d _ _ _ _ _ => [d]

def insOps : LLVMInstr → List Operand
  | .alloca .. => []
  | .load _ _ _ a _ _ | .zext _ _ a _ | .sext _ _ a _ | .trunc _ _ a _ | .bitcast _ _ a _
  | .inttoptr _ _ a _ | .ptrtoint _ _ a _ | .extractvalue _ _ a _ | .prefetch a _ _ => [a]
  | .store _ _ a b _ _ | .add _ _ _ a b | .sub _ _ _ a b | .mul _ _ _ a b
  | .udiv _ _ _ a b | .sdiv _ _ _ a b | .urem _ _ a b | .srem _ _ a b | .and_ _ _ a b
  | .or_ _ _ a b | .xor _ _ a b | .shl _ _ _ a b | .lshr _ _ _ a b | .ashr _ _ _ a b
  | .icmp _ _ _ a b | .fadd _ _ a b | .fsub _ _ a b | .fmul _ _ a b | .fdiv _ _ a b
  | .fcmp _ _ _ a b | .atomicrmw _ _ a _ b _ _ _ | .extractelement _ _ _ a _ b
  | .shufflevector _ _ _ _ a b _ | .insertvalue _ _ a _ b _ | .vbin _ _ _ _ a b => [a, b]
  | .getelementptr _ _ _ a is _ => a :: is.map (·.2)
  | .select _ c _ a b | .insertelement _ _ _ a b _ c => [a, b, c]
  | .call _ _ _ args _ _ _ => args.map (·.2)

def termOps : Terminator → List Operand
  | .condBr c _ _ => [c]
  | .switch _ c _ _ => [c]
  | .ret (some (_, a)) => [a]
  | _ => []

def succs : Terminator → List BlockLabel
  | .br l | .brNoUnroll l => [l]
  | .condBr _ a b => [a, b]
  | .switch _ _ d cs => d :: cs.map (·.2)
  | _ => []

/-- All registers of these operands are in `S`. -/
def Have (S : List RegName) (os : List Operand) : Prop := ∀ o ∈ os, opRegs o ⊆ S

def dsts (is : List LLVMInstr) : List RegName := is.flatMap insDst

/-- Straight code from the registers `S` on: each use after its definition. -/
def Line : List RegName → List LLVMInstr → Prop
  | _, [] => True
  | S, i :: is => Have S (insOps i) ∧ Line (S ++ insDst i) is

def phiDsts (ph : List PhiNode) : List RegName := ph.map (·.dst)

def blockDsts (b : LLVMBlock) : List RegName := phiDsts b.phis ++ dsts b.body

def fnDsts (fn : LLVMFn) : List RegName := fn.params.map (·.name) ++ fn.blocks.flatMap blockDsts

/-! ## The property -/

/-- There is a path of jumps from the entry to the start of block `b` that defines exactly `S`. -/
inductive Reach (fn : LLVMFn) : LLVMBlock → List RegName → Prop where
  | entry {b : LLVMBlock} {bs : List LLVMBlock} (h : fn.blocks = b :: bs) :
    Reach fn b (fn.params.map (·.name))
  | step {p c : LLVMBlock} {S : List RegName} (h : Reach fn p S) (hc : c ∈ fn.blocks)
    (hj : c.label ∈ succs p.term) : Reach fn c (S ++ blockDsts p)

/-- What does not depend on paths. -/
structure Shape (fn : LLVMFn) : Prop where
  /-- each register is defined once, each label too -/
  regs : (fnDsts fn).Nodup
  labels : (fn.blocks.map (·.label)).Nodup
  /-- the first block has no phi, and nothing jumps to it -/
  entry : fn.blocks ≠ [] ∧ ∀ b ∈ fn.blocks.head?, b.phis = [] ∧ ∀ p ∈ fn.blocks, b.label ∉ succs p.term
  /-- jumps go to blocks of the function, to different ones -/
  jumps : ∀ p ∈ fn.blocks, (succs p.term).Nodup ∧
    ∀ l ∈ succs p.term, l ∈ fn.blocks.map (·.label)
  /-- a phi has one value for each predecessor, and no other -/
  phis : ∀ b ∈ fn.blocks, ∀ ph ∈ b.phis, (ph.incomings.map (·.2)).Nodup ∧
    (∀ l ∈ ph.incomings.map (·.2), ∃ p ∈ fn.blocks, p.label = l ∧ b.label ∈ succs p.term) ∧
    ∀ p ∈ fn.blocks, b.label ∈ succs p.term → p.label ∈ ph.incomings.map (·.2)

/-- Valid SSA. -/
structure SSA (fn : LLVMFn) : Prop extends Shape fn where
  /-- a use in a block comes after the definition, on every path to it -/
  uses : ∀ b S, Reach fn b S → Line (S ++ phiDsts b.phis) b.body ∧
    Have (S ++ blockDsts b) (termOps b.term)
  /-- the value of a phi is defined at the end of the predecessor it belongs to -/
  phiUses : ∀ b S, Reach fn b S → ∀ c ∈ fn.blocks, c.label ∈ succs b.term → ∀ ph ∈ c.phis,
    ∀ q ∈ ph.incomings, q.2 = b.label → opRegs q.1 ⊆ S ++ blockDsts b

/-! ## Certificates -/

/-- `G l`: registers that are defined on every path to the start of block `l`. -/
abbrev Cert := BlockLabel → List RegName

/-- The uses are right if `G` is. -/
def UsesOk (fn : LLVMFn) (G : Cert) : Prop :=
  ∀ b ∈ fn.blocks, (Line (G b.label ++ phiDsts b.phis) b.body ∧
    Have (G b.label ++ blockDsts b) (termOps b.term)) ∧
    ∀ c ∈ fn.blocks, c.label ∈ succs b.term → ∀ ph ∈ c.phis,
      ∀ q ∈ ph.incomings, q.2 = b.label → opRegs q.1 ⊆ G b.label ++ blockDsts b

/-- `G` holds at the entry and along each jump. -/
def EdgesOk (fn : LLVMFn) (G : Cert) : Prop :=
  (∀ b ∈ fn.blocks.head?, G b.label ⊆ fn.params.map (·.name)) ∧
  ∀ b ∈ fn.blocks, ∀ c ∈ fn.blocks, c.label ∈ succs b.term → G c.label ⊆ G b.label ++ blockDsts b

theorem Have.mono {S T : List RegName} {os : List Operand} (h : Have S os) (hs : S ⊆ T) :
    Have T os := fun o ho => (h o ho).trans hs

theorem sub_app {S T : List RegName} (h : S ⊆ T) (a : List RegName) : S ++ a ⊆ T ++ a :=
  List.append_subset.mpr ⟨h.trans (List.subset_append_left ..), List.subset_append_right ..⟩

theorem Line.mono {is : List LLVMInstr} : ∀ {S T : List RegName}, Line S is → S ⊆ T → Line T is := by
  induction is with
  | nil => intros; trivial
  | cons i is ih => intro S T h hs; exact ⟨h.1.mono hs, ih h.2 (sub_app hs _)⟩

theorem Reach.mem {fn : LLVMFn} {b : LLVMBlock} {S : List RegName} (h : Reach fn b S) :
    b ∈ fn.blocks := by
  cases h with
  | entry h => rw [h]; exact List.mem_cons_self
  | step _ hc _ => exact hc

theorem Reach.cert {fn : LLVMFn} {G : Cert} (hG : EdgesOk fn G) {b : LLVMBlock}
    {S : List RegName} (h : Reach fn b S) : G b.label ⊆ S := by
  induction h with
  | entry h => exact hG.1 _ (by rw [h]; rfl)
  | step hp hc hj ih => exact (hG.2 _ hp.mem _ hc hj).trans (sub_app ih _)

theorem SSA.of_cert {fn : LLVMFn} {G : Cert} (hs : Shape fn) (he : EdgesOk fn G)
    (hu : UsesOk fn G) : SSA fn where
  toShape := hs
  uses b _ h :=
    have hb := (hu b h.mem).1
    ⟨hb.1.mono (sub_app (h.cert he) _), hb.2.mono (sub_app (h.cert he) _)⟩
  phiUses b _ h c hc hj ph hp q hq e :=
    ((hu b h.mem).2 c hc hj ph hp q hq e).trans (sub_app (h.cert he) _)

/-! ## The checker -/

instance (S : List RegName) (os : List Operand) : Decidable (Have S os) :=
  inferInstanceAs (Decidable (∀ o ∈ os, opRegs o ⊆ S))

instance Line.dec : (S : List RegName) → (is : List LLVMInstr) → Decidable (Line S is)
  | _, [] => .isTrue trivial
  | S, i :: is =>
    have := Line.dec (S ++ insDst i) is
    inferInstanceAs (Decidable (Have S (insOps i) ∧ Line (S ++ insDst i) is))

instance (fn : LLVMFn) (G : Cert) : Decidable (UsesOk fn G) := by unfold UsesOk; infer_instance

instance (fn : LLVMFn) (G : Cert) : Decidable (EdgesOk fn G) := by unfold EdgesOk; infer_instance

set_option synthInstance.maxHeartbeats 200000 in
set_option synthInstance.maxSize 1000 in
instance (fn : LLVMFn) : Decidable (Shape fn) :=
  decidable_of_iff ((fnDsts fn).Nodup ∧ (fn.blocks.map (·.label)).Nodup ∧
    (fn.blocks ≠ [] ∧ ∀ b ∈ fn.blocks.head?, b.phis = [] ∧ ∀ p ∈ fn.blocks, b.label ∉ succs p.term) ∧
    (∀ p ∈ fn.blocks, (succs p.term).Nodup ∧
      ∀ l ∈ succs p.term, l ∈ fn.blocks.map (·.label)) ∧
    ∀ b ∈ fn.blocks, ∀ ph ∈ b.phis, (ph.incomings.map (·.2)).Nodup ∧
      (∀ l ∈ ph.incomings.map (·.2), ∃ p ∈ fn.blocks, p.label = l ∧ b.label ∈ succs p.term) ∧
      ∀ p ∈ fn.blocks, b.label ∈ succs p.term → p.label ∈ ph.incomings.map (·.2))
    ⟨fun h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩,
      fun h => ⟨h.regs, h.labels, h.entry, h.jumps, h.phis⟩⟩

/-! The certificate: start with all registers in every block, and take away what some jump does not
bring, until nothing changes. This is the greatest one. It is kept as a table: as a function it would
be computed again at every use. -/

/-- The registers of `b` that every jump to it brings. -/
def keep (fn : LLVMFn) (G : Cert) (b : LLVMBlock) : List RegName :=
  (G b.label).filter fun r =>
    decide ((∀ e ∈ fn.blocks.head?, e.label = b.label → r ∈ fn.params.map (·.name)) ∧
      ∀ p ∈ fn.blocks, b.label ∈ succs p.term → r ∈ G p.label ++ blockDsts p)

abbrev Table := List (BlockLabel × List RegName)

def ofList (t : Table) : Cert := fun l => (t.lookup l).getD []

def tabulate (fn : LLVMFn) (F : LLVMBlock → List RegName) : Table :=
  fn.blocks.map fun b => (b.label, F b)

def size (fn : LLVMFn) (G : Cert) : Nat := (fn.blocks.map fun b => (G b.label).length).sum

def solve (fn : LLVMFn) : Nat → Table → Table
  | 0, G => G
  | f + 1, G => if EdgesOk fn (ofList G) then G else solve fn f (tabulate fn (keep fn (ofList G)))

def certOf (fn : LLVMFn) : Table :=
  let G := tabulate fn fun _ => fnDsts fn
  solve fn (size fn (ofList G)) G

/-- The checker. -/
def ssaCheck (fn : LLVMFn) : Bool :=
  decide (Shape fn) && (let G := certOf fn; decide (EdgesOk fn (ofList G)) && decide (UsesOk fn (ofList G)))

theorem ssaCheck_sound {fn : LLVMFn} (h : ssaCheck fn = true) : SSA fn := by
  simp only [ssaCheck, Bool.and_eq_true, decide_eq_true_eq] at h
  exact .of_cert h.1 h.2.1 h.2.2

theorem lookup_map (F : LLVMBlock → List RegName) (bs : List LLVMBlock)
    (h : (bs.map (·.label)).Nodup) {b : LLVMBlock} (hb : b ∈ bs) :
    ofList (bs.map fun b => (b.label, F b)) b.label = F b := by
  unfold ofList
  induction bs with
  | nil => cases hb
  | cons a bs ih =>
    simp only [List.map_cons, List.nodup_cons] at h
    simp only [List.map_cons, List.lookup_cons]
    rcases List.mem_cons.mp hb with rfl | hb
    · simp
    · have hne : (b.label == a.label) = false := by
        simp only [beq_eq_false_iff_ne]
        exact fun e => h.1 (e ▸ List.mem_map_of_mem hb)
      rw [hne]; exact ih h.2 hb

theorem tabulate_eq {fn : LLVMFn} (h : Shape fn) (F : LLVMBlock → List RegName) {b : LLVMBlock}
    (hb : b ∈ fn.blocks) : ofList (tabulate fn F) b.label = F b := lookup_map F _ h.labels hb

theorem sum_le {bs : List LLVMBlock} {f g : LLVMBlock → Nat} (h : ∀ b ∈ bs, f b ≤ g b) :
    (bs.map f).sum ≤ (bs.map g).sum := by
  induction bs with
  | nil => exact Nat.le_refl _
  | cons a bs ih =>
    simp only [List.map_cons, List.sum_cons]
    exact Nat.add_le_add (h a List.mem_cons_self) (ih fun b hb => h b (List.mem_cons_of_mem _ hb))

theorem sum_lt {bs : List LLVMBlock} {f g : LLVMBlock → Nat} (h : ∀ b ∈ bs, f b ≤ g b)
    {b : LLVMBlock} (hb : b ∈ bs) (hl : f b < g b) : (bs.map f).sum < (bs.map g).sum := by
  induction bs with
  | nil => cases hb
  | cons a bs ih =>
    simp only [List.map_cons, List.sum_cons]
    have h1 := h a List.mem_cons_self
    have h2 := fun b hb => h b (List.mem_cons_of_mem a hb)
    rcases List.mem_cons.mp hb with rfl | hb
    · exact Nat.add_lt_add_of_lt_of_le hl (sum_le h2)
    · exact Nat.add_lt_add_of_le_of_lt h1 (ih h2 hb)

/-- A register that a jump does not bring is taken away. -/
theorem keep_lt {fn : LLVMFn} {G : Cert} {b : LLVMBlock} {r : RegName} (hr : r ∈ G b.label)
    (h : ¬ ((∀ e ∈ fn.blocks.head?, e.label = b.label → r ∈ fn.params.map (·.name)) ∧
      ∀ p ∈ fn.blocks, b.label ∈ succs p.term → r ∈ G p.label ++ blockDsts p)) :
    (keep fn G b).length < (G b.label).length := by
  refine Nat.lt_of_le_of_ne (List.length_filter_le _ _) fun e => h ?_
  exact of_decide_eq_true (List.length_filter_eq_length_iff.mp e r hr)

theorem size_lt {fn : LLVMFn} (h : Shape fn) {G : Cert} (he : ¬ EdgesOk fn G) :
    size fn (ofList (tabulate fn (keep fn G))) < size fn G := by
  have e : size fn (ofList (tabulate fn (keep fn G))) = (fn.blocks.map fun b => (keep fn G b).length).sum :=
    congrArg List.sum (List.map_congr_left fun b hb => by rw [tabulate_eq h _ hb])
  rw [e]
  apply Classical.byContradiction
  intro hs
  have key : ∀ b ∈ fn.blocks, ∀ r ∈ G b.label,
      (∀ e ∈ fn.blocks.head?, e.label = b.label → r ∈ fn.params.map (·.name)) ∧
      ∀ p ∈ fn.blocks, b.label ∈ succs p.term → r ∈ G p.label ++ blockDsts p := fun b hb r hr =>
    Classical.byContradiction fun hn =>
      hs (sum_lt (fun b _ => List.length_filter_le _ _) hb (keep_lt hr hn))
  exact he ⟨fun b hb r hr => (key b (List.mem_of_mem_head? hb) r hr).1 b hb rfl,
    fun p hp c hc hj r hr => (key c hc r hr).2 p hp hj⟩

/-- Everything that holds along the jumps stays in the solution. -/
theorem solve_ok {fn : LLVMFn} (h : Shape fn) {C : Cert} (hC : EdgesOk fn C) (f : Nat) :
    ∀ G : Table, size fn (ofList G) ≤ f → (∀ b ∈ fn.blocks, C b.label ⊆ ofList G b.label) →
      EdgesOk fn (ofList (solve fn f G)) ∧ ∀ b ∈ fn.blocks, C b.label ⊆ ofList (solve fn f G) b.label := by
  induction f with
  | zero =>
    intro G hs hG
    refine ⟨Classical.byContradiction fun he => ?_, hG⟩
    have := size_lt h (G := ofList G) he; omega
  | succ f ih =>
    intro G hs hG
    unfold solve
    split
    · exact ⟨‹_›, hG⟩
    · rename_i he
      refine ih _ (by have := size_lt h he; omega) fun b hb r hr => ?_
      rw [tabulate_eq h _ hb]
      refine List.mem_filter.mpr ⟨hG b hb hr, decide_eq_true ⟨fun e hm el => ?_, fun p hp hj => ?_⟩⟩
      · exact hC.1 e hm (el ▸ hr)
      · exact sub_app (hG p hp) _ (hC.2 p hp b hb hj hr)

/-- The checker accepts whatever has a certificate (with registers of the function). -/
theorem ssaCheck_of_cert {fn : LLVMFn} {C : Cert} (hs : Shape fn) (he : EdgesOk fn C)
    (hu : UsesOk fn C) (hr : ∀ b ∈ fn.blocks, C b.label ⊆ fnDsts fn) : ssaCheck fn = true := by
  have h := solve_ok hs he _ (tabulate fn fun _ => fnDsts fn) (Nat.le_refl _)
    fun b hb => by rw [tabulate_eq hs _ hb]; exact hr b hb
  simp only [ssaCheck, Bool.and_eq_true, decide_eq_true_eq]
  refine ⟨hs, h.1, fun b hb => ?_⟩
  have hm := h.2 b hb
  have h1 := hu b hb
  exact ⟨⟨h1.1.1.mono (sub_app hm _), h1.1.2.mono (sub_app hm _)⟩,
    fun c hc hj ph hp q hq e => (h1.2 c hc hj ph hp q hq e).trans (sub_app hm _)⟩

end LeanNative.Loop
