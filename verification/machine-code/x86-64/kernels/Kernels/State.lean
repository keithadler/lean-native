module

public import Kernels.Wide
public import Kernels.Reaches

/-! Programs of integer and vector instructions. The registers of an assertion include the 32 ZMM
and the 8 mask registers, and an instruction may be restarted when part of its store is done.

`Runs`, `Step` and `Halts` in the namespace `Vec` play the part that `Computes`, `Step` and
`Demo.Halts` play for integer code. -/

@[expose] public section
namespace Kernels
open X86 X86.User X86.User.Linux X86.User.WpEnv X86.Insn X86.Sem
variable {α : Type} {s : WpEnv} {G : Target} {x : InstrState} {r : Regs}

/-! ## From interference to the logic of `x86-demo` -/

/-- Alone, a part of an instruction may assume that nothing else happens. The kernel must be able to
restart from every memory that the instruction may leave. -/
theorem Par.wp {Q : α → InstrState → Prop} {t : Prog α} (p : Par s G Q t x)
    (restarts : ∀ y, G.Leads x y → s.Restarts y) :
    s.Wp t x fun a y => G.Leads x y ∧ Q a y := by
  induction t generalizing x with
  | ret => exact ⟨.refl _, p _ (.refl _)⟩
  | exit e =>
    cases e with
    | «raise» e =>
      obtain ⟨late, la, acc, cause, rfl, there⟩ := p x (.refl _)
      have := restarts x (.refl _) la acc cause there
      rwa [show { x with delayed := true } = x by rw [← late]] at this
    | _ => exact p
  | ask _ _ ih =>
    refine ⟨(p x (.refl _)).1, (p x (.refl _)).2.mono fun a y w => ?_⟩
    exact Wp.mono (ih a w.2 fun z l => restarts z (w.1.trans l)) fun _ _ q =>
      ⟨w.1.trans q.1, q.2⟩

theorem SPar.runs {Q : α → InstrState → Prop} {m : Sem α} {K : α → Regs → InstrState → Prop}
    (p : SPar s G r Q m x) (restarts : ∀ y, G.Leads x y → s.Restarts y)
    (k : ∀ a y, G.Leads x y → Q a y → K a r y) : s.Runs m r x K :=
  Wp.mono (Par.wp p restarts) fun _ y ⟨l, e, q⟩ => e ▸ k _ y l q

namespace Vec

/-- The registers that code of integer and vector instructions uses. -/
structure Registers where
  int : IntRegs
  vec : Table VReg (Bits 512)
  mask : Table KReg (Bits 64)

def registers (u : UserRegs) : Registers := ⟨intRegs u, u.vec, u.mask⟩

def withRegisters (r : Regs) (a : Registers) : Regs :=
  { withIntRegs r a.int with vec := a.vec, mask := a.mask }

def Registers.at (a : Registers) (rip : U64) : Registers := { a with int.rip := rip }

/-- The instruction changes only integer, vector and mask registers and memory. `a.int.rip` is the
address after it. Compare `WpEnv.Computes`. -/
def Computes (s : WpEnv) (i : Instr) (a : Registers) (x : InstrState)
    (Q : Registers → Contents → Prop) : Prop :=
  ∀ r, Ordinary s.config r → registers r.user = a → s.Runs i.dispatch r x fun _ r' y =>
    y.saved = x.saved ∧ ∃ b, r' = withRegisters r b ∧ Q b y.mem

/-- An integer instruction leaves the vector and mask registers alone. -/
theorem Computes.ofInt {i : Instr} {a : Registers} {Q : Registers → Contents → Prop}
    (c : s.Computes i a.int x fun b m => Q { a with int := b } m) : Computes s i a x Q := by
  rintro r o rfl
  refine (c r o rfl).mono fun _ _ _ ⟨same, b, e, q⟩ => ⟨same, _, ?_, q⟩
  exact e

/-- One instruction, from every memory in `M`: those that it can leave when a page fault stops it.
For an instruction that does not write, `M` is one memory. -/
def Step (h : UserConfig) (f : Footprint) (v : View interface State) (a : Registers)
    (M : Contents → Prop) (Q : Registers → Contents → Prop) : Prop :=
  ∃ bytes insn next, ∀ m, M m →
    Fetches (fun _ _ _ => true) h f a.int { v with mem := m } bytes insn next ∧
    ∀ onFault j saved,
      let s : WpEnv := ⟨h, v.kernel.space, f, onFault, ⟨h.cfg.cpu j, saved⟩⟩
      Ordinary h saved → registers saved.user = a →
      (∀ y : InstrState, y.saved = saved → M y.mem → s.Restarts y) →
      Computes s insn (a.at next) ⟨saved, m, false⟩ Q

/-- Every run from here gets to `Q` in finitely many instructions. -/
inductive Reaches (h : UserConfig) (f : Footprint) (v : View interface State)
    (Q : Registers → Contents → Prop) : Registers → Contents → Prop
  | done {a m} (here : Q a m) : Reaches h f v Q a m
  | step {a m} (M : Contents → Prop) (here : M m) (P : Registers → Contents → Prop)
      (now : Step h f v a M P) (next : ∀ b m', P b m' → Reaches h f v Q b m') :
      Reaches h f v Q a m

variable {h : UserConfig} {f : Footprint} {v : View interface State} {M : Contents → Prop}
  {P Q : Registers → Contents → Prop} {a : Registers} {m : Contents}

theorem Step.reaches (here : M m) (now : Step h f v a M (Reaches h f v Q)) :
    Reaches h f v Q a m := .step M here _ now fun _ _ => id

theorem Reaches.trans (p : Reaches h f v P a m)
    (next : ∀ b m', P b m' → Reaches h f v Q b m') : Reaches h f v Q a m := by
  induction p with
  | done here => exact next _ _ here
  | step M here P now _ ih => exact .step M here P now ih

/-! ## The closed machine -/

/-- A run to a good end: steps as above, and steps of `x86-demo`'s logic, which may be system calls
and whose rules say nothing of the vector and mask registers. -/
inductive Plan (X : Demo.Setting) : (a : Registers) → (v : View interface State) → Type
  | compute {a : Registers} {v : View interface State} (M : Contents → Prop) (here : M v.mem) (P : Registers → Contents → Prop)
      (now : Step X.config X.footprint v a M P)
      (next : ∀ b m, P b m → Plan X b { v with mem := m }) : Plan X a v
  | other {a : Registers} {v : View interface State} (P : IntRegs → View interface State → Prop)
      (now : Demo.Step X a.int v P)
      (next : ∀ b w, P b.int w → Plan X b w) : Plan X a v

def Halts (X : Demo.Setting) (a : Registers) (v : View interface State) : Prop :=
  Nonempty (Plan X a v)

variable {X : Demo.Setting}

theorem Reaches.halts (p : Reaches X.config X.footprint v Q a m)
    (after : ∀ b m', Q b m' → Halts X b { v with mem := m' }) : Halts X a { v with mem := m } := by
  induction p with
  | done here => exact after _ _ here
  | step M here P now _ ih => exact ⟨.compute M here P now fun b m p => Classical.choice (ih b m p)⟩

/-- A caller that ends well by `x86-demo`'s logic ends well by this one. -/
theorem Halts.ofDemo {v : View interface State} : ∀ {a : Registers},
    Demo.Halts X a.int v → Halts X a v := by
  rintro a ⟨p⟩
  generalize e : a.int = i at p
  induction p generalizing a with
  | step P now _ ih => subst e; exact ⟨.other P now fun b w p => Classical.choice (ih _ w p rfl)⟩

abbrev Node (X : Demo.Setting) : Type := Σ a v, Plan X a v

def Node.At : Node X → Registers → View interface State → Prop
  | ⟨a, v, .compute M _ _ _ _⟩, b, w => b = a ∧ ∃ m, M m ∧ w = { v with mem := m }
  | ⟨a, v, .other _ _ _⟩, b, w => b.int = a.int ∧ w = v

def Node.Next : Node X → Node X → Prop
  | ⟨_, v, .compute _ _ P _ next⟩, y =>
    ∃ b m, ∃ p : P b m, y = ⟨b, { v with mem := m }, next b m p⟩
  | ⟨_, _, .other P _ next⟩, y => ∃ b w, ∃ p : P b.int w, y = ⟨b, w, next b w p⟩

theorem Node.here : ∀ p : Plan X a v, Node.At ⟨a, v, p⟩ a v
  | .compute _ here _ _ _ => ⟨rfl, _, here, rfl⟩
  | .other _ _ _ => ⟨rfl, rfl⟩

variable (X) in
def spec : Spec interface State (Node X) where
  Inv x u v := Plain u ∧ v.kernel.Plain 0 ∧ Node.At x (registers u) v
  Next := Node.Next

theorem Plan.ends (p : Plan X a v) : (spec X).Ends ⟨a, v, p⟩ := by
  induction p with
  | compute _ _ _ _ _ ih => exact .step fun _ ⟨_, _, p, e⟩ => e ▸ ih _ _ p
  | other _ _ _ ih => exact .step fun _ ⟨_, _, p, e⟩ => e ▸ ih _ _ p

theorem kernelMono {ω : Type} {K : Kernel interface State} {W : World interface ω}
    {goal : TraceSpec interface} {i : Nat} {Q Q' : UserRegs → View interface State → Prop}
    {c : KernelProg interface State UserRegs} {pins : List Pin} {v : View interface State}
    (w : KernelProgWp f K W goal i Q c pins v) (k : ∀ u v, Q u v → Q' u v) :
    KernelProgWp f K W goal i Q' c pins v := by
  induction c generalizing pins v with
  | ret => exact k _ _ w
  | exit e => cases e <;> exact w
  | ask q _ ih => exact KernelWp.mono w fun a _ w => ih a w

theorem retires {ω σ : Type} {K : Kernel interface State} {W : World interface ω}
    {goal : TraceSpec interface} {i : Nat} {sp : Spec interface State σ} {x : σ} {y : InstrState}
    (user : r.inUserMode = true) (kept : CommitsInModel y.saved r true)
    (after : sp.After x false r.user { v with mem := y.mem }) : sp.Done f K W goal i x v r y := by
  rw [Spec.Done, user]
  exact ⟨kept, after⟩

/-- The step of `x86-demo` at one state, with what follows it. -/
theorem instructionOther {ω : Type} {W : World interface ω} {goal : TraceSpec interface}
    {subset : InstrSet} {scope : Scope} {i : Nat} {σ : Type} {sp : Spec interface State σ} {x : σ}
    {P : IntRegs → View interface State → Prop} {r : Regs} {j : Fin (h.lastCore + 1)}
    (steps : ∀ τ (p : Program τ) y, (∀ b w, P b w → p.After y b w) → p.scope = scope →
      p.Steps subset h f W goal i y (intRegs r.user) v)
    (plain : Plain r.user) (idle : v.kernel.Plain i)
    (mode : ThreadMode h (scope.linux.hasTiles v.kernel i) r.system)
    (settled : NothingPending r.hidden)
    (stay : sp.Inv x r.user v) (resumes : ∀ u junk w, sp.Inv x u w → sp.Inv x (clobber u junk) w)
    (next : ∀ u w, Plain u → w.kernel.Plain i → P (intRegs u) w → ∃ y, sp.Next x y ∧ sp.Inv y u w) :
    User.Wp h (scope.linux.space v.kernel) f (sp.Done f scope.linux W goal i x v)
      (sp.Raised f scope.linux W goal i x v) (isaWithin subset (h.cfg.cpu j) r .instruction)
      ⟨r, v.mem, false⟩ := by
  let p : Program Bool :=
    ⟨scope, fun y b w => if y then P b w else False, fun x y => x = false ∧ y = true⟩
  have after : ∀ u w, (p.plan i).After false false u w → sp.After x false u w := by
    rintro u w (⟨_, ⟨_, rfl⟩, now⟩ | ⟨no, _⟩)
    · exact .inl (next u w now.1 now.2.1 now.2.2)
    · nomatch no
  rw [isaWithin_plain mode.1.runsPlainly]
  let raised := sp.Raised f scope.linux W goal i x v
  let s : WpEnv := ⟨h, v.kernel.space, f, raised, h.cfg.cpu j, r⟩
  have o : Ordinary h r := ⟨plain, mode.1, settled⟩
  have restarts : s.Restarts ⟨r, v.mem, false⟩ := fun _ _ cause granted =>
    paging_wp rfl (pageFault_wp (cause := cause) idle (Option.some_get granted).symm
      fun _ => .inr ⟨rfl, resumes _ _ _ stay⟩)
  have cycle {bytes insn next Q} (code : Fetches subset h f (intRegs r.user) v bytes insn next) :=
    WpEnv.Wp.cycle (s := s) (Q := Q) (code.inSubset _ o rfl) rfl o rfl code.low code.code
      (code.decodes j) restarts
  cases steps Bool p false (fun _ _ q => ⟨true, ⟨rfl, rfl⟩, q⟩) rfl with
  | compute fetches computes =>
    refine cycle fetches ?_
    refine (computes _ _ r o rfl restarts _ (o.fetched _) (fetches.next ▸ rfl)).mono ?_
    rintro _ _ ⟨_, m, _⟩ ⟨rfl, b, rfl, _, ⟨_, rfl⟩, there⟩
    refine ⟨plain.noStep, ?_⟩
    exact retires o.inUser ⟨rfl, ⟨settled, .same _⟩, ⟨rfl, rfl, plain.data⟩, ⟨rfl, rfl, rfl⟩, fun _ => ⟨rfl, rfl⟩⟩
      (.inl (next _ _ { plain with } idle there))
  | call fetches stay =>
    cases fetches.next
    refine cycle fetches ?_
    refine .systemCall (o.fetched _) fun _ _ _ => ⟨masked_tf _ plain.noStep, o.called, ?_⟩
    exact paging_wp rfl (kernelMono (stay _ _ _ { plain with } idle rfl) after)

/-- The step of `Vec.Step`, with what follows it. -/
theorem instructionCompute {ω : Type} {W : World interface ω} {goal : TraceSpec interface}
    {K : Kernel interface State}
    {i : Nat} {σ : Type} {sp : Spec interface State σ} {x : σ} {r : Regs} {j : Fin (h.lastCore + 1)}
    (scope : Scope) (linux : K = scope.linux)
    (now : Step h f v (registers r.user) M P) (here : M v.mem)
    (plain : Plain r.user) (idle : v.kernel.Plain i)
    (mode : ThreadMode h (K.hasTiles v.kernel i) r.system)
    (settled : NothingPending r.hidden)
    (again : ∀ m junk, M m → sp.Inv x (clobber r.user junk) { v with mem := m })
    (next : ∀ u m, Plain u → P (registers u) m → ∃ y, sp.Next x y ∧ sp.Inv y u { v with mem := m }) :
    User.Wp h (K.space v.kernel) f (sp.Done f K W goal i x v)
      (sp.Raised f K W goal i x v) (isaWithin (fun _ _ _ => true) (h.cfg.cpu j) r .instruction)
      ⟨r, v.mem, false⟩ := by
  subst linux
  obtain ⟨_, _, _, now⟩ := now
  have ⟨fetches, computes⟩ := now _ here
  rw [isaWithin_plain mode.1.runsPlainly]
  let raised := sp.Raised f scope.linux W goal i x v
  let s : WpEnv := ⟨h, v.kernel.space, f, raised, h.cfg.cpu j, r⟩
  have o : Ordinary h r := ⟨plain, mode.1, settled⟩
  have restarts : ∀ y : InstrState, y.saved = r → M y.mem → s.Restarts y := by
    rintro ⟨_, m, _⟩ rfl part _ _ cause granted
    exact paging_wp rfl (pageFault_wp (v := { v with mem := m }) (cause := cause) idle
      (Option.some_get granted).symm fun _ => .inr ⟨rfl, again _ _ part⟩)
  refine WpEnv.Wp.cycle (s := s) (fetches.inSubset _ o rfl) rfl o rfl fetches.low fetches.code
    (fetches.decodes j) (restarts _ rfl here) ?_
  refine (computes _ _ r o rfl restarts _ (o.fetched _) (fetches.next ▸ rfl)).mono ?_
  rintro _ _ ⟨_, m, _⟩ ⟨rfl, b, rfl, there⟩
  refine ⟨plain.noStep, ?_⟩
  exact retires o.inUser ⟨rfl, ⟨settled, .same _⟩, ⟨rfl, rfl, plain.data⟩, ⟨rfl, rfl, rfl⟩, fun _ => ⟨rfl, rfl⟩⟩
    (.inl (next _ _ { plain with } there))

theorem spec_follows (valid : X.footprint.Valid) :
    Refines (isaWithin fun _ _ _ => true) X.config X.footprint X.scope.linux
      (.reliableOutput 1#64) (Demo.goal X.text) 0 (spec X) where
  valid := valid
  quiet := .of_still (fun _ _ _ _ => id) fun _ _ => rfl
  answers := answerExists
  calm _ _ _ now := now.2.1.calm
  current _ _ _ now := switchTo_alone now.2.1.stores.2
  interrupt _ _ _ now := paging_wp rfl
    (interrupt_wp now.2.1 fun _ => .inr ⟨rfl, { now.1 with }, now.2⟩)
  instruction := by
    rintro ⟨a, w, p⟩ r v j ⟨plain, idle, here⟩ mode settled
    cases p with
    | compute M _ P now next =>
      obtain ⟨rfl, m, there, rfl⟩ := here
      exact instructionCompute X.scope rfl now there plain idle mode settled
        (fun m _ part => ⟨{ plain with }, idle, rfl, m, part, rfl⟩)
        fun u m plain q => ⟨_, ⟨_, _, q, rfl⟩, plain, idle, Node.here _⟩
    | other P now next =>
      obtain ⟨e, rfl⟩ := here
      refine instructionOther (scope := X.scope) (P := P) (fun τ p y q same => ?_) plain idle mode
        settled ⟨plain, idle, e, rfl⟩ (fun _ _ _ now => ⟨{ now.1 with }, now.2⟩)
        fun u w plain idle q => ⟨_, ⟨registers u, w, q, rfl⟩, plain, idle, Node.here _⟩
      exact (show intRegs r.user = a.int from e) ▸ now τ p y q

/-- As `Demo.Halts.total`, for code that also uses vectors: every fair run of the closed machine
ends and meets the goal, with store buffers, torn accesses, paging, faults, interrupts and
migration between cores. -/
theorem Halts.total {u} {s : UserMachine interface State} (halts : Halts X (registers u) v)
    (valid : X.footprint.Valid) (alone : Alone X.footprint ⟨s, (), []⟩ 0 v)
    (ready : s.threads.get 0 = .ready u) (plain : Plain u) (idle : v.kernel.Plain 0) :
    Total x86Isa X.config X.scope.linux (.reliableOutput 1#64) ⟨s, (), []⟩ fun _ =>
      (Demo.goal X.text).post := by
  have ⟨p⟩ := halts
  exact (adequate _ _ _ _ (isaWithin fun _ _ _ => true) X.config _ X.scope.linux
    (.reliableOutput 1#64) (Demo.goal X.text) (spec X) _ 0 ⟨_, _, p⟩ u v
    (spec_follows valid) alone ready ⟨plain, idle, Node.here p⟩ trivial
    ⟨0, _, rfl, .start⟩).2.2 id p.ends

end Vec
end Kernels
