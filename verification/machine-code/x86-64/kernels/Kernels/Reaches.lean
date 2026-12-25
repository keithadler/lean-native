module

public import X86Demo.Proofs.Logic

/-! Termination and results of a piece of straight machine code with loops, over the one-thread
program logic of `x86-demo`. The model and that logic are imported unchanged. -/

@[expose] public section
namespace Kernels
open X86 X86.User X86.User.Linux X86.Insn

/-- One instruction, fetched from memory and decoded by the model on every processor of the
machine, leads to `Q` for every answer to its nondeterministic questions. Each address it uses may
page-fault and be restarted. All state other than integer registers and memory is unchanged: that
is part of `WpEnv.Computes`. -/
def Step (h : UserConfig) (f : Footprint) (v : View interface State) (a : IntRegs) (m : Contents)
    (Q : IntRegs → Contents → Prop) : Prop :=
  ∃ bytes insn next,
    Fetches (fun _ _ _ => true) h f a { v with mem := m } bytes insn next ∧
    ∀ onFault j saved,
      let s : WpEnv := ⟨h, v.kernel.space, f, onFault, ⟨h.cfg.cpu j, saved⟩⟩
      Ordinary h saved → intRegs saved.user = a → s.Restarts ⟨saved, m, false⟩ →
      s.Computes insn { a with rip := next } ⟨saved, m, false⟩ Q

/-- Every run from here gets to `Q` in finitely many instructions. -/
inductive Reaches (h : UserConfig) (f : Footprint) (v : View interface State)
    (Q : IntRegs → Contents → Prop) : IntRegs → Contents → Prop
  | done {a m} (here : Q a m) : Reaches h f v Q a m
  | step {a m} (P : IntRegs → Contents → Prop) (now : Step h f v a m P)
      (next : ∀ b m', P b m' → Reaches h f v Q b m') : Reaches h f v Q a m

variable {h : UserConfig} {f : Footprint} {v : View interface State}
  {Q : IntRegs → Contents → Prop} {a : IntRegs} {m : Contents}

theorem Step.reaches (now : Step h f v a m (Reaches h f v Q)) : Reaches h f v Q a m :=
  .step _ now fun _ _ => id

/-- If the caller's code ends well from every state in `Q`, it ends well from the call. With
`Halts.total` this is about every fair run of the closed machine: store buffers, paging, faults,
interrupts and migration included. -/
theorem Reaches.halts {X : Demo.Setting} (r : Reaches X.config X.footprint v Q a m)
    (after : ∀ b m', Q b m' → Demo.Halts X b { v with mem := m' }) :
    Demo.Halts X a { v with mem := m } := by
  induction r with
  | done here => exact after _ _ here
  | step P now _ ih =>
    have ⟨_, _, _, fetches, computes⟩ := now
    exact Demo.Step.halts fun _ _ _ next => .compute fetches fun onFault j saved o e restarts r o' e' =>
      (computes onFault j saved o e restarts r o' e').mono
        fun _ _ _ ⟨same, b, regs, p⟩ => ⟨same, b, regs, next _ _ (ih _ _ p)⟩

/-- The instruction at `offset` of code that starts at `base`. -/
theorem Step.at {base : Nat} {code : List Byte} {insn : Instr}
    (held : PointsTo v.kernel.space f m .execute base code) (low : base + code.length < 2 ^ 47)
    (offset length : Nat) (rip : a.rip = Bits.ofNat 64 (base + offset))
    (inside : offset + length ≤ code.length)
    (decodes : ∀ j, Decodes (h.cfg.cpu j) ((code.drop offset).take length) insn)
    (computes : ∀ onFault env saved,
      let s : WpEnv := ⟨h, v.kernel.space, f, onFault, env⟩
      Plain saved.user → s.Restarts ⟨saved, m, false⟩ →
      s.Computes insn { a with rip := Bits.ofNat 64 (base + offset + length) } ⟨saved, m, false⟩ Q) :
    Step h f v a m Q := by
  have address : a.rip.toNat = base + offset := rip ▸ Nat.mod_eq_of_lt (by omega)
  have size : ((code.drop offset).take length).length = length :=
    List.length_take_of_le (List.length_drop ▸ by omega)
  refine ⟨_, insn, _, ⟨address ▸ (held.drop offset).take length, by omega, decodes, ?_,
    fun _ _ _ => rfl⟩, fun _ _ saved o _ restarts => computes _ _ _ o.user restarts⟩
  rw [size, rip]
  exact (BitVec.ofNat_add ..).symm

/-- Decoding on every processor with the named features, from the model's own round trip. -/
theorem decodes_of {cpu : CpuModel} {i : Instr} {bytes : List Byte} (features : List Feature)
    (has : features.all cpu.has = true)
    (encoded : encodePortably (Encode.baseline .long64 features) i = some bytes) :
    Decodes cpu bytes i :=
  fun _ => encodePortablyDecodes _ _ _ _ (Encode.extends_baseline has) encoded

end Kernels
