import Arm64.Trusted.ISA

/-! Lowering glue shared by both feasibility proofs: code layout, one fetch-decode-execute step. -/

namespace Feas
open Arm64

abbrev St := CpuState Unit Unit

/-- The instruction words `ws` sit at `base`, 4-byte aligned, in executable memory. -/
structure CodeAt (m : Mem) (base : BitVec 64) (ws : List (BitVec 32)) : Prop where
  align : base.toNat % 4 = 0
  word : ∀ (i : Nat) (w : BitVec 32), ws[i]? = some w →
    m.canExec (base + BitVec.ofNat 64 (4 * i)) 4 = true ∧ m.read32 (base + BitVec.ofNat 64 (4 * i)) = w

theorem CodeAt.fetch {m : Mem} {base ws} (c : CodeAt m base ws) (prog : CpuProgram) (i : Nat) {w inst}
    (hw : ws[i]? = some w) (hd : decode w = some inst) :
    prog.fetchMem m (base + BitVec.ofNat 64 (4 * i)) = some inst := by
  obtain ⟨h1, h2⟩ := c.word i w hw
  have h3 : (base + BitVec.ofNat 64 (4 * i)).toNat % 4 = 0 := by
    have := c.align
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  simp only [CpuProgram.fetchMem, h1, h2, h3, hd]; simp

/-- One deterministic step: fetch word `i` from memory, decode it with the model's decoder, execute. -/
theorem exec1 {prog : CpuProgram} {done : St → Prop} {s : St} {base ws}
    (c : CodeAt s.mem base ws) (i : Nat) {w inst}
    (hw : ws[i]? = some w) (hd : decode w = some inst) (hsvc : inst ≠ .system false 0#16)
    (hr : s.status = .Running) (hpc : s.pc = base + BitVec.ofNat 64 (4 * i))
    (k : StepReaches prog done (execInstPure inst s)) : StepReaches prog done s := by
  have hf : prog.fetchMem s.mem s.pc = some inst := hpc ▸ c.fetch prog i hw hd
  refine .step hr ⟨_, .exec hr hf hsvc⟩ fun s' h => ?_
  cases h with
  | exec _ hf' _ => rw [hf] at hf'; cases hf'; exact k
  | exec_svc _ hf' _ => rw [hf] at hf'; cases hf'; exact absurd rfl hsvc
  | halt_unmapped _ hf' => rw [hf] at hf'; cases hf'

theorem _root_.Arm64.StepReaches.mono {prog : CpuProgram} {d d' : St → Prop} (h : ∀ s, d s → d' s) {s : St}
    (r : StepReaches prog d s) : StepReaches prog d' s := by
  induction r with
  | here hd => exact .here (h _ hd)
  | step hr hp _ ih => exact .step hr hp ih

end Feas
