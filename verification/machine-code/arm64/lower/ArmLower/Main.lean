import ArmLower.EmitProof
import LeanNative.Roadmap.Loop.Mach.Main

/-!
# The checker and the theorem

`check k h bytes` tests bytes against a program with the help of an untrusted hint. `check_correct`
covers every program, every hint and every byte list.
-/

namespace ArmLower

open Arm64 AsmCore Feas LeanNative.Loop.Mach LeanNative.Backend.TargetIR
open LeanNative.Loop hiding St

/-! ## The checker -/

/-- What the search found: registers to clear at entry, the register of each virtual register, and the
live registers at the loop heads. -/
structure Found where
  zero : Live VR
  place : List (VR × Nat)
  heads : Hint VR
  deriving Repr, Inhabited

/-- 99 is no register, so `fit` rejects code with a virtual register that has no place. -/
def Found.at (f : Found) (r : VR) : Nat := (f.place.lookup r).getD 99

/-- Little-endian words; `none` if the length is not a multiple of 4. -/
def words : List (BitVec 8) → Option (List (BitVec 32))
  | [] => some []
  | a :: b :: c :: d :: r => (words r).map ((d ++ c ++ b ++ a) :: ·)
  | _ => none

def isArg : VR → Bool
  | .arg _ => true
  | _ => false

/-- Only argument registers are live at entry, each in its place of the calling convention. -/
def entryOk (ρ : VR → Nat) (L : Live VR) : Bool :=
  L.all fun r => !r.1 && match r.2 with
    | .arg p => ρ (.arg p) == p && decide (p < 8)
    | _ => false

/-- The number of argument registers; a caller's buffer takes two. -/
def abiArgs (k : K) : Nat := argCount k.params + match k.out with | .into _ => 2 | _ => 0

def check (k : K) (f : Found) (bytes : List (BitVec 8)) : Bool :=
  sup k && decide (abiArgs k ≤ 8) && !f.zero.any (fun r => !r.1 && isArg r.2) && f.at .res == 0 &&
    match assign f.at (comp f.zero k) f.heads [(false, .res)], words bytes with
    | some (c, L), some ws =>
      fit c && entryOk f.at L && ws.map decode == (emit c ++ [Instr.ret (x 30)]).map some
    | _, _ => false

/-! ## Before and after -/

/-- The bytes are at `p`, readable and executable. -/
def Mapped (m : Mem) (p : BitVec 64) (bytes : List (BitVec 8)) : Prop :=
  ∀ i b, bytes[i]? = some b → m.read8 (p + BitVec.ofNat 64 i) = b ∧
    (m.perm (p + BitVec.ofNat 64 i)).r = true ∧ (m.perm (p + BitVec.ofNat 64 i)).x = true

/-- The caller's output buffer: `K.outSize` bytes from the pointer after the declared arguments. It is
empty for a program that returns a word. -/
def outPtr (k : K) (s : St) : BitVec 64 := rg s (argCount k.params)

def Buffer (k : K) (xs : List Arg) (s : St) (a : BitVec 64) : Prop :=
  ∃ i, i < (k.outSize xs).toNat ∧ a = outPtr k s + BitVec.ofNat 64 i

/-- A state at the first instruction of `bytes`, called with the arguments `xs`. `Args` says that word
arguments are in x0, x1, .. with open upper bits, and that each byte array is given by pointer and size,
is readable, holds its bytes and is apart from the output buffer. -/
structure Before (k : K) (xs : List Arg) (bytes : List (BitVec 8)) (s : St) : Prop where
  running : s.status = .Running
  aligned : s.pc.toNat % 4 = 0
  mapped : Mapped s.mem s.pc bytes
  args : Args (fun a => (s.mem.perm a).r = true) (Buffer k xs s) (rg s) s.mem.read8 0 k.params xs
  buffer : ∀ a, Buffer k xs s a →
    (s.mem.perm a).r = true ∧ (s.mem.perm a).w = true ∧ (s.mem.perm a).x = false

/-- A state after the return to the caller of `s`. -/
structure After (k : K) (xs : List Arg) (s u : St) : Prop where
  running : u.status = .Running
  pc : u.pc = s.regs.regs 30#5
  /-- A word in x0, zero-extended; or the pointer in x0 and the bytes in the caller's buffer. -/
  result : Result (outPtr k s) (u.regs.regs 0#5) u.mem.read8 (k.denote xs)
  /-- Bytes and permissions outside the buffer. -/
  memory : ∀ a, u.mem.perm a = s.mem.perm a ∧ (¬ Buffer k xs s a → u.mem.cells a = s.mem.cells a)
  sp : u.sp = s.sp
  /-- x18 is the platform register; x19 to x30 belong to the caller. -/
  saved : ∀ r : BitVec 5, 18 ≤ r.toNat → r.toNat ≤ 30 → u.regs.regs r = s.regs.regs r
  /-- d8 to d15. -/
  savedD : ∀ r : BitVec 5, 8 ≤ r.toNat → r.toNat ≤ 15 →
    (u.vregs.regs r).setWidth 64 = (s.vregs.regs r).setWidth 64

/-! ## Proof -/

theorem words_at {m : Mem} : ∀ {bytes : List (BitVec 8)} {ws : List (BitVec 32)} {p : BitVec 64},
    words bytes = some ws → Mapped m p bytes → ∀ n w, ws[n]? = some w →
      m.canExec (p + BitVec.ofNat 64 (4 * n)) 4 = true ∧ m.read32 (p + BitVec.ofNat 64 (4 * n)) = w := by
  intro bytes
  induction bytes using words.induct with
  | case1 => intro ws p h _ n w hw; cases h; simp at hw
  | case2 a b c d r ih =>
    intro ws p h hm n w hw
    rw [words, Option.map_eq_some_iff] at h
    obtain ⟨vs, hv, rfl⟩ := h
    cases n with
    | zero =>
      have h0 := hm 0 a rfl; have h1 := hm 1 b rfl; have h2 := hm 2 c rfl; have h3 := hm 3 d rfl
      cases hw
      rw [show p + BitVec.ofNat 64 (4 * 0) = p from BitVec.add_zero p]
      refine ⟨(canExec_iff _ _ _).2 fun i hi => ?_, ?_⟩
      · match i, hi with
        | 0, _ => exact h0.2.2
        | 1, _ => exact h1.2.2
        | 2, _ => exact h2.2.2
        | 3, _ => exact h3.2.2
      · simp only [Mem.read32]
        rw [show m.read8 (p + 0#64) = a from h0.1, show m.read8 (p + 1#64) = b from h1.1,
          show m.read8 (p + 2#64) = c from h2.1, show m.read8 (p + 3#64) = d from h3.1]
    | succ n =>
      have := ih (p := p + BitVec.ofNat 64 4) hv (fun i b hb => by
        rw [Feas.add_ofNat]; exact hm (4 + i) b (by rw [Nat.add_comm]; exact hb)) n w hw
      rwa [Feas.add_ofNat, show 4 + 4 * n = 4 * (n + 1) by omega] at this
  | case3 bs h1 h2 => intro ws p h; cases bs with
    | nil => exact absurd rfl h1
    | cons a r =>
      rcases r with _ | ⟨b, _ | ⟨c, _ | ⟨d, r⟩⟩⟩
      · cases h
      · cases h
      · cases h
      · exact absurd rfl (h2 a b c d r)

theorem at_of_mapped {wr : BitVec 64 → Prop} {m : Mem} {p : BitVec 64} {bytes : List (BitVec 8)}
    {ws : List (BitVec 32)} {is : Arm} (hp : p.toNat % 4 = 0) (hm : Mapped m p bytes) (hw : words bytes = some ws)
    (hd : ws.map decode = is.map some) (hx : ∀ a, wr a → (m.perm a).x = false) : At wr m p is := by
  refine ⟨hp, fun n i hi => ⟨_, rfl, ?_⟩⟩
  have h : (ws.map decode)[n]? = some (some i) := by rw [hd, List.getElem?_map, hi]; rfl
  rw [List.getElem?_map, Option.map_eq_some_iff] at h
  obtain ⟨w, h1, h2⟩ := h
  obtain ⟨h3, h4⟩ := words_at hw hm n w h1
  refine ⟨h3, fun j hj h => ?_, by rw [h4]; exact h2⟩
  rw [canExec_iff] at h3
  have := h3 j hj
  rw [hx _ h] at this; cases this

/-- **Correctness for all programs.** If the checker accepts `bytes` for `k`, with any hint, then from
every state that is a call of `bytes` with arguments `xs` in the contract of `k`, every execution of the
model ends in a return to the caller with the value `K.denote k xs`. -/
theorem check_correct {k : K} {f : Found} {bytes : List (BitVec 8)} (h : check k f bytes = true)
    {xs : List Arg} (hb : k.inBounds xs = true) (prog : CpuProgram) {s : St} (hs : Before k xs bytes s) :
    StepReaches prog (After k xs s) s := by
  simp only [check, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, Bool.not_eq_true'] at h
  obtain ⟨⟨⟨⟨hk, -⟩, hz⟩, hres⟩, h⟩ := h
  split at h
  · rename_i c L ws hc hw
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨hfit, hent⟩, hd⟩ := h
    have hbuf : Span (Buffer k xs s) (rg s (argCount k.params)) (k.outSize xs).toNat := fun i hi => ⟨i, hi, rfl⟩
    obtain ⟨t', hr, hres'⟩ := comp_runs hk f.zero (fun r hr p e => by
      rw [List.any_eq_false] at hz
      exact hz r hr (by rw [e]; rfl)) hb hs.args hbuf
    let t : MSt Nat := ⟨rg s, fun n => vg s (16 + n), s.mem.read8⟩
    have ha : Agree f.at L ⟨initX (rg s), fun _ => 0, s.mem.read8⟩ t := by
      have hent := List.all_eq_true.1 hent
      refine ⟨fun r hr => ?_, fun r hr => ?_, rfl⟩
      · have := hent _ hr
        cases r <;> simp only [Bool.not_false, Bool.true_and, Bool.false_eq_true, Bool.and_eq_true, beq_iff_eq] at this
        rename_i p
        show rg s (f.at (.arg p)) = rg s p
        rw [this.1]
      · have := hent _ hr
        simp at this
    obtain ⟨u', hu, ha'⟩ := assign_runs hr hc ha
    have hp : Perms (fun a => (s.mem.perm a).r = true) (Buffer k xs s) s.mem := ⟨fun _ h => h, hs.buffer⟩
    have hat := at_of_mapped hs.aligned hs.mapped hw hd fun a h => (hs.buffer a h).2.2
    refine emit_reaches hu hfit s ⟨fun _ _ => rfl, fun _ _ => rfl, rfl⟩ hs.running hp hat.left fun u h1 h2 h3 => ?_
    refine ((hat.right.keep h2.mem).cast h3.symm).step nofun (h2.status.trans hs.running) (.here ?_)
    have h30 : u.readReg64 (x 30) = s.regs.regs 30#5 :=
      (read_x u (by omega)).trans (h2.reg 30 (by omega) (by omega))
    refine ⟨h2.status.trans hs.running, h30, ?_, fun a => ⟨h2.mem.perm a, h2.mem.cell a⟩, h2.sp, fun r h18 _ => ?_,
      fun r h8 h15 => ?_⟩
    · have e0 : rg u 0 = t'.x .res := by
        rw [h1.x 0 (by omega), ← ha'.x .res (by simp), hres]
      have em : u.mem.read8 = t'.m := h1.m.symm.trans ha'.m
      show Result _ (rg u 0) u.mem.read8 _
      rw [e0, em]; exact hres'
    · have := h2.reg r.toNat h18 r.isLt
      show u.regs.regs r = _
      simpa only [rg, BitVec.ofNat_toNat, BitVec.setWidth_eq] using this
    · have := h2.vreg r.toNat h8 (by omega)
      simp only [vg, BitVec.ofNat_toNat, BitVec.setWidth_eq] at this
      exact congrArg (·.setWidth 64) this
  · cases h

end ArmLower
