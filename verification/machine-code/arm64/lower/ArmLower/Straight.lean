import ArmLower.Emit

/-!
# Straight-line code

`Str wr is s u`: the instructions `is` lead from `s` to `u`, one after the other, and change memory
only in `wr`. `Str.reach` turns this into the model's `StepReaches` when `is` is at the program
counter.
-/

namespace ArmLower

open Arm64 AsmCore Feas

/-- Permissions are equal, and so is each cell outside `wr`. -/
structure Keep (wr : BitVec 64 → Prop) (m m' : Mem) : Prop where
  perm : ∀ a, m'.perm a = m.perm a
  cell : ∀ a, ¬ wr a → m'.cells a = m.cells a

theorem Keep.refl {wr : BitVec 64 → Prop} (m : Mem) : Keep wr m m := ⟨fun _ => rfl, fun _ _ => rfl⟩

theorem Keep.trans {wr : BitVec 64 → Prop} {m m' m'' : Mem} (h : Keep wr m m') (h' : Keep wr m' m'') :
    Keep wr m m'' :=
  ⟨fun a => (h'.perm a).trans (h.perm a), fun a ha => (h'.cell a ha).trans (h.cell a ha)⟩

/-- The instructions `is` are at `p`: aligned, executable, not in `wr`, and the words decode to them. -/
def At (wr : BitVec 64 → Prop) (m : Mem) (p : BitVec 64) (is : Arm) : Prop :=
  p.toNat % 4 = 0 ∧ ∀ k i, is[k]? = some i → ∃ q, q = p + BitVec.ofNat 64 (4 * k) ∧
    m.canExec q 4 = true ∧ (∀ j, j < 4 → ¬ wr (q + BitVec.ofNat 64 j)) ∧ decode (m.read32 q) = some i

variable {wr : BitVec 64 → Prop}

theorem At.keep {m m' : Mem} {p is} (h : At wr m p is) (k : Keep wr m m') : At wr m' p is := by
  refine ⟨h.1, fun n i hi => ?_⟩
  obtain ⟨q, hq, hx, hw, hd⟩ := h.2 n i hi
  refine ⟨q, hq, ?_, hw, ?_⟩
  · rw [canExec_iff] at hx ⊢
    intro j hj
    rw [k.perm]; exact hx j hj
  · rw [read32_congr (m := m) fun j hj => k.cell _ (hw j hj)]; exact hd

theorem At.left {m : Mem} {p is js} (h : At wr m p (is ++ js)) : At wr m p is :=
  ⟨h.1, fun n i hi => h.2 n i (by
    have := (List.getElem?_eq_some_iff.1 hi).1
    rw [List.getElem?_append_left this]; exact hi)⟩

theorem At.right {m : Mem} {p is js} (h : At wr m p (is ++ js)) :
    At wr m (p + ahead is.length) js := by
  refine ⟨?_, fun n i hi => ?_⟩
  · have := h.1
    simp only [ahead, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  · obtain ⟨q, hq, r⟩ := h.2 (is.length + n) i (by
      rw [List.getElem?_append_right (by omega)]; simpa using hi)
    refine ⟨q, ?_, r⟩
    rw [hq, ahead, Feas.add_ofNat]; congr 2; omega

theorem At.tail {m : Mem} {p i is} (h : At wr m p (i :: is)) : At wr m (p + 4#64) is :=
  At.right (is := [i]) h

theorem At.step {prog : CpuProgram} {done : St → Prop} {s : St} {i is} (h : At wr s.mem s.pc (i :: is))
    (hn : i ≠ .system false 0#16) (hr : s.status = .Running)
    (k : StepReaches prog done (execInstPure i s)) : StepReaches prog done s := by
  obtain ⟨q, hq, hx, -, hd⟩ := h.2 0 i rfl
  have hq : q = s.pc := by simpa using hq
  subst hq
  have hf : prog.fetchMem s.mem s.pc = some i := by
    simp only [CpuProgram.fetchMem, hx, hd, h.1]; simp
  refine .step hr ⟨_, .exec hr hf hn⟩ fun s' h => ?_
  cases h with
  | exec _ hf' _ => rw [hf] at hf'; cases hf'; exact k
  | exec_svc _ hf' _ => rw [hf] at hf'; cases hf'; exact absurd rfl hn
  | halt_unmapped _ hf' => rw [hf] at hf'; cases hf'

inductive Str (wr : BitVec 64 → Prop) : Arm → St → St → Prop where
  | nil {s} : Str wr [] s s
  | cons {i is s u} (hn : i ≠ .system false 0#16) (hr : (execInstPure i s).status = s.status)
      (hp : (execInstPure i s).pc = s.pc + 4#64) (hk : Keep wr s.mem (execInstPure i s).mem)
      (h : Str wr is (execInstPure i s) u) : Str wr (i :: is) s u

theorem Str.append {is js s t u} (h : Str wr is s t) (h' : Str wr js t u) : Str wr (is ++ js) s u := by
  induction h with
  | nil => exact h'
  | cons hn hr hp hk _ ih => exact .cons hn hr hp hk (ih h')

theorem ahead_add (p : BitVec 64) (a b : Nat) : p + ahead a + ahead b = p + ahead (a + b) := by
  rw [ahead, ahead, Feas.add_ofNat, ahead]; congr 2; omega

theorem Str.pc {is s u} (h : Str wr is s u) : u.pc = s.pc + ahead is.length := by
  induction h with
  | nil => simp [ahead]
  | @cons i is s u _ _ hp _ _ ih =>
    rw [ih, hp, show (4#64) = ahead 1 from rfl, ahead_add, List.length_cons, Nat.add_comm]

theorem Str.reach {prog : CpuProgram} {done : St → Prop} {is js s u} (h : Str wr is s u) :
    At wr s.mem s.pc (is ++ js) → s.status = .Running →
      (At wr u.mem u.pc js → StepReaches prog done u) → StepReaches prog done s := by
  induction h with
  | nil => intro a _ k; exact k a
  | cons hn hr hp hk _ ih =>
    intro a r k
    refine a.step hn r (ih ?_ (hr.trans r) k)
    rw [hp]; exact a.tail.keep hk

/-! ## Registers -/

def rg (s : St) (n : Nat) : BitVec 64 := s.regs.regs (BitVec.ofNat 5 n)

def vg (s : St) (n : Nat) : BitVec 128 := s.vregs.regs (BitVec.ofNat 5 n)

/-- `u` is `s` but for the registers `K`, the flags and the program counter. Entry `32 + n` of `K` stands
for `vn`. SVE state above 128 bits and predicates are not mentioned: they are free to use. -/
structure Same (K : List Nat) (s u : St) : Prop where
  status : u.status = s.status
  mem : u.mem = s.mem
  sp : u.sp = s.sp
  vreg : ∀ n, n < 32 → 32 + n ∉ K → vg u n = vg s n
  reg : ∀ n, n < 32 → n ∉ K → rg u n = rg s n

theorem Same.refl (K : List Nat) (s : St) : Same K s s :=
  ⟨rfl, rfl, rfl, fun _ _ _ => rfl, fun _ _ _ => rfl⟩

theorem Same.trans {K K' : List Nat} {s t u : St} (h : Same K s t) (h' : Same K' t u) :
    Same (K ++ K') s u :=
  ⟨h'.status.trans h.status, h'.mem.trans h.mem, h'.sp.trans h.sp, 
    fun n hn hk => (h'.vreg n hn fun e => hk (List.mem_append_right _ e)).trans
      (h.vreg n hn fun e => hk (List.mem_append_left _ e)),
    fun n hn hk => (h'.reg n hn fun e => hk (List.mem_append_right _ e)).trans
      (h.reg n hn fun e => hk (List.mem_append_left _ e))⟩

theorem Same.mono {K K' : List Nat} {s u : St} (h : Same K s u) (hs : ∀ n ∈ K, n ∈ K') : Same K' s u :=
  ⟨h.status, h.mem, h.sp, fun n hn hk => h.vreg n hn fun e => hk (hs _ e), fun n hn hk => h.reg n hn fun e => hk (hs n e)⟩

theorem ofNat5_inj {a b : Nat} (ha : a < 32) (hb : b < 32) (h : BitVec.ofNat 5 a = BitVec.ofNat 5 b) :
    a = b := by
  have := congrArg BitVec.toNat h
  simp only [BitVec.toNat_ofNat] at this; omega

theorem ne31 {n : Nat} (h : n < 31) : (BitVec.ofNat 5 n == 31#5) = false := by
  rw [beq_eq_false_iff_ne]
  intro e; have := ofNat5_inj (by omega) (by omega) e; omega

theorem read_x (s : St) {n : Nat} (h : n < 31) : s.readReg64 (x n) = rg s n := by
  simp only [CpuState.readReg64, x, ne31 h]; rfl

/-- `is` leads to a state with `P` and changes no register but those of `K`, the flags and the program
counter. -/
def Goes (wr : BitVec 64 → Prop) (K : List Nat) (is : Arm) (s : St) (P : St → Prop) : Prop :=
  ∃ u, Str wr is s u ∧ Same K s u ∧ P u

theorem Goes.nil {K : List Nat} {s : St} {P : St → Prop} (h : P s) : Goes wr K [] s P :=
  ⟨s, .nil, .refl _ _, h⟩

theorem Goes.imp {K : List Nat} {is : Arm} {s : St} {P Q : St → Prop} (h : Goes wr K is s P)
    (k : ∀ u, P u → Q u) : Goes wr K is s Q := by
  obtain ⟨u, a, b, c⟩ := h
  exact ⟨u, a, b, k u c⟩

/-- First `is`, then `js`. -/
theorem Goes.after {K K' : List Nat} {is js : Arm} {s : St} {P Q : St → Prop} (h : Goes wr K is s P)
    (hs : ∀ n ∈ K, n ∈ K') (k : ∀ u, Same K s u → P u → Goes wr K' js u Q) :
    Goes wr K' (is ++ js) s Q := by
  obtain ⟨u, a, b, c⟩ := h
  obtain ⟨t, a', b', c'⟩ := k u b c
  exact ⟨t, a.append a', (b.trans b').mono fun n hn => (List.mem_append.1 hn).elim (hs n) id, c'⟩

/-- One instruction. -/
theorem Goes.step {i : Arm64.Instr} {s u : St} {K : List Nat} {P : St → Prop} (h : execInstPure i s = u)
    (hn : i ≠ .system false 0#16) (hp : u.pc = s.pc + 4#64) (hu : Same K s u) (k : P u) : Goes wr K [i] s P := by
  subst h
  exact ⟨_, .cons hn hu.status hp (by rw [hu.mem]; exact .refl _) .nil, hu, k⟩

/-- A write of the vector register `d`. -/
theorem Goes.vone {i : Arm64.Instr} {d : Nat} {v : BitVec 128} {s : St} {K : List Nat} (hd : d < 32)
    (hK : 32 + d ∈ K) (h : execInstPure i s = (s.writeVReg128 (BitVec.ofNat 5 d) v).advancePC)
    (hn : i ≠ .system false 0#16) : Goes wr K [i] s fun u => vg u d = v := by
  refine .step h hn rfl ⟨rfl, rfl, rfl, fun n hn hk => ?_, fun _ _ _ => rfl⟩ ?_
  · have : BitVec.ofNat 5 n ≠ BitVec.ofNat 5 d := fun e => hk (by rw [ofNat5_inj hn hd e]; exact hK)
    simp [vg, CpuState.advancePC, CpuState.writeVReg128, VRegFile.write, this]
  · simp [vg, CpuState.advancePC, CpuState.writeVReg128, VRegFile.write]

theorem Goes.one {i : Arm64.Instr} {d : Nat} {v : BitVec 64} {s : St} {K : List Nat} (hd : d < 31)
    (hK : d ∈ K) (h : execInstPure i s = (s.writeReg64 (x d) v).advancePC)
    (hn : i ≠ .system false 0#16) :
    Goes wr K [i] s fun u => u.pstate = s.pstate ∧ rg u d = v := by
  refine .step h hn rfl ⟨rfl, rfl, rfl, fun _ _ _ => rfl, fun n hn hk => ?_⟩ ⟨rfl, ?_⟩
  · have : BitVec.ofNat 5 n ≠ BitVec.ofNat 5 d := fun e =>
      hk (by rw [ofNat5_inj hn (by omega) e]; exact hK)
    simp [rg, CpuState.advancePC, CpuState.writeReg64, x, ne31 hd, RegFile.write, this]
  · simp only [rg, CpuState.advancePC, CpuState.writeReg64, x, ne31 hd, RegFile.write]
    simp

end ArmLower
