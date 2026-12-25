import Feas.Exec

/-! # Proof 1 (feasibility specimen, not a product kernel): wrapping sum of a `u64` array

Words produced by `clang` from `sum_u64.s`; the listing is only test data, the theorem is about the words. -/

namespace Feas.Sum
open Arm64

def code : List (BitVec 32) :=
  [0xaa0003e2#32, 0xd2800000#32, 0xb40000a1#32, 0xf8408443#32, 0x8b030000#32, 0xf1000421#32, 0x54ffffa1#32, 0xd65f03c0#32]

theorem d0 : decode 0xaa0003e2#32 = some (.logicalShift .W64 .ORR (.gpr 2#5) .xzr (.gpr 0#5) .LSL 0) := by decide +kernel
theorem d1 : decode 0xd2800000#32 = some (.moveWide .W64 .MOVZ (.gpr 0#5) 0 0) := by decide +kernel
theorem d2 : decode 0xb40000a1#32 = some (.cbz .W64 false (.gpr 1#5) 20) := by decide +kernel
theorem d3 : decode 0xf8408443#32 = some (.ldr .W64 .X64 false (.gpr 3#5) (.PostIndex (.gpr 2#5) 8)) := by decide +kernel
theorem d4 : decode 0x8b030000#32 = some (.addSubShift .W64 .ADD (.gpr 0#5) (.gpr 0#5) (.gpr 3#5) .LSL 0) := by decide +kernel
theorem d5 : decode 0xf1000421#32 = some (.addSubImm .W64 .SUBS (.gpr 1#5) (.gpr 1#5) 1 false) := by decide +kernel
theorem d6 : decode 0x54ffffa1#32 = some (.bCond .NE (-12#64)) := by decide +kernel
theorem d7 : decode 0xd65f03c0#32 = some (.ret (.gpr 30#5)) := by decide +kernel

/-- Registers the caller may see changed: `x0..x3` (all caller-saved in AAPCS64) and the flags. Everything else is kept. -/
structure Frame (s0 s : St) : Prop where
  gpr : ∀ r : BitVec 5, 4 ≤ r.toNat → s.regs.regs r = s0.regs.regs r
  mem : s.mem = s0.mem
  sp : s.sp = s0.sp
  vregs : s.vregs = s0.vregs
  sve : s.sve = s0.sve
  fpsr : s.fpsr = s0.fpsr
  tls : s.tpidrEl0 = s0.tpidrEl0
  dit : s.dit = s0.dit
  excl : s.exclFails = s0.exclFails
  status : s.status = s0.status

/-- `xs` sits at `p` as little-endian `u64`s and is readable. -/
def ArrayAt (m : Mem) (p : BitVec 64) (xs : List (BitVec 64)) : Prop :=
  ∀ (i : Nat) (x : BitVec 64), xs[i]? = some x →
    m.canRead (p + BitVec.ofNat 64 (8 * i)) 8 = true ∧ m.read64 (p + BitVec.ofNat 64 (8 * i)) = x

/-- Loop head: `i` elements consumed, at least one left. -/
structure Inv (s0 : St) (base p : BitVec 64) (xs : List (BitVec 64)) (i : Nat) (s : St) : Prop where
  pc : s.pc = base + BitVec.ofNat 64 (4 * 3)
  x0 : s.regs.regs 0#5 = (xs.take i).sum
  x1 : s.regs.regs 1#5 = BitVec.ofNat 64 (xs.length - i)
  x2 : s.regs.regs 2#5 = p + BitVec.ofNat 64 (8 * i)
  frame : Frame s0 s

/-- What the caller gets. -/
structure Post (s0 : St) (xs : List (BitVec 64)) (s : St) : Prop where
  ret : s.pc = s0.regs.regs 30#5
  result : s.regs.regs 0#5 = xs.sum
  frame : Frame s0 s

/-- Flags of `subs k, #1` as the model computes them. -/
abbrev subsFlags (k : BitVec 64) : PState := (AddWithCarry64 k 18446744073709551614#64 true).2

theorem subs_fst (k : BitVec 64) : (AddWithCarry64 k 18446744073709551614#64 true).1 = k - 1#64 := by
  apply BitVec.eq_of_toNat_eq
  simp [AddWithCarry64, BitVec.toNat_add, BitVec.toNat_sub]; omega

theorem subs_one (k : BitVec 64) : evalAddSub .W64 .SUBS k 1#64 = (k - 1#64, some (subsFlags k)) := by
  rw [← subs_fst]; rfl

theorem subs_z (k : BitVec 64) : (subsFlags k).z = (k - 1#64 == 0#64) := by
  rw [← subs_fst]; rfl

theorem add64 (x y : BitVec 64) : evalAddSub .W64 .ADD x y = (x + y, none) := by
  have h : (AddWithCarry64 x y false).1 = x + y := by
    apply BitVec.eq_of_toNat_eq
    simp [AddWithCarry64, BitVec.toNat_add]; omega
  rw [← h]; rfl

/-! Effect of each word on the machine state, as a record update. -/
section
variable (s : St)

theorem e0 : execInstPure (.logicalShift .W64 .ORR (.gpr 2#5) .xzr (.gpr 0#5) .LSL 0) s =
    { s with regs := s.regs.write 2#5 (s.regs.regs 0#5), pc := s.pc + 4#64 } := by
  simp [execInstPure, evalLogical, shiftVal, shift64, CpuState.readReg, CpuState.readReg64, CpuState.writeReg,
    CpuState.writeReg64, CpuState.advancePC, RegFile.read]

theorem e1 : execInstPure (.moveWide .W64 .MOVZ (.gpr 0#5) 0 0) s =
    { s with regs := s.regs.write 0#5 0, pc := s.pc + 4#64 } := by
  simp [execInstPure, CpuState.writeReg, CpuState.writeReg64, CpuState.advancePC]

theorem e2 : execInstPure (.cbz .W64 false (.gpr 1#5) 20) s =
    { s with pc := if s.regs.regs 1#5 = 0#64 then s.pc + 20#64 else s.pc + 4#64 } := by
  simp only [execInstPure, CpuState.readReg, CpuState.readReg64, RegFile.read]
  by_cases h : s.regs.regs 1#5 = 0#64 <;> simp [h, CpuState.setPC, CpuState.advancePC]

theorem e3 (h : s.mem.canRead (s.regs.regs 2#5) 8 = true) :
    execInstPure (.ldr .W64 .X64 false (.gpr 3#5) (.PostIndex (.gpr 2#5) 8)) s =
    { s with regs := (s.regs.write 2#5 (s.regs.regs 2#5 + 8#64)).write 3#5 (s.mem.read64 (s.regs.regs 2#5)), pc := s.pc + 4#64 } := by
  simp [execInstPure, checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg, evalAddrMode, MemWidth.bytes, h,
    CpuState.readReg64, CpuState.writeReg, CpuState.writeReg64, CpuState.advancePC, RegFile.read, AsmCore.Mem.readSized]

theorem e4 : execInstPure (.addSubShift .W64 .ADD (.gpr 0#5) (.gpr 0#5) (.gpr 3#5) .LSL 0) s =
    { s with regs := s.regs.write 0#5 (s.regs.regs 0#5 + s.regs.regs 3#5), pc := s.pc + 4#64 } := by
  simp [execInstPure, add64, shiftVal, shift64, CpuState.readReg, CpuState.readReg64, CpuState.writeReg,
    CpuState.writeReg64, CpuState.advancePC, RegFile.read]

theorem e5 : execInstPure (.addSubImm .W64 .SUBS (.gpr 1#5) (.gpr 1#5) 1 false) s =
    { s with regs := s.regs.write 1#5 (s.regs.regs 1#5 - 1#64), pstate := subsFlags (s.regs.regs 1#5), pc := s.pc + 4#64 } := by
  simp [execInstPure, subs_one, CpuState.readReg, CpuState.readReg64, CpuState.writeReg,
    CpuState.writeReg64, CpuState.advancePC, CpuState.setPState, RegFile.read]

theorem e6 : execInstPure (.bCond .NE (-12#64)) s =
    { s with pc := if s.pstate.z then s.pc + 4#64 else s.pc + -12#64 } := by
  by_cases h : s.pstate.z <;> simp [execInstPure, ConditionHolds, h, CpuState.setPC, CpuState.advancePC]

theorem e7 : execInstPure (.ret (.gpr 30#5)) s = { s with pc := s.regs.regs 30#5 } := by
  simp [execInstPure, CpuState.readReg64, CpuState.setPC, RegFile.read]
end

theorem ret_post {prog : CpuProgram} {s0 s : St} {base : BitVec 64} {xs : List (BitVec 64)}
    (hr0 : s0.status = .Running) (hc : CodeAt s0.mem base code)
    (hpc : s.pc = base + BitVec.ofNat 64 (4 * 7)) (h0 : s.regs.regs 0#5 = xs.sum) (f : Frame s0 s) :
    StepReaches prog (Post s0 xs) s := by
  refine exec1 (f.mem ▸ hc) 7 rfl d7 (by simp) (f.status.trans hr0) hpc (.here ?_)
  rw [e7]
  exact ⟨f.gpr 30#5 (by decide), h0, { f with }⟩

theorem sum_take_succ (xs : List (BitVec 64)) (i : Nat) (h : i < xs.length) :
    (xs.take (i + 1)).sum = (xs.take i).sum + xs[i] := by
  rw [List.take_succ_eq_append_getElem h, List.sum_append]; simp

/-- One iteration, from the loop head to just after the back branch. -/
theorem body {prog : CpuProgram} {s0 : St} {base p : BitVec 64} {xs : List (BitVec 64)}
    (hr0 : s0.status = .Running) (hc : CodeAt s0.mem base code) (ha : ArrayAt s0.mem p xs)
    (hn : xs.length < 2 ^ 64) (i : Nat) (s : St) (hi : i < xs.length) (inv : Inv s0 base p xs i s)
    (kNext : i + 1 < xs.length → ∀ s', Inv s0 base p xs (i + 1) s' → StepReaches prog (Post s0 xs) s') :
    StepReaches prog (Post s0 xs) s := by
  obtain ⟨hrd, hval⟩ := ha i xs[i] (List.getElem?_eq_getElem hi)
  have hst := inv.frame.status.trans hr0
  have hm := inv.frame.mem
  have hc' : CodeAt s.mem base code := hm ▸ hc
  rw [← hm] at hrd hval
  refine exec1 hc' 3 rfl d3 (by simp) hst inv.pc ?_
  rw [e3 _ (by rw [inv.x2]; exact hrd)]
  refine exec1 hc' 4 rfl d4 (by simp) hst (by simp [inv.pc, BitVec.add_assoc]) ?_
  rw [e4]
  refine exec1 hc' 5 rfl d5 (by simp) hst (by simp [inv.pc, BitVec.add_assoc]) ?_
  rw [e5]
  refine exec1 hc' 6 rfl d6 (by simp) hst (by simp [inv.pc, BitVec.add_assoc]) ?_
  rw [e6]
  have hcnt : BitVec.ofNat 64 (xs.length - i) - 1#64 = BitVec.ofNat 64 (xs.length - (i + 1)) := by
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_sub]; omega
  have hptr : p + BitVec.ofNat 64 (8 * i) + 8#64 = p + BitVec.ofNat 64 (8 * (i + 1)) := by
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_add]; omega
  have hsum : (xs.take i).sum + s.mem.read64 (p + BitVec.ofNat 64 (8 * i)) = (xs.take (i + 1)).sum := by
    rw [hval, sum_take_succ xs i hi]
  by_cases hl : i + 1 < xs.length
  · refine kNext hl _ ⟨?_, ?_, ?_, ?_, ?_⟩
    · have hne : (BitVec.ofNat 64 (xs.length - (i + 1)) == 0#64) = false := by
        simp [← BitVec.toNat_inj]; omega
      simp [RegFile.write, subs_z, inv.x1, hcnt, hne, inv.pc, BitVec.add_assoc]
    · simp [RegFile.write, inv.x0, inv.x2, hsum]
    · simp [RegFile.write, inv.x1, hcnt]
    · simp [RegFile.write, inv.x2, hptr]
    · exact { inv.frame with
        gpr := fun r hr => by
          rw [← inv.frame.gpr r hr]
          have h0 : r ≠ 0#5 := by rintro rfl; simp at hr
          have h1 : r ≠ 1#5 := by rintro rfl; simp at hr
          have h2 : r ≠ 2#5 := by rintro rfl; simp at hr
          have h3 : r ≠ 3#5 := by rintro rfl; simp at hr
          simp [RegFile.write, h0, h1, h2, h3] }
  · have hlast : xs.length = i + 1 := by omega
    refine ret_post hr0 hc ?_ ?_ ?_
    · have hz : (BitVec.ofNat 64 (xs.length - (i + 1)) == 0#64) = true := by simp [hlast]
      simp [RegFile.write, subs_z, inv.x1, hcnt, hz, inv.pc, BitVec.add_assoc]
    · simp [RegFile.write, inv.x0, inv.x2, hsum]
      rw [← hlast, List.take_length]
    · exact { inv.frame with
        gpr := fun r hr => by
          rw [← inv.frame.gpr r hr]
          have h0 : r ≠ 0#5 := by rintro rfl; simp at hr
          have h1 : r ≠ 1#5 := by rintro rfl; simp at hr
          have h2 : r ≠ 2#5 := by rintro rfl; simp at hr
          have h3 : r ≠ 3#5 := by rintro rfl; simp at hr
          simp [RegFile.write, h0, h1, h2, h3] }

theorem loop {prog : CpuProgram} {s0 : St} {base p : BitVec 64} {xs : List (BitVec 64)}
    (hr0 : s0.status = .Running) (hc : CodeAt s0.mem base code) (ha : ArrayAt s0.mem p xs)
    (hn : xs.length < 2 ^ 64) :
    ∀ (k i : Nat) (s : St), xs.length - i = k + 1 → Inv s0 base p xs i s → StepReaches prog (Post s0 xs) s := by
  intro k
  induction k with
  | zero => exact fun i s hk inv => body hr0 hc ha hn i s (by omega) inv (fun h => by omega)
  | succ k ih => exact fun i s hk inv => body hr0 hc ha hn i s (by omega) inv (fun _ s' => ih (i + 1) s' (by omega))

/-- Starting at the first word with `x0 = p`, `x1 = xs.length`, the eight words terminate (every path reaches `Post`):
return to `x30`, `x0` = wrapping sum, and nothing but `x0..x3`, the flags and the pc has changed. -/
theorem sum_correct {prog : CpuProgram} {s0 : St} {base p : BitVec 64} {xs : List (BitVec 64)}
    (hr0 : s0.status = .Running) (hpc : s0.pc = base) (hc : CodeAt s0.mem base code)
    (h0 : s0.regs.regs 0#5 = p) (h1 : s0.regs.regs 1#5 = BitVec.ofNat 64 xs.length)
    (hn : xs.length < 2 ^ 64) (ha : ArrayAt s0.mem p xs) :
    StepReaches prog (Post s0 xs) s0 := by
  refine exec1 hc 0 rfl d0 (by simp) hr0 (by simp [hpc]) ?_
  rw [e0]
  refine exec1 hc 1 rfl d1 (by simp) hr0 (by simp [hpc]) ?_
  rw [e1]
  refine exec1 hc 2 rfl d2 (by simp) hr0 (by simp [hpc, BitVec.add_assoc]) ?_
  rw [e2]
  have fr : ∀ r : BitVec 5, 4 ≤ r.toNat → r ≠ 0#5 ∧ r ≠ 2#5 := by
    intro r hr; constructor <;> (rintro rfl; simp at hr)
  cases hxs : xs.length with
  | zero =>
    have hnil : xs = [] := List.eq_nil_of_length_eq_zero hxs
    refine ret_post hr0 hc ?_ ?_ ?_
    · simp [RegFile.write, h1, hxs, hpc, BitVec.add_assoc]
    · simp [RegFile.write, hnil]
    · exact { gpr := fun r hr => by simp [RegFile.write, fr r hr], mem := rfl, sp := rfl, vregs := rfl, sve := rfl,
              fpsr := rfl, tls := rfl, dit := rfl, excl := rfl, status := rfl }
  | succ k =>
    refine loop hr0 hc ha hn k 0 _ (by omega) ⟨?_, ?_, ?_, ?_, ?_⟩
    · have hne : ¬ BitVec.ofNat 64 xs.length = 0#64 := by simp [← BitVec.toNat_inj]; omega
      simp only [RegFile.write, h1]
      simp [hne, hpc, BitVec.add_assoc]
    · simp [RegFile.write]
    · simp [RegFile.write, h1]
    · simp [RegFile.write, h0]
    · exact { gpr := fun r hr => by simp [RegFile.write, fr r hr], mem := rfl, sp := rfl, vregs := rfl, sve := rfl,
              fpsr := rfl, tls := rfl, dit := rfl, excl := rfl, status := rfl }

end Feas.Sum
