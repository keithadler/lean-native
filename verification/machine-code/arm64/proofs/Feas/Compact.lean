import Feas.SveOps

/-! # Proof 2 (feasibility specimen, not a product kernel): SVE compaction `filter (t < ·)` on `u32`

Words produced by `clang` from `compact_u32.s`. The theorem holds for every architectural vector length (128..2048 bits). -/

set_option linter.unusedSimpArgs false
set_option linter.deprecated false

namespace Feas.Compact
open Arm64 AsmCore Arm64.Sve.Arith
open Arm64.Sve hiding decode

def code : List (BitVec 32) :=
  [0xd2800004#32, 0xd2800005#32, 0x05a03863#32, 0x25a21c80#32, 0x54000120#32, 0xa5444020#32, 0x24830011#32,
   0x05a18401#32, 0xe5454001#32, 0x25ac8825#32, 0x04b0e3e4#32, 0x25a21c80#32, 0x54ffff21#32, 0xaa0503e0#32, 0xd65f03c0#32]

theorem d0 : decode 0xd2800004#32 = some (.moveWide .W64 .MOVZ (.gpr 4#5) 0 0) := by decide +kernel
theorem d1 : decode 0xd2800005#32 = some (.moveWide .W64 .MOVZ (.gpr 5#5) 0 0) := by decide +kernel
theorem d2 : decode 0x05a03863#32 = some (.sve (.dupGpr .S32 3#5 3#5)) := by decide +kernel
theorem d3 : decode 0x25a21c80#32 = some (.sve (.whileCmp .S32 .lo true 4#5 2#5 0#4)) := by decide +kernel
theorem d4 : decode 0x54000120#32 = some (.bCond .EQ 36#64) := by decide +kernel
theorem d5 : decode 0xa5444020#32 = some (.sve (.ld1Reg .normal .S32 .S32 false 0#3 1#5 4#5 0#5)) := by decide +kernel
theorem d6 : decode 0x24830011#32 = some (.sve (.intCmpVec .S32 .hi 0#3 0#5 3#5 1#4)) := by decide +kernel
theorem d7 : decode 0x05a18401#32 = some (.sve (.compact false 1#3 0#5 1#5)) := by decide +kernel
theorem d8 : decode 0xe5454001#32 = some (.sve (.st1Reg false .S32 .S32 0#3 0#5 5#5 1#5)) := by decide +kernel
theorem d9 : decode 0x25ac8825#32 = some (.sve (.incDecPScalar .S32 .wrap false false 1#4 5#5)) := by decide +kernel
theorem d10 : decode 0x04b0e3e4#32 = some (.sve (.incDecScalar .S32 .wrap false false 4#5 31#5 0#4)) := by decide +kernel
theorem d12 : decode 0x54ffff21#32 = some (.bCond .NE (-28#64)) := by decide +kernel
theorem d13 : decode 0xaa0503e0#32 = some (.logicalShift .W64 .ORR (.gpr 0#5) .xzr (.gpr 5#5) .LSL 0) := by decide +kernel
theorem d14 : decode 0xd65f03c0#32 = some (.ret (.gpr 30#5)) := by decide +kernel

/-- Everything but `x0 x4 x5`, `z0 z1 z3`, `p0 p1`, the flags, the pc and memory is kept
(so in particular all AAPCS64 callee-saved registers, `x18`, `x30` and `sp`). -/
structure Frame (s0 s : St) : Prop where
  gpr : ∀ r : BitVec 5, r ≠ 0#5 → r ≠ 4#5 → r ≠ 5#5 → s.regs.regs r = s0.regs.regs r
  v : ∀ r : BitVec 5, r ≠ 0#5 → r ≠ 1#5 → r ≠ 3#5 → s.vregs.regs r = s0.vregs.regs r
  zHigh : ∀ r : BitVec 5, r ≠ 0#5 → r ≠ 1#5 → r ≠ 3#5 → s.sve.zHigh.regs r = s0.sve.zHigh.regs r
  p : ∀ r : BitVec 4, r ≠ 0#4 → r ≠ 1#4 → s.sve.pregs.regs r = s0.sve.pregs.regs r
  vl : s.sve.vlLen = s0.sve.vlLen
  ffr : s.sve.ffr = s0.sve.ffr
  sp : s.sp = s0.sp
  fpsr : s.fpsr = s0.fpsr
  tls : s.tpidrEl0 = s0.tpidrEl0
  dit : s.dit = s0.dit
  excl : s.exclFails = s0.exclFails
  status : s.status = s0.status

section
variable {s0 s : St} (f : Frame s0 s)
include f
theorem Frame.z (r : BitVec 5) (x : BitVec 2048) (hr : r = 0#5 ∨ r = 1#5 ∨ r = 3#5) :
    Frame s0 (s.writeZReg r x).advancePC :=
  { f with
    v := fun q h0 h1 h3 => by
      have : q ≠ r := by rintro rfl; simp_all
      exact ((writeZ_lo s r q x).trans (if_neg this)).trans (f.v q h0 h1 h3)
    zHigh := fun q h0 h1 h3 => by
      have : q ≠ r := by rintro rfl; simp_all
      exact ((writeZ_hi s r q x).trans (if_neg this)).trans (f.zHigh q h0 h1 h3) }
theorem Frame.pr (r : BitVec 4) (x : BitVec 256) (hr : r = 0#4 ∨ r = 1#4) : Frame s0 (s.writePReg r x) :=
  { f with
    p := fun q h0 h1 => by
      have : q ≠ r := by rintro rfl; simp_all
      exact ((writeP_reg s r q x).trans (if_neg this)).trans (f.p q h0 h1) }
theorem Frame.ps (x : PState) : Frame s0 (s.setPState x) := { f with }
theorem Frame.pc (x : BitVec 64) : Frame s0 { s with pc := x } := { f with }
theorem Frame.mem (x : Mem) : Frame s0 (s.setMem x) := { f with }
theorem Frame.x (r : BitVec 5) (x pc : BitVec 64) (hr : r = 0#5 ∨ r = 4#5 ∨ r = 5#5) :
    Frame s0 { s with regs := s.regs.write r x, pc := pc } :=
  { f with
    gpr := fun q h0 h4 h5 => by
      have : q ≠ r := by rintro rfl; simp_all
      exact (if_neg this).trans (f.gpr q h0 h4 h5) }
end

/-- Keep predicate: strictly above the threshold, unsigned. -/
abbrev keep (t x : BitVec 32) : Bool := decide (t < x)

/-- Caller's obligations. -/
structure Pre (s0 : St) (base dst src : BitVec 64) (xs : List (BitVec 32)) (t : BitVec 32) : Prop where
  run : s0.status = .Running
  pc : s0.pc = base
  code : CodeAt s0.mem base code
  x0 : s0.regs.regs 0#5 = dst
  x1 : s0.regs.regs 1#5 = src
  x2 : s0.regs.regs 2#5 = BitVec.ofNat 64 xs.length
  w3 : (s0.regs.regs 3#5).setWidth 32 = t
  len : 4 * xs.length + 1024 ≤ 2 ^ 64
  input : Words s0.mem src xs
  room : ∀ j, j < 4 * xs.length → ((s0.mem.perm (dst + BitVec.ofNat 64 j)).w && !(s0.mem.perm (dst + BitVec.ofNat 64 j)).x) = true
  disj : ∀ j k, j < 4 * xs.length → k < 4 * xs.length → src + BitVec.ofNat 64 j ≠ dst + BitVec.ofNat 64 k

/-- Memory after the run (or part of it): permissions kept, bytes outside `dst[0, 4n)` kept. -/
structure MemFrame (s0 s : St) (dst : BitVec 64) (n : Nat) : Prop where
  perm : ∀ a, s.mem.perm a = s0.mem.perm a
  out : ∀ a, (∀ j, j < 4 * n → a ≠ dst + BitVec.ofNat 64 j) → s.mem.cells a = s0.mem.cells a

/-- What the caller gets. -/
structure Post (s0 : St) (dst : BitVec 64) (xs : List (BitVec 32)) (t : BitVec 32) (s : St) : Prop where
  ret : s.pc = s0.regs.regs 30#5
  count : s.regs.regs 0#5 = BitVec.ofNat 64 (xs.filter (keep t)).length
  out : ∀ j x, (xs.filter (keep t))[j]? = some x → s.mem.read32 (dst + BitVec.ofNat 64 (4 * j)) = x
  mem : MemFrame s0 s dst xs.length
  frame : Frame s0 s

/-- Loop head: `i < n` elements consumed. -/
structure Inv (s0 : St) (base dst src : BitVec 64) (xs : List (BitVec 32)) (t : BitVec 32) (i : Nat) (s : St) : Prop where
  lt : i < xs.length
  pc : s.pc = base + BitVec.ofNat 64 (4 * 5)
  x0 : s.regs.regs 0#5 = dst
  x4 : s.regs.regs 4#5 = BitVec.ofNat 64 i
  x5 : s.regs.regs 5#5 = BitVec.ofNat 64 ((xs.take i).filter (keep t)).length
  p0 : ∀ e, e < lanesS s0.sve → act (s.readPReg 0#4) e = decide (i + e < xs.length)
  z3 : ∀ e, e < lanesS s0.sve → lane (s.readZReg 3#5) e = t.zeroExtend 64
  out : ∀ j x, ((xs.take i).filter (keep t))[j]? = some x → s.mem.read32 (dst + BitVec.ofNat 64 (4 * j)) = x
  mem : MemFrame s0 s dst xs.length
  frame : Frame s0 s

theorem pc_next {b p : BitVec 64} {k : Nat} (h : p = b + BitVec.ofNat 64 (4 * k)) :
    p + 4#64 = b + BitVec.ofNat 64 (4 * (k + 1)) := by rw [h]; exact add_ofNat b (4 * k) 4

theorem lanes_vl {a b : SveState} (h : a.vlLen = b.vlLen) : lanesS a = lanesS b := by rw [lanesS_eq, lanesS_eq, h]

theorem codeOf {s0 s : St} {base dst src : BitVec 64} {xs : List (BitVec 32)} {t : BitVec 32} (pre : Pre s0 base dst src xs t) (m : MemFrame s0 s dst xs.length) :
    CodeAt s.mem base code :=
  pre.code.keep m.perm fun a hx => m.out a fun j hj h => by
    have := pre.room j hj; rw [← h, hx] at this; simp at this

theorem wordsOf {s0 s : St} {base dst src : BitVec 64} {xs : List (BitVec 32)} {t : BitVec 32} (pre : Pre s0 base dst src xs t) (m : MemFrame s0 s dst xs.length) :
    Words s.mem src xs := by
  intro j x hx
  have hj : j < xs.length := (List.getElem?_eq_some_iff.mp hx).1
  obtain ⟨h1, h2⟩ := pre.input j x hx
  rw [canRead_iff] at h1
  refine ⟨by rw [canRead_iff]; intro i hi; rw [m.perm]; exact h1 i hi, ?_⟩
  rw [read32_congr (fun i hi => m.out _ fun k hk => ?_), h2]
  rw [add_ofNat]; exact pre.disj _ _ (by omega) hk

/-- `mov x0, x5; ret`. -/
theorem finish {prog : CpuProgram} {s0 s : St} {base dst src : BitVec 64} {xs : List (BitVec 32)} {t : BitVec 32} (pre : Pre s0 base dst src xs t)
    (hpc : s.pc = base + BitVec.ofNat 64 (4 * 13))
    (h5 : s.regs.regs 5#5 = BitVec.ofNat 64 (xs.filter (keep t)).length)
    (ho : ∀ j x, (xs.filter (keep t))[j]? = some x → s.mem.read32 (dst + BitVec.ofNat 64 (4 * j)) = x)
    (hm : MemFrame s0 s dst xs.length) (hf : Frame s0 s) : StepReaches prog (Post s0 dst xs t) s := by
  have hc := codeOf pre hm
  have hst := hf.status.trans pre.run
  refine exec1 hc 13 rfl d13 (by simp) hst hpc ?_
  have e : execInstPure (.logicalShift .W64 .ORR (.gpr 0#5) .xzr (.gpr 5#5) .LSL 0) s =
      { s with regs := s.regs.write 0#5 (s.regs.regs 5#5), pc := s.pc + 4#64 } := by
    simp [execInstPure, evalLogical, shiftVal, shift64, CpuState.readReg, CpuState.readReg64, CpuState.writeReg,
      CpuState.writeReg64, CpuState.advancePC, RegFile.read]
  rw [e]
  have hf' := hf.x 0#5 (s.regs.regs 5#5) (s.pc + 4#64) (.inl rfl)
  refine exec1 (s := { s with regs := s.regs.write 0#5 (s.regs.regs 5#5), pc := s.pc + 4#64 })
    hc 14 rfl d14 (by simp) hst (pc_next hpc) (.here ?_)
  exact { ret := hf'.gpr 30#5 (by decide) (by decide) (by decide), count := h5, out := ho, mem := ⟨hm.perm, hm.out⟩,
          frame := hf'.pc _ }

/-- `whilelo` then a flag test: the predicate for position `i`, and `Z` iff nothing is left. -/
theorem while_facts (sve : SveState) (n i : Nat) (hn : 4 * n + 1024 ≤ 2 ^ 64) (hi : i ≤ n + 64) :
    (∀ e, e < lanesS sve → act (evalWhileBits .S32 .lo (BitVec.ofNat 64 i) (BitVec.ofNat 64 n) (lanesS sve)) e =
      decide (i + e < n)) ∧
    ((predTestPState sve.pMask (evalWhileBits .S32 .lo (BitVec.ofNat 64 i) (BitVec.ofNat 64 n) (lanesS sve))
      (lanesS sve) 4).z = decide (n ≤ i)) := by
  have hw : ∀ e, e < lanesS sve → act (evalWhileBits .S32 .lo (BitVec.ofNat 64 i) (BitVec.ofNat 64 n) (lanesS sve)) e =
      decide (i + e < n) := fun e he => whilelo_act i n _ (lanesS_le sve) (by omega) (by omega) e he
  refine ⟨hw, ?_⟩
  have hz := predTest_z sve.pMask (evalWhileBits .S32 .lo (BitVec.ofNat 64 i) (BitVec.ofNat 64 n) (lanesS sve)) (lanesS sve)
  rw [Bool.eq_iff_iff, hz, decide_eq_true_eq]
  constructor
  · intro h
    have := h 0 (lanesS_pos sve)
    rw [act_pMask _ _ (lanesS_pos sve), hw 0 (lanesS_pos sve)] at this
    simp at this; omega
  · intro h j hj
    rw [hw j hj]; simp; omega

/-- One iteration, from the loop head through the back branch. -/
theorem body {prog : CpuProgram} {s0 : St} {base dst src : BitVec 64} {xs : List (BitVec 32)} {t : BitVec 32} (pre : Pre s0 base dst src xs t) (i : Nat) (s : St)
    (inv : Inv s0 base dst src xs t i s)
    (next : ∀ s', Inv s0 base dst src xs t (i + lanesS s0.sve) s' → StepReaches prog (Post s0 dst xs t) s') :
    StepReaches prog (Post s0 dst xs t) s := by
  have hL := lanesS_le s0.sve
  have hLp := lanesS_pos s0.sve
  have hlt := inv.lt
  have hlen := pre.len
  have hst := inv.frame.status.trans pre.run
  have hc := codeOf pre inv.mem
  have hL0 : lanesS s.sve = lanesS s0.sve := lanes_vl inv.frame.vl
  have ip0 := inv.p0
  have iz3 := inv.z3
  have ix5 := inv.x5
  have iout := inv.out
  generalize hLd : lanesS s0.sve = L at *
  -- ld1w
  obtain ⟨v0, he0, hv0⟩ := x_ld1 s src xs i ((inv.frame.gpr 1#5 (by decide) (by decide) (by decide)).trans pre.x1) inv.x4
    (wordsOf pre inv.mem) (by rw [hL0]; exact ip0)
  rw [hL0] at hv0
  refine exec1 hc 5 rfl d5 (by simp) hst inv.pc ?_
  rw [he0]
  have f1 := inv.frame.z 0#5 v0 (.inl rfl)
  have pc1 := pc_next inv.pc
  have z01 : ∀ e, e < L → lane ((s.writeZReg 0#5 v0).advancePC.readZReg 0#5) e = elt xs (i + e) := fun e he => by
    show lane ((s.writeZReg 0#5 v0).readZReg 0#5) e = _
    rw [readZ_writeZ_same, lane_and_zMask _ _ _ (by rw [hL0]; exact he), hv0 e he]
  have z31 : (s.writeZReg 0#5 v0).advancePC.readZReg 3#5 = s.readZReg 3#5 := readZ_writeZ_ne s _ _ _ (by decide)
  have p01 : (s.writeZReg 0#5 v0).advancePC.readPReg 0#4 = s.readPReg 0#4 := rfl
  obtain ⟨s1, hs1⟩ : ∃ s1, s1 = (s.writeZReg 0#5 v0).advancePC := ⟨_, rfl⟩
  have r1 : s1.regs = s.regs := by rw [hs1]; rfl
  have m1 : s1.mem = s.mem := by rw [hs1]; rfl
  replace pc1 : s1.pc = base + BitVec.ofNat 64 (4 * 6) := by rw [hs1]; exact pc1
  rw [← hs1] at f1 z01 z31 p01 ⊢
  -- cmphi
  have hL1 : lanesS s1.sve = L := (lanes_vl f1.vl).trans hLd
  obtain ⟨c, ps, he1, hv1⟩ := x_cmphi s1
  rw [hL1] at hv1
  refine exec1 (m1 ▸ hc) 6 rfl d6 (by simp) (f1.status.trans pre.run) pc1 ?_
  rw [he1]
  have f2 := ((f1.pr 1#4 c (.inr rfl)).ps ps).pc (s1.pc + 4#64)
  obtain ⟨s2, hs2⟩ : ∃ s2, s2 = ((s1.writePReg 1#4 c).setPState ps).advancePC := ⟨_, rfl⟩
  have pc2 : s2.pc = base + BitVec.ofNat 64 (4 * 7) := by rw [hs2]; exact pc_next pc1
  have r2 : s2.regs = s.regs := by rw [hs2]; exact r1
  have m2 : s2.mem = s.mem := by rw [hs2]; exact m1
  have z02 : s2.readZReg 0#5 = s1.readZReg 0#5 := by rw [hs2]; rfl
  have z32 : s2.readZReg 3#5 = s.readZReg 3#5 := by rw [hs2]; exact z31
  have p02 : s2.readPReg 0#4 = s.readPReg 0#4 := by
    rw [hs2]; exact (readP_writeP_ne s1 1#4 0#4 c (by decide)).trans p01
  have p12 : ∀ e, e < L → act (s2.readPReg 1#4) e = (xs[i + e]?).any (keep t) := fun e he => by
    rw [hs2]; show act ((s1.writePReg 1#4 c).readPReg 1#4) e = _
    rw [readP_writeP_same, act_and_pMask _ _ _ (by rw [hL1]; exact he), hv1 e he, p01, ip0 e he, z31, iz3 e he, z01 e he]
    by_cases h : i + e < xs.length
    · have h1 := t.isLt
      have h2 := xs[i + e].isLt
      simp [h, elt, keep, BitVec.lt_def]; omega
    · simp [h]
  rw [show ((s1.writePReg 1#4 c).setPState ps).advancePC = s2 from hs2.symm]
  replace f2 : Frame s0 s2 := by rw [hs2]; exact f2
  -- compact
  have hL2 : lanesS s2.sve = L := (lanes_vl f2.vl).trans hLd
  obtain ⟨v1, he2, hv2⟩ := x_compact s2 (keep t) xs i (by rw [hL2, z02]; exact z01) (by rw [hL2]; exact p12)
  rw [hL2] at hv2
  refine exec1 (m2 ▸ hc) 7 rfl d7 (by simp) (f2.status.trans pre.run) pc2 ?_
  rw [he2]
  have f3 := f2.z 1#5 v1 (.inr (.inl rfl))
  obtain ⟨s3, hs3⟩ : ∃ s3, s3 = (s2.writeZReg 1#5 v1).advancePC := ⟨_, rfl⟩
  rw [← hs3] at f3 ⊢
  have pc3 : s3.pc = base + BitVec.ofNat 64 (4 * 8) := by rw [hs3]; exact pc_next pc2
  have r3 : s3.regs = s.regs := by rw [hs3]; exact r2
  have m3 : s3.mem = s.mem := by rw [hs3]; exact m2
  have p03 : s3.readPReg 0#4 = s.readPReg 0#4 := by rw [hs3]; exact p02
  have p13 : s3.readPReg 1#4 = s2.readPReg 1#4 := by rw [hs3]; rfl
  have z33 : s3.readZReg 3#5 = s.readZReg 3#5 := by
    rw [hs3]; exact (readZ_writeZ_ne s2 1#5 3#5 v1 (by decide)).trans z32
  have z13 : ∀ e, e < L → lane (s3.readZReg 1#5) e = (((kept (keep t) xs i L)[e]?).getD 0#32).zeroExtend 64 := fun e he => by
    rw [hs3]; show lane ((s2.writeZReg 1#5 v1).readZReg 1#5) e = _
    rw [readZ_writeZ_same, lane_and_zMask _ _ _ (by rw [hL2]; exact he), hv2 e (by omega)]
  -- st1w
  have hL3 : lanesS s3.sve = L := (lanes_vl f3.vl).trans hLd
  have hci : ((xs.take i).filter (keep t)).length ≤ i :=
    Nat.le_trans (List.length_filter_le _ _) (by rw [List.length_take]; omega)
  generalize hcd : ((xs.take i).filter (keep t)).length = cnt at *
  have he3 := x_st1 s3 dst cnt (min L (xs.length - i)) (fun e => ((kept (keep t) xs i L)[e]?).getD 0#32)
    (by rw [hL3]; omega) (by rw [r3]; exact inv.x0) (by rw [r3]; exact ix5)
    (by rw [hL3, p03]; intro e he; rw [ip0 e he]; congr 1; apply propext; omega)
    (by rw [hL3]; exact z13)
    (by
      intro e he; rw [canWrite_iff]; intro j hj
      rw [m3, inv.mem.perm, add_ofNat, add_ofNat]; exact pre.room _ (by omega))
  refine exec1 (m3 ▸ hc) 8 rfl d8 (by simp) (f3.status.trans pre.run) pc3 ?_
  rw [he3]
  generalize hmd : wr s3.mem (dst + BitVec.ofNat 64 (4 * cnt)) (fun e => ((kept (keep t) xs i L)[e]?).getD 0#32)
    (min L (xs.length - i)) = m4
  have hk : kept (keep t) xs i L = ((xs.drop i).take L).filter (keep t) := rfl
  have hkl : (kept (keep t) xs i L).length ≤ min L (xs.length - i) :=
    Nat.le_trans (List.length_filter_le _ _) (by rw [List.length_take, List.length_drop]; omega)
  have hsplit : (xs.take (i + L)).filter (keep t) = (xs.take i).filter (keep t) ++ kept (keep t) xs i L := by
    rw [hk, ← List.filter_append, List.take_add]
  have mf4 : ∀ a, m4.perm a = s0.mem.perm a := fun a => by rw [← hmd, wr_perm, m3, inv.mem.perm]
  have mo4 : ∀ a, (∀ j, j < 4 * xs.length → a ≠ dst + BitVec.ofNat 64 j) → m4.cells a = s0.mem.cells a := fun a ha => by
    rw [← hmd, wr_out _ _ _ _ _ (fun j hj => by rw [add_ofNat]; exact ha _ (by omega)), m3]
    exact inv.mem.out a ha
  have out4 : ∀ j x, ((xs.take (i + L)).filter (keep t))[j]? = some x → m4.read32 (dst + BitVec.ofNat 64 (4 * j)) = x := by
    intro j x hx
    rw [hsplit] at hx
    by_cases hj : j < cnt
    · rw [List.getElem?_append_left (by rw [hcd]; exact hj)] at hx
      rw [← iout j x hx, ← hmd, m3]
      refine read32_congr fun a ha => wr_out _ _ _ _ _ fun b hb => ?_
      rw [add_ofNat, add_ofNat, Ne, add_inj dst (by omega) (by omega)]; omega
    · rw [List.getElem?_append_right (by omega), hcd] at hx
      have hjl := (List.getElem?_eq_some_iff.mp hx).1
      have := wr_read s3.mem (dst + BitVec.ofNat 64 (4 * cnt)) (fun e => ((kept (keep t) xs i L)[e]?).getD 0#32)
        (min L (xs.length - i)) (by omega) (j - cnt) (by omega)
      rw [hmd, add_ofNat, show 4 * cnt + 4 * (j - cnt) = 4 * j by omega] at this
      rw [this]; simp only [hx]; rfl
  have f4 := (f3.mem m4).pc (s3.pc + 4#64)
  obtain ⟨s4, hs4⟩ : ∃ s4, s4 = (s3.setMem m4).advancePC := ⟨_, rfl⟩
  rw [← hs4]
  replace f4 : Frame s0 s4 := by rw [hs4]; exact f4
  have pc4 : s4.pc = base + BitVec.ofNat 64 (4 * 9) := by rw [hs4]; exact pc_next pc3
  have r4 : s4.regs = s.regs := by rw [hs4]; exact r3
  have m4' : s4.mem = m4 := by rw [hs4]; rfl
  have p14 : s4.readPReg 1#4 = s2.readPReg 1#4 := by rw [hs4]; exact p13
  have z34 : s4.readZReg 3#5 = s.readZReg 3#5 := by rw [hs4]; exact z33
  have mem4 : MemFrame s0 s4 dst xs.length := ⟨by rw [m4']; exact mf4, by rw [m4']; exact mo4⟩
  have hc4 := codeOf pre mem4
  have hst4 := f4.status.trans pre.run
  have hL4 : lanesS s4.sve = L := (lanes_vl f4.vl).trans hLd
  -- incp
  refine exec1 hc4 9 rfl d9 (by simp) hst4 pc4 ?_
  have hcount : s4.regs.regs 5#5 + BitVec.ofNat 64 (countActivePred (s4.readPReg 1#4) (lanesS s4.sve) 4) =
      BitVec.ofNat 64 ((xs.take (i + L)).filter (keep t)).length := by
    rw [hL4, p14, count_kept _ (keep t) xs i L p12, r4, ix5, hsplit, List.length_append, hcd, BitVec.ofNat_add]
  rw [x_incp, hcount]
  have f5 := f4.x 5#5 (BitVec.ofNat 64 ((xs.take (i + L)).filter (keep t)).length) (s4.pc + 4#64) (.inr (.inr rfl))
  obtain ⟨s5, hs5⟩ : ∃ s5 : St, s5 = { s4 with
    regs := s4.regs.write 5#5 (BitVec.ofNat 64 ((xs.take (i + L)).filter (keep t)).length), pc := s4.pc + 4#64 } := ⟨_, rfl⟩
  rw [← hs5] at f5 ⊢
  have pc5 : s5.pc = base + BitVec.ofNat 64 (4 * 10) := by rw [hs5]; exact pc_next pc4
  have x45 : s5.regs.regs 4#5 = BitVec.ofNat 64 i := by rw [hs5]; show s4.regs.regs 4#5 = _; rw [r4]; exact inv.x4
  have x05 : s5.regs.regs 0#5 = dst := by rw [hs5]; show s4.regs.regs 0#5 = _; rw [r4]; exact inv.x0
  have x55 : s5.regs.regs 5#5 = BitVec.ofNat 64 ((xs.take (i + L)).filter (keep t)).length := by rw [hs5]; rfl
  have m5 : s5.mem = m4 := by rw [hs5]; exact m4'
  have z35 : s5.readZReg 3#5 = s.readZReg 3#5 := by rw [hs5]; exact z34
  have hL5 : lanesS s5.sve = L := (lanes_vl f5.vl).trans hLd
  -- incw
  refine exec1 (by rw [m5, ← m4']; exact hc4) 10 rfl d10 (by simp) (f5.status.trans pre.run) pc5 ?_
  have hinc : s5.regs.regs 4#5 + BitVec.ofNat 64 (lanesS s5.sve * 1) = BitVec.ofNat 64 (i + L) := by
    rw [hL5, x45, Nat.mul_one, BitVec.ofNat_add]
  rw [x_incw, hinc]
  have f6 := f5.x 4#5 (BitVec.ofNat 64 (i + L)) (s5.pc + 4#64) (.inr (.inl rfl))
  obtain ⟨s6, hs6⟩ : ∃ s6 : St, s6 = { s5 with regs := s5.regs.write 4#5 (BitVec.ofNat 64 (i + L)), pc := s5.pc + 4#64 } :=
    ⟨_, rfl⟩
  rw [← hs6] at f6 ⊢
  have pc6 : s6.pc = base + BitVec.ofNat 64 (4 * 11) := by rw [hs6]; exact pc_next pc5
  have x46 : s6.regs.regs 4#5 = BitVec.ofNat 64 (i + L) := by rw [hs6]; rfl
  have x06 : s6.regs.regs 0#5 = dst := by rw [hs6]; exact x05
  have x56 : s6.regs.regs 5#5 = BitVec.ofNat 64 ((xs.take (i + L)).filter (keep t)).length := by rw [hs6]; exact x55
  have x26 : s6.regs.regs 2#5 = BitVec.ofNat 64 xs.length := (f6.gpr 2#5 (by decide) (by decide) (by decide)).trans pre.x2
  have m6 : s6.mem = m4 := by rw [hs6]; exact m5
  have z36 : s6.readZReg 3#5 = s.readZReg 3#5 := by rw [hs6]; exact z35
  have hL6 : lanesS s6.sve = L := (lanes_vl f6.vl).trans hLd
  -- whilelo
  refine exec1 (by rw [m6, ← m4']; exact hc4) 11 rfl d3 (by simp) (f6.status.trans pre.run) pc6 ?_
  obtain ⟨hw, hz⟩ := while_facts s6.sve xs.length (i + L) hlen (by omega)
  rw [x_while, x46, x26]
  generalize hW : evalWhileBits .S32 .lo (BitVec.ofNat 64 (i + L)) (BitVec.ofNat 64 xs.length) (lanesS s6.sve) = W at *
  generalize hP : predTestPState s6.sve.pMask W (lanesS s6.sve) 4 = P at *
  have f7 := ((f6.ps P).pr 0#4 W (.inl rfl)).pc (s6.pc + 4#64)
  obtain ⟨s7, hs7⟩ : ∃ s7, s7 = ((s6.setPState P).writePReg 0#4 W).advancePC := ⟨_, rfl⟩
  rw [← hs7]
  replace f7 : Frame s0 s7 := by rw [hs7]; exact f7
  have pc7 : s7.pc = base + BitVec.ofNat 64 (4 * 12) := by rw [hs7]; exact pc_next pc6
  have m7 : s7.mem = m4 := by rw [hs7]; exact m6
  have ps7 : s7.pstate.z = decide (xs.length ≤ i + L) := by rw [hs7]; exact hz
  have r7 : s7.regs = s6.regs := by rw [hs7]; rfl
  have z37 : s7.readZReg 3#5 = s.readZReg 3#5 := by rw [hs7]; exact z36
  have p07 : ∀ e, e < L → act (s7.readPReg 0#4) e = decide (i + L + e < xs.length) := fun e he => by
    rw [hs7]; show act (((s6.setPState P).writePReg 0#4 W).readPReg 0#4) e = _
    rw [readP_writeP_same]
    exact (act_and_pMask s6.sve W e (by rw [hL6]; exact he)).trans (hw e (by rw [hL6]; exact he))
  -- b.any
  refine exec1 (by rw [m7, ← m4']; exact hc4) 12 rfl d12 (by simp) (f7.status.trans pre.run) pc7 ?_
  rw [x_bNE, ps7]
  by_cases hdone : xs.length ≤ i + L
  · have htake : xs.take (i + L) = xs := List.take_of_length_le hdone
    rw [htake] at out4 x56
    refine finish pre ?_ (by show s7.regs.regs 5#5 = _; rw [r7]; exact x56) (by show ∀ j x, _ → s7.mem.read32 _ = x; rw [m7]; exact out4)
      ⟨by show ∀ a, s7.mem.perm a = _; rw [m7]; exact mf4, by show ∀ a, _ → s7.mem.cells a = _; rw [m7]; exact mo4⟩ (f7.pc _)
    simp only [hdone, decide_true, if_true]; exact pc_next pc7
  · refine next _ ⟨by omega, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, f7.pc _⟩
    · simp only [hdone, decide_false, Bool.false_eq_true, if_false, pc7]
      rw [BitVec.add_assoc]; rfl
    · show s7.regs.regs 0#5 = _; rw [r7]; exact x06
    · show s7.regs.regs 4#5 = _; rw [r7]; exact x46
    · show s7.regs.regs 5#5 = _; rw [r7]; exact x56
    · intro e he; exact p07 e (by omega)
    · intro e he; show lane (s7.readZReg 3#5) e = _; rw [z37]; exact iz3 e (by omega)
    · show ∀ j x, _ → s7.mem.read32 _ = x; rw [m7]; exact out4
    · exact ⟨by show ∀ a, s7.mem.perm a = _; rw [m7]; exact mf4, by show ∀ a, _ → s7.mem.cells a = _; rw [m7]; exact mo4⟩

theorem loop {prog : CpuProgram} {s0 : St} {base dst src : BitVec 64} {xs : List (BitVec 32)} {t : BitVec 32} (pre : Pre s0 base dst src xs t) :
    ∀ (k i : Nat) (s : St), xs.length - i ≤ k → Inv s0 base dst src xs t i s → StepReaches prog (Post s0 dst xs t) s := by
  intro k; induction k with
  | zero => intro i s hk inv; have := inv.lt; omega
  | succ k ih =>
    intro i s hk inv
    have := lanesS_pos s0.sve
    exact body pre i s inv fun s' inv' => ih _ s' (by omega) inv'

/-- From `Pre`, the fifteen words terminate on every path with `Post`: the count in `x0`, the kept elements in order at
`dst`, no byte changed outside `dst[0, 4n)`, return to `x30`, and every register kept that `Frame` lists (all but `x0 x4 x5`,
`z0 z1 z3`, `p0 p1`, the flags and the pc). Any vector length, any contents. -/
theorem compact_correct {prog : CpuProgram} {s0 : St} {base dst src : BitVec 64} {xs : List (BitVec 32)} {t : BitVec 32} (pre : Pre s0 base dst src xs t) :
    StepReaches prog (Post s0 dst xs t) s0 := by
  have hc := pre.code
  have hst := pre.run
  have hlen := pre.len
  have f0 : Frame s0 s0 := ⟨fun _ _ _ _ => rfl, fun _ _ _ _ => rfl, fun _ _ _ _ => rfl, fun _ _ _ => rfl, rfl, rfl, rfl, rfl,
    rfl, rfl, rfl, rfl⟩
  have em : ∀ (r : BitVec 5) (s : St), r = 4#5 ∨ r = 5#5 → execInstPure (.moveWide .W64 .MOVZ (.gpr r) 0 0) s =
      { s with regs := s.regs.write r 0#64, pc := s.pc + 4#64 } := by
    rintro r s (rfl | rfl) <;> simp [execInstPure, CpuState.writeReg, CpuState.writeReg64, CpuState.advancePC]
  have pc0 : s0.pc = base + BitVec.ofNat 64 (4 * 0) := by simp [pre.pc]
  refine exec1 hc 0 rfl d0 (by simp) hst pc0 ?_
  rw [em 4#5 s0 (.inl rfl)]
  have f1 := f0.x 4#5 0#64 (s0.pc + 4#64) (.inr (.inl rfl))
  refine exec1 (s := { s0 with regs := s0.regs.write 4#5 0#64, pc := s0.pc + 4#64 }) hc 1 rfl d1 (by simp) hst (pc_next pc0) ?_
  rw [em 5#5 _ (.inr rfl)]
  have f2 := f1.x 5#5 0#64 (s0.pc + 4#64 + 4#64) (.inr (.inr rfl))
  obtain ⟨s2, hs2⟩ : ∃ s2 : St, s2 = { s0 with
    regs := (s0.regs.write 4#5 0#64).write 5#5 0#64, pc := s0.pc + 4#64 + 4#64 } := ⟨_, rfl⟩
  replace f2 : Frame s0 s2 := by rw [hs2]; exact f2
  have pc2 : s2.pc = base + BitVec.ofNat 64 (4 * 2) := by rw [hs2]; exact pc_next (pc_next pc0)
  have m2 : s2.mem = s0.mem := by rw [hs2]
  have x02 : s2.regs.regs 0#5 = dst := by rw [hs2]; exact pre.x0
  have x42 : s2.regs.regs 4#5 = BitVec.ofNat 64 0 := by rw [hs2]; rfl
  have x52 : s2.regs.regs 5#5 = BitVec.ofNat 64 0 := by rw [hs2]; rfl
  show StepReaches prog (Post s0 dst xs t) { s0 with
    regs := (s0.regs.write 4#5 0#64).write 5#5 0#64, pc := s0.pc + 4#64 + 4#64 }
  rw [← hs2]
  -- dup
  refine exec1 (m2 ▸ hc) 2 rfl d2 (by simp) (f2.status.trans hst) pc2 ?_
  rw [x_dup]
  have hL2 : lanesS s2.sve = lanesS s0.sve := lanes_vl f2.vl
  have hdup := dup_lane (lanesS s2.sve) (lanesS_le _) (s2.regs.regs 3#5)
  generalize replicateLane 32 (lanesS s2.sve) (s2.regs.regs 3#5) = v at *
  have f3 := f2.z 3#5 v (.inr (.inr rfl))
  obtain ⟨s3, hs3⟩ : ∃ s3, s3 = (s2.writeZReg 3#5 v).advancePC := ⟨_, rfl⟩
  rw [← hs3] at f3 ⊢
  have pc3 : s3.pc = base + BitVec.ofNat 64 (4 * 3) := by rw [hs3]; exact pc_next pc2
  have m3 : s3.mem = s0.mem := by rw [hs3]; exact m2
  have r3 : s3.regs = s2.regs := by rw [hs3]; rfl
  have hL3 : lanesS s3.sve = lanesS s0.sve := lanes_vl f3.vl
  have z33 : ∀ e, e < lanesS s0.sve → lane (s3.readZReg 3#5) e = t.zeroExtend 64 := fun e he => by
    rw [hs3]; show lane ((s2.writeZReg 3#5 v).readZReg 3#5) e = _
    rw [readZ_writeZ_same, lane_and_zMask _ _ _ (by rw [hL2]; exact he), hdup e (by rw [hL2]; exact he),
      f2.gpr 3#5 (by decide) (by decide) (by decide), pre.w3]
  -- whilelo
  refine exec1 (m3 ▸ hc) 3 rfl d3 (by simp) (f3.status.trans hst) pc3 ?_
  obtain ⟨hw, hz⟩ := while_facts s3.sve xs.length 0 hlen (by omega)
  rw [x_while, r3, x42, show s2.regs.regs 2#5 = BitVec.ofNat 64 xs.length from
    (f2.gpr 2#5 (by decide) (by decide) (by decide)).trans pre.x2]
  generalize hW : evalWhileBits .S32 .lo (BitVec.ofNat 64 0) (BitVec.ofNat 64 xs.length) (lanesS s3.sve) = W at *
  generalize hP : predTestPState s3.sve.pMask W (lanesS s3.sve) 4 = P at *
  have f4 := ((f3.ps P).pr 0#4 W (.inl rfl)).pc (s3.pc + 4#64)
  obtain ⟨s4, hs4⟩ : ∃ s4, s4 = ((s3.setPState P).writePReg 0#4 W).advancePC := ⟨_, rfl⟩
  rw [← hs4]
  replace f4 : Frame s0 s4 := by rw [hs4]; exact f4
  have pc4 : s4.pc = base + BitVec.ofNat 64 (4 * 4) := by rw [hs4]; exact pc_next pc3
  have m4 : s4.mem = s0.mem := by rw [hs4]; exact m3
  have r4 : s4.regs = s2.regs := by rw [hs4]; exact r3
  have ps4 : s4.pstate.z = decide (xs.length ≤ 0) := by rw [hs4]; exact hz
  have z34 : s4.readZReg 3#5 = s3.readZReg 3#5 := by rw [hs4]; rfl
  have p04 : ∀ e, e < lanesS s0.sve → act (s4.readPReg 0#4) e = decide (0 + e < xs.length) := fun e he => by
    rw [hs4]; show act (((s3.setPState P).writePReg 0#4 W).readPReg 0#4) e = _
    rw [readP_writeP_same]
    exact (act_and_pMask s3.sve W e (by rw [hL3]; exact he)).trans (hw e (by rw [hL3]; exact he))
  have mf : ∀ x, MemFrame s0 { s4 with pc := x } dst xs.length := fun x =>
    ⟨by show ∀ a, s4.mem.perm a = _; rw [m4]; exact fun _ => rfl, by show ∀ a, _ → s4.mem.cells a = _; rw [m4]; exact fun _ _ => rfl⟩
  -- b.none
  refine exec1 (m4 ▸ hc) 4 rfl d4 (by simp) (f4.status.trans hst) pc4 ?_
  rw [x_bEQ, ps4]
  by_cases hn : xs.length ≤ 0
  · have hnil : xs = [] := List.eq_nil_of_length_eq_zero (by omega)
    refine finish pre ?_ (by show s4.regs.regs 5#5 = _; rw [r4, x52, hnil]; rfl) (by rw [hnil]; simp) (mf _) (f4.pc _)
    simp only [hn, decide_true, if_true, pc4]; exact add_ofNat base _ 36
  · refine loop pre xs.length 0 _ (by omega) ⟨by omega, ?_, ?_, ?_, ?_, p04, ?_, by simp, mf _, f4.pc _⟩
    · simp only [hn, decide_false, Bool.false_eq_true, if_false]; exact pc_next pc4
    · show s4.regs.regs 0#5 = _; rw [r4]; exact x02
    · show s4.regs.regs 4#5 = _; rw [r4]; exact x42
    · show s4.regs.regs 5#5 = _; rw [r4, x52]; simp
    · intro e he; show lane (s4.readZReg 3#5) e = _; rw [z34]; exact z33 e he

end Feas.Compact
