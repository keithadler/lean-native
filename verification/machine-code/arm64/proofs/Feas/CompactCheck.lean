import Feas.Compact

/-! The hypotheses of `compact_correct` are satisfiable, at two vector lengths: a concrete run. Also prints the axioms. -/

namespace Feas.Compact
open Arm64

def exXs : List (BitVec 32) := [7, 1, 9, 5, 0xffffffff, 6]

/-- `code` at `0x1000` (r-x), `exXs` at `0x2000` (r--), 24 writable bytes at `0x3000`. -/
def exMem : Mem := Mem.ofFn
  (fun a =>
    if a.toNat / 64 = 0x1000 / 64 then ((code[(a.toNat - 0x1000) / 4]?).getD 0 >>> (8 * (a.toNat % 4))).truncate 8
    else if a.toNat / 32 = 0x2000 / 32 then ((exXs[(a.toNat - 0x2000) / 4]?).getD 0 >>> (8 * (a.toNat % 4))).truncate 8
    else 0xaa)
  (fun a => if a.toNat / 64 = 0x1000 / 64 then some .rx else if a.toNat / 32 = 0x2000 / 32 then some .ro
    else if a.toNat / 8 = 0x3000 / 8 ∨ a.toNat / 8 = 0x3008 / 8 ∨ a.toNat / 8 = 0x3010 / 8 then some .rw else none)

def exSt (vl : BitVec 4) : St :=
  { pc := 0x1000, mem := exMem, sp := 0x8000, os := (), sve := SveState.ofVlLen vl
    regs := ⟨fun r => if r = 0 then 0x3000 else if r = 1 then 0x2000 else if r = 2 then 6 else if r = 3 then 5
      else if r = 30 then 0x4444 else 0⟩ }

theorem exPre (vl : BitVec 4) : Pre (exSt vl) 0x1000 0x3000 0x2000 exXs 5 where
  run := rfl
  pc := rfl
  code := {
    align := by decide
    word := fun i w h => by
      have hi : i < 15 := (List.getElem?_eq_some_iff.mp h).1
      have all : ∀ i : Fin 15, exMem.canExec (0x1000#64 + BitVec.ofNat 64 (4 * i.1)) 4 = true ∧
          some (exMem.read32 (0x1000#64 + BitVec.ofNat 64 (4 * i.1))) = code[i.1]? := by decide +kernel
      exact ⟨(all ⟨i, hi⟩).1, Option.some.inj ((all ⟨i, hi⟩).2.trans h)⟩ }
  x0 := rfl
  x1 := rfl
  x2 := rfl
  w3 := rfl
  len := by decide
  input := fun i x h => by
    have hi : i < 6 := (List.getElem?_eq_some_iff.mp h).1
    have all : ∀ i : Fin 6, exMem.canRead (0x2000#64 + BitVec.ofNat 64 (4 * i.1)) 4 = true ∧
        some (exMem.read32 (0x2000#64 + BitVec.ofNat 64 (4 * i.1))) = exXs[i.1]? := by decide +kernel
    exact ⟨(all ⟨i, hi⟩).1, Option.some.inj ((all ⟨i, hi⟩).2.trans h)⟩
  room := fun j hj => by
    have all : ∀ j : Fin 24, ((exMem.perm (0x3000#64 + BitVec.ofNat 64 j.1)).w &&
        !(exMem.perm (0x3000#64 + BitVec.ofNat 64 j.1)).x) = true := by decide +kernel
    exact all ⟨j, hj⟩
  disj := fun j k hj hk h => by
    have hj' : j < 24 := hj
    have hk' : k < 24 := hk
    have := congrArg BitVec.toNat h
    have a1 : (0x2000 : BitVec 64).toNat = 0x2000 := rfl
    have a2 : (0x3000 : BitVec 64).toNat = 0x3000 := rfl
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat, a1, a2] at this; omega

/-- At any vector length the run returns 4 and leaves `[7, 9, 2^32-1, 6]` at `dst`. -/
theorem ex_run (prog : CpuProgram) (vl : BitVec 4) :
    StepReaches prog (fun s => s.pc = 0x4444 ∧ s.regs.regs 0#5 = 4 ∧ s.mem.read32 0x3000 = 7 ∧ s.mem.read32 0x3004 = 9 ∧
      s.mem.read32 0x3008 = 0xffffffff ∧ s.mem.read32 0x300c = 6 ∧ s.sp = 0x8000) (exSt vl) :=
  (compact_correct (exPre vl)).mono fun _ h =>
    ⟨h.ret, h.count.trans (by decide), h.out 0 7 (by decide), h.out 1 9 (by decide), h.out 2 0xffffffff (by decide),
      h.out 3 6 (by decide), h.frame.sp⟩

end Feas.Compact

#print axioms Feas.Compact.compact_correct
#print axioms Feas.Compact.ex_run
