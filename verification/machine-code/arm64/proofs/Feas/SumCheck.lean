import Feas.Sum

/-! The hypotheses of `sum_correct` are satisfiable: a concrete two-element run. Also prints the axioms. -/

namespace Feas.Sum
open Arm64

/-- Memory holding `code` at `0x1000` (r-x) and `[5, 2^64-2]` at `0x2000` (r--). -/
def exMem : Mem := Mem.ofFn
  (fun a =>
    if a.toNat / 32 = 0x1000 / 32 then ((code[(a.toNat - 0x1000) / 4]?).getD 0 >>> (8 * (a.toNat % 4))).truncate 8
    else if a = 0x2000#64 then 5 else if a = 0x2008#64 then 0xfe
    else if 0x2008 < a.toNat ∧ a.toNat < 0x2010 then 0xff else 0)
  (fun a => if a.toNat / 32 = 0x1000 / 32 then some .rx else if a.toNat / 16 = 0x2000 / 16 then some .ro else none)

def exXs : List (BitVec 64) := [5, 0xfffffffffffffffe]

def exSt : St :=
  { pc := 0x1000, mem := exMem, sp := 0x8000, os := ()
    regs := ⟨fun r => if r = 0 then 0x2000 else if r = 1 then 2 else if r = 30 then 0x4444 else 0⟩ }

theorem exCode : CodeAt exMem 0x1000 code where
  align := by decide
  word i w h := by
    have hi : i < 8 := (List.getElem?_eq_some_iff.mp h).1
    have all : ∀ i : Fin 8, exMem.canExec (0x1000#64 + BitVec.ofNat 64 (4 * i.1)) 4 = true ∧
        some (exMem.read32 (0x1000#64 + BitVec.ofNat 64 (4 * i.1))) = code[i.1]? := by decide +kernel
    exact ⟨(all ⟨i, hi⟩).1, Option.some.inj ((all ⟨i, hi⟩).2.trans h)⟩

theorem exArray : ArrayAt exMem 0x2000 exXs := by
  intro i x h
  have hi : i < 2 := (List.getElem?_eq_some_iff.mp h).1
  have all : ∀ i : Fin 2, exMem.canRead (0x2000#64 + BitVec.ofNat 64 (8 * i.1)) 8 = true ∧
      some (exMem.read64 (0x2000#64 + BitVec.ofNat 64 (8 * i.1))) = exXs[i.1]? := by decide +kernel
  exact ⟨(all ⟨i, hi⟩).1, Option.some.inj ((all ⟨i, hi⟩).2.trans h)⟩

theorem ex_run (prog : CpuProgram) :
    StepReaches prog (fun s => s.pc = 0x4444 ∧ s.regs.regs 0#5 = 3 ∧ s.mem = exMem ∧ s.sp = 0x8000) exSt :=
  (sum_correct (s0 := exSt) (p := 0x2000) (xs := exXs) rfl rfl exCode rfl rfl (by decide) exArray).mono
    fun _ h => ⟨h.ret, h.result.trans (by decide), h.frame.mem, h.frame.sp⟩

end Feas.Sum

#print axioms Feas.Sum.sum_correct
#print axioms Feas.Sum.ex_run
