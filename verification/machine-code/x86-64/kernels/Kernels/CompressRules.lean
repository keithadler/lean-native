module

public import Kernels.MemRules
public import Kernels.Compress

/-! Rules for mask registers: compare into a mask, compress under a mask, move a mask to an integer
register, and the count and the address computation that follow. -/

@[expose] public section
namespace Kernels
open X86 X86.User X86.User.WpEnv X86.Insn X86.Sem
variable {s : WpEnv} {x : InstrState}

namespace Vec
variable {a : Registers} {Q : Registers → Contents → Prop} {dst left right src : VReg}
  {length : Length}

def Registers.setMask (a : Registers) (k : KReg) (y : Bits 64) : Registers :=
  { a with mask := a.mask.set k y }

/-- VPCMPD, VPCMPUD, VPTESTMD and the other lane sizes, without a mask of their own. -/
theorem compare_rule (avx : Avx512 s.config) {lane : Size} {predicate : IntPredicate} {k : KReg}
    (q : Q (a.setMask k (Bits.ofFlags 64 ((List.range (length.bits / lane.bits)).map fun i =>
      (i, predicate.holds ((Bits.zext length.bits (a.vec.get left)).lane lane.bits i)
        ((Bits.zext length.bits (a.vec.get right)).lane lane.bits i))))) x.mem) :
    Computes s (.simdCompare (.vpcmp predicate lane ⟨length, none, k, left, .reg right⟩)) a x Q := by
  rintro r o rfl
  refine .bind (.done (avx.enter (encoding := .evex) o nofun) (.bind (.done rfl ?_)))
  exact .done rfl ⟨rfl, _, rfl, q⟩

/-- VPCOMPRESSD and VPCOMPRESSQ to a register, with zeroing. -/
theorem compress_rule (avx : Avx512 s.config) {lane : Lane} {k : Writemask}
    (q : Q (a.setVec dst (Bits.zext 512 (compressLanes lane.bits
      ((List.range (length.bits / lane.bits)).filter (a.mask.get k.reg).bit) (0#length.bits)
      (Bits.zext length.bits (a.vec.get src))))) x.mem) :
    Computes s (.simdShuffle (.vcompress lane (.reg (.evex length (.zero k)) dst src))) a x Q := by
  rintro r o rfl
  refine .bind (.done (avx.enter (encoding := .evex) o nofun) (.bind (.done rfl (.bind (.done rfl
    (.bind (.done rfl (.done (writeVec_eq nofun (avx.wide o)) ⟨rfl, _, rfl, q⟩))))))))

/-- KMOVB to KMOVQ, to an integer register. -/
theorem kmovToGpr_rule (avx : Avx512 s.config) {size : Size} {g : Gpr} {k : KReg}
    (q : Q { a with int := a.int.set g (Bits.zext 64 (Bits.zext size.bits (a.mask.get k))) } x.mem) :
    Computes s (.opmask (.kmov size (.toGpr g k))) a x Q := by
  rintro r o rfl
  exact .bind (.done (avx.enter (encoding := .evex) o nofun) (.bind (.done rfl (.done rfl
    ⟨rfl, _, rfl, q⟩))))

end Vec

variable {a : IntRegs} {Q : IntRegs → Contents → Prop} {g src : Gpr}

theorem popcnt32_rule
    (q : ∀ f, Q { a.set g (Bits.zext 64 (Bits.ofNat 32
      (Bits.onePositions (Bits.zext 32 (a.gpr.get src))).length)) with flags := f } x.mem) :
    s.Computes (.bitOps (.popcnt .b32 g (.reg (.low src)) .set)) a x Q := by
  rintro r _ rfl
  exact ⟨rfl, _, rfl, q _⟩

/-- `base + 4 * index`. -/
def leaWords (g base index : Gpr) : Instr :=
  .move (.lea .b64 g ⟨.ds, .regs (some base) (some ⟨index, .x4⟩), 0#64, .b64⟩)

theorem leaWords_rule {base index : Gpr}
    (q : Q (a.set g (a.gpr.get base + a.gpr.get index <<< 2)) x.mem) :
    s.Computes (leaWords g base index) a x Q := by
  rintro r _ rfl
  refine ⟨rfl, (intRegs r.user).set g (Bits.zext 64 (Bits.zext 64 (Bits.zext 64 (Bits.zext 64
    (r.gpr.get base + r.gpr.get index <<< 2 + 0#64))))), rfl, ?_⟩
  have e : Bits.zext 64 (Bits.zext 64 (Bits.zext 64 (Bits.zext 64 (r.gpr.get base +
      r.gpr.get index <<< 2 + 0#64)))) = r.gpr.get base + r.gpr.get index <<< 2 := by
    simp [Bits.zext]
  exact e.symm ▸ q

end Kernels
