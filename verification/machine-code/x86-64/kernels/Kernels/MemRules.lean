module

public import Kernels.VecRules
public import Kernels.Scalar

/-! Integer rules for loops over arrays of any element size: counters whose borrow is tested, and
moves to and from memory at any alignment. -/

@[expose] public section
namespace Kernels
open X86 X86.User X86.User.WpEnv X86.Insn X86.Sem
variable {s : WpEnv} {x : InstrState} {g src : Gpr}

/-! ## Counters -/

theorem borrow_nat {t p q : Nat} (hp : p < 2 * t) (hq : q < 2 * t) :
    ((!decide (t ≤ p) && decide (t ≤ q)) ||
      ((!decide (t ≤ p) || decide (t ≤ q)) && decide (t ≤ (2 * t - q + p) % (2 * t)))) =
      decide (p < q) := by
  by_cases lt : p < q
  · rw [Nat.mod_eq_of_lt (by omega)]
    by_cases h₁ : t ≤ p <;> by_cases h₂ : t ≤ q <;> by_cases h₃ : t ≤ 2 * t - q + p <;>
      simp [h₁, h₂, h₃, lt] <;> omega
  · rw [show 2 * t - q + p = p - q + 2 * t by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt (show p - q < 2 * t by omega)]
    by_cases h₁ : t ≤ p <;> by_cases h₂ : t ≤ q <;> by_cases h₃ : t ≤ p - q <;>
      simp [h₁, h₂, h₃, lt] <;> omega

theorem borrow {n : Nat} (a b : Bits (n + 1)) :
    Bits.msb ((~~~a &&& b) ||| ((~~~a ||| b) &&& (a - b))) = decide (a.toNat < b.toNat) := by
  have last (x : Bits (n + 1)) : Bits.msb x = BitVec.msb x := (BitVec.msb_eq_getLsbD_last x).symm
  have two : 2 ^ (n + 1) = 2 * 2 ^ n := by rw [Nat.pow_succ, Nat.mul_comm]
  have ha : BitVec.toNat a < 2 * 2 ^ n := two ▸ a.isLt
  have hb : BitVec.toNat b < 2 * 2 ^ n := two ▸ b.isLt
  rw [last, BitVec.msb_or, BitVec.msb_and, BitVec.msb_and, BitVec.msb_or, BitVec.msb_not]
  simp only [BitVec.msb_eq_decide, BitVec.toNat_sub, Nat.add_sub_cancel, two, Nat.zero_lt_succ,
    decide_true, Bool.true_and]
  exact borrow_nat ha hb

def subImm (g : Gpr) (w : U64) : Instr :=
  .arithmetic (.alu .sub .b64 (.inPlace (.reg (.low g) (.imm w))) .set)

section
variable {a : IntRegs} {Q : IntRegs → Contents → Prop}

theorem subImm_rule {w} (k : ∀ f, f.cf = decide ((a.gpr.get g).toNat < w.toNat) →
      f.zf = (a.gpr.get g - w == 0#64) → Q { a.set g (a.gpr.get g - w) with flags := f } x.mem) :
    s.Computes (subImm g w) a x Q := by
  rintro r _ rfl
  exact ⟨rfl, _, rfl, k _ (borrow (n := 63) ..) rfl⟩

theorem addImm_zero {w} (k : ∀ f, f.zf = (a.gpr.get g + w == 0#64) →
      Q { a.set g (a.gpr.get g + w) with flags := f } x.mem) :
    s.Computes (addImm g w) a x Q := by
  rintro r _ rfl
  exact ⟨rfl, _, rfl, k _ rfl⟩

theorem add32_rule (k : ∀ f, Q { a.set g (Bits.zext 64 (Bits.zext 32 (a.gpr.get g) +
      Bits.zext 32 (a.gpr.get src))) with flags := f } x.mem) :
    s.Computes (User.alu .add .b32 g src) a x Q := by
  rintro r _ rfl
  exact ⟨rfl, _, rfl, k _⟩
end

/-! ## Moves -/

/-- What a register holds after a write of this size. -/
def written (sz : Size) (old : U64) (v : Bits sz.bits) : U64 :=
  if sz.bits <ᵇ 32 then Bits.splice old 0 v else Bits.zext 64 v

def loadReg (sz : Size) (g : Gpr) (at_ : Address) : Instr :=
  .move (.mov sz (.reg (.low g) (.mem at_)))
def storeReg (sz : Size) (at_ : Address) (g : Gpr) : Instr :=
  .move (.mov sz (.mem at_ (.reg (.low g))))

namespace Vec
variable {a : Registers} {Q : Registers → Contents → Prop} {sz : Size} {at_ : Address} {la : U64}

theorem loadReg_rule {v : Bits sz.bits} (plain : Plain x.saved.user)
    (restarts : ∀ y : InstrState, y.saved = x.saved → y.mem = x.mem → s.Restarts y)
    (starts : ∀ r : Regs, registers r.user = a → Starts r at_ la)
    (low : la.toNat + sz.bits / 8 ≤ 2 ^ 47)
    (bytes : PointsTo s.space s.footprint x.mem .read la.toNat v.toBytes)
    (k : Q { a with int := a.int.set g (written sz (a.int.gpr.get g) v) } x.mem) :
    Computes s (loadReg sz g at_) a x Q := by
  rintro r o rfl
  refine .bind (.done rfl (.bind ?_))
  refine SPar.runs (SPar.readMem o plain (starts r rfl) low bytes)
    (fun y l => restarts y l.saved l.mem.eq) ?_
  rintro _ y l rfl
  exact .done rfl ⟨l.saved, _, rfl, l.mem.eq ▸ k⟩

theorem storeReg_rule {m : Contents} {old : List Byte} (plain : Plain x.saved.user)
    (apart : s.space.Apart) (value : Bits sz.bits)
    (from_ : Bits.zext sz.bits (a.int.gpr.get g) = value)
    (starts : ∀ r : Regs, registers r.user = a → Starts r at_ la)
    (low : la.toNat + sz.bits / 8 ≤ 2 ^ 47)
    (room : PointsTo s.space s.footprint m .write la.toNat old) (size : old.length = sz.bits / 8)
    (part : (Target.of s.space m la.toNat value.toBytes).Part m x.mem)
    (restarts : ∀ y : InstrState, y.saved = x.saved →
      (Target.of s.space m la.toNat value.toBytes).Part m y.mem → s.Restarts y)
    (k : Q a (s.space.store m la.toNat value.toBytes)) :
    Computes s (storeReg sz at_ g) a x Q := by
  rintro r o rfl
  subst value
  have mapped := Kernels.PointsTo.mapped room
  have writes := room.writes
  rw [size] at mapped writes
  refine .bind (.done rfl (.bind (.done rfl ?_)))
  refine SPar.runs (SPar.writeMem
    (G := Target.of s.space m la.toNat (Bits.zext sz.bits (r.gpr.get g)).toBytes) o plain
    (starts r rfl) low mapped writes (Target.takes apart room (by rw [size_toBytes, size])))
    (fun y l => restarts y l.saved (part.trans l.mem)) ?_
  intro _ y l done
  refine ⟨l.saved, registers r.user, rfl, ?_⟩
  rwa [(part.trans l.mem).whole (by rwa [size_toBytes])]

end Vec
end Kernels
