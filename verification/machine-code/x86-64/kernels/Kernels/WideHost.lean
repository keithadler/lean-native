module

public import X86User.Proofs.ValidHost

/-! A machine with AVX-512 that meets all that the model asks of a machine (`UserConfig.Valid`).
The model's own example, `plainHost`, has AVX2 only. -/

@[expose] public section
namespace Kernels
open X86 X86.User

/-- As `plainLeaves`, with AVX-512 F, CD, DQ, BW and VL and the three register files that they need. -/
def wideLeaves (id leaf subleaf : Nat) : CpuidResult :=
  if leaf == 7 then ⟨0#32, if subleaf == 0 then 0xD0832168#32 else 0#32, 0#32, 0#32⟩
  else if leaf == 0xD then
    if subleaf == 0 then ⟨0xE7#32, 2688#32, 2688#32, 0#32⟩
    else if subleaf == 2 then ⟨256#32, 576#32, 0#32, 0#32⟩
    else if subleaf == 5 then ⟨64#32, 1088#32, 0#32, 0#32⟩
    else if subleaf == 6 then ⟨512#32, 1152#32, 0#32, 0#32⟩
    else if subleaf == 7 then ⟨1024#32, 1664#32, 0#32, 0#32⟩ else ⟨0#32, 0#32, 0#32, 0#32⟩
  else plainLeaves .manual id leaf subleaf

def wideCpu (id : Nat) : CpuModel :=
  .asReported
    { vendor := .intel, cpuid := wideLeaves id
      result f n x := (Evidence.manual.knownResult f n x).getD 0#n
      lacksMsr _ := true, features _ := false, vmx := .absent }

def wideHost (lastCore : Nat) : Linux.Host :=
  { plainHost lastCore .manual with
    cfg :=
      { cpu j := wideCpu j.val, topology := ⟨(·.val), fun _ => 0⟩, msrScope _ := none
        ramPage page := page <ᵇ 2 ^ 40, profile := (wideCpu 0).profile .manual }
    xcr0 :=
      { x87 := true, sse := true, avx := true, bndregs := false, bndcsr := false, opmask := true
        zmmHi256 := true, hi16Zmm := true, pkru := false, tilecfg := false, tiledata := false
        apx := false } }

theorem wide_beyond {id leaf subleaf} (reg) (beyond : (wideCpu id).lastLeaf leaf < leaf) :
    (wideLeaves id leaf subleaf).get reg = 0#32 := by
  have other (x) (within : ¬(wideCpu 0).lastLeaf x < x)
      (same : (wideCpu id).lastLeaf x = (wideCpu 0).lastLeaf x) : (leaf == x) = false :=
    beq_false_of_ne fun eq => within (same ▸ eq ▸ beyond)
  rw [wideLeaves, plainLeaves, other 0 (by decide) rfl, other 1 (by decide) rfl,
    other 7 (by decide) rfl, other 0xB (by decide) rfl, other 0xD (by decide) rfl,
    other 0x80000000 (by decide) rfl, other 0x80000001 (by decide) rfl,
    other 0x80000008 (by decide) rfl]
  cases reg <;> rfl

theorem wide_valid {c} (few : c < 2 ^ 32) : (wideHost c).config.Valid .manual := by
  have wide (id) : (wideCpu id).physBits = 52 := by kernel_rfl
  have saves (id) : (wideCpu id).saveAreaFits = true := by kernel_rfl
  have ids (id) : (wideCpu id).apicId = Bits.ofNat 32 id := by kernel_rfl
  refine ⟨⟨fun _ _ _ => id, fun _ _ n _ _ h => congrArg (·.getD 0#n) h,
    fun _ => ?_, fun _ => ?_, fun _ _ => id, fun _ _ _ => id,
    fun _ _ => rfl, fun _ _ _ => wide_beyond,
    fun _ _ => saves _, fun i j same => ?apart,
    fun _ => Nat.le_of_eq (wide _), fun j (a : Nat) ram => ?ram⟩, fun _ => ?_,
    fun _ _ _ => ?_, fun _ _ _ => rfl, fun _ => rfl,
    fun _ => ⟨fun _ => ?_, fun _ => ?_⟩, nofun, nofun, nofun, nofun, nofun, nofun,
    fun _ _ => leb_iff.1 ?_⟩
  case apart =>
    have : i.val % 2 ^ 32 = j.val % 2 ^ 32 :=
      congrArg BitVec.toNat ((ids i).symm.trans (same.trans (ids j)))
    have : (wideHost c).lastCore = c := rfl
    omega
  case ram =>
    have : a / 4096 < 2 ^ 40 := ltb_iff.1 ram
    exact (wide j).symm ▸ show a < 2 ^ 52 by omega
  all_goals kernel_rfl

end Kernels
