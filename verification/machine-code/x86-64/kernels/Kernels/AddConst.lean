module

public import Kernels.MemRules
public import Kernels.Arrays
public import Kernels.Fold

/-! Feasibility specimen 3: add a constant to every 32-bit word of an array with AVX-512, sixteen
words at a time and the rest one by one, from the bytes of the code. -/

@[expose] public section
namespace Kernels.AddConst
open X86 X86.User X86.User.Linux X86.Insn

/-- What GNU as makes of `listing/addc.s`. -/
def code : List Byte :=
  [0x62, 0xF2, 0x7D, 0x48, 0x7C, 0xC2, 0x48, 0x83, 0xEE, 0x10, 0x72, 0x1C,
   0x62, 0xF1, 0x7E, 0x48, 0x6F, 0x0F, 0x62, 0xF1, 0x75, 0x48, 0xFE, 0xC8,
   0x62, 0xF1, 0x7E, 0x48, 0x7F, 0x0F, 0x48, 0x83, 0xC7, 0x40, 0x48, 0x83, 0xEE, 0x10, 0x73, 0xE4,
   0x48, 0x83, 0xC6, 0x10, 0x74, 0x0F, 0x8B, 0x07, 0x01, 0xD0, 0x89, 0x07, 0x48, 0x83, 0xC7, 0x04,
   0x48, 0xFF, 0xCE, 0x75, 0xF1, 0xC5, 0xF8, 0x77, 0xC3]

/-- The specification: `c` added to every word, modulo `2 ^ 32`. -/
def added (c : Bits 32) (words : List (Bits 32)) : List Byte :=
  (words.map (· + c)).flatMap Bits.toBytes

/-- What a call assumes. `words` lie at RDI, at any address: no alignment is asked. Their number is
in RSI and the constant in the low half of RDX. The array can be read and written, and lies apart
from the code and from the return address. -/
structure Call (h : UserConfig) (f : Footprint) (v : View interface State) (m : Contents)
    (base : Nat) (words : List (Bits 32)) (ret : U64) (g₀ : Table Gpr U64) : Prop where
  text : PointsTo v.kernel.space f m .execute base code
  textLow : base + code.length < 2 ^ 47
  count : g₀.get .rsi = Bits.ofNat 64 words.length
  data : PointsTo v.kernel.space f m .read (g₀.get .rdi).toNat (words.flatMap Bits.toBytes)
  room : PointsTo v.kernel.space f m .write (g₀.get .rdi).toNat (words.flatMap Bits.toBytes)
  dataLow : (g₀.get .rdi).toNat + 4 * words.length ≤ 2 ^ 47
  notText : base + code.length ≤ (g₀.get .rdi).toNat ∨
    (g₀.get .rdi).toNat + 4 * words.length ≤ base
  slot : PointsTo v.kernel.space f m .read (g₀.get .rsp).toNat ret.toBytes
  slotLow : (g₀.get .rsp).toNat < 2 ^ 47
  slotAligned : (g₀.get .rsp).toNat % 8 = 0
  notSlot : (g₀.get .rsp).toNat + 8 ≤ (g₀.get .rdi).toNat ∨
    (g₀.get .rdi).toNat + 4 * words.length ≤ (g₀.get .rsp).toNat
  retLow : ret.toNat < 2 ^ 47
  apart : v.kernel.space.Apart
  avx : Avx512 h
  avx512f : ∀ j, (h.cfg.cpu j).has .avx512f = true
  avxCpu : ∀ j, (h.cfg.cpu j).has .avx = true

/-- The state after the return. RSP is 8 higher, since RET pops the return address. RAX, RDI, RSI and
the flags are free, and every other integer register is as before; of ZMM0 and ZMM1 only the
upper parts are known. ZMM2 to ZMM15 keep their low 128 bits (VZEROUPPER), ZMM16 to ZMM31 all. -/
structure Returned (g₀ : Table Gpr U64) (t₀ : Table VReg (Bits 512)) (k₀ : Table KReg (Bits 64))
    (ret : U64) (M : Contents) (b : Vec.Registers) (m' : Contents) : Prop where
  memory : m' = M
  rip : b.int.rip = ret
  rsp : b.int.gpr.get .rsp = g₀.get .rsp + 8#64
  kept : ∀ g, g ∉ [.rsp, .rax, .rdi, .rsi] → b.int.gpr.get g = g₀.get g
  vec : ∀ i, i ≠ 0#5 → i ≠ 1#5 → b.vec.get i = (Vec.zeroUpper t₀).get i
  upper : ∀ i : VReg, i.toNat < 16 → Vec.low128 (b.vec.get i) = b.vec.get i
  mask : b.mask = k₀

/-- Between instructions: `words` are still to do, and doing them gives `M`. -/
structure Ready (f : Footprint) (v : View interface State) (base : Nat) (ret : U64)
    (g₀ : Table Gpr U64) (t₀ : Table VReg (Bits 512)) (k₀ : Table KReg (Bits 64)) (M : Contents)
    (words : List (Bits 32)) (a : Vec.Registers) (m : Contents) : Prop where
  keeps : Keeps g₀ a.int.gpr
  vec : ∀ i, i ≠ 0#5 → i ≠ 1#5 → a.vec.get i = t₀.get i
  mask : a.mask = k₀
  text : PointsTo v.kernel.space f m .execute base code
  slot : PointsTo v.kernel.space f m .read (g₀.get .rsp).toNat ret.toBytes
  data : PointsTo v.kernel.space f m .read (a.int.gpr.get .rdi).toNat (words.flatMap Bits.toBytes)
  room : PointsTo v.kernel.space f m .write (a.int.gpr.get .rdi).toNat (words.flatMap Bits.toBytes)
  low : (a.int.gpr.get .rdi).toNat + 4 * words.length ≤ 2 ^ 47
  notText : base + code.length ≤ (a.int.gpr.get .rdi).toNat ∨
    (a.int.gpr.get .rdi).toNat + 4 * words.length ≤ base
  notSlot : (g₀.get .rsp).toNat + 8 ≤ (a.int.gpr.get .rdi).toNat ∨
    (a.int.gpr.get .rdi).toNat + 4 * words.length ≤ (g₀.get .rsp).toNat
  goal : v.kernel.space.store m (a.int.gpr.get .rdi).toNat
    (added (Bits.zext 32 (g₀.get .rdx)) words) = M

variable {h : UserConfig} {f : Footprint} {v : View interface State} {m₀ m M : Contents}
  {base : Nat} {words xs ys : List (Bits 32)} {ret : U64} {g₀ : Table Gpr U64}
  {t₀ : Table VReg (Bits 512)} {k₀ : Table KReg (Bits 64)} {a b : Vec.Registers} {c : Bits 32}

theorem toNat_step {la : U64} {k : Nat} (low : la.toNat + k < 2 ^ 64) :
    (la + Bits.ofNat 64 k).toNat = la.toNat + k := by
  have := la.isLt
  simp only [Bits.toNat, Bits.ofNat, BitVec.toNat_add, BitVec.toNat_ofNat] at *
  omega

theorem length_added : (added c words).length = 4 * words.length := by
  rw [added, length_words, List.length_map]

theorem added_append : added c (xs ++ ys) = added c xs ++ added c ys := by
  simp [added]

/-- Registers outside the assertion may change. -/
theorem Ready.same (R : Ready f v base ret g₀ t₀ k₀ M words a m) (keeps : Keeps g₀ b.int.gpr)
    (rdi : b.int.gpr.get .rdi = a.int.gpr.get .rdi)
    (vec : ∀ i, i ≠ 0#5 → i ≠ 1#5 → b.vec.get i = a.vec.get i) (mask : b.mask = a.mask) :
    Ready f v base ret g₀ t₀ k₀ M words b m where
  keeps := keeps
  vec i h₀ h₁ := (vec i h₀ h₁).trans (R.vec i h₀ h₁)
  mask := mask.trans R.mask
  text := R.text
  slot := R.slot
  data := rdi ▸ R.data
  room := rdi ▸ R.room
  low := rdi ▸ R.low
  notText := rdi ▸ R.notText
  notSlot := rdi ▸ R.notSlot
  goal := rdi ▸ R.goal

/-- The words `xs` are done and RDI has moved past them. -/
theorem Ready.advance (R : Ready f v base ret g₀ t₀ k₀ M (xs ++ ys) a m)
    (apart : v.kernel.space.Apart) (keeps : Keeps g₀ b.int.gpr)
    (rdi : b.int.gpr.get .rdi = a.int.gpr.get .rdi + Bits.ofNat 64 (4 * xs.length))
    (vec : ∀ i, i ≠ 0#5 → i ≠ 1#5 → b.vec.get i = a.vec.get i) (mask : b.mask = a.mask) :
    Ready f v base ret g₀ t₀ k₀ M ys b
      (v.kernel.space.store m (a.int.gpr.get .rdi).toNat
        (added (Bits.zext 32 (g₀.get .rdx)) xs)) := by
  have ⟨_, _, _, text, slot, data, room, low, notText, notSlot, goal⟩ := R
  rw [List.length_append] at low notText notSlot
  have next : (b.int.gpr.get .rdi).toNat = (a.int.gpr.get .rdi).toNat + 4 * xs.length :=
    rdi ▸ toNat_step (by omega)
  have size : (added (Bits.zext 32 (g₀.get .rdx)) xs).length = 4 * xs.length := length_added
  have slotSize : ret.toBytes.length = 8 := size_toBytes ..
  have front : (xs.flatMap Bits.toBytes).length = 4 * xs.length := length_words xs
  rw [List.flatMap_append] at data room
  have rest {kind} (p : PointsTo v.kernel.space f m kind (a.int.gpr.get .rdi).toNat
      (xs.flatMap Bits.toBytes ++ ys.flatMap Bits.toBytes)) :
      PointsTo v.kernel.space f m kind (b.int.gpr.get .rdi).toNat (ys.flatMap Bits.toBytes) := by
    have := p.drop (4 * xs.length)
    rwa [← front, List.drop_left, front, ← next] at this
  exact {
    keeps := keeps
    vec := fun i h₀ h₁ => (vec i h₀ h₁).trans (R.vec i h₀ h₁)
    mask := mask.trans R.mask
    text := text.store_outside apart (by omega)
    slot := slot.store_outside apart (by omega)
    data := (rest data).store_outside apart (by omega)
    room := (rest room).store_outside apart (by omega)
    low := by omega
    notText := by omega
    notSlot := by omega
    goal := by
      rw [next, ← size, store_append room _ _ (by rw [size, List.length_append]; omega),
        ← added_append]
      exact goal }

/-! ## The instructions -/

abbrev broadcast : Instr := .simdShuffle (.vpbroadcastGpr .b32 .v512 .none 0#5 (.reg .rdx))
abbrev load : Instr := .simdMove (.mov .unaligned .b32 (.evex .v512 .none) 1#5 (.mem (at_ .rdi)))
abbrev add : Instr := .simdInt (.binary .padd .b32 (.vec (.evex .v512 .none 1#5 1#5 (.reg 0#5))))
abbrev store : Instr := .simdMove (.movStore .unaligned .b32 (.evex .v512 none) (at_ .rdi) 1#5)

theorem to_offset {n k : Nat} {d : U64} (to : Nat)
    (e : Bits.ofNat 64 (n + k) + d = Bits.ofNat 64 to) :
    Bits.ofNat 64 (base + n + k) + d = Bits.ofNat 64 (base + to) := by
  simp only [Bits.ofNat, Nat.add_assoc, BitVec.ofNat_add base] at e ⊢
  rw [BitVec.add_assoc, e]

theorem fewer {n k : Nat} : Bits.ofNat 64 (n + k) - Bits.ofNat 64 k = Bits.ofNat 64 n := by
  simp only [Bits.ofNat, BitVec.ofNat_add, BitVec.add_sub_cancel]

variable (S : Call h f v m₀ base words ret g₀)
include S

/-- VZEROUPPER and RET. -/
theorem finish (R : Ready f v base ret g₀ t₀ k₀ M [] a m)
    (rip : a.int.rip = Bits.ofNat 64 (base + 61)) :
    Vec.Reaches h f v (Returned g₀ t₀ k₀ ret M) a m := by
  refine Vec.Step.next (.at R.text S.textLow 61 3 rip (by decide) (insn := .state .vzeroupper)
    (fun j => decodes_of [.avx] (by simp [S.avxCpu j]) (by decide +kernel)) fun _ _ _ _ _ =>
      Vec.vzeroupper_rule S.avx ?_)
  refine Vec.Step.next (.at R.text S.textLow 64 1 rfl (by decide) (insn := Kernels.ret)
    (fun _ => decodes_of [] rfl (by decide +kernel)) fun _ _ _ plain restarts =>
      .ofInt (ret_rule plain (restarts _ rfl rfl) S.slotAligned S.slotLow
        (R.keeps .rsp (by decide)) S.retLow R.slot ?_))
  refine .done ⟨R.goal, rfl, ?_, fun g other => ?_, fun i h₀ h₁ => ?_, fun i low => ?_, R.mask⟩
  · simp [IntRegs.set, Vec.Registers.at, Table.get_set']
  · simp only [List.mem_cons, not_or] at other
    simpa [IntRegs.set, Vec.Registers.at, Table.get_set', other.1] using R.keeps g (by simp [other])
  · simp only [Vec.Registers.at, Vec.zeroUpper, Table.get_ofFn, R.vec i h₀ h₁]
  · simp only [Vec.Registers.at, Vec.zeroUpper, Table.get_ofFn, low, ite_true, Vec.low128_twice]

/-- One turn of the loop over single words. -/
theorem word {w : Bits 32} {ws : List (Bits 32)}
    (R : Ready f v base ret g₀ t₀ k₀ M (w :: ws) a m) (rip : a.int.rip = Bits.ofNat 64 (base + 46))
    (rsi : a.int.gpr.get .rsi = Bits.ofNat 64 (ws.length + 1))
    (again : ∀ b m', Ready f v base ret g₀ t₀ k₀ M ws b m' → ws ≠ [] →
      b.int.rip = Bits.ofNat 64 (base + 46) → b.int.gpr.get .rsi = Bits.ofNat 64 ws.length →
      Vec.Reaches h f v (Returned g₀ t₀ k₀ ret M) b m') :
    Vec.Reaches h f v (Returned g₀ t₀ k₀ ret M) a m := by
  have low := R.low
  have codeLow := S.textLow
  have size : code.length = 65 := rfl
  rw [List.length_cons] at low
  have data := R.data
  have room := R.room
  rw [List.flatMap_cons] at data room
  have rdx := R.keeps .rdx (by decide)
  refine Vec.Step.next (.at R.text S.textLow 46 2 rip (by decide)
    (insn := loadReg .b32 .rax (at_ .rdi))
    (fun _ => decodes_of [] rfl (by decide +kernel)) fun _ _ _ plain restarts =>
      Vec.loadReg_rule (v := w) plain restarts (Vec.starts_from rfl) (by
        show (a.int.gpr.get .rdi).toNat + 32 / 8 ≤ _
        omega) data.left ?_)
  refine Vec.Step.next (.at R.text S.textLow 48 2 rfl (by decide)
    (insn := User.alu .add .b32 .rax .rdx)
    (fun _ => decodes_of [] rfl (by decide +kernel)) fun _ _ _ _ _ =>
      .ofInt (add32_rule fun fl => ?_))
  have next := R.advance (xs := [w]) (b := { a with int := a.int.set .rdi (a.int.gpr.get .rdi + 4#64) })
    S.apart (R.keeps.set (by decide)) (by simp [IntRegs.set, Table.get_set']) (fun _ _ _ => rfl) rfl
  have once : added (Bits.zext 32 (g₀.get .rdx)) [w] =
      (w + Bits.zext 32 (g₀.get .rdx)).toBytes := List.append_nil _
  rw [once] at next
  refine Vec.Step.reaches (fun _ => .inl rfl) (.storeAt (l := (a.int.gpr.get .rdi).toNat)
    (new := (w + Bits.zext 32 (g₀.get .rdx)).toBytes) (old := w.toBytes)
    R.text S.textLow S.apart (by simp [size_toBytes])
    (by have := R.notText; simp only [size_toBytes, List.length_cons] at this ⊢; omega)
    50 2 rfl (by decide)
    (insn := storeReg .b32 (at_ .rdi) .rax)
    (fun _ => decodes_of [] rfl (by decide +kernel)) fun _ _ _ _ plain part restarts =>
      Vec.storeReg_rule (sz := .b32) (la := a.int.gpr.get .rdi) (old := w.toBytes)
        plain S.apart (w + Bits.zext 32 (g₀.get .rdx)) ?_
        (Vec.starts_from ?_) (by
          show (a.int.gpr.get .rdi).toNat + 32 / 8 ≤ _
          omega) room.left (size_toBytes _) part restarts ?_)
  · simp [IntRegs.set, Vec.Registers.at, Table.get_set', written, rdx, Bits.zext]
  · simp [IntRegs.set, Vec.Registers.at, Table.get_set']
  refine Vec.Step.next (.at next.text S.textLow 52 4 rfl (by decide)
    (insn := addImm .rdi 4#64) (fun _ => decodes_of [] rfl (by decide +kernel)) fun _ _ _ _ _ =>
      .ofInt (addImm_rule fun fl => ?_))
  refine Vec.Step.next (.at next.text S.textLow 56 3 rfl (by decide)
    (insn := dec .rsi) (fun _ => decodes_of [] rfl (by decide +kernel)) fun _ _ _ _ _ =>
      .ofInt (dec_rule fun fl zero => ?_))
  have fewer : Bits.ofNat 64 (ws.length + 1) - 1#64 = Bits.ofNat 64 ws.length := fewer (k := 1)
  simp only [IntRegs.set, Vec.Registers.at, Table.get_set', reduceCtorEq, ite_true, ite_false,
    rsi, fewer] at zero ⊢
  have done {b : Vec.Registers} {p q : U64} (gpr : b.int.gpr = ((((a.int.gpr.set .rax p).set .rax q).set .rdi
      (a.int.gpr.get .rdi + 4#64)).set .rsi (Bits.ofNat 64 ws.length)))
      (vec : b.vec = a.vec) (mask : b.mask = a.mask) :=
    next.same (b := b) (gpr ▸ (((R.keeps.set (by decide)).set (by decide)).set (by decide)).set
      (by decide)) (by simp [gpr, IntRegs.set, Table.get_set']) (fun _ _ _ => by rw [vec]) mask
  refine Vec.Step.next (.at next.text S.textLow 59 2 rfl (by decide)
    (insn := .branch (.jcc .notEqual .b64 (Bits.ofInt 64 (-15))))
    (fun _ => decodes_of [] rfl (by decide +kernel)) fun _ _ _ _ _ =>
      .ofInt (.jcc ?_ (fun more => ?_) fun last => ?_))
  · show (Bits.ofNat 64 (base + 59 + 2) + _).toNat < _
    rw [to_offset 46 (by decide)]
    exact Nat.lt_of_le_of_lt (Nat.mod_le ..) (by omega)
  · refine again _ _ (done rfl rfl rfl) ?_ (to_offset 46 (by decide)) (by simp [Vec.Registers.at, Table.get_set'])
    rintro rfl
    simp [Cond.holds, Vec.Registers.at, zero] at more
  · simp only [Cond.holds, Vec.Registers.at, zero, Bool.not_eq_false', beq_iff_eq] at last
    have := congrArg BitVec.toNat last
    simp only [Bits.ofNat, BitVec.toNat_ofNat] at this
    obtain rfl := List.length_eq_zero_iff.1 (show ws.length = 0 by omega)
    exact finish S (done rfl rfl rfl) rfl

/-- The loop over single words, at least one of them. -/
theorem tail (w : Bits 32) (ws : List (Bits 32)) (a : Vec.Registers) (m : Contents)
    (R : Ready f v base ret g₀ t₀ k₀ M (w :: ws) a m) (rip : a.int.rip = Bits.ofNat 64 (base + 46))
    (rsi : a.int.gpr.get .rsi = Bits.ofNat 64 (ws.length + 1)) :
    Vec.Reaches h f v (Returned g₀ t₀ k₀ ret M) a m := by
  induction ws generalizing w a m with
  | nil => exact word S R rip rsi fun _ _ _ no => absurd rfl no
  | cons w' ws ih => exact word S R rip rsi fun b m' R _ rip rsi => ih w' b m' R rip rsi

/-- Where the vector loop leaves off: fewer than sixteen words are to do, and RSI is their number
less sixteen. -/
theorem rest {left : List (Bits 32)} (R : Ready f v base ret g₀ t₀ k₀ M left a m)
    (rip : a.int.rip = Bits.ofNat 64 (base + 40))
    (rsi : a.int.gpr.get .rsi + 16#64 = Bits.ofNat 64 left.length) :
    Vec.Reaches h f v (Returned g₀ t₀ k₀ ret M) a m := by
  have low := R.low
  have codeLow := S.textLow
  have size : code.length = 65 := rfl
  refine Vec.Step.next (.at R.text S.textLow 40 4 rip (by decide)
    (insn := addImm .rsi 16#64) (fun _ => decodes_of [] rfl (by decide +kernel)) fun _ _ _ _ _ =>
      .ofInt (addImm_zero fun fl zero => ?_))
  simp only [IntRegs.set, Vec.Registers.at, rsi] at zero ⊢
  have same {b : Vec.Registers} (gpr : b.int.gpr = a.int.gpr.set .rsi (Bits.ofNat 64 left.length))
      (vec : b.vec = a.vec) (mask : b.mask = a.mask) :=
    R.same (b := b) (gpr ▸ R.keeps.set (by decide)) (by simp [gpr, Table.get_set'])
      (fun _ _ _ => by rw [vec]) mask
  refine Vec.Step.next (.at R.text S.textLow 44 2 rfl (by decide)
    (insn := .branch (.jcc .equal .b64 15#64))
    (fun _ => decodes_of [] rfl (by decide +kernel)) fun _ _ _ _ _ =>
      .ofInt (.jcc ?_ (fun none => ?_) fun more => ?_))
  · show (Bits.ofNat 64 (base + 44 + 2) + _).toNat < _
    rw [to_offset 61 (by decide)]
    exact Nat.lt_of_le_of_lt (Nat.mod_le ..) (by omega)
  · simp only [Cond.holds, Vec.Registers.at, zero, beq_iff_eq] at none
    have := congrArg BitVec.toNat none
    simp only [Bits.ofNat, BitVec.toNat_ofNat] at this
    obtain rfl := List.length_eq_zero_iff.1 (show left.length = 0 by omega)
    exact finish S (same rfl rfl rfl) (to_offset 61 (by decide))
  · cases left with
    | nil => simp [Cond.holds, Vec.Registers.at, zero] at more
    | cons w ws => exact tail S w ws _ _ (same rfl rfl rfl) rfl (by simp [Vec.Registers.at, Table.get_set'])

/-- One turn of the vector loop: sixteen words are loaded, added to and stored back. -/
theorem block (length : xs.length = 16)
    (R : Ready f v base ret g₀ t₀ k₀ M (xs ++ ys) a m) (rip : a.int.rip = Bits.ofNat 64 (base + 12))
    (rsi : a.int.gpr.get .rsi = Bits.ofNat 64 ys.length)
    (zmm0 : a.vec.get 0#5 = replicate 512 (Bits.zext 32 (g₀.get .rdx)))
    (again : ∀ b m', Ready f v base ret g₀ t₀ k₀ M ys b m' → 16 ≤ ys.length →
      b.int.rip = Bits.ofNat 64 (base + 12) →
      b.int.gpr.get .rsi + 16#64 = Bits.ofNat 64 ys.length →
      b.vec.get 0#5 = replicate 512 (Bits.zext 32 (g₀.get .rdx)) →
      Vec.Reaches h f v (Returned g₀ t₀ k₀ ret M) b m') :
    Vec.Reaches h f v (Returned g₀ t₀ k₀ ret M) a m := by
  have low := R.low
  have codeLow := S.textLow
  have size : code.length = 65 := rfl
  rw [List.length_append, length] at low
  have data := R.data
  have room := R.room
  rw [List.flatMap_append] at data room
  have front : (xs.flatMap Bits.toBytes).length = 64 := by rw [length_words, length]
  have loaded : (Bits.ofList 512 xs).toBytes = xs.flatMap Bits.toBytes :=
    toBytes_ofList (by decide) (by decide) (by rw [length])
  have stored : (Bits.ofList 512 (xs.map (· + Bits.zext 32 (g₀.get .rdx)))).toBytes =
      added (Bits.zext 32 (g₀.get .rdx)) xs :=
    toBytes_ofList (by decide) (by decide) (by rw [List.length_map, length])
  have next := R.advance (b := { a with int := a.int.set .rdi (a.int.gpr.get .rdi + 64#64) })
    S.apart (R.keeps.set (by decide)) (by simp [IntRegs.set, Table.get_set', length])
    (fun _ _ _ => rfl) rfl
  refine Vec.Step.next (.at R.text S.textLow 12 6 rip (by decide) (insn := load)
    (fun j => decodes_of [.avx512f] (by simp [S.avx512f j]) (by decide +kernel))
    fun _ _ _ plain restarts =>
      Vec.load_rule (v := Bits.ofList 512 xs) S.avx plain restarts (Vec.starts_from rfl) (by
        show (a.int.gpr.get .rdi).toNat + 512 / 8 ≤ _
        omega) (loaded ▸ data.left) ?_)
  refine Vec.Step.next (.at R.text S.textLow 18 6 rfl (by decide) (insn := add)
    (fun j => decodes_of [.avx512f] (by simp [S.avx512f j]) (by decide +kernel))
    fun _ _ _ _ _ => Vec.binary_rule S.avx ?_)
  refine Vec.Step.reaches (fun _ => .inl rfl) (.storeAt (l := (a.int.gpr.get .rdi).toNat)
    (new := added (Bits.zext 32 (g₀.get .rdx)) xs) (old := xs.flatMap Bits.toBytes)
    R.text S.textLow S.apart (by rw [length_added, front, length])
    (by have := R.notText; rw [List.length_append, length] at this; rw [front]; omega)
    24 6 rfl (by decide) (insn := store)
    (fun j => decodes_of [.avx512f] (by simp [S.avx512f j]) (by decide +kernel))
    fun _ _ _ _ plain part restarts => ?_)
  rw [← stored] at part restarts next
  refine Vec.store_rule (la := a.int.gpr.get .rdi) (old := xs.flatMap Bits.toBytes) S.avx plain
    S.apart (Bits.ofList 512 (xs.map (· + Bits.zext 32 (g₀.get .rdx)))) ?_ (Vec.starts_from rfl) (by
      show (a.int.gpr.get .rdi).toNat + 512 / 8 ≤ _
      omega) room.left front part restarts ?_
  · rw [← zipLanes_ofList (by decide) (by rw [length])]
    simp [Vec.Registers.at, Vec.Registers.setVec, Table.get_set', zmm0, zext_self]
    rfl
  refine Vec.Step.next (.at next.text S.textLow 30 4 rfl (by decide)
    (insn := addImm .rdi 64#64) (fun _ => decodes_of [] rfl (by decide +kernel)) fun _ _ _ _ _ =>
      .ofInt (addImm_rule fun fl => ?_))
  refine Vec.Step.next (.at next.text S.textLow 34 4 rfl (by decide)
    (insn := subImm .rsi 16#64) (fun _ => decodes_of [] rfl (by decide +kernel)) fun _ _ _ _ _ =>
      .ofInt (subImm_rule fun fl carry _ => ?_))
  simp only [IntRegs.set, Vec.Registers.at, Vec.Registers.setVec, Table.get_set', reduceCtorEq,
    ite_true, ite_false, rsi] at carry ⊢
  have fewer : (Bits.ofNat 64 ys.length).toNat < (16#64 : U64).toNat ↔ ys.length < 16 := by
    simp only [Bits.toNat, Bits.ofNat, BitVec.toNat_ofNat]; omega
  simp only [fewer] at carry
  have done {b : Vec.Registers} {p q : Bits 512} (gpr : b.int.gpr = ((a.int.gpr.set .rdi
      (a.int.gpr.get .rdi + 64#64)).set .rsi (Bits.ofNat 64 ys.length - 16#64)))
      (vec : b.vec = (a.vec.set 1#5 p).set 1#5 q) (mask : b.mask = a.mask) :=
    next.same (b := b) (gpr ▸ (R.keeps.set (by decide)).set (by decide))
      (by simp [gpr, IntRegs.set, Table.get_set'])
      (fun _ _ no => by simp [vec, Table.get_set', no]) mask
  have back : Bits.ofNat 64 ys.length - 16#64 + 16#64 = Bits.ofNat 64 ys.length :=
    BitVec.sub_add_cancel ..
  refine Vec.Step.next (.at next.text S.textLow 38 2 rfl (by decide)
    (insn := .branch (.jcc .aboveOrEqual .b64 (Bits.ofInt 64 (-28))))
    (fun _ => decodes_of [] rfl (by decide +kernel)) fun _ _ _ _ _ =>
      .ofInt (.jcc ?_ (fun more => ?_) fun last => ?_))
  · show (Bits.ofNat 64 (base + 38 + 2) + _).toNat < _
    rw [to_offset 12 (by decide)]
    exact Nat.lt_of_le_of_lt (Nat.mod_le ..) (by omega)
  · refine again _ _ (done rfl rfl rfl) (by simpa [Cond.holds, Vec.Registers.at, carry] using more)
      (to_offset 12 (by decide)) (by simpa [Vec.Registers.at, Table.get_set'] using back) ?_
    simpa [Vec.Registers.at, Table.get_set'] using zmm0
  · exact rest S (done rfl rfl rfl) rfl (by simpa [Vec.Registers.at, Table.get_set'] using back)

/-- The vector loop, with at least sixteen words to do. -/
theorem blocks (n : Nat) : ∀ (left : List (Bits 32)) (a : Vec.Registers) (m : Contents),
    left.length ≤ n → 16 ≤ left.length → Ready f v base ret g₀ t₀ k₀ M left a m →
    a.int.rip = Bits.ofNat 64 (base + 12) →
    a.int.gpr.get .rsi + 16#64 = Bits.ofNat 64 left.length →
    a.vec.get 0#5 = replicate 512 (Bits.zext 32 (g₀.get .rdx)) →
    Vec.Reaches h f v (Returned g₀ t₀ k₀ ret M) a m := by
  induction n with
  | zero => intros; omega
  | succ n ih =>
    intro left a m short long R rip rsi zmm0
    have length : (left.take 16).length = 16 := List.length_take_of_le long
    have length' : (left.drop 16).length + 16 = left.length := by rw [List.length_drop]; omega
    have e := List.take_append_drop 16 left
    rw [← e] at R
    refine block S length R rip ?_ zmm0 fun b m' R more rip rsi zmm0 =>
      ih _ b m' (by omega) more R rip rsi zmm0
    rw [← length'] at rsi
    have := congrArg (· - 16#64) rsi
    rwa [fewer (k := 16), show ∀ x y : U64, x + y - y = x from fun x y => BitVec.add_sub_cancel x y]
      at this

/-- From the first byte of `code`, for every array in the lower half of the address space at any
address and of any length, the processor returns to the caller with the constant added to every
word and nothing else in memory changed. -/
theorem correct (gpr : a.int.gpr = g₀) (rip : a.int.rip = Bits.ofNat 64 base) :
    Vec.Reaches h f v (Returned g₀ a.vec a.mask ret (v.kernel.space.store m₀ (g₀.get .rdi).toNat
      (added (Bits.zext 32 (g₀.get .rdx)) words))) a m₀ := by
  have codeLow := S.textLow
  have size : code.length = 65 := rfl
  have low := S.dataLow
  have R : Ready f v base ret g₀ a.vec a.mask (v.kernel.space.store m₀ (g₀.get .rdi).toNat
      (added (Bits.zext 32 (g₀.get .rdx)) words)) words a m₀ :=
    ⟨fun _ _ => by rw [gpr], fun _ _ _ => rfl, rfl, S.text, S.slot, gpr ▸ S.data, gpr ▸ S.room,
      gpr ▸ S.dataLow, gpr ▸ S.notText, gpr ▸ S.notSlot, by rw [gpr]⟩
  refine Vec.Step.next (.at S.text S.textLow 0 6 rip (by decide) (insn := broadcast)
    (fun j => decodes_of [.avx512f] (by simp [S.avx512f j]) (by decide +kernel))
    fun _ _ _ _ _ => Vec.broadcastGpr_rule S.avx ?_)
  refine Vec.Step.next (.at S.text S.textLow 6 4 rfl (by decide)
    (insn := subImm .rsi 16#64) (fun _ => decodes_of [] rfl (by decide +kernel)) fun _ _ _ _ _ =>
      .ofInt (subImm_rule fun fl carry _ => ?_))
  have rsi : a.int.gpr.get .rsi = Bits.ofNat 64 words.length := by rw [gpr, S.count]
  simp only [IntRegs.set, Vec.Registers.at, Vec.Registers.setVec, rsi] at carry ⊢
  have few : (Bits.ofNat 64 words.length).toNat < (16#64 : U64).toNat ↔ words.length < 16 := by
    simp only [Bits.toNat, Bits.ofNat, BitVec.toNat_ofNat]; omega
  simp only [few] at carry
  have done {b : Vec.Registers} {p : Bits 512} (gpr : b.int.gpr = a.int.gpr.set .rsi
      (Bits.ofNat 64 words.length - 16#64)) (vec : b.vec = a.vec.set 0#5 p) (mask : b.mask = a.mask) :=
    R.same (b := b) (gpr ▸ R.keeps.set (by decide)) (by simp [gpr, Table.get_set'])
      (fun _ no _ => by simp [vec, Table.get_set', no]) mask
  have back : Bits.ofNat 64 words.length - 16#64 + 16#64 = Bits.ofNat 64 words.length :=
    BitVec.sub_add_cancel ..
  refine Vec.Step.next (.at S.text S.textLow 10 2 rfl (by decide)
    (insn := .branch (.jcc .below .b64 28#64))
    (fun _ => decodes_of [] rfl (by decide +kernel)) fun _ _ _ _ _ =>
      .ofInt (.jcc ?_ (fun _ => ?_) fun many => ?_))
  · show (Bits.ofNat 64 (base + 10 + 2) + _).toNat < _
    rw [to_offset 40 (by decide)]
    exact Nat.lt_of_le_of_lt (Nat.mod_le ..) (by omega)
  · exact rest S (done rfl rfl rfl) (to_offset 40 (by decide))
      (by simpa [Vec.Registers.at, Table.get_set'] using back)
  · refine blocks S _ words _ _ (Nat.le_refl _) (by simpa [Cond.holds, Vec.Registers.at, carry] using many)
      (done rfl rfl rfl) rfl (by simpa [Vec.Registers.at, Table.get_set'] using back) ?_
    simp [Vec.Registers.at, Table.get_set', gpr, zext_self]

/-- What the memory of `correct` is: the array holds the new words, and every byte outside it is as
before. -/
theorem memory (c : Bits 32) :
    let M := v.kernel.space.store m₀ (g₀.get .rdi).toNat (added c words)
    PointsTo v.kernel.space f M .read (g₀.get .rdi).toNat (added c words) ∧
    ∀ p, p ∉ v.kernel.space.loc .write (g₀.get .rdi).toNat (4 * words.length) →
      M.get p = m₀.get p := by
  have length : (words.flatMap Bits.toBytes).length = 4 * words.length := length_words words
  have length' : (added c words).length = 4 * words.length := length_added
  refine ⟨?_, fun p outside => store_elsewhere (length' ▸ outside)⟩
  have := S.data.store (bytes := added c words) S.room S.apart (by omega)
  rwa [List.drop_eq_nil_of_le (by omega), List.append_nil] at this

end Kernels.AddConst
