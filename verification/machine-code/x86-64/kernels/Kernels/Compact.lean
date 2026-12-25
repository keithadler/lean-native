module

public import Kernels.CompressRules
public import Kernels.AddConst

/-! Feasibility specimen 4: one step of a compaction loop. Of sixteen 32-bit words, those below a
bound are written in order, with zeros after them, and counted; from the bytes of the code. -/

@[expose] public section
namespace Kernels.Compact
open X86 X86.User X86.User.Linux X86.Insn

/-- What GNU as makes of `listing/compact.s`. -/
def code : List Byte :=
  [0x62, 0xF2, 0x7D, 0x48, 0x7C, 0xC6, 0x62, 0xF1, 0x7E, 0x48, 0x6F, 0x0F,
   0x62, 0xF3, 0x75, 0x48, 0x1E, 0xC8, 0x01, 0x62, 0xF2, 0x7D, 0xC9, 0x8B, 0xCA,
   0x62, 0xF1, 0x7E, 0x48, 0x7F, 0x12, 0xC5, 0xF8, 0x93, 0xC1, 0xF3, 0x0F, 0xB8, 0xC0,
   0x48, 0x8D, 0x14, 0x82, 0xC5, 0xF8, 0x77, 0xC3]

/-- The specification: the words below the bound, unsigned, in their order. -/
def kept (bound : Bits 32) (words : List (Bits 32)) : List (Bits 32) :=
  words.filter fun w => decide (w.toNat < bound.toNat)

/-- All sixteen words that are written. -/
def output (bound : Bits 32) (words : List (Bits 32)) : List Byte :=
  (kept bound words ++ List.replicate (16 - (kept bound words).length) 0#32).flatMap Bits.toBytes

/-- What a call assumes. Sixteen words lie at RDI and 64 bytes can be written at RDX, both at any
address; the two may overlap in any way. The bound is in the low half of RSI. -/
structure Call (h : UserConfig) (f : Footprint) (v : View interface State) (m : Contents)
    (base : Nat) (words : List (Bits 32)) (old : List Byte) (ret : U64) (g₀ : Table Gpr U64) :
    Prop where
  text : PointsTo v.kernel.space f m .execute base code
  textLow : base + code.length < 2 ^ 47
  sixteen : words.length = 16
  data : PointsTo v.kernel.space f m .read (g₀.get .rdi).toNat (words.flatMap Bits.toBytes)
  dataLow : (g₀.get .rdi).toNat + 64 ≤ 2 ^ 47
  room : PointsTo v.kernel.space f m .write (g₀.get .rdx).toNat old
  size : old.length = 64
  roomLow : (g₀.get .rdx).toNat + 64 ≤ 2 ^ 47
  notText : base + code.length ≤ (g₀.get .rdx).toNat ∨ (g₀.get .rdx).toNat + 64 ≤ base
  slot : PointsTo v.kernel.space f m .read (g₀.get .rsp).toNat ret.toBytes
  slotLow : (g₀.get .rsp).toNat < 2 ^ 47
  slotAligned : (g₀.get .rsp).toNat % 8 = 0
  notSlot : (g₀.get .rsp).toNat + 8 ≤ (g₀.get .rdx).toNat ∨
    (g₀.get .rdx).toNat + 64 ≤ (g₀.get .rsp).toNat
  retLow : ret.toNat < 2 ^ 47
  apart : v.kernel.space.Apart
  avx : Avx512 h
  avx512f : ∀ j, (h.cfg.cpu j).has .avx512f = true
  avxCpu : ∀ j, (h.cfg.cpu j).has .avx = true
  popcnt : ∀ j, (h.cfg.cpu j).has .popcnt = true

/-- After the store: the words are written and K1 marks the kept ones. -/
structure Written (base : Nat) (a₀ : Vec.Registers) (k1 : Bits 64) (M : Contents)
    (b : Vec.Registers) (m' : Contents) : Prop where
  memory : m' = M
  rip : b.int.rip = Bits.ofNat 64 (base + 31)
  gpr : b.int.gpr = a₀.int.gpr
  chosen : b.mask.get Writemask.k1.reg = k1
  vec : ∀ i, i ∉ [0#5, 1#5, 2#5] → b.vec.get i = a₀.vec.get i
  mask : ∀ k, k ≠ Writemask.k1.reg → b.mask.get k = a₀.mask.get k

/-- After the step, before VZEROUPPER: `n` words are kept, RAX is `n` and RDX has moved past them. -/
structure Stepped (base : Nat) (a₀ : Vec.Registers) (n : Nat) (M : Contents)
    (b : Vec.Registers) (m' : Contents) : Prop where
  memory : m' = M
  rip : b.int.rip = Bits.ofNat 64 (base + 43)
  rax : b.int.gpr.get .rax = Bits.ofNat 64 n
  rdx : b.int.gpr.get .rdx = a₀.int.gpr.get .rdx + Bits.ofNat 64 (4 * n)
  others : ∀ g, g ∉ [.rax, .rdx] → b.int.gpr.get g = a₀.int.gpr.get g
  vec : ∀ i, i ∉ [0#5, 1#5, 2#5] → b.vec.get i = a₀.vec.get i
  mask : ∀ k, k ≠ Writemask.k1.reg → b.mask.get k = a₀.mask.get k

/-- After the return. RAX is the count, RDX has advanced past the kept words and RSP is 8 higher, since
RET pops the return address; every other integer register is as before. The flags are free; K1 and ZMM0 to ZMM2 are overwritten. -/
structure Returned (a₀ : Vec.Registers) (ret : U64) (n : Nat) (M : Contents)
    (b : Vec.Registers) (m' : Contents) : Prop where
  memory : m' = M
  rip : b.int.rip = ret
  rsp : b.int.gpr.get .rsp = a₀.int.gpr.get .rsp + 8#64
  rax : b.int.gpr.get .rax = Bits.ofNat 64 n
  rdx : b.int.gpr.get .rdx = a₀.int.gpr.get .rdx + Bits.ofNat 64 (4 * n)
  others : ∀ g, g ∉ [.rsp, .rax, .rdx] → b.int.gpr.get g = a₀.int.gpr.get g
  vec : ∀ i, i ∉ [0#5, 1#5, 2#5] → b.vec.get i = (Vec.zeroUpper a₀.vec).get i
  upper : ∀ i : VReg, i.toNat < 16 → Vec.low128 (b.vec.get i) = b.vec.get i
  mask : ∀ k, k ≠ Writemask.k1.reg → b.mask.get k = a₀.mask.get k

/-! ## The values -/

variable {words : List (Bits 32)} {bound : Bits 32}

/-- What VPCMPLTUD leaves in the mask register. -/
def chosen (bound : Bits 32) (words : List (Bits 32)) : Bits 64 :=
  Bits.ofFlags 64 ((List.range 16).map fun i => (i, IntPredicate.below.holds
    ((Bits.ofList 512 words).lane 32 i) ((replicate 512 bound).lane 32 i)))

theorem kept_le (sixteen : words.length = 16) : (kept bound words).length ≤ 16 :=
  sixteen ▸ List.length_filter_le ..

theorem chosen_bit (sixteen : words.length = 16) (i : Nat) : (chosen bound words).getLsbD i =
    (decide (i < words.length) && decide ((words.getD i 0#32).toNat < bound.toNat)) := by
  rw [chosen, getLsbD_ofFlags, sixteen]
  by_cases lt : i < 16
  · rw [lane_ofList (by decide) lt, lane_replicate (by decide) lt]
    simp [lt, show i < 64 by omega]
    rfl
  · simp [lt]

theorem compressed (sixteen : words.length = 16) :
    compressLanes 32 ((List.range 16).filter (chosen bound words).bit) (0#512) (Bits.ofList 512 words) =
      Bits.ofList 512 (kept bound words) := by
  have := compress_filter (n := 512) (by decide) words (by rw [sixteen])
    (fun w => decide (w.toNat < bound.toNat)) (chosen bound words).bit fun i lt => by
      refine (chosen_bit sixteen i).trans ?_
      rw [decide_eq_true lt, Bool.true_and]
  rwa [sixteen] at this

theorem stored (sixteen : words.length = 16) :
    (Bits.ofList 512 (kept bound words)).toBytes = output bound words := by
  have := kept_le (bound := bound) sixteen
  rw [output, ← toBytes_ofList (n := 512) (by decide) (by decide)
    (by rw [List.length_append, List.length_replicate]; omega), ofList_zeros (by decide)]

theorem length_output (sixteen : words.length = 16) : (output bound words).length = 64 := by
  rw [← stored sixteen, size_toBytes]

/-- KMOVW and POPCNT count the kept words. -/
theorem counted (sixteen : words.length = 16) :
    (Bits.onePositions (Bits.zext 32 (Bits.zext 64 (Bits.zext 16 (chosen bound words))))).length =
      (kept bound words).length := by
  refine ones_filter words _ _ (by omega) fun i => ?_
  simp only [Bits.zext, BitVec.getLsbD_setWidth, chosen_bit sixteen, sixteen]
  by_cases lt : i < 16
  · simp [lt, show i < 32 by omega, show i < 64 by omega]
  · simp [lt]

theorem scaled {n : Nat} : (Bits.ofNat 64 n) <<< 2 = Bits.ofNat 64 (4 * n) := by
  refine BitVec.eq_of_toNat_eq ?_
  simp only [Bits.ofNat, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
  omega

/-! ## The code -/

abbrev broadcast : Instr := .simdShuffle (.vpbroadcastGpr .b32 .v512 .none 0#5 (.reg .rsi))
abbrev load : Instr := .simdMove (.mov .unaligned .b32 (.evex .v512 .none) 1#5 (.mem (at_ .rdi)))
abbrev compare : Instr :=
  .simdCompare (.vpcmp .below .b32 ⟨.v512, none, Writemask.k1.reg, 1#5, .reg 0#5⟩)
abbrev compress : Instr := .simdShuffle (.vcompress .b32 (.reg (.evex .v512 (.zero .k1)) 2#5 1#5))
abbrev store : Instr := .simdMove (.movStore .unaligned .b32 (.evex .v512 none) (at_ .rdx) 2#5)
abbrev kmov : Instr := .opmask (.kmov .b16 (.toGpr .rax Writemask.k1.reg))
abbrev count : Instr := .bitOps (.popcnt .b32 .rax (.reg (.low .rax)) .set)

variable {h : UserConfig} {f : Footprint} {v : View interface State} {m₀ : Contents} {base : Nat}
  {old : List Byte} {ret : U64} {g₀ : Table Gpr U64} {a : Vec.Registers}
  (S : Call h f v m₀ base words old ret g₀)
include S

/-- Load, compare, compress and store. -/
theorem written (gpr : a.int.gpr = g₀) (rip : a.int.rip = Bits.ofNat 64 base)
    (rsi : Bits.zext 32 (g₀.get .rsi) = bound) :
    Vec.Reaches h f v (Written base a (chosen bound words)
      (v.kernel.space.store m₀ (g₀.get .rdx).toNat (output bound words))) a m₀ := by
  subst gpr
  have sixteen := S.sixteen
  have size := S.size
  have few := kept_le (bound := bound) sixteen
  have length := length_output (bound := bound) sixteen
  have loaded : (Bits.ofList 512 words).toBytes = words.flatMap Bits.toBytes :=
    toBytes_ofList (by decide) (by decide) (by rw [sixteen])
  refine Vec.Step.next (.at S.text S.textLow 0 6 rip (by decide) (insn := broadcast)
    (fun j => decodes_of [.avx512f] (by simp [S.avx512f j]) (by decide +kernel))
    fun _ _ _ _ _ => Vec.broadcastGpr_rule S.avx ?_)
  refine Vec.Step.next (.at S.text S.textLow 6 6 rfl (by decide) (insn := load)
    (fun j => decodes_of [.avx512f] (by simp [S.avx512f j]) (by decide +kernel))
    fun _ _ _ plain restarts =>
      Vec.load_rule (v := Bits.ofList 512 words) S.avx plain restarts (Vec.starts_from rfl)
        S.dataLow (loaded ▸ S.data) ?_)
  refine Vec.Step.next (.at S.text S.textLow 12 7 rfl (by decide) (insn := compare)
    (fun j => decodes_of [.avx512f] (by simp [S.avx512f j]) (by decide +kernel))
    fun _ _ _ _ _ => Vec.compare_rule S.avx ?_)
  refine Vec.Step.next (.at S.text S.textLow 19 6 rfl (by decide) (insn := compress)
    (fun j => decodes_of [.avx512f] (by simp [S.avx512f j]) (by decide +kernel))
    fun _ _ _ _ _ => Vec.compress_rule S.avx ?_)
  refine Vec.Step.reaches (fun _ => .inl rfl) (.storeAt (l := (a.int.gpr.get .rdx).toNat)
    (new := output bound words) (old := old) S.text S.textLow S.apart (by rw [length, size])
    (by rw [size]; exact S.notText) 25 6 rfl (by decide) (insn := store)
    (fun j => decodes_of [.avx512f] (by simp [S.avx512f j]) (by decide +kernel))
    fun _ _ _ _ plain part restarts => ?_)
  rw [← stored sixteen] at part restarts ⊢
  refine Vec.store_rule (la := a.int.gpr.get .rdx) (old := old) S.avx plain S.apart
    (Bits.ofList 512 (kept bound words)) ?_ (Vec.starts_from rfl) S.roomLow S.room size part
    restarts ?_
  · rw [← compressed sixteen]
    simp [Vec.Registers.at, Vec.Registers.setVec, Vec.Registers.setMask, Table.get_set', zext_self]
    rw [← rsi]; rfl
  refine .done ⟨rfl, rfl, rfl, ?_, fun i other => ?_, fun k other => ?_⟩
  · simp [Vec.Registers.at, Vec.Registers.setVec, Vec.Registers.setMask, Table.get_set', zext_self]
    rw [← rsi]; rfl
  · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at other
    simp [Vec.Registers.at, Vec.Registers.setVec, Vec.Registers.setMask, Table.get_set', other]
  · simp [Vec.Registers.at, Vec.Registers.setVec, Vec.Registers.setMask, Table.get_set', other]

/-- The step, for use in front of any code that follows it. -/
theorem step (gpr : a.int.gpr = g₀) (rip : a.int.rip = Bits.ofNat 64 base)
    (rsi : Bits.zext 32 (g₀.get .rsi) = bound) :
    Vec.Reaches h f v (Stepped base a (kept bound words).length
      (v.kernel.space.store m₀ (g₀.get .rdx).toNat (output bound words))) a m₀ := by
  have sixteen := S.sixteen
  have few := kept_le (bound := bound) sixteen
  have length := length_output (bound := bound) sixteen
  refine (written S gpr rip rsi).trans ?_
  subst gpr
  rintro b _ ⟨rfl, rip, gpr, marks, vec, mask⟩
  have text : PointsTo v.kernel.space f (v.kernel.space.store m₀ (a.int.gpr.get .rdx).toNat
      (output bound words)) .execute base code :=
    S.text.store_outside S.apart (by have := S.notText; omega)
  refine Vec.Step.next (.at text S.textLow 31 4 rip (by decide) (insn := kmov)
    (fun j => decodes_of [.avx512f] (by simp [S.avx512f j]) (by decide +kernel))
    fun _ _ _ _ _ => Vec.kmovToGpr_rule S.avx ?_)
  refine Vec.Step.next (.at text S.textLow 35 4 rfl (by decide) (insn := count)
    (fun j => decodes_of [.popcnt] (by simp [S.popcnt j]) (by decide +kernel))
    fun _ _ _ _ _ => .ofInt (popcnt32_rule fun fl => ?_))
  refine Vec.Step.next (.at text S.textLow 39 4 rfl (by decide) (insn := leaWords .rdx .rdx .rax)
    (fun _ => decodes_of [] rfl (by decide +kernel))
    fun _ _ _ _ _ => .ofInt (leaWords_rule ?_))
  have number : Bits.zext 64 (Bits.ofNat 32 (kept bound words).length) =
      Bits.ofNat 64 (kept bound words).length := by
    refine BitVec.eq_of_toNat_eq ?_
    simp only [Bits.zext, Bits.ofNat, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
    omega
  have rax := (congrArg (fun n => Bits.zext 64 (Bits.ofNat 32 n))
    (counted (bound := bound) sixteen)).trans number
  rw [← marks] at rax
  refine .done ⟨rfl, rfl, ?_, ?_, fun g other => ?_, vec, mask⟩
  · simpa [IntRegs.set, Vec.Registers.at, Table.get_set'] using rax
  · have shifted := (congrArg (fun y : U64 => y <<< 2) rax).trans scaled
    simpa [IntRegs.set, Vec.Registers.at, Table.get_set', gpr] using shifted
  · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at other
    simp [IntRegs.set, Vec.Registers.at, Table.get_set', other, gpr]

/-- From the first byte of `code` the processor returns to the caller; the kept words, and zeros
after them, are at the output and nothing else in memory changed. -/
theorem correct (gpr : a.int.gpr = g₀) (rip : a.int.rip = Bits.ofNat 64 base) :
    let b := Bits.zext 32 (g₀.get .rsi)
    Vec.Reaches h f v (Returned a ret (kept b words).length
      (v.kernel.space.store m₀ (g₀.get .rdx).toNat (output b words))) a m₀ := by
  intro bound
  have length := length_output (bound := bound) S.sixteen
  refine (step S gpr rip rfl).trans ?_
  subst gpr
  rintro b _ ⟨rfl, rip, rax, rdx, others, vec, mask⟩
  have text : PointsTo v.kernel.space f (v.kernel.space.store m₀ (a.int.gpr.get .rdx).toNat
      (output bound words)) .execute base code :=
    S.text.store_outside S.apart (by have := S.notText; omega)
  have slotSize : ret.toBytes.length = 8 := size_toBytes ..
  have slot : PointsTo v.kernel.space f (v.kernel.space.store m₀ (a.int.gpr.get .rdx).toNat
      (output bound words)) .read (a.int.gpr.get .rsp).toNat ret.toBytes :=
    S.slot.store_outside S.apart (by have := S.notSlot; omega)
  refine Vec.Step.next (.at text S.textLow 43 3 rip (by decide) (insn := .state .vzeroupper)
    (fun j => decodes_of [.avx] (by simp [S.avxCpu j]) (by decide +kernel)) fun _ _ _ _ _ =>
      Vec.vzeroupper_rule S.avx ?_)
  refine Vec.Step.next (.at text S.textLow 46 1 rfl (by decide) (insn := Kernels.ret)
    (fun _ => decodes_of [] rfl (by decide +kernel)) fun _ _ _ plain restarts =>
      .ofInt (ret_rule plain (restarts _ rfl rfl) S.slotAligned S.slotLow
        (others .rsp (by decide)) S.retLow slot ?_))
  refine .done ⟨rfl, rfl, ?_, ?_, ?_, fun g other => ?_, fun i other => ?_, fun i low => ?_, mask⟩
  · simp [IntRegs.set, Vec.Registers.at, Table.get_set']
  · simpa [IntRegs.set, Vec.Registers.at, Table.get_set'] using rax
  · simpa [IntRegs.set, Vec.Registers.at, Table.get_set'] using rdx
  · simp only [List.mem_cons, not_or] at other
    simpa [IntRegs.set, Vec.Registers.at, Table.get_set', other.1] using others g (by simp [other])
  · simp only [Vec.Registers.at, Vec.zeroUpper, Table.get_ofFn, vec i other]
  · simp only [Vec.Registers.at, Vec.zeroUpper, Table.get_ofFn, low, ite_true, Vec.low128_twice]

/-- What the memory of `correct` is: the output bytes at RDX, and every byte outside as before. -/
theorem memory (bound : Bits 32) :
    let M := v.kernel.space.store m₀ (g₀.get .rdx).toNat (output bound words)
    PointsTo v.kernel.space f M .write (g₀.get .rdx).toNat (output bound words) ∧
    ∀ p, p ∉ v.kernel.space.loc .write (g₀.get .rdx).toNat 64 → M.get p = m₀.get p := by
  have length := length_output (bound := bound) S.sixteen
  refine ⟨?_, fun p outside => store_elsewhere (by rwa [length])⟩
  have := S.room.store (bytes := output bound words) S.room S.apart (by rw [length, S.size]; decide)
  rwa [List.drop_eq_nil_of_le (by rw [length, S.size]; decide), List.append_nil] at this

end Kernels.Compact
