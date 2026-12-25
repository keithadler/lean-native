module

public import Kernels.State
public import Kernels.Lanes
public import Kernels.Rules

/-! Rules for vector instructions, and steps for code that lies in memory. -/

@[expose] public section
namespace Kernels
open X86 X86.User X86.User.WpEnv X86.Insn X86.Sem

/-- The operating system has enabled the AVX-512 state. -/
structure Avx512 (h : UserConfig) : Prop where
  osxsave : h.osxsave = true
  state : (h.xcr0.sse && h.xcr0.avx && h.xcr0.opmask && h.xcr0.zmmHi256 && h.xcr0.hi16Zmm) = true

section
variable {h : UserConfig} {r : Regs} {env : Env}

theorem Avx512.wide (avx : Avx512 h) (o : Ordinary h r) : r.xcr0.zmmHi256 = true := by
  have s := avx.state
  simp only [Bool.and_eq_true] at s
  rw [o.system.xcr0.1]
  exact s.1.2

theorem Avx512.enter (avx : Avx512 h) (o : Ordinary h r) {encoding : Encoding}
    (modern : encoding ≠ .legacy) : requireSimd encoding env r = .ret ((), r) := by
  have s := avx.state
  have e := o.system.sse
  simp only [Bool.and_eq_true] at s e
  have em : r.cr0.em = false := by rw [o.system.cr0]; rfl
  have ts : r.cr0.ts = false := by rw [o.system.cr0]; rfl
  have sse : (r.cr4.osfxsr && !r.cr0.em) = true := by rw [e.1, em]; rfl
  have avx' : (r.cr4.osxsave && r.xcr0.sse && r.xcr0.avx) = true := by
    rw [o.system.osxsave, avx.osxsave, o.system.xcr0.1, s.1.1.1.1, s.1.1.1.2]; rfl
  have more : (r.xcr0.opmask && r.xcr0.zmmHi256 && r.xcr0.hi16Zmm) = true := by
    rw [o.system.xcr0.1, s.1.1.2, s.1.2, s.2]; rfl
  refine bind_done rfl ?_
  dsimp only
  rw [sse, avx']
  cases encoding with
  | legacy => exact absurd rfl modern
  | vex => exact bind_done rfl (bind_done rfl (when_false ts))
  | evex =>
    simp only [Bool.true_and]
    rw [more]
    exact bind_done rfl (bind_done rfl (when_false ts))
end

/-- A base register and no more. -/
theorem starts_at {r : Regs} {g : Gpr} {la : U64} (e : r.gpr.get g = la) : Starts r (at_ g) la :=
  ⟨rfl, rfl, by simp [at_, AddrOrigin.value, e]⟩

namespace Vec
variable {s : WpEnv} {a : Registers} {x : InstrState} {r : Regs}
  {Q : Registers → Contents → Prop} {dst left right src : VReg} {length : Length} {lane : Size}

def Registers.setVec (a : Registers) (v : VReg) (y : Bits 512) : Registers :=
  { a with vec := a.vec.set v y }

theorem length_bits : length.bits ≤ 512 ∧ 128 ≤ length.bits ∧ length.bits % 16 = 0 ∧
    length.bits % lane.bits = 0 ∧ length.bits / 8 ≤ pageBytes := by
  cases length <;> cases lane <;> decide

theorem writes {y : Bits length.bits} (avx : Avx512 s.config) (o : Ordinary s.config r)
    {x' : InstrState} (same : x'.saved = x.saved)
    (k : Q ((registers r.user).setVec dst (Bits.zext 512 y)) x'.mem) :
    s.Runs (writeLanes ⟨.evex, length, lane, .none⟩ dst y) r x' fun _ r' y =>
      y.saved = x.saved ∧ ∃ b, r' = withRegisters r b ∧ Q b y.mem :=
  .done (writeLanes_eq nofun (length_bits (lane := lane)).2.1
    length_bits.2.2.2.1 (avx.wide o)) ⟨same, _, rfl, k⟩

/-! ## Registers to registers -/

theorem broadcastGpr_rule (avx : Avx512 s.config) {g : Gpr}
    (k : Q (a.setVec dst (Bits.zext 512 (replicate length.bits
      (Bits.zext lane.bits (a.int.gpr.get g))))) x.mem) :
    Computes s (.simdShuffle (.vpbroadcastGpr lane length .none dst (.reg g))) a x Q := by
  rintro r o rfl
  exact .bind (.done (avx.enter (encoding := .evex) o nofun) (.bind (.done rfl (writes avx o rfl k))))

/-- VPADDB to VPADDQ, VPSUBB, VPANDD, VPMINUD and the other lane-by-lane functions. -/
theorem binary_rule (avx : Avx512 s.config) {op}
    (k : Q (a.setVec dst (Bits.zext 512 (zipLanes lane.bits (fun a b => op.apply a b)
      (Bits.zext length.bits (a.vec.get left)) (Bits.zext length.bits (a.vec.get right))))) x.mem) :
    Computes s (.simdInt (.binary op lane (.vec (.evex length .none dst left (.reg right)))))
      a x Q := by
  rintro r o rfl
  refine .bind (.done (avx.enter (encoding := .evex) o nofun) (.bind (.done rfl (.bind (.done rfl (.bind (.done rfl
    (writes avx o rfl ?_))))))))
  rw [zext_self]
  exact k

/-! ## Memory -/

theorem unaligned {shape : Shape} {at_ : Address} {env : Env} (masking : shape.masking = .none) :
    checkMoveAlignment .unaligned shape at_ env r = .ret (.move, r) := by
  obtain ⟨_, _, _, _⟩ := shape
  cases masking
  refine bind_done rfl ?_
  dsimp only
  split <;> rfl

variable {lane : Lane}

/-- An unmasked load of 16, 32 or 64 bytes at any address. -/
theorem load_rule (avx : Avx512 s.config) {at_ : Address} {la : U64} {v : Bits length.bits}
    (plain : Plain x.saved.user)
    (restarts : ∀ y : InstrState, y.saved = x.saved → y.mem = x.mem → s.Restarts y)
    (starts : ∀ r : Regs, registers r.user = a → Starts r at_ la)
    (low : la.toNat + length.bits / 8 ≤ 2 ^ 47)
    (bytes : PointsTo s.space s.footprint x.mem .read la.toNat v.toBytes)
    (k : Q (a.setVec dst (Bits.zext 512 v)) x.mem) :
    Computes s (.simdMove (.mov .unaligned lane (.evex length .none) dst (.mem at_))) a x Q := by
  rintro r o rfl
  have ⟨_, big, even, _, short⟩ := length_bits (length := length) (lane := .b32)
  refine .bind (.done (avx.enter (encoding := .evex) o nofun) (.bind (.done (unaligned rfl) (.bind ?_))))
  refine SPar.runs (SPar.loadUnmasked (v := v) o plain (starts r rfl) low bytes even (by omega) short)
    (fun y l => restarts y l.saved l.mem.eq) ?_
  rintro _ y l rfl
  exact writes avx o l.saved (l.mem.eq ▸ k)

/-- An unmasked store of 16, 32 or 64 bytes at any address, begun when some of its bytes may be
written already: `m` is the memory before the first attempt. -/
theorem store_rule (avx : Avx512 s.config) {at_ : Address} {la : U64} {m : Contents}
    {old : List Byte} (plain : Plain x.saved.user) (apart : s.space.Apart)
    (value : Bits length.bits) (from_ : Bits.zext length.bits (a.vec.get src) = value)
    (starts : ∀ r : Regs, registers r.user = a → Starts r at_ la)
    (low : la.toNat + length.bits / 8 ≤ 2 ^ 47)
    (room : PointsTo s.space s.footprint m .write la.toNat old) (size : old.length = length.bits / 8)
    (part : (Target.of s.space m la.toNat value.toBytes).Part m x.mem)
    (restarts : ∀ y : InstrState, y.saved = x.saved →
      (Target.of s.space m la.toNat value.toBytes).Part m y.mem → s.Restarts y)
    (k : Q a (s.space.store m la.toNat value.toBytes)) :
    Computes s (.simdMove (.movStore .unaligned lane (.evex length none) at_ src)) a x Q := by
  rintro r o rfl
  subst value
  have ⟨_, big, even, _, short⟩ := length_bits (length := length) (lane := .b32)
  have mapped := Kernels.PointsTo.mapped room
  have writes := room.writes
  rw [size] at mapped writes
  refine .bind (.done (avx.enter (encoding := .evex) o nofun) (.bind (.done (unaligned rfl) (.bind (.done rfl ?_)))))
  refine SPar.runs (SPar.storeUnmasked (w := length.bits)
    (G := Target.of s.space m la.toNat (Bits.zext length.bits (r.vec.get src)).toBytes) o plain
    (starts r rfl) low mapped writes (Target.takes apart room (by rw [size_toBytes, size])) even
    (by omega) short) (fun y l => restarts y l.saved (part.trans l.mem)) ?_
  intro _ y l done
  refine ⟨l.saved, registers r.user, rfl, ?_⟩
  rwa [(part.trans l.mem).whole (by rwa [size_toBytes])]

/-! ## VZEROUPPER -/

def low128 (x : Bits 512) : Bits 512 := Bits.zext 512 (Bits.zext 128 x)

/-- ZMM0 to ZMM15 keep their low 128 bits; the others keep all. -/
def zeroUpper (t : Table VReg (Bits 512)) : Table VReg (Bits 512) :=
  .ofFn fun v => if v.toNat < 16 then low128 (t.get v) else t.get v

theorem low128_twice (x : Bits 512) : low128 (low128 x) = low128 x := by
  refine BitVec.eq_of_getLsbD_eq fun i lt => ?_
  simp only [low128, Bits.zext, BitVec.getLsbD_setWidth]
  by_cases h : i < 128 <;> simp [h, lt]

theorem keepLow (avx : r.xcr0.zmmHi256 = true) {env : Env} (l : List VReg) :
    Sem.forM (keepLowBits 128) l env r = .ret ((),
      { r with vec := l.foldl (fun t v => t.set v (low128 (t.get v))) r.vec }) := by
  induction l generalizing r with
  | nil => rfl
  | cons v l ih =>
    refine bind_done (bind_done readVec_eq (writeVec_eq (encoding := .vex) nofun avx)) ?_
    exact ih (r := setVReg r v _) avx

theorem get_keepLow (l : List VReg) (t : Table VReg (Bits 512)) (v : VReg) :
    (l.foldl (fun t v => t.set v (low128 (t.get v))) t).get v =
      if v ∈ l then low128 (t.get v) else t.get v := by
  induction l generalizing t with
  | nil => simp
  | cons u l ih =>
    rw [List.foldl_cons, ih, Table.get_set']
    by_cases e : v = u
    · subst e; simp [low128_twice]
    · simp [e]

theorem mem_low (v : VReg) :
    v ∈ (List.range Mode.long64.lowVectors).map (Bits.ofNat 5) ↔ v.toNat < 16 := by
  revert v; decide

theorem zeroUpper_eq (t : Table VReg (Bits 512)) :
    ((List.range Mode.long64.lowVectors).map (Bits.ofNat 5)).foldl
      (fun t v => t.set v (low128 (t.get v))) t = zeroUpper t := by
  refine Table.ext _ _ fun v => ?_
  rw [get_keepLow, zeroUpper, Table.get_ofFn]
  simp only [mem_low]

theorem vzero_eq (mode : r.mode = .long64) (wide : r.xcr0.zmmHi256 = true) {env : Env} :
    vzero 128 env r = .ret ((), { r with vec := zeroUpper r.vec }) := by
  refine bind_done rfl ?_
  rw [mode, keepLow wide, zeroUpper_eq]

theorem vzeroupper_rule (avx : Avx512 s.config) (k : Q { a with vec := zeroUpper a.vec } x.mem) :
    Computes s (.state .vzeroupper) a x Q := by
  rintro r o rfl
  exact .bind (.done (avx.enter (encoding := .vex) o nofun)
    (.done (vzero_eq o.mode (avx.wide o)) ⟨rfl, _, rfl, k⟩))

/-! ## Steps -/

/-- The base register of the assertion is the base register of the machine. -/
theorem starts_from {g : Gpr} {la : U64} (e : a.int.gpr.get g = la) (r : Regs)
    (same : registers r.user = a) : Starts r (at_ g) la := by
  subst same; exact starts_at e

variable {h : UserConfig} {f : Footprint} {v : View Linux.interface Linux.State} {m : Contents}

/-- A step from the one memory. -/
theorem Step.next {Q : Registers → Contents → Prop} (now : Step h f v a (· = m) (Reaches h f v Q)) :
    Reaches h f v Q a m := Step.reaches (M := (· = m)) rfl now

/-- An instruction that does not write memory, at `offset` of code that starts at `base`. -/
theorem Step.at {base : Nat} {code : List Byte} {insn : Instr}
    (held : PointsTo v.kernel.space f m .execute base code) (low : base + code.length < 2 ^ 47)
    (offset length : Nat) (rip : a.int.rip = Bits.ofNat 64 (base + offset))
    (inside : offset + length ≤ code.length)
    (decodes : ∀ j, Decodes (h.cfg.cpu j) ((code.drop offset).take length) insn)
    (computes : ∀ onFault env saved,
      let s : WpEnv := ⟨h, v.kernel.space, f, onFault, env⟩
      Plain saved.user →
      (∀ y : InstrState, y.saved = saved → y.mem = m → s.Restarts y) →
      Computes s insn (a.at (Bits.ofNat 64 (base + offset + length))) ⟨saved, m, false⟩ Q) :
    Step h f v a (· = m) Q := by
  have address : a.int.rip.toNat = base + offset := rip ▸ Nat.mod_eq_of_lt (by omega)
  have size : ((code.drop offset).take length).length = length :=
    List.length_take_of_le (List.length_drop ▸ by omega)
  refine ⟨(code.drop offset).take length, insn, Bits.ofNat 64 (base + offset + length), ?_⟩
  rintro _ rfl
  refine ⟨⟨address ▸ (held.drop offset).take length, by omega, decodes, ?_,
    fun _ _ _ => rfl⟩, fun _ _ saved o _ restarts => computes _ _ _ o.user restarts⟩
  rw [size, rip]
  exact (BitVec.ofNat_add ..).symm

/-- An instruction that writes `new` over `old`, which lies apart from the code. -/
theorem Step.storeAt {base : Nat} {code : List Byte} {insn : Instr} {l : Nat} {new old : List Byte}
    (held : PointsTo v.kernel.space f m .execute base code) (low : base + code.length < 2 ^ 47)
    (apart : v.kernel.space.Apart) (size : new.length = old.length)
    (outside : base + code.length ≤ l ∨ l + old.length ≤ base)
    (offset length : Nat) (rip : a.int.rip = Bits.ofNat 64 (base + offset))
    (inside : offset + length ≤ code.length)
    (decodes : ∀ j, Decodes (h.cfg.cpu j) ((code.drop offset).take length) insn)
    (computes : ∀ onFault env saved m',
      let s : WpEnv := ⟨h, v.kernel.space, f, onFault, env⟩
      Plain saved.user → (Target.of v.kernel.space m l new).Part m m' →
      (∀ y : InstrState, y.saved = saved → (Target.of v.kernel.space m l new).Part m y.mem →
        s.Restarts y) →
      Computes s insn (a.at (Bits.ofNat 64 (base + offset + length))) ⟨saved, m', false⟩ Q) :
    Step h f v a ((Target.of v.kernel.space m l new).Part m) Q := by
  have address : a.int.rip.toNat = base + offset := rip ▸ Nat.mod_eq_of_lt (by omega)
  have length' : ((code.drop offset).take length).length = length :=
    List.length_take_of_le (List.length_drop ▸ by omega)
  refine ⟨(code.drop offset).take length, insn, Bits.ofNat 64 (base + offset + length),
    fun m' part => ?_⟩
  have held : PointsTo v.kernel.space f m' .execute base code := by
    refine held.congr fun k a within found _ => (part a).elim id fun e => ?_
    have ⟨j, within', found'⟩ := AddressSpace.mem_loc e.1
    have := apart _ _ _ _ _ found found'
    omega
  refine ⟨⟨address ▸ (held.drop offset).take length, by omega, decodes, ?_,
    fun _ _ _ => rfl⟩, fun _ _ saved o _ restarts => computes _ _ _ _ o.user part restarts⟩
  rw [length', rip]
  exact (BitVec.ofNat_add ..).symm

end Vec
end Kernels
