module

public import Kernels.Reaches

/-! Rules for the instructions of the two specimens that `x86-demo` has no rule for. -/

@[expose] public section
namespace Kernels
open X86 X86.User X86.User.WpEnv X86.Insn X86.Sem
variable {s : WpEnv} {a : IntRegs} {x : InstrState} {r : Regs} {g : Gpr}
  {Q : IntRegs → Contents → Prop}

/-! ## Registers -/

def addImm (g : Gpr) (w : U64) : Instr :=
  .arithmetic (.alu .add .b64 (.inPlace (.reg (.low g) (.imm w))) .set)
def dec (g : Gpr) : Instr := .arithmetic (.unary .dec .b64 (.inPlace (.reg (.low g))) .set)
def zero32 (g : Gpr) : Instr := alu .xor .b32 g g
def movImm32 (g : Gpr) (w : Bits 32) : Instr := .move (.mov .b32 (.reg (.low g) (.imm w)))
def not32 (g : Gpr) : Instr := .arithmetic (.not .b32 (.inPlace (.reg (.low g))))
def at_ (g : Gpr) : Address := ⟨.ds, .regs (some g) none, 0#64, .b64⟩
def addMem (g src : Gpr) : Instr :=
  .arithmetic (.alu .add .b64 (.inPlace (.reg (.low g) (.mem (at_ src)))) .set)
def crc32Mem (g src : Gpr) : Instr := .bitOps (.crc32 .b64 g (.mem (at_ src)))
def ret : Instr := .branch (.ret .b64 0#16)

theorem addImm_rule {w} (k : ∀ f, Q { a.set g (a.gpr.get g + w) with flags := f } x.mem) :
    s.Computes (addImm g w) a x Q := by
  rintro r _ rfl
  exact ⟨rfl, _, rfl, k _⟩

theorem dec_rule (k : ∀ f, f.zf = (a.gpr.get g - 1#64 == 0#64) →
      Q { a.set g (a.gpr.get g - 1#64) with flags := f } x.mem) :
    s.Computes (dec g) a x Q := by
  rintro r _ rfl
  exact ⟨rfl, _, rfl, k _ rfl⟩

theorem zero32_rule (k : ∀ f, Q { a.set g 0#64 with flags := f } x.mem) :
    s.Computes (zero32 g) a x Q := by
  rintro r _ rfl
  have zero (y : Bits 32) : Bits.zext 64 (y ^^^ y) = 0#64 := by simp [Bits.zext]
  rw [← zero (Bits.zext 32 (r.gpr.get g))] at k
  refine ⟨trivial, fun free _ => ?_⟩
  cases free
  · exact ⟨rfl, _, rfl, k _⟩
  · exact ⟨trivial, fun _ _ => ⟨rfl, _, rfl, k _⟩⟩

theorem movImm32_rule {w} (k : Q (a.set g (Bits.zext 64 w)) x.mem) :
    s.Computes (movImm32 g w) a x Q := by
  rintro r _ rfl
  exact ⟨rfl, _, rfl, k⟩

theorem not32_rule (k : Q (a.set g (Bits.zext 64 (~~~(Bits.zext 32 (a.gpr.get g))))) x.mem) :
    s.Computes (not32 g) a x Q := by
  rintro r _ rfl
  exact ⟨rfl, _, rfl, k⟩

/-! ## Memory -/

/-- `Runs.slot` of `x86-demo`, for any segment with base zero and not just SS. -/
theorem Runs.place {la : U64} {kind bytes Q} {seg : Seg} (o : Ordinary s.config r)
    (flat : Segmentation.longModeBase r seg = 0#64) (plain : Plain x.saved.user)
    (restarts : s.Restarts x) (held : PointsTo s.space s.footprint x.mem kind la.toNat bytes)
    (size : bytes.length = 8) (aligned : la.toNat % 8 = 0) (low : la.toNat < 2 ^ 47)
    (k : ∀ loc, loc = s.space.loc kind la.toNat bytes.length → loc.length = 8 →
      (∀ cpu, Physical.tears cpu .ordinary (loc.headD 0) loc.length = .ret false) → Q loc r x) :
    s.Runs (Sem.locate seg la 8 kind) r x Q := by
  have span : Span la 8 := ⟨by omega, by omega⟩
  have ⟨a, (found : s.space.lookup kind la.toNat = some a), _⟩ := held.at (k := 0) (by omega)
  refine .bind (.done (o.linearAligned (.flat flat span) span) ?_)
  refine .bind (.done (o.programAccess _) ?_)
  rw [Physical.locate, show min 8 (pageBytes - la.toNat % pageBytes) = 8 by unfold pageBytes; omega,
    ite_eq_left (by rfl), Physical.locateLines, ite_eq_left (leb_iff.2 (by unfold lineBytes; omega))]
  obtain ⟨m, mapped, rfl⟩ := Option.map_eq_some_iff.1 found
  refine .lift (.bind (.translate plain low found restarts (k _ ?_ rfl fun cpu => ?_)))
  · have next j (within : j < 8) : s.space.lookup kind (la.toNat + j) =
        some (m.frame * pageBytes + la.toNat % pageBytes + j) := by
      have page : (la.toNat + j) / pageBytes = la.toNat / pageBytes := by unfold pageBytes; omega
      rw [AddressSpace.lookup, page, mapped, Option.map_some]
      exact congrArg some (by unfold pageBytes PAddr; omega)
    simp [size, AddressSpace.loc, List.range'_succ, Nat.add_assoc, next, found]
  · have whole : Physical.within 8 (m.frame * pageBytes + la.toNat % pageBytes) 8 = true :=
      leb_iff.2 (by unfold pageBytes; omega)
    simp [Physical.tears, Physical.tearing, List.range'_succ, whole]
    rfl

/-- The second half of a RET that pops no arguments. -/
theorem stay {env} (o : Ordinary s.config r) :
    Sem.moveStack (Bits.zext 64 0#16) env r = .ret ((), r) := by
  rw [WpEnv.moveStack o]
  have still : r.gpr.set .rsp (r.gpr.get .rsp + Bits.zext 64 0#16) = r.gpr := by
    refine Table.ext _ _ fun j => ?_
    rw [Table.get_set']
    split <;> simp [*, Bits.zext]
  rw [still]

variable {la w : U64} (plain : Plain x.saved.user) (restarts : s.Restarts x)
  (aligned : la.toNat % 8 = 0) (low : la.toNat < 2 ^ 47)
include plain restarts aligned low

theorem Runs.loadPlace {Q} {seg : Seg} (o : Ordinary s.config r)
    (flat : Segmentation.longModeBase r seg = 0#64)
    (held : PointsTo s.space s.footprint x.mem .read la.toNat w.toBytes) (k : Q w r x) :
    s.Runs (Sem.locate seg la 8 .read) r x fun loc r y => s.Runs (Sem.load 64 loc) r y Q := by
  refine Runs.place o flat plain restarts held rfl aligned low fun loc here eight whole => ?_
  refine .bind (.done rfl (.lift ?_))
  rw [Physical.load, Physical.split]
  dsimp only
  rw [whole]
  refine ⟨trivial, .inl ⟨here ▸ permits_loc, fun seen same => ?_⟩⟩
  have value : w = 0#64 ||| Bits.zext 64 (seen.read (8 * loc.length) loc) <<< 0 := by
    rw [Contents.read, eight, here, held.seen same, ofBytes_toBytes]
    simp [Bits.zext]
  rwa [value] at k

/-- A 64-bit load through a register, as any instruction with such an operand makes it. -/
theorem Runs.readAt {Q} {src : Gpr} (o : Ordinary s.config r) (address : r.gpr.get src = la)
    (held : PointsTo s.space s.footprint x.mem .read la.toNat w.toBytes) (k : Q w r x) :
    s.Runs (readMem .b64 (at_ src)) r x Q := by
  have offset : effectiveAddress (at_ src) s.env r = .ret (la, r) := by
    refine bind_done rfl ?_
    simp [at_, AddrOrigin.value, address, Bits.zext, pure]
  refine .bind (.bind (.done offset ?_))
  exact Runs.loadPlace plain restarts aligned low o rfl held k

theorem addMem_rule {src : Gpr} (address : a.gpr.get src = la)
    (held : PointsTo s.space s.footprint x.mem .read la.toNat w.toBytes)
    (k : ∀ f, Q { a.set g (a.gpr.get g + w) with flags := f } x.mem) :
    s.Computes (addMem g src) a x Q := by
  rintro r o rfl
  refine .bind (.done rfl (.bind ?_))
  exact Runs.readAt plain restarts aligned low o address held ⟨rfl, _, rfl, k _⟩

theorem crc32Mem_rule {src : Gpr} (address : a.gpr.get src = la)
    (held : PointsTo s.space s.footprint x.mem .read la.toNat w.toBytes)
    (k : Q (a.set g (Bits.zext 64 (crc32c (Bits.zext 32 (a.gpr.get g)) w))) x.mem) :
    s.Computes (crc32Mem g src) a x Q := by
  rintro r o rfl
  refine .bind (.done rfl (.bind (.done rfl (.bind ?_))))
  exact Runs.readAt plain restarts aligned low o address held ⟨rfl, _, rfl, k⟩

theorem ret_rule (rsp : a.gpr.get .rsp = la) (target : w.toNat < 2 ^ 47)
    (held : PointsTo s.space s.footprint x.mem .read la.toNat w.toBytes)
    (k : Q { a.set .rsp (la + 8#64) with rip := w } x.mem) :
    s.Computes ret a x Q := by
  rintro r o rfl
  subst rsp
  have shadow : r.shadowActive = false := by
    simp [Regs.shadowActive, Regs.shadowEnabled, o.enforcement, CetControl.ofBits, Bits.bit]
  refine .bind (.done rfl (.bind (.bind (.done rfl ?_))))
  rw [shadow]
  show s.Runs (popValue 64) _ _ _
  refine .bind (.done (WpEnv.stackOffset o) (.bind ?_))
  rw [BitVec.add_zero]
  refine .mono (.loadSlot plain restarts aligned low o held ?_) fun _ _ _ => .bind
  refine .bind (.done (WpEnv.moveStack o) (.done rfl (.bind ?_)))
  have o' : Ordinary s.config { r with gpr := r.gpr.set .rsp (r.gpr.get .rsp + 8#64) } :=
    ⟨{ o.user with }, o.system, o.hidden⟩
  have whole : Bits.zext 64 w = w := by simp [Bits.zext]
  show s.Runs (X86.Sem.jump (Bits.zext 64 w)) _ _ _
  rw [whole]
  refine .jump o' target (.done (stay (o'.setRip w)) ?_)
  exact ⟨rfl, _, rfl, k⟩

end Kernels
