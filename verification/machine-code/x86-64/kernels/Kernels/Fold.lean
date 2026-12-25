module

public import Kernels.Rules

/-! Functions whose code is one loop that folds an array of 64-bit words into RAX. The loop body is
any one instruction; the rest is the same for all of them. -/

@[expose] public section
namespace Kernels
open X86 X86.User X86.User.Linux X86.Insn

/-- What a call of `code` at `base` assumes of memory and of the registers `g₀`: `words` at RDI,
their number in RSI, and the return address on the stack. The footprint makes these bytes
readable and, during the call, unwritten by others. Lengths are bounded by the lower half of the
address space only: `8 * words.length ≤ 2 ^ 47 - RDI`. -/
structure Call (h : UserConfig) (f : Footprint) (v : View interface State) (m : Contents)
    (code : List Byte) (base : Nat) (words : List U64) (ret : U64) (g₀ : Table Gpr U64) :
    Prop where
  text : PointsTo v.kernel.space f m .execute base code
  textLow : base + code.length < 2 ^ 47
  count : g₀.get .rsi = Bits.ofNat 64 words.length
  data : PointsTo v.kernel.space f m .read (g₀.get .rdi).toNat (words.flatMap Bits.toBytes)
  dataLow : (g₀.get .rdi).toNat + 8 * words.length ≤ 2 ^ 47
  dataAligned : (g₀.get .rdi).toNat % 8 = 0
  slot : PointsTo v.kernel.space f m .read (g₀.get .rsp).toNat ret.toBytes
  slotLow : (g₀.get .rsp).toNat < 2 ^ 47
  slotAligned : (g₀.get .rsp).toNat % 8 = 0
  retLow : ret.toNat < 2 ^ 47

/-- The state after the return: the result in RAX, RIP at the return address, RSP 8
higher, the same memory, and every integer register but RAX, RDI, RSI and RSP as before. -/
structure Returned (g₀ : Table Gpr U64) (ret result : U64) (m : Contents) (b : IntRegs)
    (m' : Contents) : Prop where
  rax : b.gpr.get .rax = result
  rip : b.rip = ret
  rsp : b.gpr.get .rsp = g₀.get .rsp + 8#64
  kept : ∀ g, g ∉ [.rsp, .rax, .rdi, .rsi] → b.gpr.get g = g₀.get g
  memory : m' = m

/-- Only RAX, RDI and RSI have changed. -/
def Keeps (g₀ g : Table Gpr U64) : Prop := ∀ r, r ∉ [.rax, .rdi, .rsi] → g.get r = g₀.get r

variable {h : UserConfig} {f : Footprint} {v : View interface State} {m : Contents}
  {code : List Byte} {base : Nat} {words : List U64} {ret : U64} {g₀ g : Table Gpr U64}
  {a : IntRegs} {Q : IntRegs → Contents → Prop}

theorem Keeps.set {r w} (k : Keeps g₀ g) (own : r ∈ [.rax, .rdi, .rsi]) :
    Keeps g₀ (g.set r w) := fun r' other => by
  rw [Table.get_set']
  split
  · next e => exact absurd (e ▸ own) other
  · exact k r' other

theorem Call.returns {result : U64} (C : Call h f v m code base words ret g₀) (k : Keeps g₀ a.gpr)
    (offset : Nat) (rip : a.rip = Bits.ofNat 64 (base + offset)) (inside : offset + 1 ≤ code.length)
    (decodes : ∀ j, Decodes (h.cfg.cpu j) ((code.drop offset).take 1) Kernels.ret)
    (rax : a.gpr.get .rax = result) : Reaches h f v (Returned g₀ ret result m) a m := by
  refine Step.reaches (.at C.text C.textLow offset 1 rip inside decodes
    fun _ _ _ plain restarts => ?_)
  refine ret_rule plain restarts C.slotAligned C.slotLow (k .rsp (by decide)) C.retLow C.slot ?_
  refine .done ⟨?_, rfl, ?_, fun g other => ?_, rfl⟩
  · simpa [IntRegs.set, Table.get_set'] using rax
  · simp [IntRegs.set, Table.get_set']
  · simp only [List.mem_cons, not_or] at other
    simpa [IntRegs.set, Table.get_set', other.1] using k g (by simp [other])

/-- `body` replaces RAX by `op` of it and the word at RDI. -/
def Folds (body : Instr) (op : U64 → U64 → U64) : Prop :=
  ∀ (s : WpEnv) (a : IntRegs) (x : InstrState) (la w : U64) (Q : IntRegs → Contents → Prop),
    Plain x.saved.user → s.Restarts x → la.toNat % 8 = 0 → la.toNat < 2 ^ 47 →
    a.gpr.get .rdi = la → PointsTo s.space s.footprint x.mem .read la.toNat w.toBytes →
    (∀ fl, Q { a.set .rax (op (a.gpr.get .rax) w) with flags := fl } x.mem) → s.Computes body a x Q

/-- `code` has at `start` the loop `body; add rdi, 8; dec rsi; jne start`. -/
structure IsLoop (h : UserConfig) (code : List Byte) (start size : Nat) (body : Instr)
    (back : U64) : Prop where
  body : ∀ j, Decodes (h.cfg.cpu j) ((code.drop start).take size) body
  advance : ∀ j, Decodes (h.cfg.cpu j) ((code.drop (start + size)).take 4) (addImm .rdi 8#64)
  count : ∀ j, Decodes (h.cfg.cpu j) ((code.drop (start + size + 4)).take 3) (dec .rsi)
  jump : ∀ j, Decodes (h.cfg.cpu j) ((code.drop (start + size + 7)).take 2)
    (.branch (.jcc .notEqual .b64 back))
  offset : back + Bits.ofNat 64 (size + 9) = 0#64
  inside : start + size + 9 ≤ code.length

theorem back_to {start size : Nat} {back : U64} (e : back + Bits.ofNat 64 (size + 9) = 0#64) :
    Bits.ofNat 64 (base + (start + size + 7) + 2) + back = Bits.ofNat 64 (base + start) := by
  rw [show base + (start + size + 7) + 2 = (base + start) + (size + 9) by omega]
  simp only [Bits.ofNat, BitVec.ofNat_add (base + start)] at e ⊢
  rw [BitVec.add_assoc, BitVec.add_comm _ back, e, BitVec.add_zero]

/-- One turn of the loop. -/
theorem turn {start size : Nat} {body : Instr} {back : U64} {op : U64 → U64 → U64}
    (L : IsLoop h code start size body back) (folds : Folds body op)
    (text : PointsTo v.kernel.space f m .execute base code) (textLow : base + code.length < 2 ^ 47)
    (w : U64) (words : List U64) (a : IntRegs) (k : Keeps g₀ a.gpr)
    (rip : a.rip = Bits.ofNat 64 (base + start))
    (count : a.gpr.get .rsi = Bits.ofNat 64 (words.length + 1))
    (data : PointsTo v.kernel.space f m .read (a.gpr.get .rdi).toNat
      ((w :: words).flatMap Bits.toBytes))
    (dataLow : (a.gpr.get .rdi).toNat + 8 * (words.length + 1) ≤ 2 ^ 47)
    (aligned : (a.gpr.get .rdi).toNat % 8 = 0)
    (leave : ∀ b : IntRegs, Keeps g₀ b.gpr → b.rip = Bits.ofNat 64 (base + (start + size + 9)) →
      b.gpr.get .rdi = a.gpr.get .rdi + 8#64 → words = [] →
      b.gpr.get .rax = op (a.gpr.get .rax) w → Reaches h f v Q b m)
    (again : ∀ b : IntRegs, Keeps g₀ b.gpr → b.rip = Bits.ofNat 64 (base + start) →
      b.gpr.get .rsi = Bits.ofNat 64 words.length → b.gpr.get .rdi = a.gpr.get .rdi + 8#64 →
      b.gpr.get .rax = op (a.gpr.get .rax) w → words ≠ [] → Reaches h f v Q b m) :
    Reaches h f v Q a m := by
  have inside := L.inside
  have fewer : Bits.ofNat 64 (words.length + 1) - 1#64 = Bits.ofNat 64 words.length := by
    simp only [Bits.ofNat, BitVec.ofNat_add, BitVec.add_sub_cancel]
  rw [List.flatMap_cons] at data
  refine Step.reaches (.at text textLow start size rip (by omega) L.body
    fun _ _ _ plain restarts => folds _ _ _ _ w _ plain restarts aligned (by omega) rfl data.left
      fun _ => ?_)
  refine Step.reaches (.at text textLow (start + size) 4
    (congrArg (Bits.ofNat 64) (by omega)) (by omega)
    L.advance fun _ _ _ _ _ => addImm_rule fun _ => ?_)
  refine Step.reaches (.at text textLow (start + size + 4) 3
    (congrArg (Bits.ofNat 64) (by omega)) (by omega)
    L.count fun _ _ _ _ _ => dec_rule fun flags zero => ?_)
  have rsi : ∀ x y : U64, (((a.gpr.set .rax x).set .rdi y).get .rsi) =
      Bits.ofNat 64 (words.length + 1) := fun _ _ => by simp [Table.get_set', count]
  simp only [IntRegs.set, rsi, fewer] at zero ⊢
  have kept : ∀ x y z : U64, Keeps g₀ (((a.gpr.set .rax x).set .rdi y).set .rsi z) := fun _ _ _ =>
    ((k.set (by decide)).set (by decide)).set (by decide)
  refine Step.reaches (.at text textLow (start + size + 7) 2
    (congrArg (Bits.ofNat 64) (by omega)) (by omega)
    L.jump fun _ _ _ _ _ => .jcc ?_ (fun more => ?_) fun last => ?_)
  · rw [back_to L.offset]
    exact Nat.lt_of_le_of_lt (Nat.mod_le ..) (by omega)
  · refine again _ (kept _ _ _) (back_to L.offset) ?_ ?_ ?_ ?_
    · simp [Table.get_set']
    · simp [Table.get_set']
    · simp [Table.get_set']
    · rintro rfl
      simp [Cond.holds, zero] at more
  · refine leave _ (kept _ _ _) (congrArg (Bits.ofNat 64) (by omega)) ?_ ?_ ?_
    · simp [Table.get_set']
    · simp only [Cond.holds, zero, Bool.not_eq_false', beq_iff_eq] at last
      have := congrArg BitVec.toNat last
      simp only [Bits.ofNat, BitVec.toNat_ofNat] at this
      exact List.length_eq_zero_iff.1 (by omega)
    · simp [Table.get_set']

theorem IsLoop.fold {start size : Nat} {body : Instr} {back : U64} {op : U64 → U64 → U64}
    (L : IsLoop h code start size body back) (folds : Folds body op)
    {R : U64 → IntRegs → Contents → Prop}
    (text : PointsTo v.kernel.space f m .execute base code) (textLow : base + code.length < 2 ^ 47)
    (after : ∀ b result, Keeps g₀ b.gpr → b.rip = Bits.ofNat 64 (base + (start + size + 9)) →
      b.gpr.get .rax = result → Reaches h f v (R result) b m) :
    ∀ (w : U64) (words : List U64) (a : IntRegs), Keeps g₀ a.gpr →
      a.rip = Bits.ofNat 64 (base + start) → a.gpr.get .rsi = Bits.ofNat 64 (words.length + 1) →
      PointsTo v.kernel.space f m .read (a.gpr.get .rdi).toNat ((w :: words).flatMap Bits.toBytes) →
      (a.gpr.get .rdi).toNat + 8 * (words.length + 1) ≤ 2 ^ 47 → (a.gpr.get .rdi).toNat % 8 = 0 →
      Reaches h f v (R ((w :: words).foldl op (a.gpr.get .rax))) a m := by
  intro w words
  induction words generalizing w with
  | nil =>
    intro a k rip count data dataLow aligned
    exact turn L folds text textLow w [] a k rip count data dataLow aligned
      (fun b k rip _ _ rax => after b _ k rip rax) nofun
  | cons w' words ih =>
    intro a k rip count data dataLow aligned
    refine turn L folds text textLow w (w' :: words) a k rip count data dataLow aligned
      nofun fun b k rip count rdi rax _ => ?_
    rw [List.foldl_cons, ← rax]
    have next : (b.gpr.get .rdi).toNat = (a.gpr.get .rdi).toNat + 8 :=
      rdi ▸ toNat_add (k := 8) (by simp at dataLow; omega)
    refine ih w' b k rip count ?_ (by simp at dataLow; omega) (by omega)
    rw [next]
    exact data.drop 8

end Kernels
