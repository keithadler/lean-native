import ArmLower.Bits

/-!
# One operation on words

Operands, arithmetic and memory accesses, and the relation `Sim` between registers with flat memory and
the machine.
-/

namespace ArmLower

open Arm64 AsmCore Feas LeanNative.Loop.Mach LeanNative.Backend.TargetIR
open LeanNative.Loop hiding St

variable {wr : BitVec 64 → Prop} {K : List Nat} {s : St} {P : St → Prop}

/-! ## Operands -/

def ov (s : St) : Opd Nat → BitVec 64
  | .reg n => rg s n
  | .imm v => v

theorem Same.ov {u : St} (h : Same K s u) (hK : ∀ n ∈ K, 16 ≤ n) {o : Opd Nat} (ho : okO o = true) :
    ov u o = ov s o := by
  cases o with
  | imm v => rfl
  | reg n =>
    have hn : n < 16 := of_decide_eq_true ho
    exact h.reg n (by omega) fun e => by have := hK n e; omega

theorem Same.opR {u : St} (h : Same K s u) {k : Nat} (hk : k < 31) (hK : ∀ n ∈ K, 16 ≤ n ∧ n ≠ k)
    {o : Opd Nat} (ho : okO o = true) : u.readReg64 (opR k o).2 = s.readReg64 (opR k o).2 := by
  cases o with
  | reg n =>
    have hn : n < 16 := of_decide_eq_true ho
    rw [ArmLower.opR, read_x _ (by omega), read_x _ (by omega)]
    exact h.reg n (by omega) fun e => by have := (hK n e).1; omega
  | imm v =>
    rw [ArmLower.opR]
    split
    · rfl
    · rw [read_x _ hk, read_x _ hk]
      exact h.reg k (by omega) fun e => (hK k e).2 rfl

theorem movk_goes {d i : Nat} {v : BitVec 64} (hd : d < 31) (hK : d ∈ K) (h : rg s d = lo v i) :
    Goes wr K (movk d v i) s fun u => u.pstate = s.pstate ∧ rg u d = lo v (i + 1) := by
  rw [movk]
  split
  · rename_i h0
    exact .nil ⟨rfl, h.trans (lo_skip v i h0)⟩
  · refine .one hd hK ?_ nofun
    rw [← lo_succ, ← h, ← read_x s hd]
    rfl

theorem movImm_goes {d : Nat} (v : BitVec 64) (hd : d < 31) (hK : d ∈ K) :
    Goes wr K (movImm d v) s fun u => u.pstate = s.pstate ∧ rg u d = v := by
  rw [movImm]
  split
  · rename_i h
    refine .one hd hK ?_ nofun
    have : ~~~(((part (~~~v) 0).setWidth 64) <<< 0) = v := by
      rw [BitVec.shiftLeft_zero, ← h, BitVec.not_not]
    conv => rhs; rw [← this]
    rfl
  · refine Goes.after (is := [_]) (.one hd hK (v := lo v 1) (by rw [← lo_one]; rfl) nofun) (fun _ h => h) ?_
    rintro u - ⟨h1, h2⟩
    refine (movk_goes hd hK h2).after (fun _ h => h) ?_
    rintro u2 - ⟨h3, h4⟩
    refine (movk_goes hd hK h4).after (fun _ h => h) ?_
    rintro u3 - ⟨h5, h6⟩
    refine (movk_goes hd hK h6).imp ?_
    rintro u4 ⟨h7, h8⟩
    exact ⟨h7.trans (h5.trans (h3.trans h1)), h8.trans (lo_four v)⟩

theorem opR_goes {k : Nat} (hk : k < 31) {o : Opd Nat} (ho : okO o = true) :
    Goes wr [k] (opR k o).1 s fun u => u.pstate = s.pstate ∧ u.readReg64 (opR k o).2 = ov s o := by
  cases o with
  | reg n =>
    have hn : n < 16 := of_decide_eq_true ho
    exact .nil ⟨rfl, read_x _ (by omega)⟩
  | imm v =>
    rw [opR]
    split
    · rename_i h; exact .nil ⟨rfl, h.symm⟩
    · refine (movImm_goes v hk (List.mem_singleton.2 rfl)).imp ?_
      rintro u ⟨h1, h2⟩
      exact ⟨h1, (read_x _ hk).trans h2⟩

theorem two_goes {a b : Opd Nat} {f : Reg → Reg → Arm} (ha : okO a = true) (hb : okO b = true)
    (h16 : 16 ∈ K) (h17 : 17 ∈ K)
    (k : ∀ u r q, Same [16, 17] s u → u.pstate = s.pstate → u.readReg64 r = ov s a →
      u.readReg64 q = ov s b → Goes wr K (f r q) u P) : Goes wr K (two a b f) s P := by
  refine (opR_goes (k := 16) (by omega) ha).after (by simpa using h16) ?_
  rintro u hu ⟨h1, h2⟩
  refine (opR_goes (k := 17) (by omega) hb).after (by simpa using h17) ?_
  rintro t ht ⟨h3, h4⟩
  refine k t _ _ (hu.trans ht) (h3.trans h1) ?_ ?_
  · rw [ht.opR (by omega) (by simp) ha, h2]
  · rw [h4, hu.ov (by simp) hb]

/-! ## Arithmetic -/

theorem imm12_some {o : Opd Nat} {c : BitVec 12} (h : imm12 o = some c) : ov s o = c.setWidth 64 := by
  cases o with
  | reg n => cases h
  | imm v =>
    rw [imm12] at h
    split at h
    · rename_i e; cases h; exact e
    · cases h

theorem addSub_goes {op : AddSubOp} {d : Reg} {a b : Opd Nat} (ha : okO a = true) (hb : okO b = true)
    (h16 : 16 ∈ K) (h17 : 17 ∈ K)
    (ki : ∀ r c, s.readReg64 r = ov s a → c.setWidth 64 = ov s b →
      Goes wr K [.addSubImm .W64 op d r c false] s P)
    (ks : ∀ u r q, Same [16, 17] s u → u.readReg64 r = ov s a → u.readReg64 q = ov s b →
      Goes wr K [.addSubShift .W64 op d r q .LSL 0] u P) : Goes wr K (addSub op d a b) s P := by
  cases a with
  | imm v => exact two_goes ha hb h16 h17 fun u r q hu _ => ks u r q hu
  | reg n =>
    have hn : n < 16 := of_decide_eq_true ha
    cases h : imm12 b with
    | none =>
      simp only [addSub, h]
      exact two_goes ha hb h16 h17 fun u r q hu _ => ks u r q hu
    | some c =>
      simp only [addSub, h]
      exact ki _ _ (read_x _ (by omega)) (imm12_some h).symm

theorem x_add (d : Reg) (r q : Reg) : execInstPure (.addSubShift .W64 .ADD d r q .LSL 0) s =
    (s.writeReg64 d (s.readReg64 r + s.readReg64 q)).advancePC := by
  rw [← awc_add]; simp [execInstPure, evalAddSub, shiftVal, shift64, CpuState.readReg, CpuState.writeReg]

theorem x_sub (d : Reg) (r q : Reg) : execInstPure (.addSubShift .W64 .SUB d r q .LSL 0) s =
    (s.writeReg64 d (s.readReg64 r - s.readReg64 q)).advancePC := by
  rw [← awc_sub]; simp [execInstPure, evalAddSub, shiftVal, shift64, CpuState.readReg, CpuState.writeReg]

theorem x_cmp (r q : Reg) : execInstPure (.addSubShift .W64 .SUBS .xzr r q .LSL 0) s =
    (s.setPState (flags (s.readReg64 r) (s.readReg64 q))).advancePC := by
  simp [execInstPure, evalAddSub, shiftVal, shift64, CpuState.readReg, CpuState.writeReg, CpuState.writeReg64, flags]

theorem x_addI (d r : Reg) (c : BitVec 12) : execInstPure (.addSubImm .W64 .ADD d r c false) s =
    (s.writeReg64 d (s.readReg64 r + c.setWidth 64)).advancePC := by
  rw [← awc_add]; simp [execInstPure, evalAddSub, CpuState.readReg, CpuState.writeReg]

theorem x_subI (d r : Reg) (c : BitVec 12) : execInstPure (.addSubImm .W64 .SUB d r c false) s =
    (s.writeReg64 d (s.readReg64 r - c.setWidth 64)).advancePC := by
  rw [← awc_sub]; simp [execInstPure, evalAddSub, CpuState.readReg, CpuState.writeReg]

theorem x_cmpI (r : Reg) (c : BitVec 12) : execInstPure (.addSubImm .W64 .SUBS .xzr r c false) s =
    (s.setPState (flags (s.readReg64 r) (c.setWidth 64))).advancePC := by
  simp [execInstPure, evalAddSub, CpuState.readReg, CpuState.writeReg, CpuState.writeReg64, flags]

theorem x_logic (op : LogicalOp) (d r q : Reg) (f : BitVec 64 → BitVec 64 → BitVec 64)
    (h : ∀ a b p, evalLogical .W64 op a b p = (f a b, none)) :
    execInstPure (.logicalShift .W64 op d r q .LSL 0) s =
      (s.writeReg64 d (f (s.readReg64 r) (s.readReg64 q))).advancePC := by
  simp [execInstPure, h, shiftVal, shift64, CpuState.readReg, CpuState.writeReg]

theorem flags_goes {i : Arm64.Instr} {p : PState} (h : execInstPure i s = (s.setPState p).advancePC)
    (hn : i ≠ .system false 0#16) : Goes wr K [i] s fun u => u.pstate = p := by
  exact .step h hn rfl ⟨rfl, rfl, rfl, fun _ _ _ => rfl, fun _ _ _ => rfl⟩ rfl

theorem cmp_goes {c : Cond Nat} (hc : okC c = true) :
    Goes wr [16, 17] (cmp c) s fun u => u.pstate = flags (ov s c.a) (ov s c.b) := by
  simp only [okC, Bool.and_eq_true] at hc
  refine addSub_goes hc.1 hc.2 (by simp) (by simp) (fun r q h h' => ?_) fun u r q _ h h' => ?_
  · rw [← h, ← h']; exact flags_goes (x_cmpI _ _) nofun
  · rw [← h, ← h']; exact flags_goes (x_cmp _ _) nofun

section
variable {d : Nat} {a b : Opd Nat}

theorem Goes.val {i : Arm64.Instr} {v w : BitVec 64} (hd : d < 31) (hK : d ∈ K)
    (h : execInstPure i s = (s.writeReg64 (x d) v).advancePC) (hv : v = w) (hn : i ≠ .system false 0#16) :
    Goes wr K [i] s fun u => rg u d = w :=
  (Goes.one hd hK h hn).imp fun _ h => h.2.trans hv

theorem shift_goes {op : DataProc2Op} {f : Nat → BitfieldOp × Nat × Nat} {sh : BitVec 64 → Nat → BitVec 64}
    (hr : ∀ (s : St) r q, execInstPure (.dataProc2 .W64 op (x d) r q) s =
      (s.writeReg64 (x d) (sh (s.readReg64 r) ((s.readReg64 q).toNat % 64))).advancePC)
    (hi : ∀ k, k < 64 → ∀ a b, evalBitfield .W64 (f k).1 a b (f k).2.1 (f k).2.2 = sh b k)
    (hd : d < 31) (hK : d ∈ K) (h16 : 16 ∈ K) (ha : okO a = true) (hb : okO b = true) :
    Goes wr K (shift op f d a b) s fun u => rg u d = sh (ov s a) ((ov s b).toNat % 64) := by
  cases b with
  | reg n =>
    have hn : n < 16 := of_decide_eq_true hb
    refine (opR_goes (k := 16) (by omega) ha).after (by simpa using h16) ?_
    rintro u hu ⟨-, h2⟩
    refine .val hd hK (hr _ _ _) ?_ nofun
    rw [h2, read_x _ (by omega), ← hu.ov (o := .reg n) (by simp) hb]; rfl
  | imm v =>
    refine (opR_goes (k := 16) (by omega) ha).after (by simpa using h16) ?_
    rintro u hu ⟨-, h2⟩
    refine .val hd hK rfl ?_ nofun
    refine (hi _ (Nat.mod_lt _ (by omega)) _ _).trans ?_
    rw [← h2]; rfl

theorem udiv_ite (a b : BitVec 64) : (if b == 0#64 then 0#64 else a / b) = a / b := by
  split
  · rename_i h; rw [beq_iff_eq.1 h]; exact BitVec.udiv_zero.symm
  · rfl

theorem x_udiv (d r q : Reg) : execInstPure (.dataProc2 .W64 .UDIV d r q) s =
    (s.writeReg64 d (s.readReg64 r / s.readReg64 q)).advancePC := by
  rw [← udiv_ite]; rfl

theorem msub (a b : BitVec 64) : a - a / b * b = a % b := by
  rw [BitVec.sub_eq_iff_eq_add]
  apply BitVec.eq_of_toNat_eq
  have h := Nat.mod_add_div a.toNat b.toNat
  rw [Nat.mul_comm] at h
  rw [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_udiv, BitVec.toNat_umod, Nat.add_mod_mod, h,
    Nat.mod_eq_of_lt a.isLt]

theorem rem_goes {e : Nat} {rn rm : Reg} {v w : BitVec 64} (he : e < 31) (hd : d < 31) (heK : e ∈ K)
    (hK : d ∈ K) (hv : s.readReg64 rn = v) (hw : s.readReg64 rm = w)
    (hn : ∀ u, Same [e] s u → u.readReg64 rn = s.readReg64 rn ∧ u.readReg64 rm = s.readReg64 rm) :
    Goes wr K [.dataProc2 .W64 .UDIV (x e) rn rm, .dataProc3 .W64 .MSUB (x d) (x e) rm rn] s
      fun u => rg u d = v % w := by
  refine Goes.after (is := [_]) (K := [e]) (.one he (List.mem_singleton.2 rfl) (x_udiv _ _ _) nofun)
    (by simpa using heK) ?_
  rintro u hu ⟨-, h⟩
  refine .val hd hK rfl ?_ nofun
  rw [read_x _ he, h, (hn u hu).1, (hn u hu).2, hv, hw, msub]

theorem bin_goes {op : BinOp} (hd : d < 16) (hK : d ∈ K) (h16 : 16 ∈ K) (h17 : 17 ∈ K) (ha : okO a = true)
    (hb : okO b = true) : Goes wr K (bin d op a b) s fun u => rg u d = op.eval (ov s a) (ov s b) := by
  have hd' : d < 31 := by omega
  cases op with
  | add =>
    exact addSub_goes ha hb h16 h17 (fun r c h h' => .val hd' hK (x_addI _ _ _) (by rw [h, h']; rfl) nofun)
      fun u r q _ h h' => .val hd' hK (x_add _ _ _) (by rw [h, h']; rfl) nofun
  | sub =>
    exact addSub_goes ha hb h16 h17 (fun r c h h' => .val hd' hK (x_subI _ _ _) (by rw [h, h']; rfl) nofun)
      fun u r q _ h h' => .val hd' hK (x_sub _ _ _) (by rw [h, h']; rfl) nofun
  | mul =>
    rw [bin]
    exact two_goes ha hb h16 h17 fun u r q _ _ h h' =>
      .val hd' hK rfl (by rw [h, h']; exact BitVec.zero_add _) nofun
  | udiv =>
    rw [bin]
    exact two_goes ha hb h16 h17 fun u r q _ _ h h' => .val hd' hK (x_udiv _ _ _) (by rw [h, h']; rfl) nofun
  | and_ =>
    rw [bin, logic]
    exact two_goes ha hb h16 h17 fun u r q _ _ h h' =>
      .val hd' hK (x_logic .AND _ _ _ (· &&& ·) fun _ _ _ => rfl) (by rw [h, h']; rfl) nofun
  | or_ =>
    rw [bin, logic]
    exact two_goes ha hb h16 h17 fun u r q _ _ h h' =>
      .val hd' hK (x_logic .ORR _ _ _ (· ||| ·) fun _ _ _ => rfl) (by rw [h, h']; rfl) nofun
  | xor =>
    rw [bin, logic]
    exact two_goes ha hb h16 h17 fun u r q _ _ h h' =>
      .val hd' hK (x_logic .EOR _ _ _ (· ^^^ ·) fun _ _ _ => rfl) (by rw [h, h']; rfl) nofun
  | shl =>
    rw [bin]
    exact shift_goes (sh := fun a k => a <<< k) (fun _ _ _ => rfl) (fun k hk a b => bf_lsl a b k hk) hd' hK h16 ha hb
  | lshr =>
    rw [bin]
    exact shift_goes (sh := fun a k => a >>> k) (fun _ _ _ => rfl) (fun k hk a b => bf_lsr a b k hk) hd' hK h16 ha hb
  | ashr =>
    rw [bin]
    exact shift_goes (sh := fun a k => a.sshiftRight k) (fun _ _ _ => rfl) (fun k hk a b => bf_asr a b k hk)
      hd' hK h16 ha hb
  | urem =>
    cases a with
    | reg n =>
      have hn : n < 16 := of_decide_eq_true ha
      refine (opR_goes (k := 17) (by omega) hb).after (by simpa using h17) ?_
      rintro u hu ⟨-, h2⟩
      refine rem_goes (by omega) hd' h16 hK ?_ h2 fun t ht => ⟨?_, ht.opR (by omega) (by simp) hb⟩
      · rw [read_x _ (by omega)]; exact hu.ov (o := .reg n) (by simp) ha
      · rw [read_x _ (by omega), read_x _ (by omega)]; exact ht.ov (o := .reg n) (by simp) ha
    | imm v =>
      cases b with
      | imm w => exact (movImm_goes (v % w) hd' hK).imp fun _ h => h.2
      | reg n =>
        have hn : n < 16 := of_decide_eq_true hb
        refine (movImm_goes (d := 16) (K := [16]) v (by omega) (by simp)).after (by simpa using h16) ?_
        rintro u hu ⟨-, h2⟩
        refine rem_goes (by omega) hd' h17 hK ?_ ?_ fun t ht => ⟨?_, ?_⟩
        · rw [read_x _ (by omega)]; exact h2
        · rw [read_x _ (by omega)]; exact hu.ov (o := .reg n) (by simp) hb
        · rw [read_x _ (by omega), read_x _ (by omega)]; exact ht.reg 16 (by omega) (by simp)
        · rw [read_x _ (by omega), read_x _ (by omega)]; exact ht.ov (o := .reg n) (by simp) hb

end

/-! ## Memory -/

theorem address_goes {n b : Nat} {o : Opd Nat} (hb : b < 16) (ho : okO o = true) :
    Goes wr [17] (address n b o).1 s fun u =>
      evalAddrMode u (address n b o).2 = (rg s b + ov s o, none) ∧
        checkAddrSPAligned u (address n b o).2 = true := by
  cases o with
  | reg n =>
    have hn : n < 16 := of_decide_eq_true ho
    refine .nil ⟨?_, rfl⟩
    simp only [address, evalAddrMode, extendVal, read_x s (show b < 31 by omega), read_x s (show n < 31 by omega),
      BitVec.shiftLeft_zero]
    rfl
  | imm v =>
    rw [address]
    split
    · refine .nil ⟨?_, rfl⟩
      simp only [evalAddrMode, read_x s (show b < 31 by omega)]; rfl
    · refine (movImm_goes (d := 17) (K := [17]) v (by omega) (by simp)).after (js := []) (fun _ h => h) ?_ |> fun h => by
        rwa [List.append_nil] at h
      rintro u hu ⟨-, h⟩
      refine .nil ⟨?_, rfl⟩
      simp only [evalAddrMode, extendVal, read_x u (show b < 31 by omega), read_x u (show 17 < 31 by omega), h,
        BitVec.shiftLeft_zero, hu.reg b (by omega) (by simp; omega)]
      rfl

theorem rdN_lt (m : FlatMem) (n : Nat) : ∀ a, rdN m a n < 256 ^ n := by
  induction n with
  | zero => intro a; simp [rdN]
  | succ n ih =>
    intro a
    have := ih (a + 1); have := (m a).isLt
    rw [rdN, Nat.pow_succ]; omega

theorem x_ldr {w : IntWidth} {d : Reg} {md : AddrMode} {a : BitVec 64} (hw : okW w = true)
    (he : evalAddrMode s md = (a, none)) (hs : checkAddrSPAligned s md = true)
    (hr : s.mem.canRead a w.byteSize = true) :
    execInstPure (.ldr (regWidth w) (memSize w) false d md) s =
      (s.writeReg64 d (BitVec.ofNat 64 (rdN s.mem.read8 a w.byteSize))).advancePC := by
  have hb : (match regWidth w with
      | .W32 => ((s.mem.readSized (memSize w) false a).truncate 32).zeroExtend 64
      | .W64 => s.mem.readSized (memSize w) false a) =
      BitVec.ofNat 64 (rdN s.mem.read8 a w.byteSize) := by
    rw [read_word _ _ _ hw]
    have := rdN_lt s.mem.read8 w.byteSize a
    have small : w.byteSize ≤ 4 → ((BitVec.ofNat 64 (rdN s.mem.read8 a w.byteSize)).truncate 32).zeroExtend 64 =
        BitVec.ofNat 64 (rdN s.mem.read8 a w.byteSize) := by
      intro h
      have h2 : 256 ^ w.byteSize ≤ 256 ^ 4 := Nat.pow_le_pow_right (by omega) h
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.truncate, BitVec.zeroExtend, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
      omega
    have : regWidth w = .W32 ∧ w.byteSize ≤ 4 ∨ regWidth w = .W64 := by
      cases w <;> first | exact absurd hw (by decide) | exact .inl ⟨rfl, by decide⟩ | exact .inr rfl
    rcases this with ⟨h, h'⟩ | h
    · rw [h]; exact small h'
    · rw [h]
  rw [← hb]
  simp only [execInstPure, execLdr, hs, he, size_bytes w hw, hr, Bool.not_true, Bool.false_eq_true, ite_false,
    CpuState.writeReg]
  rfl

theorem x_str {w : IntWidth} {r : Reg} {md : AddrMode} {a : BitVec 64} (hw : okW w = true)
    (he : evalAddrMode s md = (a, none)) (hs : checkAddrSPAligned s md = true)
    (hr : s.mem.canWrite a w.byteSize = true) :
    execInstPure (.str (memSize w) r md) s =
      (s.setMem (s.mem.writeSized (memSize w) a (s.readReg64 r))).advancePC := by
  simp only [execInstPure, execStr, hs, he, size_bytes w hw, hr, Bool.not_true, Bool.false_eq_true, ite_false]

/-! ## Simulation -/

/-- The 16 registers of each file and memory. -/
structure Sim (t : MSt Nat) (s : St) : Prop where
  x : ∀ n, n < 16 → rg s n = t.x n
  v : ∀ n, n < 16 → vg s (16 + n) = t.v n
  m : t.m = s.mem.read8

/-- What code never changes. -/
structure Stay (wr : BitVec 64 → Prop) (s u : St) : Prop where
  status : u.status = s.status
  mem : Keep wr s.mem u.mem
  sp : u.sp = s.sp
  vreg : ∀ n, 8 ≤ n → n < 16 → vg u n = vg s n
  reg : ∀ n, 18 ≤ n → n < 32 → rg u n = rg s n

theorem Stay.refl (s : St) : Stay wr s s := ⟨rfl, .refl _, rfl, fun _ _ _ => rfl, fun _ _ _ => rfl⟩

theorem Stay.trans {s t u : St} (h : Stay wr s t) (h' : Stay wr t u) : Stay wr s u :=
  ⟨h'.status.trans h.status, h.mem.trans h'.mem, h'.sp.trans h.sp, 
    fun n a b => (h'.vreg n a b).trans (h.vreg n a b),
    fun n a b => (h'.reg n a b).trans (h.reg n a b)⟩

theorem Same.stay {u : St} (h : Same K s u) (hK : ∀ n ∈ K, n < 18 ∨ 32 ≤ n ∧ (n < 40 ∨ 48 ≤ n)) : Stay wr s u :=
  ⟨h.status, by rw [h.mem]; exact .refl _, h.sp,
    fun n a b => h.vreg n (by omega) fun e => by have := hK _ e; omega,
    fun n a b => h.reg n b fun e => by have := hK n e; omega⟩

theorem Sim.ov {t : MSt Nat} (h : Sim t s) {o : Opd Nat} (ho : okO o = true) : ov s o = o.eval t := by
  cases o with
  | imm v => rfl
  | reg n => exact h.x n (of_decide_eq_true ho)

/-- The permissions that `rd` and `wr` stand for. -/
structure Perms (rd wr : BitVec 64 → Prop) (m : Mem) : Prop where
  rd : ∀ a, rd a → (m.perm a).r = true
  wr : ∀ a, wr a → (m.perm a).r = true ∧ (m.perm a).w = true ∧ (m.perm a).x = false

theorem Perms.keep {rd : BitVec 64 → Prop} {m m' : Mem} (h : Perms rd wr m) (k : Keep wr m m') :
    Perms rd wr m' :=
  ⟨fun a ha => by rw [k.perm]; exact h.rd a ha, fun a ha => by rw [k.perm]; exact h.wr a ha⟩

end ArmLower
