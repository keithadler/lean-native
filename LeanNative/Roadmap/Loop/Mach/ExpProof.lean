import LeanNative.Roadmap.Loop.Mach.Comp

/-! # The code of an expression computes its value -/

namespace LeanNative.Loop.Mach

open LeanNative.Backend.TargetIR

abbrev VSt := MSt VR

/-- The register for a vector: each lane is extended by its sign, which changes only the lanes of a mask. -/
def rep {n : Nat} {w : IntWidth} (a : Vector (BitVec w.bits) n) : BitVec 128 :=
  vec (128 / n) fun i => (a.toArray.getD i 0).signExtend (128 / n)

/-- Registers hold the variables; words are zero-extended. -/
structure Rel (lv : Lv) (env : Env) (s : VSt) : Prop where
  x : ∀ w i, w.bits ≤ 64 → s.x (nm lv w i) = (env.get (.int w, i)).setWidth 64
  v : ∀ n w i, s.v (.vec n w i) = rep (env.get (.vec n w, i))

def execL (s : VSt) : List VInstr → VSt
  | [] => s
  | i :: is => execL (i.exec s) is

theorem execL_append (is js : List VInstr) : ∀ s, execL s (is ++ js) = execL (execL s is) js := by
  induction is with
  | nil => intro s; rfl
  | cons i is ih => intro s; exact ih _

theorem Opd.eval_reg {R : Type} (s : MSt R) (r : R) : (Opd.reg r).eval s = s.x r := rfl

theorem zext_i64 (x : BitVec IntWidth.i64.bits) : x.setWidth 64 = x := BitVec.setWidth_eq x

/-- Code that only computes: it sets registers `tmp n` and later, and does not load. -/
inductive Pure (n : Nat) : VInstr → Prop
  | mk {k : Nat} {r : Rhs VR} (h : n ≤ k) (hr : ∀ rd wr s, r.Ok rd wr s) : Pure n (.set (.tmp k) r)

theorem Pure.mono {n m : Nat} {i : VInstr} : Pure m i → n ≤ m → Pure n i
  | ⟨h, hr⟩, hn => ⟨Nat.le_trans hn h, hr⟩

/-- The effect of such code. -/
structure Tmp (n : Nat) (s t : VSt) : Prop where
  x : ∀ r, (∀ k, n ≤ k → r ≠ .tmp k) → t.x r = s.x r
  v : t.v = s.v
  m : t.m = s.m

theorem Tmp.refl (n : Nat) (s : VSt) : Tmp n s s := ⟨fun _ _ => rfl, rfl, rfl⟩

theorem Tmp.trans {n n' : Nat} {s t u : VSt} (h : Tmp n s t) (h' : Tmp n' t u) (hn : n ≤ n') :
    Tmp n s u :=
  ⟨fun r hr => (h'.x r fun k hk => hr k (by omega)).trans (h.x r hr), h'.v.trans h.v, h'.m.trans h.m⟩

theorem Tmp.mono {n n' : Nat} {s t : VSt} (h : Tmp n' s t) (hn : n ≤ n') : Tmp n s t :=
  (Tmp.refl n s).trans h hn

theorem Tmp.set (s : VSt) {n k : Nat} (h : n ≤ k) (v : BitVec 64) :
    Tmp n s { s with x := upd s.x (.tmp k) v } :=
  ⟨fun _ hr => upd_ne _ _ (hr k h), rfl, rfl⟩

theorem pure_tmp {n : Nat} : ∀ (is : List VInstr) (s : VSt), (∀ i ∈ is, Pure n i) →
    Tmp n s (execL s is)
  | [], s, _ => .refl n s
  | i :: is, s, h => by
    have h1 := h i (by simp)
    have h2 := pure_tmp is (i.exec s) fun j hj => h j (by simp [hj])
    refine Tmp.trans ?_ h2 (Nat.le_refl _)
    obtain ⟨hk, _⟩ := h1
    exact Tmp.set s hk _

theorem pure_runs {n : Nat} {rd wr : BitVec 64 → Prop} : ∀ (is : List VInstr) (s : VSt),
    (∀ i ∈ is, Pure n i) → Runs rd wr (block is) s (execL s is)
  | [], _, _ => .skip
  | i :: is, s, h => by
    have h1 := h i (by simp)
    refine .seq (.ins ?_) (pure_runs is (i.exec s) fun j hj => h j (by simp [hj]))
    obtain ⟨_, hr⟩ := h1
    exact hr _ _ _

theorem Rel.tmp {lv : Lv} {env : Env} {n : Nat} {s t : VSt} (h : Rel lv env s) (ht : Tmp n s t) :
    Rel lv env t :=
  ⟨fun w i hw => (ht.x _ (by intro k _; simp [nm])).trans (h.x w i hw), fun n w i => by rw [ht.v, h.v]⟩

/-- The operand uses no temporary, or one from `n` to `m - 1`. -/
def Low (n m : Nat) (o : VOpd) : Prop := ∀ k, o = .reg (.tmp k) → n ≤ k ∧ k < m

theorem Low.eval {l n m : Nat} {o : VOpd} {s t : VSt} (h : Low l n o) (ht : Tmp m s t) (hn : n ≤ m) :
    o.eval t = o.eval s := by
  cases o with
  | imm v => rfl
  | reg r => exact ht.x r fun k hk e => absurd (h k (by rw [e])).2 (by omega)

/-- The word a `Val` stands for. -/
def Val.num (s : VSt) : Val → BitVec 64
  | .opd o => o.eval s
  | .cond c => (BitVec.ofBool (c.eval s)).setWidth 64

def Val.Low (n : Nat) : Val → Prop
  | .opd o => Mach.Low n (n + 1) o
  | .cond c => Mach.Low n (n + 2) c.a ∧ Mach.Low n (n + 2) c.b

theorem Val.rhs_eval (s : VSt) (v : Val) : v.rhs.eval s = v.num s := by cases v <;> rfl

theorem Val.rhs_ok {rd wr : BitVec 64 → Prop} (s : VSt) (v : Val) : v.rhs.Ok rd wr s := by
  cases v <;> trivial

theorem Val.num_tmp {n m : Nat} {v : Val} {s t : VSt} (h : v.Low n) (ht : Tmp m s t)
    (hn : n + 2 ≤ m) : v.num t = v.num s := by
  cases v with
  | opd o => exact Mach.Low.eval h ht (by omega)
  | cond c =>
    simp only [num, Cond.eval, Mach.Low.eval h.1 ht hn, Mach.Low.eval h.2 ht hn]

/-- What is known of the code `is` for the word `v`, with its value in `o`. -/
structure Good (n : Nat) (s : VSt) (is : List VInstr) (val0 : VSt → BitVec 64) (v : BitVec 64) :
    Prop where
  pure : ∀ i ∈ is, Pure n i
  val : val0 (execL s is) = v

theorem Good.tmp {n : Nat} {s : VSt} {is : List VInstr} {val0 : VSt → BitVec 64} {v : BitVec 64}
    (h : Good n s is val0 v) : Tmp n s (execL s is) := pure_tmp is s h.pure

theorem toOpd_good {n : Nat} {s : VSt} {is : List VInstr} {v : Val} {x : BitVec 64}
    (h : Good n s is v.num x) (hv : v.Low n) :
    Good n s (is ++ (v.toOpd n).1) (v.toOpd n).2.eval x ∧ Low n (n + 1) (v.toOpd n).2 := by
  cases v with
  | opd o => exact ⟨⟨by simpa [Val.toOpd] using h.pure, by simpa [Val.toOpd, execL_append, execL, Val.num] using h.val⟩, hv⟩
  | cond c =>
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · intro i hi
      simp only [Val.toOpd, List.mem_append, List.mem_singleton] at hi
      rcases hi with hi | rfl
      · exact h.pure i hi
      · exact ⟨Nat.le_refl n, fun _ _ _ => trivial⟩
    · rw [execL_append]
      simpa [Val.toOpd, execL, Instr.exec, Opd.eval, Rhs.eval, Val.num] using h.val
    · intro k hk; simp only [Val.toOpd, Opd.reg.injEq, VR.tmp.injEq] at hk; omega

theorem toCond_eval {s : VSt} {v : Val} {c : BitVec 1} (h : v.num s = c.setWidth 64) :
    v.toCond.eval s = truth c := by
  cases v with
  | opd o =>
    simp only [Val.num] at h
    simp only [Val.toCond, Cond.eval, h]
    clear h; rcases BitVec.eq_zero_or_eq_one c with rfl | rfl <;> rfl
  | cond d =>
    simp only [Val.num] at h
    simp only [Val.toCond]
    cases hd : d.eval s <;> rw [hd] at h <;> revert h <;> revert c <;> decide

/-! ## One operation -/

theorem norm_spec {w : IntWidth} (hw : w.bits ≤ 64) (s : VSt) (r : VR) :
    execL s (norm w r) = { s with x := upd s.x r (((s.x r).setWidth w.bits).setWidth 64) } := by
  unfold norm
  split
  · next h =>
    subst h
    have : upd s.x r (((s.x r).setWidth IntWidth.i64.bits).setWidth 64) = s.x := by
      funext c; simp only [upd]; split
      · next h => subst h; simp [IntWidth.bits]
      · rfl
    rw [this]; rfl
  · simp [execL, Instr.exec, Rhs.eval, extend, Opd.eval]

theorem norm_pure (w : IntWidth) (n k : Nat) (h : n ≤ k) : ∀ i ∈ norm w (.tmp k), Pure n i := by
  intro i hi
  unfold norm at hi
  split at hi
  · simp at hi
  · simp only [List.mem_singleton] at hi; subst hi; exact ⟨h, fun _ _ _ => trivial⟩

/-- An operation that is right on the low bits, then cut. -/
theorem wrap_eval {op : BinOp} (hop : op = .add ∨ op = .sub ∨ op = .mul) {w : IntWidth}
    (hw : w.bits ≤ 64) (a b : BitVec w.bits) :
    ((op.eval (a.setWidth 64) (b.setWidth 64)).setWidth w.bits) = op.eval a b := by
  rcases hop with rfl | rfl | rfl <;> simp only [BinOp.eval]
  · rw [BitVec.setWidth_add _ _ hw]; simp [BitVec.setWidth_setWidth_of_le _ hw]
  · apply BitVec.eq_of_toNat_eq
    have ha := a.isLt; have hb := b.isLt
    have hd : 2 ^ w.bits ∣ 2 ^ 64 := Nat.pow_dvd_pow 2 hw
    have hp : 2 ^ w.bits ≤ 2 ^ 64 := Nat.pow_le_pow_right (by omega) hw
    simp only [BitVec.toNat_setWidth, BitVec.toNat_sub, Nat.mod_mod_of_dvd _ hd]
    rw [Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le ha hp), Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le hb hp)]
    obtain ⟨q, hq⟩ := hd
    have hq1 : 1 ≤ q := by
      rcases Nat.eq_zero_or_pos q with h | h
      · subst h; simp at hq
      · exact h
    rw [show 2 ^ 64 - b.toNat + a.toNat = (2 ^ w.bits - b.toNat + a.toNat) + 2 ^ w.bits * (q - 1) by
      rw [Nat.mul_sub, ← hq, Nat.mul_one]; omega]
    exact Nat.add_mul_mod_self_left _ _ _
  · rw [BitVec.setWidth_mul _ _ hw]; simp [BitVec.setWidth_setWidth_of_le _ hw]

theorem zext_toNat {n : Nat} (hn : n ≤ 64) (a : BitVec n) : (a.setWidth 64).toNat = a.toNat := by
  rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le a.isLt (Nat.pow_le_pow_right (by omega) hn))]

theorem exact_eval {op : BinOp}
    (hop : op = .and_ ∨ op = .or_ ∨ op = .xor ∨ op = .udiv ∨ op = .urem) {n : Nat}
    (hn : n ≤ 64) (a b : BitVec n) :
    op.eval (a.setWidth 64) (b.setWidth 64) = (op.eval a b).setWidth 64 := by
  apply BitVec.eq_of_toNat_eq
  rcases hop with rfl | rfl | rfl | rfl | rfl <;>
    simp only [BinOp.eval, zext_toNat hn, BitVec.toNat_and, BitVec.toNat_or, BitVec.toNat_xor,
      BitVec.toNat_udiv, BitVec.toNat_umod]

/-- The shift amount is that of the language, up to the reduction by 64 of the machine. -/
theorem amount_spec {w : IntWidth} (hw : w.bits ≤ 64) {n : Nat} {o : VOpd} {s : VSt}
    {b : BitVec w.bits} (ho : o.eval s = b.setWidth 64) (hl : Low n (n + 1) o) :
    (∀ i ∈ (amount w n o).1, Pure n i) ∧ Low n (n + 1) (amount w n o).2 ∧
      ((amount w n o).2.eval (execL s (amount w n o).1)).toNat % 64 = b.toNat % w.bits := by
  have hb := zext_toNat hw b
  have hpos : 0 < w.bits := by cases w <;> decide
  have hlt := Nat.mod_lt b.toNat hpos
  cases o with
  | imm v =>
    simp only [Opd.eval] at ho
    refine ⟨by simp [amount], by simp [amount, Low], ?_⟩
    simp only [amount, Opd.eval, ho, hb, BitVec.toNat_ofNat]
    omega
  | reg r =>
    simp only [Opd.eval] at ho
    by_cases h : w = .i64
    · subst h
      simp only [amount, ite_true]
      exact ⟨by simp, hl, by simp only [execL, Opd.eval, ho, hb]; rfl⟩
    · simp only [amount, h, ite_false]
      refine ⟨by simp only [List.mem_singleton]; rintro _ rfl; exact ⟨Nat.le_refl n, fun _ _ _ => trivial⟩,
        by simp [Low], ?_⟩
      have he : (BitVec.ofNat 64 (w.bits - 1)).toNat = w.bits - 1 := by
        rw [BitVec.toNat_ofNat]; omega
      simp only [execL, Instr.exec, Rhs.eval, Opd.eval, upd_same, BinOp.eval, ho,
        BitVec.toNat_and, hb, he]
      have : b.toNat &&& (w.bits - 1) = b.toNat % w.bits := by
        revert hw h
        cases w <;> intro hw h <;> simp only [IntWidth.bits, reduceCtorEq, not_true, not_false_eq_true] at *
        · exact Nat.and_two_pow_sub_one_eq_mod _ 0
        · exact Nat.and_two_pow_sub_one_eq_mod _ 3
        · exact Nat.and_two_pow_sub_one_eq_mod _ 4
        · exact Nat.and_two_pow_sub_one_eq_mod _ 5
        all_goals omega
      rw [this]; omega

theorem shl_eval {n : Nat} (hn : n ≤ 64) (a : BitVec n) (c : Nat) :
    ((a.setWidth 64) <<< c).setWidth n = a <<< c := by
  ext i hi
  simp only [BitVec.getElem_setWidth, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth,
    BitVec.getElem_shiftLeft]
  by_cases h : i < c
  · simp [h]
  · simp [h, show i < 64 by omega, show i - c < 64 by omega, BitVec.getLsbD_eq_getElem (show i - c < n by omega)]

theorem lshr_eval {n : Nat} (hn : n ≤ 64) (a : BitVec n) (c : Nat) :
    (a.setWidth 64) >>> c = (a >>> c).setWidth 64 := by
  apply BitVec.eq_of_toNat_eq
  rw [zext_toNat hn, BitVec.toNat_ushiftRight, BitVec.toNat_ushiftRight, zext_toNat hn]

theorem ashr_eval {n : Nat} (hn : n ≤ 64) (a : BitVec n) (c : Nat) :
    ((a.signExtend 64).sshiftRight c).setWidth n = a.sshiftRight c := by
  ext i hi
  have h64 : (a.signExtend 64).msb = a.msb := by
    by_cases h0 : n = 0
    · subst h0; omega
    · simp only [BitVec.msb_eq_getLsbD_last, BitVec.getLsbD_signExtend]
      by_cases h : n = 64
      · subst h; simp
      · simp [show ¬ 64 - 1 < n by omega]
  simp only [BitVec.getElem_setWidth, BitVec.getLsbD_sshiftRight, BitVec.getLsbD_signExtend, h64,
    BitVec.getElem_sshiftRight, show ¬ 64 ≤ i by omega, decide_false, Bool.not_false, Bool.true_and]
  by_cases h : c + i < n
  · simp [h, show c + i < 64 by omega]
  · by_cases h' : c + i < 64 <;> simp [h, h']

theorem ext_eval {w : IntWidth} (hw : w.bits ≤ 64) (a : BitVec w.bits) :
    extend true w.bits (a.setWidth 64) = a.signExtend 64 := by
  simp [extend, BitVec.setWidth_setWidth_of_le _ hw]

theorem compBin_spec (op : BinOp) {w : IntWidth} (hw : w.bits ≤ 64) {n : Nat} {a b : VOpd} {s : VSt}
    {x y : BitVec w.bits} (ha : a.eval s = x.setWidth 64) (hb : b.eval s = y.setWidth 64)
    (la : Low n (n + 1) a) (lb : Low (n + 1) (n + 2) b) :
    Good n s (compBin op w a b n) (fun t => t.x (.tmp n)) ((op.eval x y).setWidth 64) := by
  obtain ⟨p, l, e⟩ := amount_spec hw hb lb
  have ht := pure_tmp _ s p
  have ha' := (Low.eval la ht (Nat.le_refl _)).trans ha
  have hp : ∀ i ∈ (amount w (n + 1) b).1, Pure n i := fun i hi => (p i hi).mono (by omega)
  have hn := norm_pure w n n (Nat.le_refl n)
  have hs : ∀ r : Rhs VR, (∀ rd wr s, r.Ok rd wr s) → Pure n (.set (.tmp n) r) :=
    fun _ h => ⟨Nat.le_refl n, h⟩
  have wrap := fun h => wrap_eval (op := op) h hw x y
  have exact' := fun h => exact_eval (op := op) h hw x y
  cases op
  case add | sub | mul =>
    refine ⟨?_, ?_⟩
    · simp only [compBin, List.mem_cons]
      rintro i (rfl | hi)
      · exact hs _ fun _ _ _ => trivial
      · exact hn i hi
    · simp only [compBin, execL, norm_spec hw, Instr.exec, Rhs.eval, upd_same, ha, hb]
      rw [wrap (by simp)]
  case and_ | or_ | xor | udiv | urem =>
    refine ⟨by simp only [compBin, List.mem_singleton]; rintro _ rfl; exact hs _ fun _ _ _ => trivial, ?_⟩
    simp only [compBin, execL, Instr.exec, Rhs.eval, upd_same, ha, hb]
    rw [exact' (by simp)]
  case shl =>
    refine ⟨?_, ?_⟩
    · simp only [compBin, List.mem_append, List.mem_cons]
      rintro i (hi | rfl | hi)
      · exact hp i hi
      · exact hs _ fun _ _ _ => trivial
      · exact hn i hi
    · simp only [compBin, execL_append, execL, norm_spec hw, Instr.exec, Rhs.eval, upd_same, ha',
        BinOp.eval, e]
      rw [shl_eval hw]
  case lshr =>
    refine ⟨?_, ?_⟩
    · simp only [compBin, List.mem_append, List.mem_singleton]
      rintro i (hi | rfl)
      · exact hp i hi
      · exact hs _ fun _ _ _ => trivial
    · simp only [compBin, execL_append, execL, Instr.exec, Rhs.eval, upd_same, ha',
        BinOp.eval, e]
      rw [lshr_eval hw]
  case ashr =>
    by_cases h : w = .i64
    · subst h
      refine ⟨?_, ?_⟩
      · simp only [compBin, ite_true, List.mem_append, List.mem_singleton]
        rintro i (hi | rfl)
        · exact hp i hi
        · exact hs _ fun _ _ _ => trivial
      · simp only [compBin, ite_true, execL_append, execL, Instr.exec, Rhs.eval, upd_same, ha',
          BinOp.eval, e]
        rw [zext_i64, zext_i64]
        rfl
    · refine ⟨?_, ?_⟩
      · simp only [compBin, h, ite_false, List.mem_append, List.mem_cons]
        rintro i (hi | rfl | rfl | hi)
        · exact hp i hi
        · exact hs _ fun _ _ _ => trivial
        · exact hs _ fun _ _ _ => trivial
        · exact hn i hi
      · have l' : ∀ v, (amount w (n + 1) b).2.eval
            { execL s (amount w (n + 1) b).1 with x := upd (execL s (amount w (n + 1) b).1).x (.tmp n) v }
            = (amount w (n + 1) b).2.eval (execL s (amount w (n + 1) b).1) := by
          intro v
          cases h2 : (amount w (n + 1) b).2 with
          | imm _ => rfl
          | reg r =>
            refine upd_ne _ _ ?_
            rintro rfl
            exact absurd (l n h2).1 (by omega)
        simp only [compBin, h, ite_false, execL_append, execL, norm_spec hw, Instr.exec, Rhs.eval,
          upd_same, ha', BinOp.eval, l', e, ext_eval hw, Opd.eval_reg]
        rw [ashr_eval hw]

theorem zext_inj {n : Nat} (hn : n ≤ 64) {a b : BitVec n} (h : a.setWidth 64 = b.setWidth 64) :
    a = b := by
  apply BitVec.eq_of_toNat_eq
  rw [← zext_toNat hn a, ← zext_toNat hn b, h]

theorem cmp_zext {w : IntWidth} (hw : w.bits ≤ 64) (op : CmpOp) (hs : signedCmp op = false)
    (x y : BitVec w.bits) : op.eval (x.setWidth 64) (y.setWidth 64) = op.eval x y := by
  have he : (x.setWidth 64 = y.setWidth 64) ↔ x = y := ⟨zext_inj hw, fun h => by rw [h]⟩
  cases op <;> simp only [signedCmp, Bool.true_eq_false] at hs <;>
    simp only [CmpOp.eval, BitVec.ult, BitVec.ule, zext_toNat hw]
  · exact Bool.eq_iff_iff.mpr (by simp [he])
  · exact Bool.eq_iff_iff.mpr (by simp [he])

theorem cmp_sext {w : IntWidth} (hw : w.bits ≤ 64) (op : CmpOp) (hs : signedCmp op = true)
    (x y : BitVec w.bits) : op.eval (x.signExtend 64) (y.signExtend 64) = op.eval x y := by
  cases op <;> simp only [signedCmp, Bool.false_eq_true] at hs <;>
    simp only [CmpOp.eval, BitVec.slt, BitVec.sle, BitVec.toInt_signExtend_of_le hw]

theorem compCmp_spec (op : CmpOp) {w : IntWidth} (hw : w.bits ≤ 64) {n : Nat} {a b : VOpd} {s : VSt}
    {x y : BitVec w.bits} (ha : a.eval s = x.setWidth 64) (hb : b.eval s = y.setWidth 64)
    (la : Low n (n + 1) a) (lb : Low (n + 1) (n + 2) b) :
    Good n s (compCmp op w a b n).1 (Val.cond (compCmp op w a b n).2).num
        ((BitVec.ofBool (op.eval x y)).setWidth 64) ∧
      (Val.cond (compCmp op w a b n).2).Low n := by
  unfold compCmp
  split
  · next h =>
    refine ⟨⟨?_, ?_⟩, by simp [Low], by simp [Low]⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false]
      rintro _ (rfl | rfl)
      · exact ⟨Nat.le_refl n, fun _ _ _ => trivial⟩
      · exact ⟨Nat.le_succ n, fun _ _ _ => trivial⟩
    · have hb' : ∀ v, b.eval { s with x := upd s.x (.tmp n) v } = b.eval s := by
        intro v
        cases b with
        | imm _ => rfl
        | reg r =>
          refine upd_ne _ _ ?_
          rintro rfl
          exact absurd (lb n rfl).1 (by omega)
      have hne : VR.tmp n ≠ .tmp (n + 1) := by simp
      simp only [execL, Instr.exec, Rhs.eval, Val.num, Cond.eval, Opd.eval_reg, upd_same, hb', ha, hb,
        upd_ne _ _ hne, ext_eval hw, cmp_sext hw op h.1]
  · next h =>
    refine ⟨⟨by simp, ?_⟩, fun k hk => ?_, fun k hk => ?_⟩
    · simp only [execL, Val.num, Cond.eval, ha, hb]
      by_cases hs : signedCmp op = true
      · obtain rfl : w = .i64 := Decidable.byContradiction fun h' => h ⟨hs, h'⟩
        rw [zext_i64, zext_i64]
        rfl
      · rw [cmp_zext hw op (by simpa using hs)]
    · have := la k hk; omega
    · have := lb k hk; omega

/-- Two pieces of code, the second with later temporaries. -/
theorem Good.pair {n m : Nat} {s : VSt} {is js : List VInstr} {o p : VOpd} {x y : BitVec 64}
    (h : Good n s is o.eval x) (lo : Low n (n + 1) o) (hm : n + 1 ≤ m)
    (h' : Good m (execL s is) js p.eval y) :
    (∀ i ∈ is ++ js, Pure n i) ∧ o.eval (execL s (is ++ js)) = x ∧
      p.eval (execL s (is ++ js)) = y := by
  refine ⟨?_, ?_, ?_⟩
  · simp only [List.mem_append]
    rintro i (hi | hi)
    · exact h.pure i hi
    · exact (h'.pure i hi).mono (by omega)
  · rw [execL_append, Low.eval lo h'.tmp hm, h.val]
  · rw [execL_append, h'.val]

theorem Good.then {n : Nat} {s : VSt} {is js : List VInstr} {val0 : VSt → BitVec 64}
    {v : BitVec 64} (hp : ∀ i ∈ is, Pure n i) (h : Good n (execL s is) js val0 v) :
    Good n s (is ++ js) val0 v := by
  refine ⟨?_, by rw [execL_append, h.val]⟩
  simp only [List.mem_append]
  rintro i (hi | hi)
  · exact hp i hi
  · exact h.pure i hi

theorem expSup_fits {w : IntWidth} (e : Exp w) (h : expSup e = true) : w.bits ≤ 64 := by
  cases e with
  | lit | var => simpa [expSup, fits] using h
  | bin op a b => simp only [expSup, Bool.and_eq_true, fits, decide_eq_true_eq] at h; exact h.1.1
  | cmp | popcount => decide
  | sel c a b =>
    simp only [expSup, Bool.and_eq_true] at h
    exact expSup_fits a h.1.2
  | conv sg w' a => simp only [expSup, Bool.and_eq_true, fits, decide_eq_true_eq] at h; exact h.1

theorem conv_down {n m : Nat} (hn : n ≤ 64) (hm : m ≤ n) (sg : Bool) (x : BitVec n) :
    ((x.setWidth 64).setWidth m) = if sg then x.signExtend m else x.setWidth m := by
  rw [BitVec.setWidth_setWidth_of_le _ (by omega)]
  cases sg
  · rfl
  · simp [BitVec.signExtend_eq_setWidth_of_le _ hm]

theorem compExp_spec (lv : Lv) (env : Env) : {w : IntWidth} → (e : Exp w) → expSup e = true →
    ∀ (n : Nat) (s : VSt), Rel lv env s →
      Good n s (compExp lv e n).1 (compExp lv e n).2.num ((e.eval env).setWidth 64) ∧
        (compExp lv e n).2.Low n
  | _, .lit v, _, _, _, _ => ⟨⟨by simp [compExp], rfl⟩, by simp [compExp, Val.Low, Low]⟩
  | w, .var i, h, n, s, hr => by
    refine ⟨⟨by simp [compExp], ?_⟩, by simp [compExp, Val.Low, Low, nm]⟩
    exact hr.x w i (by simpa [expSup, fits] using h)
  | w, .bin op a b, h, n, s, hr => by
    simp only [expSup, Bool.and_eq_true, fits, decide_eq_true_eq] at h
    obtain ⟨⟨hw, h1⟩, h2⟩ := h
    obtain ⟨ga, la⟩ := compExp_spec lv env a h1 n s hr
    obtain ⟨ga, la⟩ := toOpd_good ga la
    obtain ⟨gb, lb⟩ := compExp_spec lv env b h2 (n + 1) _ (hr.tmp ga.tmp)
    obtain ⟨gb, lb⟩ := toOpd_good gb lb
    obtain ⟨hp, ea, eb⟩ := ga.pair la (Nat.le_refl _) gb
    refine ⟨?_, by simp [compExp, Val.Low, Low]⟩
    simp only [compExp]
    rw [← List.append_assoc]
    exact Good.then hp (compBin_spec op hw ea eb la lb)
  | _, .cmp (w := w) op a b, h, n, s, hr => by
    simp only [expSup, Bool.and_eq_true] at h
    obtain ⟨h1, h2⟩ := h
    have hw := expSup_fits a h1
    obtain ⟨ga, la⟩ := compExp_spec lv env a h1 n s hr
    obtain ⟨ga, la⟩ := toOpd_good ga la
    obtain ⟨gb, lb⟩ := compExp_spec lv env b h2 (n + 1) _ (hr.tmp ga.tmp)
    obtain ⟨gb, lb⟩ := toOpd_good gb lb
    obtain ⟨hp, ea, eb⟩ := ga.pair la (Nat.le_refl _) gb
    obtain ⟨gc, lc⟩ := compCmp_spec op hw ea eb la lb
    refine ⟨?_, lc⟩
    simp only [compExp]
    rw [← List.append_assoc]
    exact Good.then hp gc
  | w, .sel c a b, h, n, s, hr => by
    simp only [expSup, Bool.and_eq_true] at h
    obtain ⟨⟨h0, h1⟩, h2⟩ := h
    obtain ⟨gc, lc⟩ := compExp_spec lv env c h0 n s hr
    have hr' := hr.tmp gc.tmp
    obtain ⟨ga, la⟩ := compExp_spec lv env a h1 (n + 2) _ hr'
    obtain ⟨ga, la⟩ := toOpd_good ga la
    obtain ⟨gb, lb⟩ := compExp_spec lv env b h2 (n + 3) _ (hr'.tmp ga.tmp)
    obtain ⟨gb, lb⟩ := toOpd_good gb lb
    obtain ⟨hp, ea, eb⟩ := ga.pair la (Nat.le_refl _) gb
    refine ⟨?_, by simp [compExp, Val.Low, Low]⟩
    simp only [compExp]
    refine Good.then gc.pure ?_
    rw [← List.append_assoc]
    refine Good.then (fun i hi => (hp i hi).mono (by omega)) ⟨?_, ?_⟩
    · simp only [List.mem_singleton]; rintro _ rfl; exact ⟨Nat.le_refl n, fun _ _ _ => trivial⟩
    · have ec := toCond_eval ((Val.num_tmp lc (pure_tmp _ _ hp) (Nat.le_refl _)).trans gc.val)
      simp only [execL, Instr.exec, Rhs.eval, Val.num, Opd.eval_reg, upd_same, ec, ea, eb, Exp.eval]
      split <;> rfl
  | _, .conv (w := w) sg w' a, h, n, s, hr => by
    simp only [expSup, Bool.and_eq_true, fits, decide_eq_true_eq] at h
    obtain ⟨hw', h1⟩ := h
    have hw := expSup_fits a h1
    obtain ⟨ga, la⟩ := compExp_spec lv env a h1 n s hr
    obtain ⟨ga, la⟩ := toOpd_good ga la
    have one : ∀ r : Rhs VR, (∀ rd wr s, r.Ok rd wr s) → Pure n (.set (.tmp n) r) :=
      fun _ h => ⟨Nat.le_refl n, h⟩
    simp only [compExp]
    split
    · next hd =>
      split
      · next he =>
        subst he
        refine ⟨⟨ga.pure, ?_⟩, la⟩
        simp only [Val.num, ga.val, Exp.eval]
        cases sg <;> simp
      · refine ⟨Good.then ga.pure ⟨?_, ?_⟩, by simp [Val.Low, Low]⟩
        · simp only [List.mem_singleton]; rintro _ rfl; exact one _ fun _ _ _ => trivial
        · simp only [execL, Instr.exec, Rhs.eval, Val.num, Opd.eval_reg, upd_same, ga.val, extend,
            Exp.eval, Bool.false_eq_true, ite_false, conv_down hw hd sg]
    · next hd =>
      split
      · next hs =>
        subst hs
        refine ⟨Good.then ga.pure ⟨?_, ?_⟩, by simp [Val.Low, Low]⟩
        · simp only [List.mem_cons]
          rintro _ (rfl | hi)
          · exact one _ fun _ _ _ => trivial
          · exact norm_pure w' n n (Nat.le_refl n) _ hi
        · simp only [execL, norm_spec hw', Instr.exec, Rhs.eval, Val.num, Opd.eval_reg, upd_same,
            ga.val, ext_eval hw, Exp.eval, ite_true]
          congr 1
          ext i hi
          simp [BitVec.getElem_signExtend, show i < 64 by omega]
      · next hs =>
        refine ⟨⟨ga.pure, ?_⟩, la⟩
        simp only [Val.num, ga.val, Exp.eval, hs, Bool.false_eq_true, ite_false]
        apply BitVec.eq_of_toNat_eq
        rw [zext_toNat hw, zext_toNat hw', BitVec.toNat_setWidth, Nat.mod_eq_of_lt
          (Nat.lt_of_lt_of_le (a.eval env).isLt (Nat.pow_le_pow_right (by omega) (by omega)))]
  | _, .popcount a, h, n, s, hr => by
    simp only [expSup] at h
    obtain ⟨ga, la⟩ := compExp_spec lv env a h n s hr
    obtain ⟨ga, la⟩ := toOpd_good ga la
    refine ⟨Good.then ga.pure ⟨?_, ?_⟩, by simp [Val.Low, Low, compExp]⟩
    · simp only [List.mem_singleton]; rintro _ rfl; exact ⟨Nat.le_refl n, fun _ _ _ => trivial⟩
    · simp only [execL, Instr.exec, Rhs.eval, Val.num, Opd.eval_reg, upd_same, ga.val, compExp,
        Exp.eval]
      rfl

theorem compOpd_spec (lv : Lv) (env : Env) {w : IntWidth} (e : Exp w) (h : expSup e = true) (n : Nat)
    (s : VSt) (hr : Rel lv env s) :
    Good n s (compOpd lv e n).1 (compOpd lv e n).2.eval ((e.eval env).setWidth 64) ∧
      Low n (n + 1) (compOpd lv e n).2 := by
  obtain ⟨g, l⟩ := compExp_spec lv env e h n s hr
  exact toOpd_good g l

end LeanNative.Loop.Mach
