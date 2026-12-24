import LeanNative.Roadmap.Loop.Reason
import LeanNative.Roadmap.Loop.KNotation

/-!
# Reasoning about kernels with 16 lanes of 32 bits

* `Exp.nat` and `Exp.evN`: a 64-bit index expression is the number that one reads off it. The bounds of
  the variables are fixed by a table (`top`), so that "no overflow" is a computation (`Exp.chk`); only
  the bounds of the variables and `b ≤ a` for each `a - b` are left (`Exp.vb`).
* `L16 f`: the vector with lanes `f 0, …, f 15`; `exec_vload`, `exec_vstore`, `rd_putV`.
* `range_rule`: the invariant rule for statements unrolled over `List.range m`.
-/

namespace LeanNative.Loop.E3

open LeanNative.Backend.TargetIR

/-! ## Index expressions -/

/-- The number in 64-bit variable `i`. -/
def rg (s : St) (i : Nat) : Nat := (s.vars.get (.i64, i)).toNat

/-- The variables `ks` have the values `vs`. -/
def Regs (s : St) (ks vs : List Nat) : Prop := ks.map (rg s) = vs

theorem Regs.to {s t : St} {ks vs : List Nat} (h : Regs s ks vs) (f : ∀ i ∈ ks, rg t i = rg s i) :
    Regs t ks vs := (List.map_congr_left f).trans h

theorem Regs.exec {s : St} {ks vs : List Nat} (h : Regs s ks vs) {inp : Nat → ByteArray} {c : Stmt}
    (f : ∀ i ∈ ks, (Ty.i64, i) ∉ c.assigned) : Regs (c.exec inp s) ks vs :=
  h.to fun i hi => congrArg BitVec.toNat (exec_vars inp c (f i hi) s)

theorem Regs.around {s t : St} {ks vs : List Nat} (h : Regs s ks vs) {c : Stmt} {x : Nat}
    (A : Around c x s t) (f : ∀ i ∈ ks, i ≠ x ∧ (Ty.i64, i) ∉ c.assigned) : Regs t ks vs :=
  h.to fun i hi => congrArg BitVec.toNat (A.vars _ (fun e => (f i hi).1 (Prod.mk.inj e).2) (f i hi).2)

/-- Bounds of the variables. -/
def top (i : Nat) : Nat :=
  if i = 21 ∨ i = 30 ∨ i = 32 ∨ i = 33 then 2 ^ 50 else if i = 31 ∨ i = 35 then 2 ^ 24 else 2 ^ 21

/-- The value of an index expression, without wrapping. -/
def nat (env : Env) : {w : IntWidth} → Exp w → Nat
  | _, .lit v => v.toNat
  | w, .var i => (env.get (.int w, i)).toNat
  | _, .bin op a b =>
    let x := nat env a; let y := nat env b
    match op with
    | .add => x + y | .sub => x - y | .mul => x * y | .udiv => x / y | .urem => x % y | _ => 0
  | _, .sel (.cmp .ult a b) t e => if nat env a < nat env b then nat env t else nat env e
  | _, _ => 0

/-- An upper bound of `nat`, by `top`. -/
def ub : {w : IntWidth} → Exp w → Nat
  | _, .lit v => v.toNat
  | _, .var i => top i
  | _, .bin op a b =>
    match op with
    | .add => ub a + ub b | .mul => ub a * ub b | .sub | .udiv | .urem => ub a | _ => 0
  | _, .sel (.cmp .ult _ _) t e => ub t + ub e
  | _, _ => 0

/-- The expression is covered and no value below its bound wraps. -/
def chk : {w : IntWidth} → Exp w → Bool
  | _, .lit _ | _, .var _ => true
  | w, .bin op a b =>
    chk a && chk b && match op with
      | .add => decide (ub a + ub b < 2 ^ w.bits)
      | .mul => decide (ub a * ub b < 2 ^ w.bits)
      | .sub | .udiv | .urem => true
      | _ => false
  | _, .sel (.cmp .ult a b) t e => chk a && chk b && chk t && chk e
  | _, _ => false

/-- What is left: the variables keep to `top` and no subtraction goes below 0. -/
def vb (env : Env) : {w : IntWidth} → Exp w → Prop
  | w, .var i => (env.get (.int w, i)).toNat ≤ top i
  | _, .bin op a b => vb env a ∧ vb env b ∧ (op = .sub → nat env b ≤ nat env a)
  | _, .sel (.cmp .ult a b) t e => vb env a ∧ vb env b ∧ vb env t ∧ vb env e
  | _, _ => True

theorem nat_eval (env : Env) : ∀ {w : IntWidth} (e : Exp w), chk e = true → vb env e →
    (e.eval env).toNat = nat env e ∧ nat env e ≤ ub e := by
  intro w e
  fun_induction chk e with
  | case1 | case2 => intro _ h; first | exact ⟨rfl, Nat.le_refl _⟩ | exact ⟨rfl, h⟩
  | case3 w op a b iha ihb =>
    intro hc hv
    simp only [Bool.and_eq_true] at hc
    obtain ⟨⟨ca, cb⟩, co⟩ := hc
    obtain ⟨va, vb, vo⟩ := hv
    obtain ⟨a1, a2⟩ := iha ca va
    obtain ⟨b1, b2⟩ := ihb cb vb
    cases op <;> simp only [decide_eq_true_eq, Bool.false_eq_true] at co
    · refine ⟨?_, Nat.add_le_add a2 b2⟩
      show (a.eval env + b.eval env).toNat = nat env a + nat env b
      rw [BitVec.toNat_add, a1, b1]; exact Nat.mod_eq_of_lt (by omega)
    · refine ⟨?_, Nat.le_trans (Nat.sub_le _ _) a2⟩
      show (a.eval env - b.eval env).toNat = nat env a - nat env b
      have := vo rfl
      rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; omega), a1, b1]
    · have := Nat.mul_le_mul a2 b2
      refine ⟨?_, this⟩
      show (a.eval env * b.eval env).toNat = nat env a * nat env b
      rw [BitVec.toNat_mul, a1, b1]; exact Nat.mod_eq_of_lt (by omega)
    · refine ⟨?_, Nat.le_trans (Nat.div_le_self _ _) a2⟩
      show (a.eval env / b.eval env).toNat = nat env a / nat env b
      rw [BitVec.toNat_udiv, a1, b1]
    · refine ⟨?_, Nat.le_trans (Nat.mod_le _ _) a2⟩
      show (a.eval env % b.eval env).toNat = nat env a % nat env b
      rw [BitVec.toNat_umod, a1, b1]
  | case4 w w' a b t e iha ihb iht ihe =>
    intro hc hv
    simp only [Bool.and_eq_true] at hc
    obtain ⟨⟨⟨ca, cb⟩, ct⟩, ce⟩ := hc
    obtain ⟨va, vb, vt, ve⟩ := hv
    obtain ⟨a1, a2⟩ := iha ca va
    obtain ⟨b1, b2⟩ := ihb cb vb
    obtain ⟨t1, t2⟩ := iht ct vt
    obtain ⟨e1, e2⟩ := ihe ce ve
    have : truth ((Exp.cmp .ult a b).eval env) = decide (nat env a < nat env b) := by
      show truth (BitVec.ofBool ((a.eval env).ult (b.eval env))) = _
      rw [BitVec.ult, a1, b1]; cases decide (nat env a < nat env b) <;> rfl
    show (if truth ((Exp.cmp .ult a b).eval env) then t.eval env else e.eval env).toNat =
      (if nat env a < nat env b then nat env t else nat env e) ∧
      (if nat env a < nat env b then nat env t else nat env e) ≤ ub t + ub e
    rw [this]
    by_cases h : nat env a < nat env b
    · rw [decide_eq_true h, ite_eq_left rfl, ite_eq_left h]; exact ⟨t1, by omega⟩
    · rw [decide_eq_false h, ite_eq_right (by decide), ite_eq_right h]; exact ⟨e1, by omega⟩
  | case5 => intro h; cases h

/-- **An index expression is the number that one reads off it.** -/
theorem evN {env : Env} {e : Exp .i64} {x : Nat} (hc : chk e = true) (hv : vb env e)
    (h : nat env e = x) : EvN env e x := (nat_eval env e hc hv).1.trans h

section reading
variable (env : Env) (a b : Q) (i n : Nat)
theorem nat_c : nat env (c n) = n % 2 ^ 64 := BitVec.toNat_ofNat _ _
theorem nat_add : nat env (a + b) = nat env a + nat env b := rfl
theorem nat_sub : nat env (a - b) = nat env a - nat env b := rfl
theorem nat_mul : nat env (a * b) = nat env a * nat env b := rfl
theorem nat_udiv : nat env (.bin .udiv a b) = nat env a / nat env b := rfl
theorem nat_urem : nat env (.bin .urem a b) = nat env a % nat env b := rfl
theorem nat_q (s : St) : nat s.vars (q i) = rg s i := rfl
theorem vb_c : vb env (c n) = True := rfl
theorem vb_q (s : St) : vb s.vars (q i) = (rg s i ≤ top i) := rfl
theorem vb_add : vb env (a + b) = (vb env a ∧ vb env b) := by
  show (_ ∧ _ ∧ (BinOp.add = .sub → _)) = _; simp
theorem vb_mul : vb env (a * b) = (vb env a ∧ vb env b) := by
  show (_ ∧ _ ∧ (BinOp.mul = .sub → _)) = _; simp
theorem vb_udiv : vb env (.bin .udiv a b) = (vb env a ∧ vb env b) := by
  show (_ ∧ _ ∧ (BinOp.udiv = .sub → _)) = _; simp
theorem vb_urem : vb env (.bin .urem a b) = (vb env a ∧ vb env b) := by
  show (_ ∧ _ ∧ (BinOp.urem = .sub → _)) = _; simp
theorem vb_sub : vb env (a - b) = (vb env a ∧ vb env b ∧ nat env b ≤ nat env a) := by
  show (_ ∧ _ ∧ (BinOp.sub = .sub → _)) = _; simp
theorem nat_min : nat env (.sel (.cmp .ult a b) a b) = min (nat env a) (nat env b) := by
  show (if nat env a < nat env b then nat env a else nat env b) = _
  split <;> omega
theorem vb_min : vb env (.sel (.cmp .ult a b) a b) = (vb env a ∧ vb env b) := by
  show (_ ∧ _ ∧ _ ∧ _) = _
  exact propext ⟨fun h => ⟨h.1, h.2.1⟩, fun h => ⟨h.1, h.2, h.1, h.2⟩⟩
end reading

/-- Prove `EvN`: the check, the bounds, the value. `ev [h₁, …]` rewrites with values of registers. -/
macro "ev" "[" hs:Lean.Parser.Tactic.simpLemma,* "]" : tactic => `(tactic|
  refine evN (by decide +kernel)
    (by simp only [vb_c, vb_q, vb_add, vb_mul, vb_sub, vb_udiv, vb_urem, nat_c, nat_add, nat_sub, nat_mul,
      nat_udiv, nat_urem, nat_q, top, $hs,*] <;> (try simp) <;> omega)
    (by simp only [nat_c, nat_add, nat_sub, nat_mul, nat_udiv, nat_urem, nat_q, $hs,*] <;> (try simp) <;> omega))

/-- Setting a 64-bit variable. -/
theorem set_ok {inp : Nat → ByteArray} {s : St} {i x : Nat} {e : Q} (h : EvN s.vars e x) :
    rg ((Stmt.set .i64 i e).exec inp s) i = x ∧ ∀ j, j ≠ i → rg ((Stmt.set .i64 i e).exec inp s) j = rg s j :=
  ⟨(congrArg BitVec.toNat (setVar_same s (.i64, i) (e.eval s.vars))).trans h,
    fun _ hj => congrArg BitVec.toNat (setVar_ne (u := (.i64, _)) (v := (.i64, i)) s (e.eval s.vars) fun e => hj (Prod.mk.inj e).2)⟩

/-! ## A segment of words that is being written -/

abbrev W32 := BitVec IntWidth.i32.bits

/-- Words `p, …, p + m - 1` are `g 0, g 1, …`; the others are `old`. -/
def Seg (old g : Nat → W32) (p m : Nat) (A : Nat → W32) : Prop :=
  ∀ x, A x = if p ≤ x ∧ x < p + m then g (x - p) else old x

theorem Seg.start {old g A : Nat → W32} {p : Nat} (h : ∀ x, A x = old x) : Seg old g p 0 A :=
  fun x => by rw [ite_eq_right (by omega), h]

theorem Seg.step {old g A A' : Nat → W32} {p m : Nat} (S : Seg old g p m A) (d : Nat) {g' : Nat → W32}
    (h : ∀ x, A' x = if p + m ≤ x ∧ x < p + m + d then g' (x - (p + m)) else A x)
    (hg : ∀ l, l < d → g' l = g (m + l)) : Seg old g p (m + d) A' := by
  intro x
  rw [h, S]
  by_cases a : p + m ≤ x ∧ x < p + m + d
  · rw [ite_eq_left a, ite_eq_left (by omega), hg _ (by omega)]; exact congrArg g (by omega)
  · rw [ite_eq_right a]
    by_cases b : p ≤ x ∧ x < p + m
    · rw [ite_eq_left b, ite_eq_left (by omega)]
    · rw [ite_eq_right b, ite_eq_right (by omega)]

/-! ## Lanes -/

/-- The vector with lanes `f 0, …, f 15`. -/
def L16 (f : Nat → W32) : Vector W32 16 := Vector.ofFn fun i => f i

theorem L16_congr {f g : Nat → W32} (h : ∀ i, i < 16 → f i = g i) : L16 f = L16 g := by
  unfold L16; congr 1; funext i; exact h i i.isLt

theorem L16_toList (f : Nat → W32) : (L16 f).toList = (List.range 16).map f := rfl

theorem L16_bin (o : W32 → W32 → W32) (f g : Nat → W32) :
    Vector.zipWith o (L16 f) (L16 g) = L16 fun i => o (f i) (g i) := by
  apply Vector.ext; intro i hi; simp [L16]

theorem L16_splat (x : W32) : Vector.replicate 16 x = L16 fun _ => x := rfl

theorem eval_shuffle {env : Env} {mask : List Nat} {a b : VExp 16 .i32} {f g : Nat → W32}
    (ha : a.eval env = L16 f) (hb : b.eval env = L16 g) :
    (VExp.shuffle (n := 16) mask a b).eval env =
      L16 fun i => if maskAt mask 16 i < 16 then f (maskAt mask 16 i) else g (maskAt mask 16 i - 16) := by
  show Vector.ofFn (fun i : Fin 16 => (a.eval env ++ b.eval env).toArray.getD (maskAt mask 16 i) 0) = _
  rw [ha, hb]
  refine L16_congr (f := fun i => (L16 f ++ L16 g).toArray.getD (maskAt mask 16 i) 0) fun i _ => ?_
  have hm : maskAt mask 16 i < 32 := Nat.mod_lt _ (by decide)
  generalize maskAt mask 16 i = m at hm
  have hs : m < (L16 f ++ L16 g).toArray.size := by rw [Vector.size_toArray]; exact hm
  rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hs, Option.getD_some]
  refine (Vector.getElem_append (xs := L16 f) (ys := L16 g) hm).trans ?_
  split
  · exact Vector.getElem_ofFn _
  · exact Vector.getElem_ofFn _

/-! ## Vector access -/

theorem exec_vload {inp : Nat → ByteArray} {s : St} {x : Nat} {src : Src} {off : Q} {p : Nat}
    (ho : EvN s.vars off (p * 4)) (hs : (p + 16) * 4 ≤ (src.get inp s).size) :
    (Stmt.vload 16 .i32 x src off).exec inp s =
      s.setVar (.vec 16 .i32, x) (L16 fun l => rd .i32 (src.get inp s) (p + l)) := by
  unfold EvN at ho
  simp only [Stmt.exec, ho]
  rw [need_true _ (by rw [Bool.and_eq_true]; exact ⟨decide_eq_true (by show p * 4 + 16 * 4 ≤ _; omega), by decide⟩)]
  refine congrArg (s.setVar _) (L16_congr (f := fun i => BitVec.ofNat 32 (readLE _ (p * 4 + i * 4) 4)) fun i _ => ?_)
  show _ = BitVec.ofNat 32 (readLE _ ((p + i) * 4) 4)
  rw [Nat.add_mul]

/-- Words `p, …, p + 15` of buffer `b` become `f`. -/
def putV (s : St) (b p : Nat) (f : Nat → W32) : St :=
  { s with bufs := s.bufs.modify b fun a => writeWords a (p * 4) 4 ((List.range 16).map fun i => (f i).toNat) }

theorem rd_writeWords {b : ByteArray} : ∀ {m p : Nat} {f : Nat → W32}, (p + m) * 4 ≤ b.size → ∀ r,
    rd .i32 (writeWords b (p * 4) 4 ((List.range m).map fun i => (f i).toNat)) r =
      if p ≤ r ∧ r < p + m then f (r - p) else rd .i32 b r := by
  intro m
  induction m generalizing b with
  | zero => intro p f _ r; rw [ite_eq_right (by omega)]; rfl
  | succ m ih =>
    intro p f hs r
    rw [List.range_succ_eq_map, List.map_cons, List.map_map, writeWords,
      show p * 4 + 4 = (p + 1) * 4 by omega]
    have hw := rd_write (w := .i32) (by decide) b p r (f 0) (by show p * 4 + 4 ≤ _; omega)
    refine (ih (b := writeLE b (p * 4) 4 (f 0).toNat) (p := p + 1) (f := fun i => f (i + 1))
      (by rw [size_writeLE]; omega) r).trans ?_
    by_cases h : p + 1 ≤ r ∧ r < p + 1 + m
    · rw [ite_eq_left h, ite_eq_left (by omega), show r - (p + 1) + 1 = r - p by omega]
    · rw [ite_eq_right h]
      refine hw.trans ?_
      by_cases e : r = p
      · subst e; rw [ite_eq_left rfl, ite_eq_left (by omega), Nat.sub_self]
      · rw [ite_eq_right e, ite_eq_right (by omega)]

theorem exec_vstore {inp : Nat → ByteArray} {s : St} {b : Nat} {off : Q} {e : VExp 16 .i32} {p : Nat}
    {f : Nat → W32} (ho : EvN s.vars off (p * 4)) (he : e.eval s.vars = L16 f)
    (hs : (p + 16) * 4 ≤ (s.bufs.get b).size) :
    (Stmt.vstore 16 .i32 b off e).exec inp s = putV s b p f := by
  unfold EvN at ho
  simp only [Stmt.exec, ho]
  rw [ite_eq_left (by rw [Bool.and_eq_true]; exact ⟨decide_eq_true (by show p * 4 + 16 * 4 ≤ _; omega), by decide⟩),
    he, L16_toList, List.map_map]
  rfl

section
variable (s : St) (b p : Nat) (f : Nat → W32)
theorem putV_vars : (putV s b p f).vars = s.vars := rfl
theorem putV_ok : (putV s b p f).ok = s.ok := rfl
end

theorem rd_putV {s : St} {b p : Nat} {f : Nat → W32} (hs : (p + 16) * 4 ≤ (s.bufs.get b).size) (r : Nat) :
    rd .i32 ((putV s b p f).bufs.get b) r =
      if p ≤ r ∧ r < p + 16 then f (r - p) else rd .i32 (s.bufs.get b) r := by
  rw [putV, get_modify _ _ _ _ (lt_of_get_size (by omega)), ite_eq_left rfl]
  exact rd_writeWords hs r

theorem size_putV {s : St} {b p c : Nat} {f : Nat → W32} (hs : (p + 16) * 4 ≤ (s.bufs.get b).size) :
    ((putV s b p f).bufs.get c).size = (s.bufs.get c).size := by
  rw [putV, get_modify _ _ _ _ (lt_of_get_size (by omega))]
  split
  · rename_i e; subst e; exact size_writeWords _ _ _ _
  · rfl

/-! ## Unrolled statements -/

theorem exec_append (inp : Nat → ByteArray) (l l' : List Stmt) (s : St) :
    (block (l ++ l')).exec inp s = (block l').exec inp ((block l).exec inp s) := by
  induction l generalizing s with
  | nil => rfl
  | cons c l ih => exact ih _

theorem exec_block_cons (inp : Nat → ByteArray) (c : Stmt) (l : List Stmt) (s : St) :
    (block (c :: l)).exec inp s = (block l).exec inp (c.exec inp s) := rfl

theorem range_rule {inp : Nat → ByteArray} {f : Nat → List Stmt} {s : St} (P : Nat → St → Prop) (m : Nat)
    (h0 : P 0 s) (hs : ∀ i t, i < m → P i t → P (i + 1) ((block (f i)).exec inp t)) :
    P m ((block ((List.range m).flatMap f)).exec inp s) := by
  induction m with
  | zero => exact h0
  | succ m ih =>
    rw [List.range_succ, List.flatMap_append, exec_append, List.flatMap_singleton]
    exact hs m _ (by omega) (ih fun i t hi => hs i t (by omega))

/-! ## Loops with a rest -/

theorem trip_le {l h d : Nat} (hd : 0 < d) (hl : l ≤ h) : h ≤ l + trip l h d * d := by
  unfold trip
  rw [ite_eq_right (by omega)]
  have a := Nat.div_add_mod' (h - l + d - 1) d
  have b := Nat.mod_lt (h - l + d - 1) hd
  generalize (h - l + d - 1) / d * d = x at a ⊢
  omega

theorem trip_from {l h : Nat} (hl : l ≤ h) : l + trip l h 1 = h := by
  unfold trip
  rw [ite_eq_right (by omega), Nat.div_one]; omega

theorem readLE_add (b : ByteArray) (o n m : Nat) :
    readLE b o (n + m) = readLE b o n + 256 ^ n * readLE b (o + n) m := by
  induction n generalizing o with
  | zero => simp [readLE]
  | succ n ih =>
    rw [show n + 1 + m = (n + m) + 1 by omega, readLE, readLE, ih, Nat.mul_add, Nat.pow_succ',
      Nat.mul_assoc, show o + 1 + n = o + (n + 1) by omega, ← Nat.add_assoc]

theorem rd_nat (b : ByteArray) (i : Nat) :
    (rd .i64 b i).toNat = (rd .i32 b (2 * i)).toNat + 2 ^ 32 * (rd .i32 b (2 * i + 1)).toNat := by
  rw [rd_toNat (by decide), rd_toNat (by decide), rd_toNat (by decide)]
  show readLE b (i * 8) (4 + 4) = readLE b (2 * i * 4) 4 + 2 ^ 32 * readLE b ((2 * i + 1) * 4) 4
  rw [readLE_add, show 2 * i * 4 = i * 8 by omega, show (2 * i + 1) * 4 = i * 8 + 4 by omega]

/-- The two halves of slot `i`. -/
theorem rd_half {b : ByteArray} {i : Nat} {x : BitVec 64} (h : rd .i64 b i = x) :
    rd .i32 b (2 * i) = x.setWidth 32 ∧ rd .i32 b (2 * i + 1) = (x >>> 32).setWidth 32 := by
  have e : x.toNat = (rd .i32 b (2 * i)).toNat + 2 ^ 32 * (rd .i32 b (2 * i + 1)).toNat := by
    rw [← h]; exact rd_nat b i
  have l1 : (rd .i32 b (2 * i)).toNat < 2 ^ 32 := (rd .i32 b (2 * i)).isLt
  have l2 : (rd .i32 b (2 * i + 1)).toNat < 2 ^ 32 := (rd .i32 b (2 * i + 1)).isLt
  constructor <;> apply BitVec.eq_of_toNat_eq
  · refine Eq.trans ?_ (BitVec.toNat_setWidth _ _).symm
    show _ = x.toNat % 2 ^ 32; omega
  · refine Eq.trans ?_ (BitVec.toNat_setWidth _ _).symm
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
    show _ = x.toNat / 2 ^ 32 % 2 ^ 32; omega

theorem rd_whole {b : ByteArray} {i : Nat} {x : BitVec 64} (h1 : rd .i32 b (2 * i) = x.setWidth 32)
    (h2 : rd .i32 b (2 * i + 1) = (x >>> 32).setWidth 32) : rd .i64 b i = x := by
  have e := rd_nat b i
  rw [h1, h2] at e
  apply BitVec.eq_of_toNat_eq
  refine e.trans ?_
  have l := x.isLt
  have a1 : (x.setWidth 32).toNat = x.toNat % 2 ^ 32 := BitVec.toNat_setWidth _ _
  have a2 : ((x >>> 32).setWidth 32).toNat = x.toNat / 2 ^ 32 % 2 ^ 32 := by
    rw [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  refine (congr (congrArg (fun a b => a + 2 ^ 32 * b) a1) a2).trans ?_
  show x.toNat % 2 ^ 32 + 2 ^ 32 * (x.toNat / 2 ^ 32 % 2 ^ 32) = x.toNat
  omega

end LeanNative.Loop.E3
