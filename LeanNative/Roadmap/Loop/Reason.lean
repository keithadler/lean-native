import LeanNative.Roadmap.Loop.Into
import LeanNative.Roadmap.Loop.Static

/-!
# Reasoning about `K` programs

Reusable facts; nothing here mentions a particular program.

* `EvN env e n`: the 64-bit expression `e` is the number `n`, with rules that carry the bounds.
* `rd w b i`: word `i` of width `w` of a byte array, with load after store (`rd_write`),
  extensionality (`eq_packW`) and packing (`packW`, `rd_packW`).
* `exec_load`, `exec_store`, `St.put`: one access as an equation between states.
* `exec_vars`, `exec_bufs`, `exec_size`, `exec_used`: what a statement leaves alone.
* `for_rule`: the invariant rule for `for_`.
* `Tile`: the invariant of a pass in groups of `R` words at distance `h` (butterflies, blocks).
* `unbox_box`: the 64-bit slot `2 * v + 1` of a 32-bit word `v`.
-/

namespace LeanNative.Loop

open LeanNative.Backend.TargetIR

/-! ## Numbers in 64-bit expressions -/

def EvN (env : Env) (e : Exp .i64) (n : Nat) : Prop := (e.eval env).toNat = n

namespace EvN

variable {env : Env} {a b : Exp .i64} {x y : Nat}

theorem var {i : Nat} (h : (env.get (.i64, i)).toNat = x) : EvN env (.var i) x := h

theorem lit (n : Nat) (h : n < 2 ^ 64) : EvN env (.lit (BitVec.ofNat 64 n)) n := by
  show (BitVec.ofNat 64 n).toNat = n
  rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt h

theorem add (ha : EvN env a x) (hb : EvN env b y) (h : x + y < 2 ^ 64) :
    EvN env (.bin .add a b) (x + y) := by
  show (a.eval env + b.eval env).toNat = _
  unfold EvN at ha hb
  rw [BitVec.toNat_add, ha, hb]; exact Nat.mod_eq_of_lt h

theorem mul (ha : EvN env a x) (hb : EvN env b y) (h : x * y < 2 ^ 64) :
    EvN env (.bin .mul a b) (x * y) := by
  show (a.eval env * b.eval env).toNat = _
  unfold EvN at ha hb
  rw [BitVec.toNat_mul, ha, hb]; exact Nat.mod_eq_of_lt h

theorem shl {k : Nat} (ha : EvN env a x) (hk : k < 64) (h : x * 2 ^ k < 2 ^ 64) :
    EvN env (.bin .shl a (.lit (BitVec.ofNat 64 k))) (x * 2 ^ k) := by
  show (a.eval env <<< ((BitVec.ofNat 64 k).toNat % 64)).toNat = _
  unfold EvN at ha
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show k < 2 ^ 64 by omega), Nat.mod_eq_of_lt hk,
    BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, ha]
  exact Nat.mod_eq_of_lt h

theorem lshr {k : Nat} (ha : EvN env a x) (hk : k < 64) :
    EvN env (.bin .lshr a (.lit (BitVec.ofNat 64 k))) (x / 2 ^ k) := by
  show (a.eval env >>> ((BitVec.ofNat 64 k).toNat % 64)).toNat = _
  unfold EvN at ha
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show k < 2 ^ 64 by omega), Nat.mod_eq_of_lt hk,
    BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, ha]

theorem to {n : Nat} (h : EvN env a x) (e : x = n) : EvN env a n := e ▸ h

theorem sub (ha : EvN env a x) (hb : EvN env b y) (h : y ≤ x) :
    EvN env (.bin .sub a b) (x - y) := by
  show (a.eval env - b.eval env).toNat = _
  unfold EvN at ha hb
  have hx := (a.eval env).isLt
  have : b.eval env ≤ a.eval env := by rw [BitVec.le_def, ha, hb]; exact h
  rw [BitVec.toNat_sub_of_le this, ha, hb]

theorem sel {c : Exp .i1} {p : Prop} [Decidable p] (hc : truth (c.eval env) = decide p)
    (ha : EvN env a x) (hb : EvN env b y) : EvN env (.sel c a b) (if p then x else y) := by
  show (if truth (c.eval env) then a.eval env else b.eval env).toNat = _
  unfold EvN at ha hb
  rw [hc]; by_cases h : p <;> simp [h, ha, hb]

theorem eq (ha : EvN env a x) (hb : EvN env b y) :
    truth ((Exp.cmp .eq a b).eval env) = decide (x = y) := by
  unfold EvN at ha hb
  show truth (BitVec.ofBool (a.eval env == b.eval env)) = _
  rw [show (a.eval env == b.eval env) = decide (x = y) by
    rw [← ha, ← hb, Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_eq, BitVec.toNat_inj]]
  cases decide (x = y) <;> rfl

theorem ult (ha : EvN env a x) (hb : EvN env b y) :
    truth ((Exp.cmp .ult a b).eval env) = decide (x < y) := by
  unfold EvN at ha hb
  show truth (BitVec.ofBool ((a.eval env).ult (b.eval env))) = _
  rw [BitVec.ult, ha, hb]; cases decide (x < y) <;> rfl

theorem ule (ha : EvN env a x) (hb : EvN env b y) :
    truth ((Exp.cmp .ule a b).eval env) = decide (x ≤ y) := by
  unfold EvN at ha hb
  show truth (BitVec.ofBool ((a.eval env).ule (b.eval env))) = _
  rw [BitVec.ule, ha, hb]; cases decide (x ≤ y) <;> rfl

end EvN

/-! ## Little-endian numbers -/

theorem readLE_lt (b : ByteArray) (off n : Nat) : readLE b off n < 256 ^ n := by
  induction n generalizing off with
  | zero => exact Nat.one_pos
  | succ n ih =>
    have := ih (off + 1)
    have := (getB b off).toNat_lt
    rw [readLE, Nat.pow_succ]; omega

/-- The digits of the number are the bytes. -/
theorem readLE_digit (b : ByteArray) (off n k : Nat) (h : k < n) :
    readLE b off n / 256 ^ k % 256 = (getB b (off + k)).toNat := by
  induction n generalizing off k with
  | zero => omega
  | succ n ih =>
    have hb := (getB b off).toNat_lt
    rw [readLE]
    cases k with
    | zero => simp only [Nat.pow_zero, Nat.div_one, Nat.add_zero]; omega
    | succ k =>
      rw [Nat.pow_succ', ← Nat.div_div_eq_div_mul,
        show ((getB b off).toNat + 256 * readLE b (off + 1) n) / 256 = readLE b (off + 1) n by omega,
        ih _ _ (by omega), show off + 1 + k = off + (k + 1) by omega]

theorem readLE_congr {b c : ByteArray} {off n : Nat} (h : ∀ k, k < n → getB b (off + k) = getB c (off + k)) :
    readLE b off n = readLE c off n := by
  induction n generalizing off with
  | zero => rfl
  | succ n ih =>
    rw [readLE, readLE, ih (fun k hk => by
      have := h (k + 1) (by omega)
      rwa [show off + (k + 1) = off + 1 + k by omega] at this)]
    have := h 0 (by omega)
    rw [Nat.add_zero] at this; rw [this]

theorem getB_writeLE_out (b : ByteArray) (off n v j : Nat) (hs : off + n ≤ b.size)
    (h : j < off ∨ off + n ≤ j) : getB (writeLE b off n v) j = getB b j := by
  induction n generalizing b off v with
  | zero => rfl
  | succ n ih =>
    rw [writeLE, ih _ _ _ (by rw [size_setB]; omega) (by omega), getB_setB _ _ _ _ (by omega),
      ite_eq_right (by omega)]

theorem readLE_writeLE_out (b : ByteArray) (off n v off' n' : Nat) (hs : off + n ≤ b.size)
    (h : off' + n' ≤ off ∨ off + n ≤ off') :
    readLE (writeLE b off n v) off' n' = readLE b off' n' :=
  readLE_congr fun k hk => getB_writeLE_out b off n v _ hs (by omega)

theorem readLE_writeLE (b : ByteArray) (off n v : Nat) (hs : off + n ≤ b.size) :
    readLE (writeLE b off n v) off n = v % 256 ^ n := by
  induction n generalizing b off v with
  | zero => rw [Nat.pow_zero, Nat.mod_one]; rfl
  | succ n ih =>
    rw [writeLE, readLE, ih _ _ _ (by rw [size_setB]; omega),
      getB_writeLE_out _ _ _ _ _ (by rw [size_setB]; omega) (by omega),
      getB_setB _ _ _ _ (by omega), ite_eq_left rfl, Nat.pow_succ, Nat.mul_comm (256 ^ n),
      Nat.mod_mul]
    show (v % 256) % 256 + _ = _
    rw [Nat.mod_mod]

/-! ## Words -/

theorem pow_bytes {w : IntWidth} (hw : w ≠ .i1) : 256 ^ w.byteSize = 2 ^ w.bits := by
  have h : w.bits = 8 * w.byteSize := by cases w <;> first | exact absurd rfl hw | rfl
  rw [h, Nat.pow_mul]

/-- Word `i` of `b`, a sequence of words of width `w`. -/
def rd (w : IntWidth) (b : ByteArray) (i : Nat) : BitVec w.bits :=
  BitVec.ofNat w.bits (readLE b (i * w.byteSize) w.byteSize)

theorem rd_toNat {w : IntWidth} (hw : w ≠ .i1) (b : ByteArray) (i : Nat) :
    (rd w b i).toNat = readLE b (i * w.byteSize) w.byteSize := by
  rw [rd, BitVec.toNat_ofNat, ← pow_bytes hw]
  exact Nat.mod_eq_of_lt (readLE_lt _ _ _)

theorem word_le {i n sz : Nat} (h : i < n) : i * sz + sz ≤ n * sz := by
  have := Nat.mul_le_mul_right sz (show i + 1 ≤ n from h)
  rwa [Nat.succ_mul] at this

theorem word_apart {i j sz : Nat} (h : j ≠ i) : j * sz + sz ≤ i * sz ∨ i * sz + sz ≤ j * sz := by
  rcases Nat.lt_or_gt_of_ne h with h | h
  · exact Or.inl (word_le h)
  · exact Or.inr (word_le h)

/-- **Load after store.** -/
theorem rd_write {w : IntWidth} (hw : w ≠ .i1) (b : ByteArray) (i j : Nat) (v : BitVec w.bits)
    (hs : i * w.byteSize + w.byteSize ≤ b.size) :
    rd w (writeLE b (i * w.byteSize) w.byteSize v.toNat) j = if j = i then v else rd w b j := by
  unfold rd
  split
  · rename_i e; subst e
    rw [readLE_writeLE _ _ _ _ hs, pow_bytes hw, Nat.mod_eq_of_lt v.isLt, BitVec.ofNat_toNat,
      BitVec.setWidth_eq]
  · rename_i e
    rw [readLE_writeLE_out _ _ _ _ _ _ hs (word_apart e)]

/-- The byte array of the `n` words `f 0, f 1, ...` of width `w`. -/
def packW (w : IntWidth) (n : Nat) (f : Nat → BitVec w.bits) : ByteArray :=
  ⟨Array.ofFn fun k : Fin (n * w.byteSize) =>
    UInt8.ofNat ((f (k / w.byteSize)).toNat / 256 ^ (k % w.byteSize))⟩

@[simp] theorem size_packW (w : IntWidth) (n : Nat) (f : Nat → BitVec w.bits) :
    (packW w n f).size = n * w.byteSize := Array.size_ofFn

theorem getB_packW (w : IntWidth) (n : Nat) (f : Nat → BitVec w.bits) {k : Nat}
    (h : k < n * w.byteSize) :
    getB (packW w n f) k = UInt8.ofNat ((f (k / w.byteSize)).toNat / 256 ^ (k % w.byteSize)) := by
  unfold getB
  rw [dite_eq_left (show k < (packW w n f).size by rwa [size_packW])]
  exact Array.getElem_ofFn _

theorem ext_getB {b c : ByteArray} (hs : b.size = c.size) (h : ∀ k, k < b.size → getB b k = getB c k) :
    b = c := by
  apply ByteArray.ext
  apply Array.ext hs
  intro i h1 h2
  have := h i h1
  unfold getB at this
  rw [dite_eq_left (show i < b.size from h1), dite_eq_left (show i < c.size from h2)] at this
  exact this

/-- Two arrays of `n` words with the same words are the same bytes. -/
theorem ext_rd {w : IntWidth} (hw : w ≠ .i1) {n : Nat} {b c : ByteArray}
    (hb : b.size = n * w.byteSize) (hc : c.size = n * w.byteSize)
    (h : ∀ i, i < n → rd w b i = rd w c i) : b = c := by
  refine ext_getB (hb.trans hc.symm) fun k hk => ?_
  have hz := byteSize_pos w
  have hi : k / w.byteSize < n := (Nat.div_lt_iff_lt_mul hz).2 (hb ▸ hk)
  have hm : k % w.byteSize < w.byteSize := Nat.mod_lt _ hz
  have e := congrArg BitVec.toNat (h _ hi)
  rw [rd_toNat hw, rd_toNat hw] at e
  have h1 := readLE_digit b (k / w.byteSize * w.byteSize) _ _ hm
  have h2 := readLE_digit c (k / w.byteSize * w.byteSize) _ _ hm
  rw [Nat.div_add_mod'] at h1 h2
  exact UInt8.toNat_inj.mp (by rw [← h1, ← h2, e])

theorem readLE_eq_of_digits {b : ByteArray} {off n v : Nat} (hv : v < 256 ^ n)
    (h : ∀ k, k < n → (getB b (off + k)).toNat = v / 256 ^ k % 256) : readLE b off n = v := by
  induction n generalizing off v with
  | zero => rw [Nat.pow_zero] at hv; rw [readLE]; omega
  | succ n ih =>
    rw [Nat.pow_succ] at hv
    have h0 := h 0 (by omega)
    rw [Nat.add_zero, Nat.pow_zero, Nat.div_one] at h0
    rw [readLE, h0, ih (v := v / 256) (by omega) (fun k hk => by
      have := h (k + 1) (by omega)
      rw [show off + 1 + k = off + (k + 1) by omega, this, Nat.pow_succ, Nat.mul_comm,
        Nat.div_div_eq_div_mul])]
    omega

theorem rd_packW {w : IntWidth} (hw : w ≠ .i1) {n : Nat} (f : Nat → BitVec w.bits) {i : Nat}
    (h : i < n) : rd w (packW w n f) i = f i := by
  apply BitVec.eq_of_toNat_eq
  rw [rd_toNat hw]
  refine readLE_eq_of_digits (by rw [pow_bytes hw]; exact (f i).isLt) fun k hk => ?_
  have := word_le (sz := w.byteSize) h
  have hz := byteSize_pos w
  rw [getB_packW _ _ _ (by omega), Nat.mul_comm i, Nat.mul_add_div hz, Nat.div_eq_of_lt hk,
    Nat.mul_add_mod, Nat.mod_eq_of_lt hk]
  rfl

/-- To show that a buffer is `packW w n f`, look at its words. -/
theorem eq_packW {w : IntWidth} (hw : w ≠ .i1) {n : Nat} {b : ByteArray} {f : Nat → BitVec w.bits}
    (hb : b.size = n * w.byteSize) (h : ∀ i, i < n → rd w b i = f i) : b = packW w n f :=
  ext_rd hw hb (size_packW _ _ _) fun i hi => (h i hi).trans (rd_packW hw f hi).symm

/-! ### 32-bit words in 64-bit slots -/

/-- The slot of a small scalar `v` in a Lean object array: `2 * v + 1`. -/
def box32 (v : BitVec 32) : BitVec 64 := BitVec.ofNat 64 (2 * v.toNat + 1)

theorem unbox_box (v : BitVec 32) : (box32 v >>> 1).setWidth 32 = v := by
  apply BitVec.eq_of_toNat_eq
  have := v.isLt
  rw [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, box32, BitVec.toNat_ofNat,
    Nat.shiftRight_eq_div_pow]
  omega

theorem box32_inj {u v : BitVec 32} (h : box32 u = box32 v) : u = v := by
  rw [← unbox_box u, h, unbox_box]

/-- `(zext v << 1) + 1` is the slot of `v`. -/
theorem box32_eq (v : BitVec 32) : (v.setWidth 64 <<< 1) + 1#64 = box32 v := by
  apply BitVec.eq_of_toNat_eq
  have := v.isLt
  rw [box32, BitVec.toNat_ofNat, BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_setWidth,
    Nat.shiftLeft_eq, BitVec.toNat_ofNat]
  omega

/-! ## One access -/

/-- Word `i` of private buffer `b` becomes `v`. -/
def St.put (s : St) (w : IntWidth) (b i : Nat) (v : BitVec w.bits) : St :=
  { s with bufs := s.bufs.modify b fun a => writeLE a (i * w.byteSize) w.byteSize v.toNat }

section simps
variable (s : St) (w : IntWidth) (b i : Nat) (v : BitVec w.bits)

@[simp] theorem put_vars : (s.put w b i v).vars = s.vars := rfl
@[simp] theorem put_ok : (s.put w b i v).ok = s.ok := rfl
@[simp] theorem put_used : (s.put w b i v).used = s.used := rfl
@[simp] theorem setVar_bufs (x : Var) (a : x.1.Val) : (s.setVar x a).bufs = s.bufs := rfl
@[simp] theorem setVar_ok (x : Var) (a : x.1.Val) : (s.setVar x a).ok = s.ok := rfl
@[simp] theorem setVar_used (x : Var) (a : x.1.Val) : (s.setVar x a).used = s.used := rfl
attribute [simp] setVar_same

end simps

theorem put_get_ne (s : St) (w : IntWidth) {b c : Nat} (i : Nat) (v : BitVec w.bits) (h : c ≠ b) :
    (s.put w b i v).bufs.get c = s.bufs.get c := by
  simp only [St.put, Bufs.get, Array.getD_eq_getD_getElem?, Array.getElem?_modify,
    ite_eq_right (Ne.symm h)]

theorem put_get {s : St} {w : IntWidth} {b i : Nat} (v : BitVec w.bits)
    (hs : i * w.byteSize + w.byteSize ≤ (s.bufs.get b).size) :
    (s.put w b i v).bufs.get b = writeLE (s.bufs.get b) (i * w.byteSize) w.byteSize v.toNat := by
  have := byteSize_pos w
  rw [St.put, get_modify _ _ _ _ (lt_of_get_size (by omega)), ite_eq_left rfl]

theorem put_size {s : St} {w : IntWidth} {b i : Nat} (v : BitVec w.bits) (c : Nat)
    (hs : i * w.byteSize + w.byteSize ≤ (s.bufs.get b).size) :
    ((s.put w b i v).bufs.get c).size = (s.bufs.get c).size := by
  by_cases e : c = b
  · subst e; rw [put_get v hs, size_writeLE]
  · rw [put_get_ne _ _ _ _ e]

/-- **Load after store**, for states. -/
theorem put_rd {s : St} {w : IntWidth} (hw : w ≠ .i1) {b i : Nat} (v : BitVec w.bits) (j : Nat)
    (hs : i * w.byteSize + w.byteSize ≤ (s.bufs.get b).size) :
    rd w ((s.put w b i v).bufs.get b) j = if j = i then v else rd w (s.bufs.get b) j := by
  rw [put_get v hs, rd_write hw _ _ _ _ hs]

theorem need_true (s : St) {p : Bool} (h : p = true) : s.need p = s := by
  subst h; cases s; simp [St.need]

theorem exec_load {inp : Nat → ByteArray} {s : St} {w : IntWidth} {x : Nat} {src : Src}
    {off : Exp .i64} {i : Nat} (ho : EvN s.vars off (i * w.byteSize))
    (hs : i * w.byteSize + w.byteSize ≤ (src.get inp s).size) :
    (Stmt.load w x src off).exec inp s = s.setVar (.int w, x) (rd w (src.get inp s) i) := by
  unfold EvN at ho
  simp only [Stmt.exec, ho]
  rw [need_true _ (decide_eq_true hs)]; rfl

theorem exec_store {inp : Nat → ByteArray} {s : St} {w : IntWidth} {b : Nat}
    {off : Exp .i64} {e : Exp w} {i : Nat} (ho : EvN s.vars off (i * w.byteSize))
    (hs : i * w.byteSize + w.byteSize ≤ (s.bufs.get b).size) :
    (Stmt.store w b off e).exec inp s = s.put w b i (e.eval s.vars) := by
  unfold EvN at ho
  simp only [Stmt.exec, ho]
  rw [ite_eq_left hs]; rfl

theorem exec_ite {inp : Nat → ByteArray} {s : St} {c : Exp .i1} {a b : Stmt} {p : Prop}
    [Decidable p] (h : truth (c.eval s.vars) = decide p) :
    (Stmt.ite c a b).exec inp s = if p then a.exec inp s else b.exec inp s := by
  simp only [Stmt.exec, h]; by_cases hp : p <;> simp [hp]

/-! ## What a statement leaves alone -/

/-- Private buffers that a statement may change. -/
def Stmt.writes : Stmt → List Nat
  | .store _ b _ _ | .vstore _ _ b _ _ => [b]
  | .seq a b | .ite _ a b => a.writes ++ b.writes
  | .for_ _ _ _ _ body | .while_ _ _ body => body.writes
  | .alloc b _ body => body.writes.filter (· ≠ b)
  | _ => []

theorem loop_ind {f : Nat → St → St} {R : St → Prop} (hf : ∀ i s, R s → R (f i s)) (d n i : Nat)
    (s : St) (h : R s) : R (loop f d n i s) := by
  induction n generalizing i s with
  | zero => exact h
  | succ n ih => exact ih _ _ (hf _ _ h)

theorem while_ind {c : St → Bool} {f : St → St} {R : St → Prop} (hf : ∀ s, R s → R (f s))
    (hn : ∀ s p, R s → R (s.need p)) (n : Nat) (s : St) (h : R s) : R (whileLoop c f n s) := by
  induction n generalizing s with
  | zero => exact hn _ _ h
  | succ n ih =>
    rw [whileLoop]; split
    · exact ih _ (hf _ h)
    · exact h

theorem writeWords_size (b : ByteArray) (o n : Nat) (l : List Nat) :
    (writeWords b o n l).size = b.size := by
  induction l generalizing b o with
  | nil => rfl
  | cons v l ih => rw [writeWords, ih, size_writeLE]

theorem exec_vars (inp : Nat → ByteArray) (c : Stmt) {v : Var} (hv : v ∉ c.assigned) (s : St) :
    (c.exec inp s).vars.get v = s.vars.get v := by
  induction c generalizing s with
  | skip | prefetch => rfl
  | seq a b iha ihb =>
    simp only [Stmt.assigned, List.mem_append, not_or] at hv
    exact (ihb hv.2 _).trans (iha hv.1 _)
  | set w x e =>
    exact setVar_ne _ _ (fun e => hv (by simp [Stmt.assigned, e]))
  | load w x src off =>
    exact Env.get_set_ne _ _ (fun e => hv (by simp [Stmt.assigned, e]))
  | store w b off e => simp only [Stmt.exec]; split <;> rfl
  | ite c a b iha ihb =>
    simp only [Stmt.assigned, List.mem_append, not_or] at hv
    simp only [Stmt.exec]; split
    · exact iha hv.1 _
    · exact ihb hv.2 _
  | for_ x lo hi step body ih =>
    simp only [Stmt.exec]
    by_cases e : v = (.i64, x)
    · subst e; exact setVar_same _ _ _
    · rw [setVar_ne _ _ e]
      have hv' : v ∉ body.assigned := fun h => hv (by simp [Stmt.assigned, h, e])
      exact loop_ind (R := fun t => t.vars.get v = s.vars.get v)
        (fun i t ht => (ih hv' _).trans ((setVar_ne _ _ e).trans ht)) _ _ _ _ rfl
  | alloc b size body ih => exact ih hv _
  | while_ n c body ih =>
    exact while_ind (R := fun t => t.vars.get v = s.vars.get v)
      (fun t ht => (ih hv _).trans ht) (fun _ _ h => h) _ _ rfl
  | vset | vload | lane => exact Env.get_set_ne _ _ (fun e => hv (by simp [Stmt.assigned, e]))
  | vstore => simp only [Stmt.exec]; split <;> rfl

theorem exec_bufs (inp : Nat → ByteArray) (c : Stmt) {b : Nat} (hb : b ∉ c.writes) (s : St) :
    (c.exec inp s).bufs.get b = s.bufs.get b := by
  induction c generalizing s with
  | skip | set | load | vset | vload | lane | prefetch => rfl
  | seq _ _ iha ihb =>
    simp only [Stmt.writes, List.mem_append, not_or] at hb
    exact (ihb hb.2 _).trans (iha hb.1 _)
  | store w b' off e =>
    have hne : b ≠ b' := fun e => hb (by simp [Stmt.writes, e])
    simp only [Stmt.exec]; split
    · simp only [Bufs.get, Array.getD_eq_getD_getElem?, Array.getElem?_modify,
        ite_eq_right (Ne.symm hne)]
    · rfl
  | ite c _ _ iha ihb =>
    simp only [Stmt.writes, List.mem_append, not_or] at hb
    simp only [Stmt.exec]; split
    · exact iha hb.1 _
    · exact ihb hb.2 _
  | for_ x lo hi step body ih =>
    exact loop_ind (f := fun i t => body.exec inp (t.setVar (.i64, x) (BitVec.ofNat 64 i)))
      (R := fun t => t.bufs.get b = s.bufs.get b)
      (fun i t ht => (ih hb _).trans ht) _ _ _ _ rfl
  | alloc b' size body ih =>
    simp only [Stmt.exec]
    by_cases e : b = b'
    · subst e; rw [Bufs.get_put_same]
    · rw [Bufs.get_put_ne _ _ e, ih (fun h => hb (by simp [Stmt.writes, h, e]))]
      exact Bufs.get_put_ne _ _ e
  | while_ n c body ih =>
    exact while_ind (R := fun t => t.bufs.get b = s.bufs.get b)
      (fun t ht => (ih hb _).trans ht) (fun _ _ h => h) _ _ rfl
  | vstore n w b' off e =>
    have hne : b ≠ b' := fun e => hb (by simp [Stmt.writes, e])
    simp only [Stmt.exec]; split
    · simp only [Bufs.get, Array.getD_eq_getD_getElem?, Array.getElem?_modify,
        ite_eq_right (Ne.symm hne)]
    · rfl

theorem exec_used (inp : Nat → ByteArray) (c : Stmt) (h : c.allocs = false) (s : St) :
    (c.exec inp s).used = s.used := by
  induction c generalizing s with
  | skip | set | load | vset | vload | lane | prefetch => rfl
  | seq _ _ iha ihb =>
    simp only [Stmt.allocs, Bool.or_eq_false_iff] at h
    exact (ihb h.2 _).trans (iha h.1 _)
  | store => simp only [Stmt.exec]; split <;> rfl
  | ite c _ _ iha ihb =>
    simp only [Stmt.allocs, Bool.or_eq_false_iff] at h
    simp only [Stmt.exec]; split
    · exact iha h.1 _
    · exact ihb h.2 _
  | for_ x lo hi step body ih =>
    exact loop_ind (f := fun i t => body.exec inp (t.setVar (.i64, x) (BitVec.ofNat 64 i)))
      (R := fun t => t.used = s.used)
      (fun i t ht => (ih h _).trans ht) _ _ _ _ rfl
  | alloc => cases h
  | while_ n c body ih =>
    exact while_ind (R := fun t => t.used = s.used)
      (fun t ht => (ih h _).trans ht) (fun _ _ h => h) _ _ rfl
  | vstore => simp only [Stmt.exec]; split <;> rfl

/-! ## Loops -/

/-- `t` agrees with `s` on everything that the body `c` of a loop over `x` cannot change. -/
structure Around (c : Stmt) (x : Nat) (s t : St) : Prop where
  vars : ∀ v, v ≠ (.i64, x) → v ∉ c.assigned → t.vars.get v = s.vars.get v
  bufs : ∀ b, b ∉ c.writes → t.bufs.get b = s.bufs.get b
  size : ∀ b, (t.bufs.get b).size = (s.bufs.get b).size

theorem loop_inv {f : Nat → St → St} {d : Nat} (P : Nat → St → Prop) (n l : Nat) (s : St)
    (h0 : P 0 s) (hs : ∀ k t, k < n → P k t → P (k + 1) (f (l + k * d) t)) :
    P n (loop f d n l s) := by
  induction n generalizing l s P with
  | zero => exact h0
  | succ n ih =>
    refine ih (fun k t => P (k + 1) t) (l + d) (f l s) ?_ fun k t hk ht => ?_
    · have := hs 0 s (by omega) h0
      rwa [Nat.zero_mul, Nat.add_zero] at this
    · have := hs (k + 1) t (by omega) ht
      rwa [Nat.succ_mul, Nat.add_comm (k * d), ← Nat.add_assoc] at this

/-- **Invariant rule.** `P k t`: `k` rounds are done in state `t`. The invariant may not depend on
the counter `x` (`hx`). In round `k` the body starts in a state `t` where `x` is `l + k * d` and
everything that the body does not assign is as before the loop; `ok` is handled by the rule. -/
theorem for_rule {inp : Nat → ByteArray} {x : Nat} {lo hi step : Exp .i64} {body : Stmt} {s : St}
    (P : Nat → St → Prop) {l h d : Nat} (hl : EvN s.vars lo l) (hh : EvN s.vars hi h)
    (hd : EvN s.vars step d) (hd0 : 0 < d) (hw : h + d ≤ 2 ^ 64) (hok : s.ok = true)
    (hx : ∀ k t a, P k t → P k (t.setVar (.i64, x) a)) (h0 : P 0 s)
    (hs : ∀ k t, l + k * d < h → P k t → t.ok = true → Around body x s t →
      (t.vars.get (.i64, x)).toNat = l + k * d →
      (body.exec inp t).ok = true ∧ P (k + 1) (body.exec inp t)) :
    ((Stmt.for_ x lo hi step body).exec inp s).ok = true ∧
      P (trip l h d) ((Stmt.for_ x lo hi step body).exec inp s) := by
  unfold EvN at hl hh hd
  simp only [Stmt.exec, hl, hh, hd]
  rw [need_true _ (decide_eq_true ⟨by omega, hw⟩)]
  have key := loop_inv (f := fun i t => body.exec inp (t.setVar (.i64, x) (BitVec.ofNat 64 i)))
    (d := d) (fun k t => t.ok = true ∧ P k t ∧ Around body x s t) (trip l h d) l s
    ⟨hok, h0, ⟨fun _ _ _ => rfl, fun _ _ => rfl, fun _ => rfl⟩⟩ (fun k t hk ⟨h1, h2, h3⟩ => by
      have hlt : l + k * d < h := by
        unfold trip at hk
        rw [ite_eq_right (by omega), Nat.lt_div_iff_mul_lt hd0] at hk
        omega
      have ha : Around body x s (t.setVar (.i64, x) (BitVec.ofNat 64 (l + k * d))) :=
        ⟨fun v e hv => (setVar_ne _ _ e).trans (h3.vars v e hv), h3.bufs, h3.size⟩
      have r := hs k _ hlt (hx _ _ _ h2) h1 ha ((congrArg BitVec.toNat
        (setVar_same t (.i64, x) (BitVec.ofNat 64 (l + k * d)))).trans
          ((BitVec.toNat_ofNat _ _).trans (Nat.mod_eq_of_lt (show l + k * d < 2 ^ 64 by omega))))
      exact ⟨r.1, r.2, fun v e hv => (exec_vars _ _ hv _).trans (ha.vars v e hv),
        fun b hb => (exec_bufs _ _ hb _).trans (ha.bufs b hb),
        fun b => (exec_size _ _ _ _).trans (ha.size b)⟩)
  exact ⟨key.1, hx _ _ _ key.2.1⟩

/-! ### Tiles

A pass over an array in groups of `R` words at distance `h`: group `(q, i)`, `i < h`, holds the
positions `pos R h q i c` for `c < R`. `Tile` is the invariant of the two nested loops over `q` and
`i`: the finished groups hold `G`, the others still hold `A0`. -/

def pos (R h q i c : Nat) : Nat := q * (R * h) + (c * h + i)

theorem pos_inj {R h q i c q' i' c' : Nat} (hi : i < h) (hc : c < R) (hi' : i' < h) (hc' : c' < R)
    (e : pos R h q i c = pos R h q' i' c') : q = q' ∧ i = i' ∧ c = c' := by
  have form : ∀ q i c, pos R h q i c = h * (R * q + c) + i := fun q i c => by
    unfold pos
    rw [Nat.mul_add, ← Nat.add_assoc, Nat.mul_comm c h, Nat.mul_comm R h, Nat.mul_comm q,
      Nat.mul_assoc]
  have uniq : ∀ {d x y r t : Nat}, r < d → t < d → d * x + r = d * y + t → x = y ∧ r = t := by
    intro d x y r t hr ht e
    have h1 := congrArg (· / d) e
    have h2 := congrArg (· % d) e
    simp only [Nat.mul_add_div (show d > 0 by omega), Nat.div_eq_of_lt hr, Nat.div_eq_of_lt ht,
      Nat.mul_add_mod, Nat.mod_eq_of_lt hr, Nat.mod_eq_of_lt ht, Nat.add_zero] at h1 h2
    exact ⟨h1, h2⟩
  rw [form, form] at e
  obtain ⟨e1, e2⟩ := uniq hi hi' e
  obtain ⟨e3, e4⟩ := uniq hc hc' e1
  exact ⟨e3, e2, e4⟩

theorem pos_lt {R h Q q i c : Nat} (hq : q < Q) (hi : i < h) (hc : c < R) :
    pos R h q i c < Q * (R * h) := by
  have h1 := word_le (sz := R * h) hq
  have h2 := word_le (sz := h) hc
  unfold pos; omega

/-- Every position below `Q * (R * h)` is in one group. -/
theorem pos_surj {R h Q r : Nat} (hr : r < Q * (R * h)) :
    ∃ q i c, q < Q ∧ i < h ∧ c < R ∧ r = pos R h q i c := by
  have h0 : 0 < R * h := Nat.pos_of_ne_zero fun e => by rw [e, Nat.mul_zero] at hr; omega
  have hh : 0 < h := Nat.pos_of_mul_pos_left h0
  refine ⟨r / (R * h), r % (R * h) % h, r % (R * h) / h, (Nat.div_lt_iff_lt_mul h0).2 hr,
    Nat.mod_lt _ hh, (Nat.div_lt_iff_lt_mul hh).2 (Nat.mod_lt _ h0), ?_⟩
  unfold pos
  rw [Nat.div_add_mod', Nat.div_add_mod']

def Tile {α : Type} (R h Q q j : Nat) (A0 : Nat → α) (G : Nat → Nat → Nat → α) (A : Nat → α) :
    Prop :=
  ∀ q' i c, q' < Q → i < h → c < R →
    A (pos R h q' i c) = if q' < q ∨ q' = q ∧ i < j then G q' i c else A0 (pos R h q' i c)

namespace Tile
variable {α : Type} {R h Q q j : Nat} {A0 A A' : Nat → α} {G : Nat → Nat → Nat → α}

theorem start (e : ∀ r, A r = A0 r) : Tile R h Q 0 0 A0 G A := fun q' i c _ _ _ => by
  rw [ite_eq_right (by omega), e]

/-- One group is done: `h1` gives its new words, `h2` says that the rest has not changed. -/
theorem step (hj : j < h) (T : Tile R h Q q j A0 G A)
    (h1 : ∀ c, c < R → A' (pos R h q j c) = G q j c)
    (h2 : ∀ r, (∀ c, c < R → r ≠ pos R h q j c) → A' r = A r) : Tile R h Q q (j + 1) A0 G A' := by
  intro q' i c hq hi hc
  by_cases e : q' = q ∧ i = j
  · obtain ⟨rfl, rfl⟩ := e
    rw [h1 c hc, ite_eq_left (by omega)]
  · rw [h2 _ fun c' hc' e' => e (by have := pos_inj hi hc hj hc' e'; exact ⟨this.1, this.2.1⟩),
      T q' i c hq hi hc]
    by_cases d : q' < q ∨ q' = q ∧ i < j
    · rw [ite_eq_left d, ite_eq_left (by omega)]
    · rw [ite_eq_right d, ite_eq_right (by omega)]

theorem next (T : Tile R h Q q h A0 G A) : Tile R h Q (q + 1) 0 A0 G A := by
  intro q' i c hq hi hc
  rw [T q' i c hq hi hc]
  by_cases d : q' < q ∨ q' = q ∧ i < h
  · rw [ite_eq_left d, ite_eq_left (by omega)]
  · rw [ite_eq_right d, ite_eq_right (by omega)]

/-- The words of a group that is still to do. -/
theorem todo (T : Tile R h Q q j A0 G A) (hq : q < Q) (hj : j < h) {c : Nat} (hc : c < R) :
    A (pos R h q j c) = A0 (pos R h q j c) := by
  rw [T q j c hq hj hc, ite_eq_right (by omega)]

theorem done (T : Tile R h Q Q 0 A0 G A) {q i c : Nat} (hq : q < Q) (hi : i < h) (hc : c < R) :
    A (pos R h q i c) = G q i c := by
  rw [T q i c hq hi hc, ite_eq_left (Or.inl hq)]

end Tile

theorem trip_mul {q d : Nat} (hd : 0 < d) : trip 0 (q * d) d = q := by
  unfold trip
  rw [ite_eq_right (by omega), Nat.sub_zero, Nat.add_sub_assoc hd, Nat.add_comm,
    Nat.add_mul_div_right _ _ hd, Nat.div_eq_of_lt (by omega), Nat.zero_add]

theorem trip_one (n : Nat) : trip 0 n 1 = n := by
  have := trip_mul (q := n) (d := 1) (by omega)
  rwa [Nat.mul_one] at this

/-! ## Straight-line code

On code made of `set` alone the variables can be a function. `Stmt.regs` then computes: for a closed
program and a variable function `r`, `c.regs r v` reduces to an expression in the values of `r`. -/

/-- The variables as a function. -/
abbrev RegFile := (v : Var) → v.1.Val

def RegFile.set (r : RegFile) (v : Var) (b : v.1.Val) : RegFile :=
  fun u => if h : u = v then h ▸ b else r u

def Exp.evalR (r : RegFile) : {w : IntWidth} → Exp w → BitVec w.bits
  | _, .lit v => v
  | w, .var i => r (.int w, i)
  | _, .bin op a b => op.eval (a.evalR r) (b.evalR r)
  | _, .cmp op a b => BitVec.ofBool (op.eval (a.evalR r) (b.evalR r))
  | _, .sel c a b => if truth (c.evalR r) then a.evalR r else b.evalR r
  | _, .conv signed w' a =>
    if signed then (a.evalR r).signExtend w'.bits else (a.evalR r).setWidth w'.bits
  | _, .popcount a => BitVec.ofNat 64 (ones (a.evalR r))

theorem Exp.eval_eq (env : Env) {w : IntWidth} (e : Exp w) : e.eval env = e.evalR env.get := by
  induction e with
  | lit => rfl
  | var => rfl
  | bin _ _ _ ha hb => simp only [Exp.eval, Exp.evalR, ha, hb]
  | cmp op _ _ ha hb =>
    show BitVec.ofBool (op.eval _ _) = BitVec.ofBool (op.eval _ _)
    rw [ha, hb]
  | sel _ _ _ hc ha hb => simp only [Exp.eval, Exp.evalR, ha, hb, hc]
  | conv _ _ _ ha => simp only [Exp.eval, Exp.evalR, ha]
  | popcount _ ha => simp only [Exp.eval, Exp.evalR, ha]; rfl

theorem Env.get_set (env : Env) (v : Var) (b : v.1.Val) :
    (env.set v b).get = RegFile.set env.get v b := by
  funext u
  unfold RegFile.set
  by_cases h : u = v
  · subst h; rw [dite_eq_left rfl]; exact Env.get_set_same _ _ _
  · rw [dite_eq_right h]; exact Env.get_set_ne _ _ h

/-- Only `set`. -/
def Stmt.straight : Stmt → Bool
  | .skip | .set _ _ _ => true
  | .seq a b => a.straight && b.straight
  | _ => false

def Stmt.regs : Stmt → RegFile → RegFile
  | .seq a b, r => b.regs (a.regs r)
  | .set w x e, r => r.set (.int w, x) (e.evalR r)
  | _, r => r

/-- Straight-line code changes the variables as `Stmt.regs` says, and nothing else. -/
theorem exec_straight (inp : Nat → ByteArray) : ∀ (c : Stmt), c.straight = true → ∀ s : St,
    (c.exec inp s).vars.get = c.regs s.vars.get ∧ (c.exec inp s).ok = s.ok ∧
      (c.exec inp s).bufs = s.bufs
  | .skip, _, _ => ⟨rfl, rfl, rfl⟩
  | .set w x e, _, s => ⟨by
      show (s.vars.set (.int w, x) (e.eval s.vars)).get = _
      rw [Env.get_set, Exp.eval_eq]; rfl, rfl, rfl⟩
  | .seq a b, h, s => by
    simp only [Stmt.straight, Bool.and_eq_true] at h
    have ha := exec_straight inp a h.1 s
    have hb := exec_straight inp b h.2 (a.exec inp s)
    rw [ha.1] at hb
    exact ⟨hb.1, hb.2.1.trans ha.2.1, hb.2.2.trans ha.2.2⟩

end LeanNative.Loop
