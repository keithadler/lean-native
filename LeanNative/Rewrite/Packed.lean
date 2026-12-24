import LeanNative.Rewrite.Stages
import LeanNative.Rewrite.Buckets
/-!
# Arrays of 32-bit numbers stored as bytes

An `Array UInt32` takes eight bytes per element. If a program builds such an array itself and then only reads it, the
array can be built as a `ByteArray` with four bytes per element. `pack` states the relation between the two. It only
occurs in equations: the engine uses a packed version of a reader only where the packed array is built directly
(`pack_fold` and the other equations about `pack`), so no program converts anything at run time.
-/
namespace LeanNative.Rules.Packed

/-- Types with the values of `UInt32`. -/
class Word (α : Type) where
  toWord : α → UInt32
  ofWord : UInt32 → α
  of_to : ∀ x, ofWord (toWord x) = x

instance wordUInt32 : Word UInt32 := ⟨id, id, fun _ => rfl⟩
instance wordInt32 : Word Int32 := ⟨Int32.toUInt32, UInt32.toInt32, fun _ => rfl⟩

@[inline] def push32 (b : ByteArray) (x : UInt32) : ByteArray :=
  (((b.push x.toUInt8).push (x >>> 8).toUInt8).push (x >>> 16).toUInt8).push (x >>> 24).toUInt8

def pack {α : Type} [Word α] (a : Array α) : ByteArray :=
  a.foldl (fun b x => push32 b (Word.toWord x)) ByteArray.empty

/-! ## Builders -/

theorem pack_push {α : Type} [Word α] (a : Array α) (x : α) : pack (a.push x) = push32 (pack a) (Word.toWord x) := by
  simp [pack]

theorem pack_empty {α : Type} [Word α] : pack (#[] : Array α) = ByteArray.empty := rfl

/-! ### Counting loops

One call of `ByteArray.push` per byte would cost more than the packed array saves. So 64 elements at a time are written
in place into a block of 256 bytes, and whole blocks are appended. -/

abbrev Block := { c : ByteArray // c.size = 256 }

@[inline] def setB (c : Block) (o : USize) (v : UInt8) (h : o.toNat < 256) : Block :=
  ⟨c.1.uset o v (by rw [c.2]; exact h), by rw [Buckets.size_uset]; exact c.2⟩

theorem add_small {o : USize} (r : Nat) (h : o.toNat + r ≤ 256) : (o + USize.ofNat r).toNat = o.toNat + r := by
  rw [USize.toNat_add, Buckets.usize_ofNat (by omega), Nat.mod_eq_of_lt]
  rcases System.Platform.numBits_eq with e | e <;> rw [e] <;> omega

/-- Write `x` at offset `o`. -/
@[inline] def set32 (c : Block) (o : USize) (x : UInt32) (h : o.toNat + 4 ≤ 256) : Block :=
  setB (setB (setB (setB c (o + USize.ofNat 0) x.toUInt8 (by rw [add_small 0 (by omega)]; omega))
    (o + USize.ofNat 1) (x >>> 8).toUInt8 (by rw [add_small 1 (by omega)]; omega))
    (o + USize.ofNat 2) (x >>> 16).toUInt8 (by rw [add_small 2 (by omega)]; omega))
    (o + USize.ofNat 3) (x >>> 24).toUInt8 (by rw [add_small 3 (by omega)]; omega)

/-- Elements `k` to `stop` go to offset `o` and up. -/
@[specialize] def fillBlock {m : Nat} (e : (i : Nat) → i < m → UInt32) (stop : Nat) (hs : stop ≤ m) (k : Nat) (o : USize)
    (h : k ≤ stop ∧ o.toNat + 4 * (stop - k) = 256) (c : Block) : Block :=
  if hk : k < stop then
    fillBlock e stop hs (k + 1) (o + USize.ofNat 4) (by rw [add_small 4 (by omega)]; omega)
      (set32 c o (e k (by omega)) (by omega))
  else c
termination_by stop - k

@[specialize] def fillRest {m : Nat} (e : (i : Nat) → i < m → UInt32) (k : Nat) (b : ByteArray) : ByteArray :=
  if h : k < m then fillRest e (k + 1) (push32 b (e k h)) else b
termination_by m - k

@[specialize] def fillBlocks {m : Nat} (e : (i : Nat) → i < m → UInt32) (k : Nat) (b : ByteArray) (c : Block) : ByteArray :=
  if h : k + 64 ≤ m then
    let c := fillBlock e (k + 64) h k 0 (by rw [USize.toNat_zero]; omega) c
    fillBlocks e (k + 64) (b ++ c.1) c
  else fillRest e k b
termination_by m - k

/-- The numbers `e 0, e 1, ...`, four bytes each. -/
@[inline] def fill {m : Nat} (e : (i : Nat) → i < m → UInt32) (c : Nat) : ByteArray :=
  fillBlocks e 0 (ByteArray.emptyWithCapacity (4 * c)) ⟨⟨Array.replicate 256 0⟩, by simp [ByteArray.size]⟩

def bytes4 (x : UInt32) : List UInt8 := [x.toUInt8, (x >>> 8).toUInt8, (x >>> 16).toUInt8, (x >>> 24).toUInt8]

theorem push32_toList (b : ByteArray) (x : UInt32) : (push32 b x).data.toList = b.data.toList ++ bytes4 x := by
  simp [push32, bytes4, ByteArray.push]

/-- The bytes of the first `k` numbers. -/
def firstBytes {m : Nat} (e : (i : Nat) → i < m → UInt32) : (k : Nat) → k ≤ m → List UInt8
  | 0, _ => []
  | k + 1, h => firstBytes e k (by omega) ++ bytes4 (e k h)

theorem take_set4 (l : List UInt8) (o : Nat) (a b c d : UInt8) (h : o + 4 ≤ l.length) :
    ((((l.set (o + 0) a).set (o + 1) b).set (o + 2) c).set (o + 3) d).take (o + 4) = l.take o ++ [a, b, c, d] := by
  apply List.ext_getElem
  · simp; omega
  · intro i h1 h2
    simp only [List.length_take, List.length_set] at h1
    simp only [List.getElem_take, List.getElem_set, List.getElem_append, List.length_take]
    simp only [Nat.min_eq_left (show o ≤ l.length by omega)]
    by_cases hi : i < o
    · simp (disch := omega) only [ite_eq_right, dite_eq_left]
    · obtain ⟨r, rfl⟩ : ∃ r, i = o + r := ⟨i - o, by omega⟩
      obtain rfl | rfl | rfl | rfl : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 := by omega
      all_goals simp <;> (intro h'; omega)

theorem setB_toList (c : Block) (o : USize) (v : UInt8) (h : o.toNat < 256) :
    (setB c o v h).1.data.toList = c.1.data.toList.set o.toNat v := by
  show (c.1.data.uset o v (by rw [show c.1.data.size = 256 from c.2]; exact h)).toList = _
  simp [Array.uset]

theorem set32_take (c : Block) (o : USize) (x : UInt32) (h : o.toNat + 4 ≤ 256) :
    (set32 c o x h).1.data.toList.take (o.toNat + 4) = c.1.data.toList.take o.toNat ++ bytes4 x := by
  have hc : c.1.data.toList.length = 256 := c.2
  unfold set32
  simp only [setB_toList, add_small 0 (show o.toNat + 0 ≤ 256 by omega), add_small 1 (show o.toNat + 1 ≤ 256 by omega),
    add_small 2 (show o.toNat + 2 ≤ 256 by omega), add_small 3 (show o.toNat + 3 ≤ 256 by omega)]
  exact take_set4 _ _ _ _ _ _ (by omega)

theorem fillBlock_eq {m : Nat} (e : (i : Nat) → i < m → UInt32) (stop : Nat) (hs : stop ≤ m) (k : Nat) (o : USize)
    (h : k ≤ stop ∧ o.toNat + 4 * (stop - k) = 256) (c : Block) (l : List UInt8)
    (inv : l ++ c.1.data.toList.take o.toNat = firstBytes e k (by omega)) :
    l ++ (fillBlock e stop hs k o h c).1.data.toList = firstBytes e stop hs := by
  fun_induction fillBlock e stop hs k o h c with
  | case1 k o h c hk ih =>
    refine ih ?_
    rw [add_small 4 (by omega), set32_take, ← List.append_assoc, inv, firstBytes]
  | case2 k o h c hk =>
    have hc : c.1.data.toList.length = 256 := c.2
    obtain rfl : k = stop := by omega
    rw [List.take_of_length_le (by omega)] at inv
    exact inv

theorem fillRest_eq {m : Nat} (e : (i : Nat) → i < m → UInt32) (k : Nat) (b : ByteArray) (hk : k ≤ m)
    (inv : b.data.toList = firstBytes e k hk) : (fillRest e k b).data.toList = firstBytes e m (Nat.le_refl m) := by
  fun_induction fillRest e k b with
  | case1 k b h ih => exact ih h (by rw [push32_toList, inv, firstBytes])
  | case2 k b h => obtain rfl : k = m := by omega
                   exact inv

theorem fillBlocks_eq {m : Nat} (e : (i : Nat) → i < m → UInt32) (k : Nat) (b : ByteArray) (c : Block) (hk : k ≤ m)
    (inv : b.data.toList = firstBytes e k hk) : (fillBlocks e k b c).data.toList = firstBytes e m (Nat.le_refl m) := by
  fun_induction fillBlocks e k b c with
  | case1 k b c h c' ih =>
    refine ih h ?_
    rw [ByteArray.data_append, Array.toList_append]
    exact fillBlock_eq e (k + 64) h k 0 _ c b.data.toList (by rw [USize.toNat_zero, List.take_zero, List.append_nil, inv])
  | case2 k b c h => exact fillRest_eq e k b hk inv

/-- An array filled by a counting loop. -/
theorem pack_fold {α : Type} [Word α] {m c : Nat} {e : (i : Nat) → i < m → α} :
    pack (m.fold (fun i h a => a.push (e i h)) (Array.emptyWithCapacity c)) =
      fill (fun i h => Word.toWord (e i h)) c := by
  have h : ∀ k (hk : k ≤ m),
      (pack (k.fold (fun i h a => a.push (e i (Nat.lt_of_lt_of_le h hk))) (Array.emptyWithCapacity c))).data.toList =
      firstBytes (fun i h => Word.toWord (e i h)) k hk := by
    intro k
    induction k with
    | zero => intro _; rfl
    | succ k ih => intro hk; rw [Nat.fold_succ, pack_push, push32_toList, ih (by omega), firstBytes]
  apply ByteArray.ext
  apply Array.ext'
  rw [h m (Nat.le_refl m)]
  exact (fillBlocks_eq _ 0 _ _ (Nat.zero_le m) rfl).symm

theorem pack_fold_empty {α : Type} [Word α] {m : Nat} {e : (i : Nat) → i < m → α} :
    pack (m.fold (fun i h a => a.push (e i h)) #[]) = fill (fun i h => Word.toWord (e i h)) 0 :=
  pack_fold (c := 0)

theorem pack_ite {α : Type} [Word α] {c : Prop} [Decidable c] {a b : Array α} :
    pack (if c then a else b) = if c then pack a else pack b := by
  split <;> rfl

/-! ## Reading -/

theorem pack_toList {α : Type} [Word α] (a : Array α) :
    (pack a).data.toList = a.toList.flatMap fun x => bytes4 (Word.toWord x) := by
  have h : ∀ (l : List α) (b : ByteArray), (l.foldl (fun b x => push32 b (Word.toWord x)) b).data.toList =
      b.data.toList ++ l.flatMap fun x => bytes4 (Word.toWord x) := by
    intro l
    induction l with
    | nil => intro b; simp
    | cons x l ih => intro b; rw [List.foldl_cons, ih, push32_toList, List.flatMap_cons, List.append_assoc]
  unfold pack
  rw [← Array.foldl_toList, h]
  rfl

theorem flat_length {α : Type} [Word α] (l : List α) :
    (l.flatMap fun x => bytes4 (Word.toWord x)).length = 4 * l.length := by
  induction l with
  | nil => rfl
  | cons x l ih => rw [List.flatMap_cons, List.length_append, ih, List.length_cons]; simp [bytes4]; omega

theorem pack_size {α : Type} [Word α] (a : Array α) : (pack a).size = 4 * a.size := by
  show (pack a).data.size = _
  rw [← Array.length_toList, pack_toList, flat_length, Array.length_toList]

theorem flat_get {α : Type} [Word α] (l : List α) (i j : Nat) (hi : i < l.length) (hj : j < 4) :
    (l.flatMap fun x => bytes4 (Word.toWord x))[4 * i + j]? = (bytes4 (Word.toWord l[i]))[j]? := by
  induction l generalizing i with
  | nil => exact absurd hi (Nat.not_lt_zero _)
  | cons x l ih =>
    rw [List.flatMap_cons]
    cases i with
    | zero => rw [List.getElem?_append_left (by simp [bytes4]; omega)]; simp
    | succ i =>
      rw [List.getElem?_append_right (by simp [bytes4]; omega)]
      have : 4 * (i + 1) + j - (bytes4 (Word.toWord x)).length = 4 * i + j := by simp [bytes4]; omega
      rw [this, ih i (by simpa using hi)]
      rfl

theorem join (x : UInt32) :
    x.toUInt8.toUInt32 ||| ((x >>> 8).toUInt8.toUInt32 <<< 8) ||| ((x >>> 16).toUInt8.toUInt32 <<< 16) |||
      ((x >>> 24).toUInt8.toUInt32 <<< 24) = x := by
  apply UInt32.eq_of_toBitVec_eq
  have h8 : (8 : UInt32).toBitVec % 32 = 8#32 := rfl
  have h16 : (16 : UInt32).toBitVec % 32 = 16#32 := rfl
  have h24 : (24 : UInt32).toBitVec % 32 = 24#32 := rfl
  simp only [UInt32.toBitVec_or, UInt32.toBitVec_shiftLeft, UInt32.toBitVec_shiftRight, UInt8.toBitVec_toUInt32,
    UInt32.toBitVec_toUInt8, h8, h16, h24]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_or, BitVec.shiftLeft_eq', BitVec.ushiftRight_eq', BitVec.getLsbD_shiftLeft,
    BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight, BitVec.toNat_ofNat]
  rcases (by omega : i < 8 ∨ (8 ≤ i ∧ i < 16) ∨ (16 ≤ i ∧ i < 24) ∨ 24 ≤ i) with h | h | h | h
  all_goals
    have e1 : 8 ≤ i → 8 + (i - 8) = i := by omega
    have e2 : 16 ≤ i → 16 + (i - 16) = i := by omega
    have e3 : 24 ≤ i → 24 + (i - 24) = i := by omega
    simp (disch := omega) [e1, e2, e3, hi]
    grind

theorem mul4 {b : ByteArray} {i : USize} (h : 4 * i.toNat + 3 < b.size) (hs : b.size < USize.size) (k : Nat) (hk : k < 4) :
    (i * 4 + USize.ofNat k).toNat = 4 * i.toNat + k := by
  have h4 : ∀ k, k < 5 → (USize.ofNat k).toNat = k := by
    intro k hk
    rw [USize.toNat_ofNat']
    exact Nat.mod_eq_of_lt (by rcases System.Platform.numBits_eq with e | e <;> rw [e] <;> omega)
  have h5 : (4 : USize).toNat = 4 := h4 4 (by omega)
  unfold USize.size at hs
  rw [USize.toNat_add, USize.toNat_mul, h4 k (by omega), h5, Nat.mod_eq_of_lt (a := i.toNat * 4) (by omega),
    Nat.mod_eq_of_lt (by omega)]
  omega

/-- Element `i`, from its four bytes. -/
@[inline] def rd (b : ByteArray) (i : USize) (h : 4 * i.toNat + 3 < b.size) (hs : b.size < USize.size) : UInt32 :=
  let j := i * 4
  have e (k : Nat) (hk : k < 4) : (i * 4 + USize.ofNat k).toNat < b.size := by rw [mul4 h hs k hk]; omega
  (b.uget (j + 0) (e 0 (by omega))).toUInt32 ||| ((b.uget (j + 1) (e 1 (by omega))).toUInt32 <<< 8) |||
    ((b.uget (j + 2) (e 2 (by omega))).toUInt32 <<< 16) ||| ((b.uget (j + 3) (e 3 (by omega))).toUInt32 <<< 24)

theorem rd_pack {α : Type} [Word α] (a : Array α) (i : USize) (h : 4 * i.toNat + 3 < (pack a).size)
    (hs : (pack a).size < USize.size) (hi : i.toNat < a.size) : rd (pack a) i h hs = Word.toWord a[i.toNat] := by
  have g (k : Nat) (hk : k < 4) (h' : (i * 4 + USize.ofNat k).toNat < (pack a).size) :
      some ((pack a).uget (i * 4 + USize.ofNat k) h') = (bytes4 (Word.toWord a[i.toNat]))[k]? := by
    have e := flat_get a.toList i.toNat k (by simpa using hi) hk
    rw [← pack_toList, ← mul4 h hs k hk, Array.getElem?_toList] at e
    exact (Array.getElem?_eq_getElem (xs := (pack a).data) h').symm.trans e
  have g0 := Option.some.inj (g 0 (by omega) (by rw [mul4 h hs 0 (by omega)]; omega))
  have g1 := Option.some.inj (g 1 (by omega) (by rw [mul4 h hs 1 (by omega)]; omega))
  have g2 := Option.some.inj (g 2 (by omega) (by rw [mul4 h hs 2 (by omega)]; omega))
  have g3 := Option.some.inj (g 3 (by omega) (by rw [mul4 h hs 3 (by omega)]; omega))
  refine Eq.trans ?_ (join (Word.toWord a[i.toNat]))
  show ((pack a).uget (i * 4 + USize.ofNat 0) _).toUInt32 ||| (((pack a).uget (i * 4 + USize.ofNat 1) _).toUInt32 <<< 8) |||
    (((pack a).uget (i * 4 + USize.ofNat 2) _).toUInt32 <<< 16) |||
    (((pack a).uget (i * 4 + USize.ofNat 3) _).toUInt32 <<< 24) = _
  rw [g0, g1, g2, g3]

/-! ## Map, filter, map and fold over packed numbers -/

variable {α β γ δ : Type} [Word α]

@[specialize] def fusedLoop (f : α → β) (p : β → Bool) (g : β → γ) (op : δ → γ → δ) (b : ByteArray) (n : USize)
    (hn : 4 * n.toNat ≤ b.size) (hs : b.size < USize.size) (i : USize) (acc : δ) : δ :=
  if h : i < n then
    fusedLoop f p g op b n hn hs (i + 1) (Stages.step f p g op acc (Word.ofWord (rd b i
      (by have := USize.lt_iff_toNat_lt.mp h; omega) hs)))
  else acc
termination_by n.toNat - i.toNat
decreasing_by
  have h1 := USize.lt_iff_toNat_lt.mp h
  have h2 := n.toNat_lt_size
  have h3 : (i + 1).toNat = i.toNat + 1 := by
    rw [USize.toNat_add, USize.toNat_one]; exact Nat.mod_eq_of_lt (by unfold USize.size at h2; omega)
  omega

theorem quarter {b : ByteArray} (h : b.usize.toNat = b.size) : (b.usize / 4).toNat = b.size / 4 := by
  have h4 : (4 : USize).toNat = 4 := by
    show (USize.ofNat 4).toNat = 4
    rw [USize.toNat_ofNat']; rcases System.Platform.numBits_eq with e | e <;> rw [e] <;> rfl
  rw [USize.toNat_div, h, h4]

/-- Element `i`, for `unpack`. -/
def rdNat (b : ByteArray) (i : Nat) (h : 4 * i + 3 < b.size) : UInt32 :=
  b[4 * i].toUInt32 ||| (b[4 * i + 1].toUInt32 <<< 8) ||| (b[4 * i + 2].toUInt32 <<< 16) ||| (b[4 * i + 3].toUInt32 <<< 24)

/-- All words. Only for arrays too large for this machine: never runs. -/
@[noinline] def unpack (b : ByteArray) : Array UInt32 := Array.ofFn fun i : Fin (b.size / 4) => rdNat b i (by have := i.isLt; omega)

@[inline] def fused (f : α → β) (p : β → Bool) (g : β → γ) (op : δ → γ → δ) (b0 : δ) (b : ByteArray) : δ :=
  if h : b.usize.toNat = b.size then
    fusedLoop f p g op b (b.usize / 4) (by rw [quarter h]; omega) (h ▸ b.usize.toNat_lt_size) 0 b0
  else (unpack b).foldl (fun acc w => Stages.step f p g op acc (Word.ofWord w)) b0

theorem fusedLoop_eq (f : α → β) (p : β → Bool) (g : β → γ) (op : δ → γ → δ) (a : Array α) (n : USize)
    (hn : 4 * n.toNat ≤ (pack a).size) (ha : n.toNat = a.size) (hs : (pack a).size < USize.size) (i : USize) (acc : δ) :
    fusedLoop f p g op (pack a) n hn hs i acc = Stages.fusedLoop f p g op a n ha i acc := by
  fun_induction Stages.fusedLoop f p g op a n ha i acc with
  | case1 i acc h ih =>
    have h1 := USize.lt_iff_toNat_lt.mp h
    rw [fusedLoop, dite_eq_left h, ← ih, rd_pack a i _ hs (by omega), Word.of_to]
    rfl
  | case2 i acc h => rw [fusedLoop, dite_eq_right h]

theorem rdNat_pack (a : Array α) (i : Nat) (h : 4 * i + 3 < (pack a).size) (hi : i < a.size) :
    rdNat (pack a) i h = Word.toWord a[i] := by
  have g (k : Nat) (hk : k < 4) (h' : 4 * i + k < (pack a).size) :
      some (pack a)[4 * i + k] = (bytes4 (Word.toWord a[i]))[k]? := by
    have e := flat_get a.toList i k (by simpa using hi) hk
    rw [← pack_toList, Array.getElem?_toList] at e
    exact (Array.getElem?_eq_getElem (xs := (pack a).data) h').symm.trans e
  have g0 := Option.some.inj (g 0 (by omega) (by omega))
  have g1 := Option.some.inj (g 1 (by omega) (by omega))
  have g2 := Option.some.inj (g 2 (by omega) (by omega))
  have g3 := Option.some.inj (g 3 (by omega) (by omega))
  refine Eq.trans ?_ (join (Word.toWord a[i]))
  show (pack a)[4 * i + 0].toUInt32 ||| _ ||| _ ||| _ = _
  rw [g0, g1, g2, g3]

theorem unpack_pack (a : Array α) : unpack (pack a) = a.map Word.toWord := by
  have hq : (pack a).size / 4 = a.size := by rw [pack_size]; omega
  apply Array.ext
  · simp [unpack, hq]
  · intro i h1 h2
    simp only [unpack, Array.getElem_ofFn]
    rw [rdNat_pack a i _ (by simpa using h2), Array.getElem_map]

/-- The reader of `Stages.rule` on a packed array. -/
theorem fused_pack {f : α → β} {p : β → Bool} {g : β → γ} {op : δ → γ → δ} {b0 : δ} {a : Array α} :
    Stages.fused f p g op b0 a = fused f p g op b0 (pack a) := by
  have hr : a.foldl (Stages.step f p g op) b0 = Stages.fused f p g op b0 a := by
    unfold Stages.fused
    split
    · rw [Stages.fusedLoop_eq, USize.toNat_zero, List.drop_zero, ← Array.foldl_toList]; rfl
    · rfl
  unfold fused
  split
  · rename_i h
    have hn := quarter h
    have hz := (pack a).usize.toNat_lt_size
    rw [pack_size] at hn
    have ha : ((pack a).usize / 4).toNat = a.size := by omega
    rw [fusedLoop_eq f p g op a _ _ ha, ← hr, Stages.fusedLoop_eq, USize.toNat_zero, List.drop_zero, ← Array.foldl_toList]
    rfl
  · rw [← hr, unpack_pack, Array.foldl_map]
    simp only [Word.of_to]

/-! ## The same, when the fold adds words to a 64-bit sum

Widening every word to 64 bits halves the number of elements per vector. Here the two halves of each word are added in
32 bits, over blocks so short that neither sum can overflow, and only the sums of a block are widened. -/

/-- What element `x` adds. As a function of its own for the reason given at `Stages.step`. -/
@[specialize] def addend (f : α → β) (p : β → Bool) (g : β → γ) (w : γ → UInt32) (x : α) : UInt32 :=
  let y := f x
  if p y then w (g y) else 0

@[specialize] def sumHalves (f : α → β) (p : β → Bool) (g : β → γ) (w : γ → UInt32) (b : ByteArray) (n : USize)
    (hn : 4 * n.toNat ≤ b.size) (hs : b.size < USize.size) (i : USize) (lo hi : UInt32) : UInt64 :=
  if h : i < n then
    let x := addend f p g w (Word.ofWord (rd b i (by have := USize.lt_iff_toNat_lt.mp h; omega) hs))
    sumHalves f p g w b n hn hs (i + 1) (lo + (x &&& 0xffff)) (hi + (x >>> 16))
  else lo.toUInt64 + (hi.toUInt64 <<< 16)
termination_by n.toNat - i.toNat
decreasing_by
  have h1 := USize.lt_iff_toNat_lt.mp h
  have h2 := n.toNat_lt_size
  have h3 : (i + 1).toNat = i.toNat + 1 := by
    rw [USize.toNat_add, USize.toNat_one]; exact Nat.mod_eq_of_lt (by unfold USize.size at h2; omega)
  omega

theorem block_toNat : (16384 : USize).toNat = 16384 := by
  show (USize.ofNat 16384).toNat = 16384
  rw [USize.toNat_ofNat']; rcases System.Platform.numBits_eq with e | e <;> rw [e] <;> rfl

theorem block_add {n i : USize} (hi : i.toNat ≤ n.toNat) (h : 16384 < n - i) :
    (i + 16384).toNat = i.toNat + 16384 ∧ i.toNat + 16384 < n.toNat := by
  have h1 := USize.lt_iff_toNat_lt.mp h
  rw [USize.toNat_sub_of_le _ _ (USize.le_iff_toNat_le.mpr hi), block_toNat] at h1
  have h2 := n.toNat_lt_size
  unfold USize.size at h2
  exact ⟨by rw [USize.toNat_add, block_toNat]; exact Nat.mod_eq_of_lt (by omega), by omega⟩

@[specialize] def sumBlocks (f : α → β) (p : β → Bool) (g : β → γ) (w : γ → UInt32) (b : ByteArray) (n : USize)
    (hn : 4 * n.toNat ≤ b.size) (hs : b.size < USize.size) (i : USize) (hi : i.toNat ≤ n.toNat) (acc : UInt64) : UInt64 :=
  if h : 16384 < n - i then
    sumBlocks f p g w b n hn hs (i + 16384) (by have := block_add hi h; omega)
      (acc + sumHalves f p g w b (i + 16384) (by have := block_add hi h; omega) hs i 0 0)
  else acc + sumHalves f p g w b n hn hs i 0 0
termination_by n.toNat - i.toNat
decreasing_by have := block_add hi h; omega

@[inline] def sum (f : α → β) (p : β → Bool) (g : β → γ) (w : γ → UInt32) (b0 : UInt64) (b : ByteArray) : UInt64 :=
  if h : b.usize.toNat = b.size then
    sumBlocks f p g w b (b.usize / 4) (by rw [quarter h]; omega) (h ▸ b.usize.toNat_lt_size) 0
      (by rw [USize.toNat_zero]; exact Nat.zero_le _) b0
  else (unpack b).foldl (fun acc v => Stages.step f p g (fun acc x => acc + (w x).toUInt64) acc (Word.ofWord v)) b0

omit [Word α] in
theorem step_add (f : α → β) (p : β → Bool) (g : β → γ) (w : γ → UInt32) (acc : UInt64) (x : α) :
    Stages.step f p g (fun acc x => acc + (w x).toUInt64) acc x = acc + (addend f p g w x).toUInt64 := by
  unfold Stages.step addend
  dsimp only
  split
  · rfl
  · simp

/-- Low and high half, added to sums that have room for them. -/
theorem halves_add (lo hi x : UInt32) (h1 : lo.toNat + 65535 < 2 ^ 32) (h2 : hi.toNat + 65535 < 2 ^ 32) :
    (lo + (x &&& 0xffff)).toNat = lo.toNat + x.toNat % 65536 ∧ (hi + (x >>> 16)).toNat = hi.toNat + x.toNat / 65536 ∧
    (lo + (x &&& 0xffff)).toUInt64 + ((hi + (x >>> 16)).toUInt64 <<< 16) =
      lo.toUInt64 + (hi.toUInt64 <<< 16) + x.toUInt64 := by
  have hx := x.toNat_lt
  have e1 : (x &&& 0xffff).toNat = x.toNat % 65536 := by
    rw [UInt32.toNat_and]; exact Nat.and_two_pow_sub_one_eq_mod x.toNat 16
  have e2 : (x >>> 16).toNat = x.toNat / 65536 := by
    rw [UInt32.toNat_shiftRight]; exact Nat.shiftRight_eq_div_pow x.toNat 16
  have a1 : (lo + (x &&& 0xffff)).toNat = lo.toNat + x.toNat % 65536 := by
    rw [UInt32.toNat_add, e1]; exact Nat.mod_eq_of_lt (by omega)
  have a2 : (hi + (x >>> 16)).toNat = hi.toNat + x.toNat / 65536 := by
    rw [UInt32.toNat_add, e2]; exact Nat.mod_eq_of_lt (by omega)
  refine ⟨a1, a2, ?_⟩
  have s (y : UInt32) : (y.toUInt64 <<< 16).toNat = y.toNat * 65536 := by
    have := y.toNat_lt
    rw [UInt64.toNat_shiftLeft, UInt32.toNat_toUInt64]
    show y.toNat <<< 16 % 2 ^ 64 = _
    rw [Nat.shiftLeft_eq]; exact Nat.mod_eq_of_lt (by omega)
  apply UInt64.toNat_inj.mp
  simp only [UInt64.toNat_add, s, UInt32.toNat_toUInt64, a1, a2]
  omega

theorem sumHalves_eq (f : α → β) (p : β → Bool) (g : β → γ) (w : γ → UInt32) (b : ByteArray) (n : USize)
    (hn : 4 * n.toNat ≤ b.size) (hs : b.size < USize.size) (i : USize) (lo hi : UInt32)
    (h1 : lo.toNat + (n.toNat - i.toNat) * 65535 < 2 ^ 32) (h2 : hi.toNat + (n.toNat - i.toNat) * 65535 < 2 ^ 32) :
    sumHalves f p g w b n hn hs i lo hi =
      fusedLoop f p g (fun acc x => acc + (w x).toUInt64) b n hn hs i (lo.toUInt64 + (hi.toUInt64 <<< 16)) := by
  fun_induction sumHalves f p g w b n hn hs i lo hi with
  | case1 i lo hi h x ih =>
    have h3 := USize.lt_iff_toNat_lt.mp h
    have h4 := n.toNat_lt_size
    have h5 : (i + 1).toNat = i.toNat + 1 := by
      rw [USize.toNat_add, USize.toNat_one]; exact Nat.mod_eq_of_lt (by unfold USize.size at h4; omega)
    have ⟨a1, a2, a3⟩ := halves_add lo hi x (by omega) (by omega)
    have hx := x.toNat_lt
    rw [ih (by rw [a1, h5]; omega) (by rw [a2, h5]; omega), a3, fusedLoop.eq_def (i := i), dite_eq_left h, step_add]
  | case2 i lo hi h => rw [fusedLoop, dite_eq_right h]

theorem fusedLoop_add (f : α → β) (p : β → Bool) (g : β → γ) (w : γ → UInt32) (b : ByteArray) (n : USize)
    (hn : 4 * n.toNat ≤ b.size) (hs : b.size < USize.size) (i : USize) (acc : UInt64) :
    ∀ c, fusedLoop f p g (fun acc x => acc + (w x).toUInt64) b n hn hs i (c + acc) =
      c + fusedLoop f p g (fun acc x => acc + (w x).toUInt64) b n hn hs i acc := by
  fun_induction fusedLoop f p g (fun acc x => acc + (w x).toUInt64) b n hn hs i acc with
  | case1 i acc h ih =>
    intro c
    rw [fusedLoop, dite_eq_left h, ← ih c, step_add, step_add, UInt64.add_assoc]
  | case2 i acc h => intro c; rw [fusedLoop, dite_eq_right h]

/-- A loop up to `n` is one up to `m` and then one from there. -/
theorem fusedLoop_split (f : α → β) (p : β → Bool) (g : β → γ) (op : δ → γ → δ) (b : ByteArray) (n m : USize)
    (hn : 4 * n.toNat ≤ b.size) (hm : 4 * m.toNat ≤ b.size) (hs : b.size < USize.size) (hmn : m.toNat ≤ n.toNat)
    (i : USize) (acc : δ) (hi : i.toNat ≤ m.toNat) :
    fusedLoop f p g op b n hn hs i acc = fusedLoop f p g op b n hn hs m (fusedLoop f p g op b m hm hs i acc) := by
  fun_induction fusedLoop f p g op b m hm hs i acc with
  | case1 i acc h ih =>
    have h3 := USize.lt_iff_toNat_lt.mp h
    have h4 := m.toNat_lt_size
    have h5 : (i + 1).toNat = i.toNat + 1 := by
      rw [USize.toNat_add, USize.toNat_one]; exact Nat.mod_eq_of_lt (by unfold USize.size at h4; omega)
    rw [← ih (by omega), fusedLoop.eq_def (i := i), dite_eq_left (USize.lt_iff_toNat_lt.mpr (by omega))]
  | case2 i acc h =>
    have h3 := mt USize.lt_iff_toNat_lt.mpr h
    rw [USize.toNat_inj.mp (show i.toNat = m.toNat by omega)]

theorem sumBlocks_eq (f : α → β) (p : β → Bool) (g : β → γ) (w : γ → UInt32) (b : ByteArray) (n : USize)
    (hn : 4 * n.toNat ≤ b.size) (hs : b.size < USize.size) (i : USize) (hi : i.toNat ≤ n.toNat) (acc : UInt64) :
    sumBlocks f p g w b n hn hs i hi acc = fusedLoop f p g (fun acc x => acc + (w x).toUInt64) b n hn hs i acc := by
  have z : (0 : UInt32).toUInt64 + ((0 : UInt32).toUInt64 <<< 16) = 0 := rfl
  have z' : (0 : UInt32).toNat = 0 := rfl
  fun_induction sumBlocks f p g w b n hn hs i hi acc with
  | case1 i hi acc h ih =>
    have ⟨e, l⟩ := block_add hi h
    rw [ih, sumHalves_eq _ _ _ _ _ _ _ _ _ _ _ (by rw [e, z']; omega) (by rw [e, z']; omega), z, ← fusedLoop_add,
      UInt64.add_zero, ← fusedLoop_split _ _ _ _ _ _ _ _ _ _ (by omega) _ _ (by omega)]
  | case2 i hi acc h =>
    have h1 := mt USize.lt_iff_toNat_lt.mpr h
    rw [USize.toNat_sub_of_le _ _ (USize.le_iff_toNat_le.mpr hi), block_toNat] at h1
    rw [sumHalves_eq _ _ _ _ _ _ _ _ _ _ _ (by rw [z']; omega) (by rw [z']; omega), z, ← fusedLoop_add, UInt64.add_zero]

/-- `fused_pack` for a fold that adds 32-bit words to a 64-bit sum. -/
theorem sum_pack {f : α → β} {p : β → Bool} {g : β → γ} {w : γ → UInt32} {b0 : UInt64} {a : Array α} :
    Stages.fused f p g (fun acc x => acc + (w x).toUInt64) b0 a = sum f p g w b0 (pack a) := by
  rw [fused_pack]
  unfold sum
  split
  · rename_i h
    rw [sumBlocks_eq, fused, dite_eq_left h]
  · rename_i h
    rw [fused, dite_eq_right h]

/-- A filter of a packed array. Only for the driver (`FilterKernel.lean`), which puts a proved kernel in the place of the
function it makes from this: what stock Lean compiles here is slow and serves arrays of `2 ^ 60` bytes and more.
`LeanNative.Loop.Compact.filter` has the same text. -/
@[noinline] def filter (p : UInt32 → Bool) (b : ByteArray) : Array UInt32 := (unpack b).filter p

theorem filter_pack {p : UInt32 → Bool} {a : Array UInt32} : a.filter p = filter p (pack a) := by
  rw [filter, unpack_pack]
  show _ = (a.map id).filter p
  rw [Array.map_id]

end LeanNative.Rules.Packed
