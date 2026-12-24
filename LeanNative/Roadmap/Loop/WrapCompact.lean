import LeanNative.Roadmap.Loop.CompactProof
import LeanNative.Roadmap.Loop.WrapWalsh
import LeanNative.Roadmap.Loop.CompactDesc

/-!
# A filter of packed numbers, from the Lean function to the called function

`compactK p` fills an array object of capacity `n`, the number of all numbers. `compact_fills` is its contract for the
wrapper, `user_compact` the theorem about the function that Lean code calls. The kernel starts from a buffer of unknown
content; the theorem says nothing about the unused slots behind the last element.
-/

set_option linter.unusedSimpArgs false

namespace LeanNative.Loop.Compact

open LeanNative.Backend.TargetIR LeanNative.Backend.LLVMAst LeanNative.Loop
open LeanNative.Loop.E3
open LeanNative.Loop.Walsh (slots size_slots)
open _root_.Walsh (val)
open LeanNative.LoopABI (Ptr Object)

/-- The numbers that pass the test, in order. -/
def result (p : Pred) (b : ByteArray) : Array UInt32 := ((kept p b (b.size / 4)).map UInt32.ofBitVec).toArray

theorem result_size (p : Pred) (b : ByteArray) : (result p b).size = (kept p b (b.size / 4)).length := by
  simp [result]

theorem result_val (p : Pred) (b : ByteArray) {i : Nat} (h : i < (kept p b (b.size / 4)).length) :
    (val (result p b) i).toBitVec = (kept p b (b.size / 4)).getD i 0 := by
  have e : (result p b)[i]? = some (UInt32.ofBitVec ((kept p b (b.size / 4))[i])) := by
    simp [result, List.getElem?_eq_getElem h]
  rw [val, e, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]; rfl

/-- The words of the object without its first: size, capacity, slots. -/
def word (a : Array UInt32) (c i : Nat) : BitVec IntWidth.i64.bits :=
  show BitVec 64 from if i = 0 then BitVec.ofNat 64 a.size else if i = 1 then BitVec.ofNat 64 c else box32 (val a (i - 2)).toBitVec

theorem word_slot (a : Array UInt32) (c i : Nat) : word a c (2 + i) = box32 (val a i).toBitVec := by
  refine (ite_eq_right (by omega)).trans ((ite_eq_right (by omega)).trans ?_)
  rw [Nat.add_sub_cancel_left]

/-- The object without its first word. -/
def image (a : Array UInt32) (c : Nat) : ByteArray := packW .i64 (2 + a.size) (word a c)

theorem getB_word {b c : ByteArray} {k : Nat} (h : rd .i64 b (k / 8) = rd .i64 c (k / 8)) : getB b k = getB c k := by
  have e := congrArg BitVec.toNat h
  rw [rd_toNat (by decide), rd_toNat (by decide)] at e
  have hm : k % 8 < 8 := Nat.mod_lt _ (by decide)
  have h1 := readLE_digit b (k / 8 * 8) _ _ hm
  have h2 := readLE_digit c (k / 8 * 8) _ _ hm
  rw [Nat.div_add_mod'] at h1 h2
  exact UInt8.toNat_inj.mp (by rw [← h1, ← h2]; exact congrArg (· / 256 ^ (k % 8) % 256) e)

theorem image_slot (a : Array UInt32) (c : Nat) {i : Nat} (h : i < a.size * 8) :
    getB (image a c) (16 + i) = getB (slots a) i := by
  refine (getB_packW _ _ _ (show 16 + i < (2 + a.size) * 8 by omega)).trans
    (Eq.trans ?_ (getB_packW .i64 _ (fun i => box32 (val a i).toBitVec) h).symm)
  show UInt8.ofNat ((word a c ((16 + i) / 8)).toNat / 256 ^ ((16 + i) % 8)) = _
  rw [show (16 + i) / 8 = 2 + i / 8 by omega, show (16 + i) % 8 = i % 8 by omega, word_slot]
  rfl

theorem start_ok (kn : String) (p : Pred) (a q : ByteArray) (h1 : a.size < 2 ^ 60) (h2 : q.size < 2 ^ 63) :
    let s := (compactK kn p).startOn [.bytes a] q
    rg s 0 = a.size ∧ s.bufs.get 0 = q ∧ s.ok = true ∧ s.used = 0 :=
  ⟨(BitVec.toNat_ofNat _ _).trans (Nat.mod_eq_of_lt (show a.size < 2 ^ 64 by omega)),
    Bufs.get_put_same _ _ _, decide_eq_true h2, rfl⟩

theorem run_ok (kn : String) (p : Pred) (a q : ByteArray) (h1 : a.size < 2 ^ 60) (h2 : q.size = 16 + 8 * (a.size / 4)) :
    ((compactK kn p).runOn [.bytes a] q).ok = true ∧ ((compactK kn p).runOn [.bytes a] q).used = 0 ∧
      ∀ i, i < 16 + (result p a).size * 8 →
        getB ((compactK kn p).denoteOn [.bytes a] q) i = getB (image (result p a) (a.size / 4)) i := by
  obtain ⟨s1, s2, s3, s4⟩ := start_ok kn p a q h1 (by omega)
  obtain ⟨r1, r2, r3, r4⟩ := body_exec (inp := inputBuf [.bytes a]) (s := (compactK kn p).startOn [.bytes a] q) p
    (n := a.size / 4) s1 rfl rfl (by rw [s2, h2]) h1 s3
  refine ⟨r1, (exec_used _ (compactBody p) rfl _).trans s4, fun i hi => getB_word ?_⟩
  have hs := result_size p a
  have hd : i / 8 < 2 + (result p a).size := by omega
  refine Eq.trans ?_ (rd_packW (w := .i64) (by decide) _ hd).symm
  show rd .i64 (((compactBody p).exec (inputBuf [.bytes a]) ((compactK kn p).startOn [.bytes a] q)).bufs.get 0) (i / 8) = _
  by_cases e0 : i / 8 = 0
  · rw [e0]; exact r2.trans (congrArg (BitVec.ofNat 64) hs.symm)
  by_cases e1 : i / 8 = 1
  · rw [e1]; exact r3
  obtain ⟨j, hj⟩ : ∃ j, i / 8 = 2 + j := ⟨i / 8 - 2, by omega⟩
  have hj' : j < (kept p a (a.size / 4)).length := by omega
  rw [hj, word_slot, result_val p a hj']
  exact r4 j hj'

/-- **The contract of the kernel.** -/
theorem compact_fills {A : Allocator} {M : LLVMModule} {gl : List (GlobalSym × BitVec 64)} {kn : String} {p : Pred}
    (hc : (compactK kn p).check = true) (hM : Hosts M (compactK kn p)) (a : ByteArray) (h1 : a.size < 2 ^ 60) :
    FillsCap A M gl kn [.bytes] [.bytes a] (.buf (slots (result p a))) (a.size / 4) 0 := by
  intro st us q dst hm _ ha hr hl
  have hle : (result p a).size ≤ a.size / 4 := by rw [result_size]; exact kept_le p a _
  obtain ⟨F, m', g1, g2, g3, g4⟩ := lower_any_correct A (compactK kn p) M hc hM st hm ha rfl rfl (p := q)
    (z := 16 + 8 * (a.size / 4)) (fun i => i < 16 + (result p a).size * 8) (getB (image (result p a) (a.size / 4)))
    (fun _ => hl) (fun b hb => by
      obtain ⟨x1, x2, x3⟩ := run_ok kn p a b h1 hb
      exact ⟨x1, by rw [x2]; exact hr, fun i _ hi => x3 i hi⟩)
  have H : Holds m' q.toNat (image (result p a) (a.size / 4)) := fun i hi => by
    rw [image, size_packW] at hi
    have hi : i < (2 + (result p a).size) * 8 := hi
    exact g3 i (by omega) (by omega)
  have hsz : (image (result p a) (a.size / 4)).size = (2 + (result p a).size) * 8 := size_packW _ _ _
  have w0 : readLE (image (result p a) (a.size / 4)) 0 8 = (result p a).size := by
    refine (rd_toNat (w := .i64) (by decide) _ 0).symm.trans ?_
    rw [image, rd_packW (by decide) _ (by omega)]
    exact (BitVec.toNat_ofNat _ _).trans (Nat.mod_eq_of_lt (show _ < 2 ^ 64 by omega))
  have w1 : readLE (image (result p a) (a.size / 4)) 8 8 = a.size / 4 := by
    refine (rd_toNat (w := .i64) (by decide) _ 1).symm.trans ?_
    rw [image, rd_packW (by decide) _ (by omega)]
    exact (BitVec.toNat_ofNat _ _).trans (Nat.mod_eq_of_lt (show _ < 2 ^ 64 by omega))
  refine ⟨m', slots (result p a), (result p a).size, rfl, size_slots _, hle, g1, g2, ?_, ?_, ?_, F, fun f hf => g4 f hf dst⟩
  · exact (H.read (off := 0) (n := 8) (by omega)).trans (congrArg some w0)
  · exact (H.read (off := 8) (n := 8) (by omega)).trans (congrArg some w1)
  · intro i hi
    rw [size_slots] at hi
    rw [Nat.add_assoc, H (16 + i) (by omega), image_slot _ _ hi]

end LeanNative.Loop.Compact

namespace LeanNative.Loop

open LeanNative.Backend.TargetIR LeanNative.Backend.LLVMAst
open LeanNative.LoopABI (Ptr Object)
open LeanNative.Loop.Walsh (slots size_slots)
open LeanNative.Loop.Compact (compactK compactDesc Pred result)

theorem compact_env {kn name old : String} {o : Bool} {a : ByteArray} :
    ((compactDesc kn name old o).env [.bytes a]).get (.i64, 0) = BitVec.ofNat 64 a.size := Env.get_set_same ..

theorem compact_hit (kn name old : String) (o : Bool) {a : ByteArray} (h : a.size < 2 ^ 64) :
    (compactDesc kn name old o).hit [.bytes a] = decide (a.size < 2 ^ 60) := by
  refine (truth_andE _ _ _).trans ?_
  refine (congr (congrArg and ((truth_andE _ _ _).trans ?_)) ((truth_ofBool _).trans ?_)).trans
    (b := decide (a.size < 2 ^ 63) && decide (a.size < 2 ^ 60)) ?_
  · rw [small_eval h compact_env]; exact Bool.and_true _
  · show BitVec.ult (((compactDesc kn name old o).env [.bytes a]).get (.i64, 0)) (BitVec.ofNat 64 (2 ^ 60)) = _
    rw [compact_env]
    show decide ((BitVec.ofNat 64 a.size).toNat < _) = _
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h]; rfl
  · rw [← Bool.decide_and]; exact decide_eq_decide.mpr ⟨fun h => h.2, fun h => ⟨by omega, h⟩⟩

theorem compact_size (kn name old : String) (o : Bool) {a : ByteArray} (h : a.size < 2 ^ 60) :
    ((compactDesc kn name old o).size [.bytes a]).toNat = 8 * (a.size / 4) := by
  show BitVec.toNat (BitVec.ofNat 64 8 * ((show BitVec 64 from ((compactDesc kn name old o).env [.bytes a]).get (.i64, 0)) / BitVec.ofNat 64 4)) = _
  rw [compact_env, BitVec.toNat_mul, BitVec.toNat_udiv, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (a := a.size) (by omega)]
  show 8 * (a.size / 4) % 2 ^ 64 = _
  exact Nat.mod_eq_of_lt (by omega)

/-- **The function called `name` computes `f : ByteArray → Array UInt32`**, a filter with the test `p`. As
`ComputesBytes`, with two differences: the bound is `2 ^ 60` bytes, and the new array has room for `c` elements, not
only for those it has. -/
def ComputesKept (p : Pred) (kn : String) (f : ByteArray → Array UInt32) (name : String) : Prop :=
  ∀ {A : Allocator} (R : Runtime A) (old : String) (owned : Bool) (M : LLVMModule),
    (compactDesc kn name old owned).placed (compactK kn p) M = true →
  ∀ (st : ExecState), WF st.mem → ∀ (q : Ptr) (a : ByteArray), Object st.mem q 1 a.size a →
  ∀ (rest : List Ptr), R.refs.Refs st.mem ((if owned then [q] else []) ++ rest) →
    A.Room (allocCost (24 + 8 * (a.size / 4))) st.mem →
    (a.size < 2 ^ 60 → ∃ r c m', NewCap st.mem m' r 8 246 0 (f a).size c (slots (f a)) ∧
      Kept st.mem m' (if owned then [q] else []) rest ∧ R.refs.Refs m' rest ∧ WF m' ∧
      ∃ F, ∀ n, F ≤ n → ∀ dst, runCallWith M n st (some dst) .ccc ptrTy name [.ptr q] A.oracle =
        .inr (bindReg { st with mem := m' } dst (.ptr r))) ∧
    (¬ a.size < 2 ^ 60 → ∀ n dst,
      runCallWith M (n + 2) st (some dst) .ccc ptrTy name [.ptr q] A.oracle =
        runCallWith M (n + 1) st (some dst) .ccc ptrTy old [.ptr q] A.oracle)

theorem compact_correct (p : Pred) (kn : String) (hc : (compactK kn p).check = true) (name : String) :
    ComputesKept p kn (result p) name := by
  intro A R old owned M hf st hm q a ho rest href hr
  have hrep : ObjRep st.mem (compactDesc kn name old owned).params [.bytes a] [.ptr q] := .bytes owned a q ho .nil
  have hs := hrep.lt hm _ (List.mem_singleton.mpr rfl)
  have hown : ownedPtrs (compactDesc kn name old owned).params [.ptr q] = if owned then [q] else [] := by
    cases owned <;> rfl
  have hit := compact_hit kn name old owned hs
  obtain ⟨hL, hM⟩ := Desc.placed_links hf
  obtain ⟨h1, h2⟩ := wrap_does R hL st hm hrep (r := .buf (slots (result p a))) (need := 0)
    (fun hh => by
      have hh : a.size < 2 ^ 60 := of_decide_eq_true (hit.symm.trans hh)
      have z := compact_size kn name old owned hh
      refine ⟨?_, ?_⟩
      · show FillsCap A M st.globals kn _ _ _ (((compactDesc kn name old owned).size [.bytes a]).toNat / 8) 0
        rw [z, Nat.mul_div_cancel_left _ (by decide)]
        exact Compact.compact_fills hc hM a hh
      · show _ < 2 ^ 63 ∧ _ % 8 = 0
        rw [z]; omega)
    (rest := rest) (by rw [hown]; exact href) (fun hh => by
      have hh : a.size < 2 ^ 60 := of_decide_eq_true (hit.symm.trans hh)
      show A.Room (0 + allocCost (24 + ((compactDesc kn name old owned).size [.bytes a]).toNat)) _
      rw [compact_size kn name old owned hh, Nat.zero_add]; exact hr)
  constructor
  · intro h
    obtain ⟨v, m', g, h3⟩ := h1 (hit.trans (decide_eq_true h))
    obtain ⟨r, b, c, e, rfl, g⟩ : ∃ r b c, Res.buf (slots (result p a)) = .buf b ∧ v = .ptr r ∧
      NewCap st.mem m' r 8 246 0 (b.size / 8) c b := g
    obtain rfl := Res.buf.inj e
    rw [size_slots, Nat.mul_div_cancel _ (by decide)] at g
    rw [hown] at h3
    exact ⟨r, c, m', g, h3⟩
  · intro h
    exact h2 (hit.trans (decide_eq_false h))

/-! ## The user's function

The three definitions have the text of `LeanNative.Rules.Packed.rdNat`, `unpack` and `filter`, from which the driver
makes the function that is compiled. This library must not import those: the driver sends them to the kernel itself. -/

namespace Compact

/-- Element `i` of the packed array `b`. -/
def rdNat (b : ByteArray) (i : Nat) (h : 4 * i + 3 < b.size) : UInt32 :=
  b[4 * i].toUInt32 ||| (b[4 * i + 1].toUInt32 <<< 8) ||| (b[4 * i + 2].toUInt32 <<< 16) ||| (b[4 * i + 3].toUInt32 <<< 24)

def unpack (b : ByteArray) : Array UInt32 := Array.ofFn fun i : Fin (b.size / 4) => rdNat b i (by have := i.isLt; omega)

/-- What `Array.filter` returns for the array that `b` holds with four bytes per element. -/
def filter (p : UInt32 → Bool) (b : ByteArray) : Array UInt32 := (unpack b).filter p

theorem join (a b c d : UInt8) : (a.toUInt32 ||| (b.toUInt32 <<< 8) ||| (c.toUInt32 <<< 16) ||| (d.toUInt32 <<< 24)).toNat =
    a.toNat + 256 * (b.toNat + 256 * (c.toNat + 256 * d.toNat)) := by
  have ha := a.toNat_lt
  have hb := b.toNat_lt
  have hc := c.toNat_lt
  have hd := d.toNat_lt
  have e1 : (b.toUInt32 <<< 8).toNat = b.toNat <<< 8 := by
    rw [UInt32.toNat_shiftLeft, UInt8.toNat_toUInt32]
    refine Nat.mod_eq_of_lt ?_
    show b.toNat <<< 8 < 2 ^ 32
    rw [Nat.shiftLeft_eq]; omega
  have e2 : (c.toUInt32 <<< 16).toNat = c.toNat <<< 16 := by
    rw [UInt32.toNat_shiftLeft, UInt8.toNat_toUInt32]
    refine Nat.mod_eq_of_lt ?_
    show c.toNat <<< 16 < 2 ^ 32
    rw [Nat.shiftLeft_eq]; omega
  have e3 : (d.toUInt32 <<< 24).toNat = d.toNat <<< 24 := by
    rw [UInt32.toNat_shiftLeft, UInt8.toNat_toUInt32]
    refine Nat.mod_eq_of_lt ?_
    show d.toNat <<< 24 < 2 ^ 32
    rw [Nat.shiftLeft_eq]; omega
  rw [UInt32.toNat_or, UInt32.toNat_or, UInt32.toNat_or, e1, e2, e3, UInt8.toNat_toUInt32,
    Nat.or_comm a.toNat, ← Nat.shiftLeft_add_eq_or_of_lt (show a.toNat < 2 ^ 8 from ha),
    Nat.or_comm _ (c.toNat <<< 16), ← Nat.shiftLeft_add_eq_or_of_lt (i := 16) (by rw [Nat.shiftLeft_eq]; omega),
    Nat.or_comm _ (d.toNat <<< 24), ← Nat.shiftLeft_add_eq_or_of_lt (i := 24) (by simp only [Nat.shiftLeft_eq]; omega)]
  simp only [Nat.shiftLeft_eq]; omega

theorem rdNat_eq (b : ByteArray) (i : Nat) (h : 4 * i + 3 < b.size) : rdNat b i h = UInt32.ofBitVec (rd .i32 b i) := by
  apply UInt32.toNat_inj.mp
  refine (join _ _ _ _).trans (Eq.trans ?_ (rd_toNat (w := .i32) (by decide) b i).symm)
  show _ = (getB b (i * 4)).toNat + 256 * ((getB b (i * 4 + 1)).toNat + 256 * ((getB b (i * 4 + 1 + 1)).toNat +
    256 * ((getB b (i * 4 + 1 + 1 + 1)).toNat + 256 * 0)))
  have g (k : Nat) (hk : k < b.size) : (getB b k) = b[k] := dite_eq_left hk
  rw [g _ (by omega), g _ (by omega), g _ (by omega), g _ (by omega)]
  simp only [Nat.mul_comm i 4, Nat.add_assoc, Nat.mul_zero, Nat.add_zero, Nat.reduceAdd]

/-- Word `i`, with a type that rewriting sees. -/
def wordAt (b : ByteArray) (i : Nat) : BitVec 32 := rd .i32 b i

theorem unpack_toList (b : ByteArray) :
    (unpack b).toList = ((List.range (b.size / 4)).map (wordAt b)).map UInt32.ofBitVec := by
  apply List.ext_getElem
  · simp [unpack]
  · intro i h1 h2
    simp only [unpack, Array.toList_ofFn, List.getElem_ofFn, List.getElem_map, List.getElem_range]
    exact rdNat_eq b i _

/-- The specification of the kernel is the filter of the unpacked array. -/
theorem result_eq (p : Pred) (h : p.good = true) (b : ByteArray) : result p b = filter p.keep b := by
  apply Array.toList_inj.mp
  rw [filter, Array.toList_filter, unpack_toList, List.filter_map]
  show ((List.filter p.bit ((List.range (b.size / 4)).map (wordAt b))).map UInt32.ofBitVec) = _
  congr 1
  apply List.filter_congr
  intro x _
  exact p.bit_eq h (UInt32.ofBitVec x)

end Compact

/-- The driver applies this to the function `f` it made for a filter: `h` is `Eq.refl f`, and the first two premises are
evaluated by the kernel. -/
theorem user_compact (p : Pred) (kn : String) (hg : p.good = true) (hc : (compactK kn p).check = true)
    (f : ByteArray → Array UInt32) (h : f = Compact.filter p.keep) (name : String) : ComputesKept p kn f name := by
  obtain rfl : f = result p := h.trans (funext fun b => (Compact.result_eq p hg b).symm)
  exact compact_correct p kn hc name

end LeanNative.Loop

section
open LeanNative.Loop LeanNative.Loop.Compact
example : (compactK "v4_compact" (.dvd 3 0xAAAAAAAB)).check = true := Eq.refl true
example : (Pred.dvd 3 0xAAAAAAAB).good = true := Eq.refl true
example : (fun b : ByteArray => Compact.filter (fun x => x % 3 == 0) b) = Compact.filter (Pred.dvd 3 0xAAAAAAAB).keep := rfl
end

#print axioms LeanNative.Loop.user_compact
