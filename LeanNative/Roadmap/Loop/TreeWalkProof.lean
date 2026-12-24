import LeanNative.Roadmap.Loop.TreeWalk
import LeanNative.Roadmap.Loop.WrapFill

/-!
# The walk that overwrites a tree in place is correct

`Rep m t p ps`: the tree `t` is at `p` in the memory `m`, in the objects `ps`, whoever owns them.
`Own m t p ps tl`: the same, and the objects `ps` on the way down have one owner each, up to the leaf
(`tl = none`) or to a subtree with more owners (`tl = some _`).

`walk_ok` is about the emitted function, run by the semantics of LLVMAst.
-/

set_option linter.unusedSimpArgs false

namespace LeanNative.Loop.Tree

open LeanNative.Backend.TargetIR LeanNative.Backend.LLVMAst
open LeanNative.LoopABI (Ptr offset)

/-! ## Three small lemmas, as in `WrapWitness`, `WrapOwn` and `DropScalars` (which do not build at this commit) -/

theorem base_unique {m : ByteMem} (hm : WF m) {k k' : AllocBlock} (h : k ∈ m.allocs) (h' : k' ∈ m.allocs)
    (hn : k.base ≠ k'.base) : Apart k k' := by
  have h1 := (hm.sane k h).1
  have h2 := (hm.sane k' h').1
  apply Classical.byContradiction
  intro ha
  unfold Apart at ha
  have : ∃ a, In a k ∧ In a k' := ⟨max k.base k'.base, by unfold In; omega, by unfold In; omega⟩
  obtain ⟨a, a1, a2⟩ := this
  exact hn (congrArg AllocBlock.base (hm.eq_of_in h h' a1 a2))

theorem past {t : ExecState} {j n : Nat} {v w : LLVMVal} (h : evalOperand t (reg j) = w) (hn : j < n) :
    evalOperand (bindReg t (rn n) v) (reg j) = w := (eval_reg_bind_ne _ _ (by omega)).trans h

theorem Ends.jump {M : LLVMModule} {O : Oracle} {fn : LLVMFn} {st st' : ExecState} {b b' : LLVMBlock}
    {res : CalleeRes} {t : BlockLabel} (hp : b.phis = []) (h : Steps M O st b.body st') (ht : b.term = .br t)
    (hf : findBlock fn t = some b') (h' : Ends M O fn { st' with prevBlock := some b.label } b' res) :
    Ends M O fn st b res := by
  obtain ⟨F, h⟩ := h
  obtain ⟨F', h'⟩ := h'
  obtain ⟨l, ph, body, tt⟩ := b
  obtain rfl : ph = [] := hp
  obtain rfl : tt = _ := ht
  refine ⟨max F F' + 1, fun f k h1 h2 => ?_⟩
  obtain ⟨k, rfl⟩ : ∃ g, k = g + 1 := ⟨k - 1, by omega⟩
  rw [execBlock_eq (st' := st') (h f (by omega))]
  simp only [stepTerm, hf]
  exact h' f k (by omega) (by omega)

/-! ## Trees in memory -/

inductive Chain where
  | leaf
  | node (v : BitVec 64) (next : Chain)

def Chain.map (g : BitVec 64 → BitVec 64) : Chain → Chain
  | .leaf => .leaf
  | .node v t => .node (g v) (t.map g)

/-- A live constructor object at `p`: reference count `n`, one pointer field `c`, then the scalar `v`.
Its last two header bytes are the number of pointer fields and the constructor index. -/
structure Cell (m : ByteMem) (p : Ptr) (n : BitVec 32) (v : BitVec 64) (c : Ptr) : Prop where
  live : ∃ k ∈ m.allocs, k.base = p.toNat ∧ 24 ≤ k.size ∧ k.writable = true
  even : p &&& 1#64 = 0#64
  count : loadVal m p (.int .i32) = .bits .i32 n
  arity : m.readByte (p.toNat + 6) = .init 1
  tag : m.readByte (p.toNat + 7) = .init 1
  next : loadVal m (offset p 8) ptrTy = .ptr c
  data : loadVal m (offset p 16) (.int .i64) = .bits .i64 v

inductive Rep (m : ByteMem) : Chain → Ptr → List Ptr → Prop where
  | leaf : Rep m .leaf 1#64 []
  | node {n v c t p ps} (h : Cell m p n v c) (r : Rep m t c ps) (hp : p ∉ ps) : Rep m (.node v t) p (p :: ps)

abbrev Tail := Option (Chain × Ptr × List Ptr)

def Tail.ptrs : Tail → List Ptr
  | none => []
  | some (_, _, fs) => fs

inductive Own (m : ByteMem) : Chain → Ptr → List Ptr → Tail → Prop where
  | last {v p} (h : Cell m p 1 v 1#64) : Own m (.node v .leaf) p [p] none
  | shared {v p c t fs n v' c'} (h : Cell m p 1 v c) (h' : Cell m c n v' c') (hn : n ≠ 1) (r : Rep m t c fs)
      (hp : p ∉ fs) : Own m (.node v t) p [p] (some (t, c, fs))
  | step {v p c t ps tl} (h : Cell m p 1 v c) (r : Own m t c ps tl) (hp : p ∉ ps) (ht : p ∉ Tail.ptrs tl) :
      Own m (.node v t) p (p :: ps) tl

theorem Own.head {m x p ps tl} (h : Own m x p ps tl) : ∃ v c, Cell m p 1 v c := by
  cases h <;> exact ⟨_, _, ‹Cell m p 1 _ _›⟩

theorem Own.first {m x p ps tl} (h : Own m x p ps tl) : ps.head? = some p := by cases h <;> rfl

/-! ## What a step may change -/

/-- Live blocks stay live, and only those at `X` change. -/
def Touch (X : List Ptr) (m m' : ByteMem) : Prop :=
  (∀ k ∈ m.allocs, k ∈ m'.allocs) ∧
  ∀ k ∈ m.allocs, (∀ q ∈ X, k.base ≠ q.toNat) → ∀ a, In a k → m'.readByte a = m.readByte a

theorem Touch.trans {X Y Z : List Ptr} {a b c : ByteMem} (h : Touch X a b) (h' : Touch Y b c)
    (hx : ∀ q ∈ X, q ∈ Z) (hy : ∀ q ∈ Y, q ∈ Z) : Touch Z a c :=
  ⟨fun k hk => h'.1 k (h.1 k hk), fun k hk hz a ha =>
    (h'.2 k (h.1 k hk) (fun q hq => hz q (hy q hq)) a ha).trans (h.2 k hk (fun q hq => hz q (hx q hq)) a ha)⟩

theorem off_toNat {m : ByteMem} (hm : WF m) {p : Ptr} (hl : ∃ k ∈ m.allocs, k.base = p.toNat ∧ 24 ≤ k.size ∧
    k.writable = true) {i : Nat} (hi : i < 24) : (offset p i).toNat = p.toNat + i := by
  obtain ⟨k, h1, h2, h3, _⟩ := hl
  have := (hm.sane k h1).2.2
  rw [LoopABI.offset, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]

theorem Cell.congr {m m' : ByteMem} {p : Ptr} {n v c} (hm : WF m) (h : Cell m p n v c) {X : List Ptr}
    (ht : Touch X m m') (hp : p ∉ X) : Cell m' p n v c := by
  obtain ⟨k, k1, k2, k3, k4⟩ := h.live
  have e : ∀ a, p.toNat ≤ a → a < p.toNat + 24 → m'.readByte a = m.readByte a := fun a h1 h2 =>
    ht.2 k k1 (fun q hq e => hp (BitVec.eq_of_toNat_eq (k2.symm.trans e) ▸ hq)) a ⟨by omega, by omega⟩
  have o8 := off_toNat hm h.live (i := 8) (by decide)
  have o16 := off_toNat hm h.live (i := 16) (by decide)
  refine ⟨⟨k, ht.1 k k1, k2, k3, k4⟩, h.even, ?_, ?_, ?_, ?_, ?_⟩
  · exact (loadVal_congr fun a h1 h2 => e a h1 (by simp only [LLVMType.byteSize, IntWidth.byteSize] at h2; omega)).trans h.count
  · rw [e _ (by omega) (by omega)]; exact h.arity
  · rw [e _ (by omega) (by omega)]; exact h.tag
  · refine (loadVal_congr fun a h1 h2 => e a (by omega) ?_).trans h.next
    have : a < (offset p 8).toNat + 8 := h2
    omega
  · refine (loadVal_congr fun a h1 h2 => e a (by omega) ?_).trans h.data
    have : a < (offset p 16).toNat + 8 := h2
    omega

theorem Rep.congr {m m' : ByteMem} (hm : WF m) {X : List Ptr} (ht : Touch X m m') {t p ps}
    (h : Rep m t p ps) (hx : ∀ q ∈ ps, q ∉ X) : Rep m' t p ps := by
  induction h with
  | leaf => exact .leaf
  | node h r hp ih =>
    exact .node (h.congr hm ht (hx _ (List.mem_cons_self ..))) (ih fun q hq => hx q (List.mem_cons_of_mem _ hq)) hp

theorem Rep.head_mem {m t c fs n v c'} (h : Rep m t c fs) (hc : Cell m c n v c') : c ∈ fs := by
  cases h with
  | leaf => exact absurd hc.even (by decide)
  | node => exact List.mem_cons_self ..

theorem Own.congr {m m' : ByteMem} (hm : WF m) {X : List Ptr} (ht : Touch X m m') {t p ps tl}
    (h : Own m t p ps tl) (hx : ∀ q ∈ ps, q ∉ X) (hy : ∀ q ∈ Tail.ptrs tl, q ∉ X) : Own m' t p ps tl := by
  induction h with
  | last h => exact .last (h.congr hm ht (hx _ (List.mem_cons_self ..)))
  | shared h h' hn r hp =>
    exact .shared (h.congr hm ht (hx _ (List.mem_cons_self ..))) (h'.congr hm ht (hy _ (r.head_mem h'))) hn
      (r.congr hm ht hy) hp
  | step h r hp hq ih =>
    exact .step (h.congr hm ht (hx _ (List.mem_cons_self ..)))
      (ih (fun q hq => hx q (List.mem_cons_of_mem _ hq)) hy) hp hq

/-! ## Writing a field -/

theorem read_outside {m : ByteMem} {a : BitVec 64} {t : LLVMType} {v : LLVMVal} (hv : Fit t v) {q : Nat}
    (h : q < a.toNat ∨ a.toNat + t.byteSize ≤ q) : (storeTypedVal m a t v).readByte q = m.readByte q :=
  readByte_writeBytes_outside _ _ _ _ (by rw [store_length hv]; exact h)

theorem store_allocs (m : ByteMem) (a : BitVec 64) (t : LLVMType) (v : LLVMVal) :
    (storeTypedVal m a t v).allocs = m.allocs ∧ (storeTypedVal m a t v).nextAlloc = m.nextAlloc :=
  writeBytes_allocs _ _ _

/-- A write of eight bytes into the object at `p` touches only that object. -/
theorem touch_store {m : ByteMem} (hm : WF m) {p : Ptr} {n v c} (h : Cell m p n v c) {i : Nat} (hi : i + 8 ≤ 24)
    {t : LLVMType} (hs : t.byteSize = 8) {u : LLVMVal} (hu : Fit t u) :
    Touch [p] m (storeTypedVal m (offset p i) t u) := by
  obtain ⟨k, k1, k2, k3, k4⟩ := h.live
  have o := off_toNat hm h.live (i := i) (by omega)
  refine ⟨fun k' hk' => by rw [(store_allocs ..).1]; exact hk', fun k' hk' hq a ha => read_outside hu ?_⟩
  have := base_unique hm hk' k1 (by rw [k2]; exact hq p (List.mem_singleton.mpr rfl))
  unfold Apart at this; unfold In at ha
  rw [o, hs]; omega

theorem Cell.set_data {m : ByteMem} (hm : WF m) {p : Ptr} {n v c} (h : Cell m p n v c) (u : BitVec 64) :
    Cell (storeTypedVal m (offset p 16) (.int .i64) (.bits .i64 u)) p n u c := by
  have o8 := off_toNat hm h.live (i := 8) (by decide)
  have o16 := off_toNat hm h.live (i := 16) (by decide)
  have e : ∀ a, a < p.toNat + 16 → (storeTypedVal m (offset p 16) (.int .i64) (.bits .i64 u)).readByte a =
      m.readByte a := fun a ha => read_outside (.int .i64 u) (.inl (by omega))
  refine ⟨by rw [(store_allocs ..).1]; exact h.live, h.even, ?_, ?_, ?_, ?_, loadVal_store (.int .i64 u) _ _⟩
  · refine (loadVal_congr fun a h1 h2 => e a ?_).trans h.count
    have : a < p.toNat + 4 := h2
    omega
  · rw [e _ (by omega)]; exact h.arity
  · rw [e _ (by omega)]; exact h.tag
  · refine (loadVal_congr fun a h1 h2 => e a ?_).trans h.next
    have : a < (offset p 8).toNat + 8 := h2
    omega

theorem Cell.set_next {m : ByteMem} (hm : WF m) {p : Ptr} {n v c} (h : Cell m p n v c) (d : Ptr) :
    Cell (storeTypedVal m (offset p 8) ptrTy (.ptr d)) p n v d := by
  have o8 := off_toNat hm h.live (i := 8) (by decide)
  have o16 := off_toNat hm h.live (i := 16) (by decide)
  have e : ∀ a, a < p.toNat + 8 ∨ p.toNat + 16 ≤ a → (storeTypedVal m (offset p 8) ptrTy (.ptr d)).readByte a =
      m.readByte a := fun a ha => read_outside (.ptr d) (by
        rw [o8]; show _ ∨ p.toNat + 8 + 8 ≤ a; omega)
  refine ⟨by rw [(store_allocs ..).1]; exact h.live, h.even, ?_, ?_, ?_, loadVal_store (.ptr d) _ _, ?_⟩
  · refine (loadVal_congr fun a h1 h2 => e a ?_).trans h.count
    have : a < p.toNat + 4 := h2
    omega
  · rw [e _ (by omega)]; exact h.arity
  · rw [e _ (by omega)]; exact h.tag
  · refine (loadVal_congr fun a h1 h2 => e a ?_).trans h.data
    omega

/-! ## The pieces of code -/

theorem tag_ok {s : ExecState} {n j : Nat} {p : Ptr} (h : evalOperand s (reg j) = .ptr p) :
    ∃ s', Fresh' n s (tagTest n j) s' ∧
      evalOperand s' (reg (n + 2)) = .bits .i1 (BitVec.ofBool (p &&& 1#64 == 1#64)) := by
  let s1 := bindReg s (rn n) (.bits .i64 p)
  let s2 := bindReg s1 (rn (n + 1)) (.bits .i64 (p &&& 1#64))
  let s3 := bindReg s2 (rn (n + 2)) (.bits .i1 (BitVec.ofBool (p &&& 1#64 == 1#64)))
  have c1 : ∀ rc, stepInstrBy rc s (.ptrtoint (rn n) 0 (reg j) .i64) = .inr s1 := fun rc => by
    simp only [stepInstrBy, h, IntWidth.bits, BitVec.setWidth_eq, s1]
  have c2 : ∀ rc, stepInstrBy rc s1 (.and_ (rn (n + 1)) .i64 (reg n) (c64 1)) = .inr s2 := fun rc =>
    (step_arith rc s1 _ (eval_reg_bind _ _ _) rfl).2.2.2
  have c3 : ∀ rc, stepInstrBy rc s2 (.icmp (rn (n + 2)) .eq (.int .i64) (reg (n + 1)) (c64 1)) = .inr s3 :=
    fun rc => step_icmp rc s2 _ .eq .i64 (eval_reg_bind _ _ _) rfl
  exact ⟨s3, (Fresh'.one (Nat.le_refl _) c1).append ((Fresh'.one (Nat.le_refl _) c2).append
    (.one (Nat.le_refl _) c3) (by omega)) (by omega), eval_reg_bind _ _ _⟩

theorem one_ok {s : ExecState} {n j : Nat} {p : Ptr} {b v c} (hm : WF s.mem) (h : evalOperand s (reg j) = .ptr p)
    (hc : Cell s.mem p b v c) : ∃ s', Fresh' n s (oneTest n j) s' ∧
      evalOperand s' (reg (n + 1)) = .bits .i1 (BitVec.ofBool (b == 1#32)) := by
  obtain ⟨k, k1, k2, k3, _⟩ := hc.live
  have acc : accessCheck s.mem p (LLVMType.int .i32).byteSize 1 false = none :=
    access_ok hm k1 (n := 4) (by decide) (by omega) (by omega) false (fun h => by cases h)
  let s1 := bindReg s (rn n) (.bits .i32 b)
  have c1 : ∀ rc, stepInstrBy rc s (.load (rn n) false (.int .i32) (reg j) 1) = .inr s1 := fun rc => by
    rw [step_loadT rc s _ (.int .i32) h acc, hc.count]
  exact ⟨_, (Fresh'.one (Nat.le_refl _) c1).append
    (.one (Nat.le_refl _) fun rc => step_icmp rc s1 _ .eq .i32 (eval_reg_bind _ _ _) rfl) (by omega),
    eval_reg_bind _ _ _⟩

theorem load_ok {s : ExecState} {n j i : Nat} {p : Ptr} {b v c} (hm : WF s.mem) (h : evalOperand s (reg j) = .ptr p)
    (hc : Cell s.mem p b v c) (hi : i + 8 ≤ 24) (t : LLVMType) (ht : t.byteSize = 8) :
    ∃ s', Fresh' n s [gep n (reg j) (c64 i), .load (rn (n + 1)) false t (reg n) 1] s' ∧
      evalOperand s' (reg n) = .ptr (offset p i) ∧
      evalOperand s' (reg (n + 1)) = loadVal s.mem (offset p i) t := by
  obtain ⟨k, k1, k2, k3, _⟩ := hc.live
  have o := off_toNat hm hc.live (i := i) (by omega)
  refine ⟨_, (Fresh'.one (Nat.le_refl _) fun rc => gep_const rc s n (by omega) h).append
    (.one (Nat.le_refl _) fun rc => step_loadT rc _ _ t (eval_reg_bind _ _ _)
      (access_ok hm k1 (n := t.byteSize) (by omega) (by omega) (by omega) false (fun h => by cases h))) (by omega), ?_, ?_⟩
  · exact past (eval_reg_bind _ _ _) (by omega)
  · exact eval_reg_bind _ _ _

/-- What the walk writes into a cell with the data `v`. -/
def Walk.g (w : Walk) (v : BitVec 64) : BitVec 64 := w.data.eval (Env.set [] (.i64, 0) v)

/-- The state after one round of the loop, at the test of the child `c`. -/
structure Round (w : Walk) (s s' : ExecState) (p c root : Ptr) (v : BitVec 64) : Prop where
  run : ∀ rc, execInstrsBy rc s w.loopBody = .inr s'
  mem : s'.mem = storeTypedVal s.mem (offset p 16) (.int .i64) (.bits .i64 (w.g v))
  globals : s'.globals = s.globals
  root : evalOperand s' (reg 0) = .ptr root
  slot : evalOperand s' (reg w.n) = .ptr (offset p 8)
  child : evalOperand s' (reg (w.n + 1)) = .ptr c
  test : evalOperand s' (reg (w.n + 4)) = .bits .i1 (BitVec.ofBool (c &&& 1#64 == 1#64))

theorem frame_reg {n j : Nat} {s s' : ExecState} (h : Frame n s s') (hj : j < n) {v : LLVMVal}
    (e : evalOperand s (reg j) = v) : evalOperand s' (reg j) = v := ((Op.reg (n := n) j hj).eval h).trans e

theorem round_ok (w : Walk) {s : ExecState} {p c root : Ptr} {v : BitVec 64} (hm : WF s.mem)
    (hc : Cell s.mem p 1 v c) (h0 : evalOperand s (reg 0) = .ptr root) (h1 : evalOperand s (reg 1) = .ptr p) :
    ∃ s', Round w s s' p c root v := by
  obtain ⟨s1, f1, a1, a2⟩ := load_ok (n := 8) hm h1 hc (i := 16) (by decide) (.int .i64) rfl
  rw [hc.data] at a2
  have vb : VBound 10 walkVars := (zero_bound 10).set (.i64, 0) (.reg _ _ (by decide))
  have vr : VRel walkVars (Env.set [] (.i64, 0) v) s1 := (zero_rel s1).set (.i64, 0) (b := v) a2
  have er := lowerE_ok w.data vb vr
  obtain ⟨s2, f2, b2⟩ := er.fresh
  have f2 : Fresh' 10 s1 (walkCode w.data).is s2 := f2
  have b2 : evalTypedOperand s2 (.int .i64) (walkCode w.data).op = .bits .i64 (w.g v) := (er.op.typed s2 .i64).trans b2
  have le : 10 ≤ w.n := er.le
  have f12 := f1.append f2 (by decide)
  have m2 : s2.mem = s.mem := f12.mem
  have p2 : evalOperand s2 (reg 8) = .ptr (offset p 16) := frame_reg f2.frame (by decide) a1
  obtain ⟨k, k1, k2, k3, k4⟩ := hc.live
  have o := off_toNat hm hc.live (i := 16) (by decide)
  let s3 : ExecState := { s2 with mem := storeTypedVal s2.mem (offset p 16) (.int .i64) (.bits .i64 (w.g v)) }
  have c3 : ∀ rc, stepInstrBy rc s2 (.store false (.int .i64) (walkCode w.data).op (reg 8) 1) = .inr s3 := fun rc => by
    rw [step_storeT rc s2 _ p2 (by
      rw [m2]; exact access_ok hm k1 (n := 8) (by decide) (by omega) (by omega) true (fun _ => k4)), b2]
  have m3 : s3.mem = storeTypedVal s.mem (offset p 16) (.int .i64) (.bits .i64 (w.g v)) := by
    show storeTypedVal s2.mem _ _ _ = _; rw [m2]
  have hc3 : Cell s3.mem p 1 (w.g v) c := by rw [m3]; exact hc.set_data hm _
  have hm3 : WF s3.mem := by rw [m3]; exact hm.same (store_allocs ..).1
  have g : Frame 8 s s2 := f12.frame
  have q0 : evalOperand s3 (reg 0) = .ptr root := frame_reg (s' := s2) g (by decide) h0
  have q1 : evalOperand s3 (reg 1) = .ptr p := frame_reg (s' := s2) g (by decide) h1
  obtain ⟨s4, f4, d1, d2⟩ := load_ok (n := w.n) hm3 q1 hc3 (i := 8) (by decide) ptrTy rfl
  rw [hc3.next] at d2
  obtain ⟨s5, f5, t5⟩ := tag_ok (n := w.n + 2) d2
  refine ⟨s5, fun rc => ?_, ?_, ?_, ?_, ?_, ?_, t5⟩
  · unfold Walk.loopBody
    rw [execInstrs_append rc _ _ _ _ (f1.run rc), execInstrs_append rc _ _ _ _ (f2.run rc),
      execInstrs_append rc _ _ _ s3 (by simp only [execInstrsBy, c3]), execInstrs_append rc _ _ _ _ (f4.run rc)]
    exact f5.run rc
  · exact f5.mem.trans (f4.mem.trans m3)
  · exact f5.globals.trans (f4.globals.trans f12.globals)
  · exact frame_reg f5.frame (by omega) (frame_reg f4.frame (by omega) q0)
  · exact frame_reg f5.frame (by omega) d1
  · exact frame_reg f5.frame (by omega) d2

/-! ## The loop -/

/-- Objects that were not live before. -/
def New (m : ByteMem) (q : Ptr) : Prop := ∀ k ∈ m.allocs, k.base ≠ q.toNat

/-- **What is assumed of `stock`**, the code as Lean compiled it, for one tree `t` whose root has other owners,
from memories with the live blocks `al`: it returns the result, somewhere; it touches only the objects of its
argument (their counts), and the argument is still the tree `t` for its other owners. -/
def StockOk (M : LLVMModule) (O : Oracle) (gl : List (GlobalSym × BitVec 64)) (stock : GlobalSym)
    (f : Chain → Chain) (al : List AllocBlock) (nx : Nat) (t : Chain) : Prop :=
  ∀ (st : ExecState) (c : Ptr) (fs : List Ptr) (dst : RegName), WF st.mem → st.mem.allocs = al → st.mem.nextAlloc = nx →
    st.globals = gl → Rep st.mem t c fs → (∃ n v c', n ≠ 1 ∧ Cell st.mem c n v c') → ∃ d m' fs',
      Calls M O st (some dst) ptrTy stock [.ptr c] (bindReg { st with mem := m' } dst (.ptr d)) ∧
      Rep m' (f t) d fs' ∧ Rep m' t c fs ∧ Touch fs st.mem m' ∧ (∀ q ∈ fs', q ∈ fs ∨ New st.mem q) ∧ WF m'

/-- The result `y` is at `p`, in the cells `ps` themselves, which still have one owner each, and in `fs'`. -/
structure Result (m m' : ByteMem) (y : Chain) (p : Ptr) (ps fs' : List Ptr) (tl : Tail) : Prop where
  rep : Rep m' y p (ps ++ fs')
  one : ∀ q ∈ ps, ∃ v c, Cell m' q 1 v c
  touch : Touch (ps ++ Tail.ptrs tl) m m'
  fresh : ∀ q ∈ fs', q ∈ Tail.ptrs tl ∨ New m q
  wf : WF m'
  /-- The other owners of a shared rest still see it as it was. -/
  others : ∀ t c fs, tl = some (t, c, fs) → Rep m' t c fs
  none : tl = none → fs' = [] ∧ m'.allocs = m.allocs ∧ m'.nextAlloc = m.nextAlloc

theorem New.not_cell {m : ByteMem} {q : Ptr} (h : New m q) {n v c} : ¬ Cell m q n v c := fun hc => by
  obtain ⟨k, k1, k2, _⟩ := hc.live; exact h k k1 k2

theorem Ends.phis {M : LLVMModule} {O : Oracle} {fn : LLVMFn} {st : ExecState} {l ph is t res}
    (h : Ends M O fn (commitPhis st (evalPhis st st.prevBlock ph)) ⟨l, [], is, t⟩ res) :
    Ends M O fn st ⟨l, ph, is, t⟩ res := by
  obtain ⟨F, h⟩ := h
  refine ⟨F + 1, fun f k h1 h2 => ?_⟩
  have := h f k (by omega) (by omega)
  cases k with
  | zero => omega
  | succ k => exact this

theorem done_ok (w : Walk) {M : LLVMModule} {O : Oracle} {s : ExecState} {r : Ptr}
    (h : evalOperand s (reg 0) = .ptr r) : Ends M O w.fn s Walk.done (.returned (some (.ptr r)) s.mem) :=
  Ends.ret (st' := s) rfl (.nil s) fun rc f => by
    show CalleeRes.returned (some (evalOperand s (reg 0))) _ = _; rw [h]

theorem even_test {m : ByteMem} {p : Ptr} {n v c} (h : Cell m p n v c) : (p &&& 1#64 == 1#64) = false := by
  rw [h.even]; rfl

theorem loop_ok (w : Walk) {M : LLVMModule} {O : Oracle} {m : ByteMem} {x : Chain} {p : Ptr} {ps : List Ptr} {tl : Tail}
    (h : Own m x p ps tl) : ∀ {s : ExecState} {root : Ptr}, Own s.mem x p ps tl → WF s.mem →
    (∀ t c fs, tl = some (t, c, fs) → StockOk M O s.globals w.stock (Chain.map w.g) s.mem.allocs s.mem.nextAlloc t) →
    evalOperand s (reg 0) = .ptr root → evalOperand s (reg 1) = .ptr p →
    ∃ m' fs', Ends M O w.fn s (w.loop []) (.returned (some (.ptr root)) m') ∧
      Result s.mem m' (x.map w.g) p ps fs' tl := by
  induction h with
  | @last v p _ =>
    intro s root h hm _ h0 h1
    have hc : Cell s.mem p 1 v 1#64 := by
      cases h with
      | last h => exact h
      | step _ r => cases r
    obtain ⟨s', r⟩ := round_ok w hm hc h0 h1
    have hc' := hc.set_data hm (w.g v)
    have al := store_allocs s.mem (offset p 16) (.int .i64) (.bits .i64 (w.g v))
    have tc := touch_store hm hc (i := 16) (by decide) rfl (.int .i64 (w.g v))
    rw [← r.mem] at hc' al tc
    refine ⟨s'.mem, [], Ends.cond (b' := Walk.done) rfl (.of_all r.run) r.test rfl rfl
      (done_ok w (s := { s' with prevBlock := some "loop" }) r.root), .node hc' .leaf (by simp), ?_, tc, by simp,
      hm.same al.1, (fun _ _ _ h => by cases h), fun _ => ⟨rfl, al⟩⟩
    intro q hq
    obtain rfl := List.mem_singleton.mp hq
    exact ⟨_, _, hc'⟩
  | @shared v p c t fs n v' c' _ _ hn _ hp =>
    intro s root h hm hS h0 h1
    obtain ⟨hc, n, v', c', hd, hn, hr⟩ : Cell s.mem p 1 v c ∧ ∃ n v' c', Cell s.mem c n v' c' ∧ n ≠ 1 ∧ Rep s.mem t c fs := by
      cases h with
      | shared h h' hn r _ => exact ⟨h, _, _, _, h', hn, r⟩
      | step h r => cases r
    obtain ⟨s1, r⟩ := round_ok w hm hc h0 h1
    have al := store_allocs s.mem (offset p 16) (.int .i64) (.bits .i64 (w.g v))
    have tc := touch_store hm hc (i := 16) (by decide) rfl (.int .i64 (w.g v))
    have hc1 := hc.set_data hm (w.g v)
    rw [← r.mem] at al tc hc1
    have hm1 : WF s1.mem := hm.same al.1
    have cp : ∀ q ∈ fs, q ∉ [p] := fun q hq e => hp (List.mem_singleton.mp e ▸ hq)
    have hd1 := hd.congr hm tc (cp _ (hr.head_mem hd))
    have hr1 := hr.congr hm tc cp
    -- the test of the child
    let t1 : ExecState := { s1 with prevBlock := some "loop" }
    obtain ⟨s2, f2, b2⟩ := one_ok (s := t1) (n := w.n + 5) hm1 r.child hd1
    rw [show (n == 1#32) = false from beq_eq_false_iff_ne.mpr hn] at b2
    -- the call
    let t2 : ExecState := { s2 with prevBlock := some "test" }
    have m2 : t2.mem = s1.mem := f2.mem
    have k2 : ∀ {j v}, j < w.n + 5 → evalOperand s1 (reg j) = v → evalOperand t2 (reg j) = v :=
      fun hj e => frame_reg (s := t1) (s' := s2) f2.frame hj e
    obtain ⟨d, m3, fs', call, rep, old, tch, fr, wf3⟩ := hS t c fs rfl t2 c fs (rn (w.n + 7)) (m2 ▸ hm1)
      (by rw [m2]; exact al.1) (by rw [m2]; exact al.2) (f2.globals.trans r.globals) (m2 ▸ hr1)
      ⟨n, v', c', hn, m2 ▸ hd1⟩
    rw [m2] at tch fr
    have hc3 := hc1.congr hm1 tch hp
    have hpf : p ∉ fs' := fun h => (fr p h).elim hp fun h => h.not_cell hc1
    -- the store of its result
    let t3 : ExecState := bindReg { t2 with mem := m3 } (rn (w.n + 7)) (.ptr d)
    let t4 : ExecState := { t3 with mem := storeTypedVal m3 (offset p 8) ptrTy (.ptr d) }
    have tc4 := touch_store wf3 hc3 (i := 8) (by decide) (t := ptrTy) rfl (.ptr d)
    have hc4 := hc3.set_next wf3 d
    obtain ⟨k, k1, k3, k4, k5⟩ := hc3.live
    have o := off_toNat wf3 hc3.live (i := 8) (by decide)
    have acc : accessCheck t3.mem (offset p 8) ptrTy.byteSize 1 true = none :=
      access_ok (m := m3) wf3 k1 (n := 8) (by decide) (by omega) (by omega) true (fun _ => k5)
    have st4 : ∀ rc, stepInstrBy rc t3 (.store false ptrTy (reg (w.n + 7)) (reg w.n) 1) = .inr t4 := fun rc => by
      rw [step_storeT rc t3 _ (past (t := { t2 with mem := m3 }) (k2 (by omega) r.slot) (by omega)) acc,
        show evalTypedOperand t3 ptrTy (reg (w.n + 7)) = .ptr d from eval_reg_bind _ _ _]
      rfl
    have e4 : evalOperand t4 (reg 0) = .ptr root :=
      past (t := { t2 with mem := m3 }) (k2 (by omega) r.root) (by omega)
    have cp' : ∀ q ∈ fs', q ∉ [p] := fun q hq e => hpf (List.mem_singleton.mp e ▸ hq)
    refine ⟨t4.mem, fs', ?_, .node hc4 (rep.congr wf3 tc4 cp') hpf, ?_, ?_, fun q hq => ?_,
      wf3.same (store_allocs ..).1, (fun _ _ _ h => by cases h; exact old.congr wf3 tc4 cp), fun h => by cases h⟩
    · refine Ends.cond (b' := w.test) rfl (.of_all r.run) r.test rfl (by rw [even_test hd]; rfl) ?_
      refine Ends.cond (b' := w.shared) rfl (.of_all f2.run) b2 rfl rfl ?_
      refine Ends.jump (b' := Walk.done) (st' := t4) rfl ?_ rfl rfl
        (done_ok w (s := { t4 with prevBlock := some "shared" }) e4)
      exact (Steps.call (st := t2) (args := [(ptrTy, reg (w.n + 1))]) (vs := [.ptr c]) (congrArg (fun x => [x]) (k2 (by omega) r.child)) call).append (.one st4)
    · intro q hq
      obtain rfl := List.mem_singleton.mp hq
      exact ⟨_, _, hc4⟩
    · refine (tc.trans tch (Z := p :: fs) ?_ ?_).trans tc4 (fun _ h => h) ?_ <;> simp_all
    · exact (fr q hq).imp id fun h k hk => h k (al.1 ▸ hk)
  | @step v p c t ps tl _ r0 hp ht ih =>
    intro s root h hm hS h0 h1
    obtain ⟨hc, hr⟩ : Cell s.mem p 1 v c ∧ Own s.mem t c ps tl := by
      cases h with
      | last => cases r0
      | shared => cases r0
      | step h r => cases r0.first.symm.trans r.first; exact ⟨h, r⟩
    obtain ⟨s1, r⟩ := round_ok w hm hc h0 h1
    have al := store_allocs s.mem (offset p 16) (.int .i64) (.bits .i64 (w.g v))
    have tc := touch_store hm hc (i := 16) (by decide) rfl (.int .i64 (w.g v))
    have hc1 := hc.set_data hm (w.g v)
    rw [← r.mem] at al tc hc1
    have hm1 : WF s1.mem := hm.same al.1
    have hr1 : Own s1.mem t c ps tl := hr.congr hm tc (fun q hq e => hp (List.mem_singleton.mp e ▸ hq))
      (fun q hq e => ht (List.mem_singleton.mp e ▸ hq))
    obtain ⟨u, u', hd1⟩ := hr1.head
    let t1 : ExecState := { s1 with prevBlock := some "loop" }
    obtain ⟨s2, f2, b2⟩ := one_ok (s := t1) (n := w.n + 5) hm1 r.child hd1
    let t2 : ExecState := { s2 with prevBlock := some "test" }
    have m2 : t2.mem = s1.mem := f2.mem
    have k2 : ∀ {j v}, j < w.n + 5 → evalOperand s1 (reg j) = v → evalOperand t2 (reg j) = v :=
      fun hj e => frame_reg (s := t1) (s' := s2) f2.frame hj e
    -- the next round
    let t3 : ExecState := bindReg t2 (rn 1) (.ptr c)
    have ph : commitPhis t2 (evalPhis t2 t2.prevBlock w.phis) = t3 := by
      show bindReg t2 (rn 1) (evalOperand t2 (reg (w.n + 1))) = _
      rw [k2 (by omega) r.child]
    have m3 : t3.mem = s1.mem := m2
    obtain ⟨m', fs', en, res⟩ := ih (s := t3) (root := root) (m3 ▸ hr1) (m3 ▸ hm1)
      (fun a b d e => by
        rw [m3, al.1, al.2, show t3.globals = s.globals from f2.globals.trans r.globals]; exact hS a b d e)
      ((eval_reg_bind_ne _ _ (by decide)).trans (k2 (by omega) r.root)) (eval_reg_bind _ _ _)
    rw [m3] at res
    have hx : p ∉ ps ++ Tail.ptrs tl := by simp [hp, ht]
    have hc' := hc1.congr hm1 res.touch hx
    have hpf : p ∉ ps ++ fs' := fun h => (List.mem_append.mp h).elim hp fun h =>
      (res.fresh p h).elim ht fun h => h.not_cell hc1
    refine ⟨m', fs', ?_, .node hc' res.rep hpf, ?_, ?_, fun q hq => ?_, res.wf, res.others, fun e => ?_⟩
    · refine Ends.cond (b' := w.test) rfl (.of_all r.run) r.test rfl (by rw [even_test hd1]; rfl) ?_
      refine Ends.cond (b' := w.loop w.phis) rfl (.of_all f2.run) b2 rfl rfl ?_
      exact Ends.phis (ph.symm ▸ en)
    · intro q hq
      rcases List.mem_cons.mp hq with rfl | hq
      · exact ⟨_, _, hc'⟩
      · exact res.one q hq
    · refine tc.trans res.touch ?_ ?_ <;> simp_all
    · exact (res.fresh q hq).imp id fun h k hk => h k (al.1 ▸ hk)
    · obtain ⟨a, b, c⟩ := res.none e
      exact ⟨a, b.trans al.1, c.trans al.2⟩

/-! ## The function -/

structure Walk.Linked (w : Walk) (M : LLVMModule) : Prop where
  self : M.fns.find? (fun f => f.name == w.name) = some w.fn
  name : reserved.contains w.name = false

/-- The argument of a call, with the objects of which the caller has the only reference, all the way down. -/
theorem walk_own (w : Walk) {M : LLVMModule} {O : Oracle} (hL : w.Linked M) (st : ExecState) {x p ps tl}
    (h : Own st.mem x p ps tl) (hm : WF st.mem)
    (hS : ∀ t c fs, tl = some (t, c, fs) → StockOk M O st.globals w.stock (Chain.map w.g) st.mem.allocs st.mem.nextAlloc t)
    (dst : RegName) : ∃ m' fs', Calls M O st (some dst) ptrTy w.name [.ptr p] (bindReg { st with mem := m' } dst (.ptr p)) ∧
      Result st.mem m' (x.map w.g) p ps fs' tl := by
  obtain ⟨v, c, hc⟩ := h.head
  let s : ExecState := bindReg { mem := st.mem, globals := st.globals } (rn 0) (.ptr p)
  have a0 : evalOperand s (reg 0) = .ptr p := eval_reg_bind _ _ _
  obtain ⟨s1, f1, b1⟩ := tag_ok (n := 2) a0
  let t1 : ExecState := { s1 with prevBlock := some "entry" }
  have a1 : evalOperand t1 (reg 0) = .ptr p := frame_reg (s' := s1) f1.frame (by decide) a0
  have m1 : t1.mem = st.mem := f1.mem
  obtain ⟨s2, f2, b2⟩ := one_ok (s := t1) (n := 5) (m1 ▸ hm) a1 (m1 ▸ hc)
  let t2 : ExecState := { s2 with prevBlock := some "root" }
  have a2 : evalOperand t2 (reg 0) = .ptr p := frame_reg (s' := s2) f2.frame (by decide) a1
  let t3 : ExecState := bindReg t2 (rn 1) (.ptr p)
  have ph : commitPhis t2 (evalPhis t2 t2.prevBlock w.phis) = t3 := by
    show bindReg t2 (rn 1) (evalOperand t2 (reg 0)) = _
    rw [a2]
  have m3 : t3.mem = st.mem := f2.mem.trans m1
  obtain ⟨m', fs', en, res⟩ := loop_ok w (M := M) (O := O) h (s := t3) (root := p) (m3 ▸ h) (m3 ▸ hm)
    (by rw [m3, show t3.globals = st.globals from f2.globals.trans f1.globals]; exact hS)
    ((eval_reg_bind_ne _ _ (by decide)).trans a2) (eval_reg_bind _ _ _)
  rw [m3] at res
  refine ⟨m', fs', Calls.fn (st := st) (dst := some dst) (ty := ptrTy) (args := [.ptr p]) (fn := w.fn) (entry := Walk.entry)
    (s := s) (rv := some (.ptr p)) (m := m') hL.name hL.self rfl rfl rfl ?_, res⟩
  refine Ends.cond (b' := Walk.root) rfl (.of_all f1.run) b1 rfl (by rw [even_test hc]; rfl) ?_
  refine Ends.cond (b' := w.loop w.phis) rfl (.of_all f2.run) b2 rfl rfl ?_
  exact Ends.phis (ph.symm ▸ en)

/-- A leaf is returned, and nothing changes. -/
theorem walk_leaf (w : Walk) {M : LLVMModule} {O : Oracle} (hL : w.Linked M) (st : ExecState) (dst : RegName) :
    Calls M O st (some dst) ptrTy w.name [.ptr 1#64] (bindReg st dst (.ptr 1#64)) := by
  let s : ExecState := bindReg { mem := st.mem, globals := st.globals } (rn 0) (.ptr 1#64)
  have a0 : evalOperand s (reg 0) = .ptr 1#64 := eval_reg_bind _ _ _
  obtain ⟨s1, f1, b1⟩ := tag_ok (n := 2) a0
  have := Calls.fn (O := O) (st := st) (dst := some dst) (ty := ptrTy) (fn := w.fn) (entry := Walk.entry) (s := s)
    (args := [.ptr 1#64]) (rv := some (.ptr 1#64)) (m := st.mem) hL.name hL.self rfl rfl rfl (by
      refine Ends.cond (b' := Walk.done) rfl (.of_all f1.run) b1 rfl rfl ?_
      have := done_ok w (M := M) (O := O) (s := { s1 with prevBlock := some "entry" })
        (frame_reg (s' := s1) f1.frame (by decide) a0)
      exact (congrArg (fun m => Ends M O w.fn { s1 with prevBlock := some "entry" } Walk.done
        (.returned (some (.ptr 1#64)) m)) (show s1.mem = st.mem from f1.mem)).mp this)
  exact this

/-- An argument with more than one owner: the call is the call of `stock`. -/
theorem walk_shared (w : Walk) {M : LLVMModule} {O : Oracle} (hL : w.Linked M) (st : ExecState) {p : Ptr} {n v c}
    (hm : WF st.mem) (hc : Cell st.mem p n v c) (hn : n ≠ 1) {d : Ptr} {m' : ByteMem}
    (hS : ∀ s : ExecState, s.mem = st.mem → s.globals = st.globals →
      Calls M O s (some (rn 7)) ptrTy w.stock [.ptr p] (bindReg { s with mem := m' } (rn 7) (.ptr d))) (dst : RegName) :
    Calls M O st (some dst) ptrTy w.name [.ptr p] (bindReg { st with mem := m' } dst (.ptr d)) := by
  let s : ExecState := bindReg { mem := st.mem, globals := st.globals } (rn 0) (.ptr p)
  have a0 : evalOperand s (reg 0) = .ptr p := eval_reg_bind _ _ _
  obtain ⟨s1, f1, b1⟩ := tag_ok (n := 2) a0
  let t1 : ExecState := { s1 with prevBlock := some "entry" }
  have a1 : evalOperand t1 (reg 0) = .ptr p := frame_reg (s' := s1) f1.frame (by decide) a0
  have m1 : t1.mem = st.mem := f1.mem
  obtain ⟨s2, f2, b2⟩ := one_ok (s := t1) (n := 5) (m1 ▸ hm) a1 (m1 ▸ hc)
  rw [show (n == 1#32) = false from beq_eq_false_iff_ne.mpr hn] at b2
  let t2 : ExecState := { s2 with prevBlock := some "root" }
  have a2 : evalOperand t2 (reg 0) = .ptr p := frame_reg (s' := s2) f2.frame (by decide) a1
  refine Calls.fn (st := st) (dst := some dst) (ty := ptrTy) (args := [.ptr p]) (fn := w.fn) (entry := Walk.entry)
    (s := s) (rv := some (.ptr d)) (m := m') hL.name hL.self rfl rfl rfl ?_
  refine Ends.cond (b' := Walk.root) rfl (.of_all f1.run) b1 rfl (by rw [even_test hc]; rfl) ?_
  refine Ends.cond (b' := w.old) rfl (.of_all f2.run) b2 rfl rfl ?_
  exact Ends.ret (st' := bindReg { t2 with mem := m' } (rn 7) (.ptr d)) (rv := some (.ptr d)) rfl
    (Steps.call (st := t2) (args := [(ptrTy, reg 0)]) (vs := [.ptr p]) (congrArg (fun x => [x]) a2) (hS t2 (f2.mem.trans m1) (f2.globals.trans f1.globals)))
    fun rc f => by
      show CalleeRes.returned (some (evalOperand _ (reg 7))) _ = _
      rw [eval_reg_bind]

/-- **The smallest case, with no assumption about any other code**: a tree all of whose objects have one owner.
The emitted function returns its argument, the result is there in the same objects, still with one owner
each, no block is new or gone, and no other live byte has changed. -/
theorem walk_ok (w : Walk) {M : LLVMModule} {O : Oracle} (hL : w.Linked M) (st : ExecState) {x p ps}
    (h : Own st.mem x p ps none) (hm : WF st.mem) (dst : RegName) :
    ∃ m', Calls M O st (some dst) ptrTy w.name [.ptr p] (bindReg { st with mem := m' } dst (.ptr p)) ∧
      Rep m' (x.map w.g) p ps ∧ (∀ q ∈ ps, ∃ v c, Cell m' q 1 v c) ∧ Touch ps st.mem m' ∧
      m'.allocs = st.mem.allocs ∧ WF m' := by
  obtain ⟨m', fs', c, r⟩ := walk_own w (O := O) hL st h hm (fun _ _ _ h => by cases h) dst
  obtain ⟨rfl, al, _⟩ := r.none rfl
  refine ⟨m', c, by simpa using r.rep, r.one, by simpa [Tail.ptrs] using r.touch, al, r.wf⟩

end LeanNative.Loop.Tree
