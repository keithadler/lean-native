import LeanNative.Roadmap.Loop.TreeWalkProof

/-!
# The walk for constructors with two children: emitted code and proof

`leaf v ↦ leaf (e v)`, `node k l r ↦ node k (walk l) (walk r)`; the leaves are objects with 32 bits of data and
`k` is the constructor index. The code calls itself for the first child and loops on the last one. An object with
more than one owner goes to `stock`. `two_ok`: for a tree all of whose objects have one owner.
-/

set_option linter.unusedSimpArgs false

namespace LeanNative.Loop.Tree.Two

open LeanNative.Backend.TargetIR LeanNative.Backend.LLVMAst
open LeanNative.LoopABI (Ptr offset)

/-! ## The code -/

def vars : VMap := VMap.set (fun v => v.1.zeroOp) (.i32, 0) (reg 6)

structure Walk where
  /-- The function the program calls. -/
  top : GlobalSym
  /-- The recursive one: its argument has one owner. -/
  name : GlobalSym
  stock : GlobalSym
  data : Exp .i32

def Walk.code (w : Walk) : ECode := lowerE vars w.data 10
def Walk.n (w : Walk) : Nat := w.code.n

/-- Load the pointer at offset `i` of the object in register `1`; has that object one owner? -/
def kid (n i : Nat) : List LLVMInstr := [gep n (reg 1) (c64 i), .load (rn (n + 1)) false ptrTy (reg n) 1] ++ oneTest (n + 2) (n + 1)

def Walk.phis (w : Walk) : List PhiNode := [⟨rn 1, ptrTy, [(reg 0, "entry"), (reg (w.n + 6), "mid")]⟩]
def entry : LLVMBlock := ⟨"entry", [], [], .br "loop"⟩
def Walk.loop (_ : Walk) (ph : List PhiNode) : LLVMBlock :=
  ⟨"loop", ph, [gep 2 (reg 1) (c64 7), .load (rn 3) false (.int .i8) (reg 2) 1,
    .icmp (rn 4) .eq (.int .i8) (reg 3) (.constInt .i8 0)], .condBr (reg 4) "leaf" "node"⟩
def Walk.leaf (w : Walk) : LLVMBlock :=
  ⟨"leaf", [], [gep 5 (reg 1) (c64 8), .load (rn 6) false (.int .i32) (reg 5) 1] ++ (w.code.is ++
    [.store false (.int .i32) w.code.op (reg 5) 1]), .ret none⟩
def Walk.node (w : Walk) : LLVMBlock := ⟨"node", [], kid w.n 8, .condBr (reg (w.n + 3)) "left" "leftold"⟩
def Walk.left (w : Walk) : LLVMBlock := ⟨"left", [], [.call none .void w.name [(ptrTy, reg (w.n + 1))]], .br "mid"⟩
def Walk.old (w : Walk) (l : BlockLabel) (n q : Nat) (t : Terminator) : LLVMBlock :=
  ⟨l, [], [.call (some (rn q)) ptrTy w.stock [(ptrTy, reg (n + 1))], .store false ptrTy (reg q) (reg n) 1], t⟩
def Walk.mid (w : Walk) : LLVMBlock := ⟨"mid", [], kid (w.n + 5) 16, .condBr (reg (w.n + 8)) "loop" "rightold"⟩

def Walk.fn (w : Walk) : LLVMFn :=
  { name := w.name, retTy := .void, params := [⟨rn 0, ptrTy, []⟩]
    blocks := [entry, w.loop w.phis, w.leaf, w.node, w.left, w.old "leftold" w.n (w.n + 4) (.br "mid"), w.mid,
      w.old "rightold" (w.n + 5) (w.n + 9) (.ret none)] }

def topEntry : LLVMBlock := ⟨"entry", [], oneTest 1 0, .condBr (reg 2) "own" "old"⟩
def Walk.own (w : Walk) : LLVMBlock := ⟨"own", [], [.call none .void w.name [(ptrTy, reg 0)]], .ret (some (ptrTy, reg 0))⟩
def Walk.topOld (w : Walk) : LLVMBlock :=
  ⟨"old", [], [.call (some (rn 3)) ptrTy w.stock [(ptrTy, reg 0)]], .ret (some (ptrTy, reg 3))⟩
def Walk.topFn (w : Walk) : LLVMFn :=
  { name := w.top, retTy := ptrTy, params := [⟨rn 0, ptrTy, []⟩], blocks := [topEntry, w.own, w.topOld] }

/-! ## Objects -/

abbrev Field := Nat × LLVMType × LLVMVal

/-- A live block of at least `sz` bytes at `p` with the given fields. -/
structure Obj (m : ByteMem) (p : Ptr) (sz : Nat) (fs : List Field) : Prop where
  live : ∃ k ∈ m.allocs, k.base = p.toNat ∧ sz ≤ k.size ∧ k.writable = true
  fld : ∀ f ∈ fs, f.1 + f.2.1.byteSize ≤ sz ∧ 0 < f.2.1.byteSize ∧ loadVal m (offset p f.1) f.2.1 = f.2.2

/-- Reference count, number of pointer fields, constructor index; then the fields. -/
abbrev Leaf (m : ByteMem) (p : Ptr) (v : BitVec 32) : Prop :=
  Obj m p 16 [(0, .int .i32, .bits .i32 1#32), (6, .int .i8, .bits .i8 0#8), (7, .int .i8, .bits .i8 0#8), (8, .int .i32, .bits .i32 v)]
abbrev Node (m : ByteMem) (p : Ptr) (k : BitVec 8) (a b : Ptr) : Prop :=
  Obj m p 24 [(0, .int .i32, .bits .i32 1#32), (6, .int .i8, .bits .i8 2#8), (7, .int .i8, .bits .i8 k), (8, ptrTy, .ptr a), (16, ptrTy, .ptr b)]

theorem Obj.off {m p sz fs} (hm : WF m) (h : Obj m p sz fs) {i : Nat} (hi : i < sz) : (offset p i).toNat = p.toNat + i := by
  obtain ⟨k, h1, h2, h3, _⟩ := h.live
  have := (hm.sane k h1).2.2
  rw [LoopABI.offset, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]

theorem Obj.acc {m p sz fs} (hm : WF m) (h : Obj m p sz fs) {i n : Nat} (hn : 0 < n) (hi : i + n ≤ sz) (wr : Bool) :
    accessCheck m (offset p i) n 1 wr = none := by
  obtain ⟨k, h1, h2, h3, h4⟩ := h.live
  have o := h.off hm (i := i) (by omega)
  exact access_ok hm h1 hn (by omega) (by omega) wr fun _ => h4

theorem Obj.congr {m m' : ByteMem} {p sz fs} (hm : WF m) (h : Obj m p sz fs) {X : List Ptr}
    (ht : Touch X m m') (hp : p ∉ X) : Obj m' p sz fs := by
  obtain ⟨k, k1, k2, k3, k4⟩ := h.live
  refine ⟨⟨k, ht.1 k k1, k2, k3, k4⟩, fun f hf => ?_⟩
  obtain ⟨f1, f2, f3⟩ := h.fld f hf
  have o := h.off hm (i := f.1) (by omega)
  exact ⟨f1, f2, (loadVal_congr fun a h1 h2 => ht.2 k k1
    (fun q hq e => hp (BitVec.eq_of_toNat_eq (k2.symm.trans e) ▸ hq)) a ⟨by omega, by omega⟩).trans f3⟩

theorem Obj.touch {m p sz fs} (hm : WF m) (h : Obj m p sz fs) {i : Nat} {t : LLVMType} {u : LLVMVal} (hu : Fit t u)
    (h0 : 0 < t.byteSize) (hi : i + t.byteSize ≤ sz) : Touch [p] m (storeTypedVal m (offset p i) t u) := by
  obtain ⟨k, k1, k2, k3, k4⟩ := h.live
  have o := h.off hm (i := i) (by omega)
  refine ⟨fun k' hk' => by rw [(store_allocs ..).1]; exact hk', fun k' hk' hq a ha => read_outside hu ?_⟩
  have := base_unique hm hk' k1 (by rw [k2]; exact hq p (List.mem_singleton.mpr rfl))
  unfold Apart at this; unfold In at ha
  rw [o]; omega

/-- After a write to field `i`, the other fields are as before. -/
theorem Obj.set {m p sz fs} (hm : WF m) (h : Obj m p sz fs) {i : Nat} {t : LLVMType} {u : LLVMVal} (hu : Fit t u)
    (h0 : 0 < t.byteSize) (hi : i + t.byteSize ≤ sz) {gs : List Field}
    (hg : ∀ g ∈ gs, g = (i, t, u) ∨ g ∈ fs ∧ (g.1 + g.2.1.byteSize ≤ i ∨ i + t.byteSize ≤ g.1)) :
    Obj (storeTypedVal m (offset p i) t u) p sz gs := by
  have o := h.off hm (i := i) (by omega)
  refine ⟨by rw [(store_allocs ..).1]; exact h.live, fun g hgm => ?_⟩
  rcases hg g hgm with rfl | ⟨hf, hd⟩
  · exact ⟨hi, h0, loadVal_store hu _ _⟩
  · obtain ⟨f1, f2, f3⟩ := h.fld g hf
    have o' := h.off hm (i := g.1) (by omega)
    exact ⟨f1, f2, (loadVal_congr fun a h1 h2 => read_outside hu (by rw [o]; omega)).trans f3⟩

/-! ## Trees -/

inductive Tree where
  | leaf (v : BitVec 32)
  | node (k : BitVec 8) (l r : Tree)

def Tree.map (g : BitVec 32 → BitVec 32) : Tree → Tree
  | .leaf v => .leaf (g v)
  | .node k l r => .node k (l.map g) (r.map g)

/-- The tree `t` is at `p`, in the objects `ps`, all different, with one owner each. -/
inductive Own (m : ByteMem) : Tree → Ptr → List Ptr → Prop where
  | leaf {v p} (h : Leaf m p v) : Own m (.leaf v) p [p]
  | node {k l r p a b as bs} (h : Node m p k a b) (hk : k ≠ 0#8) (hl : Own m l a as) (hr : Own m r b bs)
      (ha : p ∉ as) (hb : p ∉ bs) (hd : ∀ q ∈ as, q ∉ bs) : Own m (.node k l r) p (p :: (as ++ bs))

theorem Own.congr {m m' : ByteMem} (hm : WF m) {X : List Ptr} (ht : Touch X m m') {t p ps}
    (h : Own m t p ps) (hx : ∀ q ∈ ps, q ∉ X) : Own m' t p ps := by
  induction h with
  | leaf h => exact .leaf (h.congr hm ht (hx _ (by simp)))
  | node h hk _ _ ha hb hd il ir =>
    exact .node (h.congr hm ht (hx _ (by simp))) hk (il fun q hq => hx q (by simp [hq])) (ir fun q hq => hx q (by simp [hq])) ha hb hd

/-- The first field of the root is its count, 1. -/
theorem Own.count {m t p ps} (h : Own m t p ps) : ∃ sz fs, Obj m p sz fs ∧ (0, .int .i32, .bits .i32 1#32) ∈ fs := by
  cases h with
  | leaf h => exact ⟨_, _, h, by simp⟩
  | node h => exact ⟨_, _, h, by simp⟩

/-- What a call or the rest of the loop does to a tree. -/
structure Post (m m' : ByteMem) (y : Tree) (p : Ptr) (ps : List Ptr) : Prop where
  own : Own m' y p ps
  touch : Touch ps m m'
  allocs : m'.allocs = m.allocs
  next : m'.nextAlloc = m.nextAlloc
  wf : WF m'

/-! ## The pieces of code -/

/-- `gep` and `load` of one field. -/
theorem field_ok {s : ExecState} {n j : Nat} {p sz fs} (hm : WF s.mem) (h : evalOperand s (reg j) = .ptr p)
    (hc : Obj s.mem p sz fs) {f : Field} (hf : f ∈ fs) (hi : f.1 < 2 ^ 63) :
    ∃ s', Fresh' n s [gep n (reg j) (c64 f.1), .load (rn (n + 1)) false f.2.1 (reg n) 1] s' ∧
      evalOperand s' (reg n) = .ptr (offset p f.1) ∧ evalOperand s' (reg (n + 1)) = f.2.2 := by
  obtain ⟨f1, f2, f3⟩ := hc.fld f hf
  refine ⟨_, (Fresh'.one (Nat.le_refl _) fun rc => gep_const rc s n hi h).append
    (.one (Nat.le_refl _) fun rc => step_loadT rc _ _ f.2.1 (eval_reg_bind _ _ _) (hc.acc hm f2 f1 false)) (by omega),
    past (eval_reg_bind _ _ _) (by omega), (eval_reg_bind _ _ _).trans f3⟩

theorem one_ok {s : ExecState} {n j : Nat} {t p ps} (hm : WF s.mem) (h : evalOperand s (reg j) = .ptr p)
    (ho : Own s.mem t p ps) : ∃ s', Fresh' n s (oneTest n j) s' ∧ evalOperand s' (reg (n + 1)) = .bits .i1 1#1 := by
  obtain ⟨sz, fs, hc, hf⟩ := ho.count
  obtain ⟨f1, f2, f3⟩ := hc.fld _ hf
  have e : offset p 0 = p := by simp [LoopABI.offset]
  have acc := hc.acc hm f2 f1 false
  rw [e] at acc f3
  let s1 := bindReg s (rn n) (.bits .i32 1#32)
  have c1 : ∀ rc, stepInstrBy rc s (.load (rn n) false (.int .i32) (reg j) 1) = .inr s1 := fun rc => by
    rw [step_loadT rc s _ (.int .i32) h acc]; exact congrArg (fun v => Sum.inr (bindReg s (rn n) v)) f3
  exact ⟨_, (Fresh'.one (Nat.le_refl _) c1).append
    (.one (Nat.le_refl _) fun rc => step_icmp rc s1 _ .eq .i32 (eval_reg_bind _ _ _) rfl) (by omega),
    eval_reg_bind _ _ _⟩

theorem kid_ok {s : ExecState} {n i : Nat} {p sz fs} (hm : WF s.mem) (h : evalOperand s (reg 1) = .ptr p)
    (hc : Obj s.mem p sz fs) {c : Ptr} (hf : (i, ptrTy, .ptr c) ∈ fs) (hi : i < 2 ^ 63) {t ps} (ho : Own s.mem t c ps) :
    ∃ s', Fresh' n s (kid n i) s' ∧ evalOperand s' (reg (n + 1)) = .ptr c ∧ evalOperand s' (reg (n + 3)) = .bits .i1 1#1 := by
  obtain ⟨s1, f1, _, a2⟩ := field_ok (n := n) hm h hc hf hi
  obtain ⟨s2, f2, b2⟩ := one_ok (n := n + 2) (f1.mem ▸ hm) a2 (f1.mem ▸ ho)
  exact ⟨s2, f1.append f2 (by omega), frame_reg f2.frame (by omega) a2, b2⟩

/-- What the walk writes into a leaf with the data `v`. -/
def Walk.g (w : Walk) (v : BitVec 32) : BitVec 32 := w.data.eval (Env.set [] (.i32, 0) v)

theorem code_ok (w : Walk) {s : ExecState} {v : BitVec 32} (h : evalOperand s (reg 6) = .bits .i32 v) :
    10 ≤ w.n ∧ ∃ s', Fresh' 10 s w.code.is s' ∧ evalTypedOperand s' (.int .i32) w.code.op = .bits .i32 (w.g v) := by
  have vb : VBound 10 vars := (zero_bound 10).set (.i32, 0) (.reg _ _ (by decide))
  have vr : VRel vars (Env.set [] (.i32, 0) v) s := (zero_rel s).set (.i32, 0) (b := v) h
  have er := lowerE_ok w.data vb vr
  obtain ⟨s2, f2, b2⟩ := er.fresh
  exact ⟨er.le, s2, f2, (er.op.typed s2 .i32).trans b2⟩

theorem leaf_ok (w : Walk) {M : LLVMModule} {O : Oracle} {s : ExecState} {p : Ptr} {v : BitVec 32} (hm : WF s.mem) (hc : Leaf s.mem p v)
    (h1 : evalOperand s (reg 1) = .ptr p) : ∃ s', Steps M O s w.leaf.body s' ∧ Post s.mem s'.mem (.leaf (w.g v)) p [p] := by
  obtain ⟨s1, f1, a1, a2⟩ := field_ok (n := 5) hm h1 hc (f := (8, .int .i32, .bits .i32 v)) (by simp) (show 8 < 2 ^ 63 by decide)
  obtain ⟨_, s2, f2, b2⟩ := code_ok w a2
  have m2 : s2.mem = s.mem := f2.mem.trans f1.mem
  have p2 : evalOperand s2 (reg 5) = .ptr (offset p 8) := frame_reg f2.frame (by decide) a1
  let s3 : ExecState := { s2 with mem := storeTypedVal s.mem (offset p 8) (.int .i32) (.bits .i32 (w.g v)) }
  have c3 : ∀ rc, stepInstrBy rc s2 (.store false (.int .i32) w.code.op (reg 5) 1) = .inr s3 := fun rc => by
    rw [step_storeT rc s2 _ p2 (by rw [m2]; exact hc.acc hm (by decide) (by decide) true), b2, m2]
  have al := store_allocs s.mem (offset p 8) (.int .i32) (.bits .i32 (w.g v))
  refine ⟨s3, (Steps.of_all f1.run).append ((Steps.of_all f2.run).append (.one c3)), .leaf ?_,
    hc.touch hm (.int .i32 _) (by decide) (by decide), al.1, al.2, hm.same al.1⟩
  refine hc.set hm (.int .i32 _) (by decide) (by decide) fun g hg => ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl <;> simp [LLVMType.byteSize, IntWidth.byteSize]

/-- The test of the constructor. -/
theorem tag_ok {s : ExecState} {p sz fs} (hm : WF s.mem) (h : evalOperand s (reg 1) = .ptr p) (hc : Obj s.mem p sz fs)
    {k : BitVec 8} (hf : (7, .int .i8, .bits .i8 k) ∈ fs) (w : Walk) : ∃ s', Fresh' 2 s (w.loop []).body s' ∧
      evalOperand s' (reg 4) = .bits .i1 (BitVec.ofBool (k == 0#8)) := by
  obtain ⟨s1, f1, _, a2⟩ := field_ok (n := 2) hm h hc hf (show 7 < 2 ^ 63 by decide)
  exact ⟨_, f1.append (.one (Nat.le_refl _) fun rc => step_icmp rc s1 _ .eq .i8 a2 rfl) (by omega), eval_reg_bind _ _ _⟩

/-! ## The recursion -/

structure Walk.Linked (w : Walk) (M : LLVMModule) : Prop where
  self : M.fns.find? (fun f => f.name == w.name) = some w.fn
  name : reserved.contains w.name = false
  top : M.fns.find? (fun f => f.name == w.top) = some w.topFn
  topName : reserved.contains w.top = false

/-- The loop, entered with the tree `t`. -/
def LoopOk (w : Walk) (M : LLVMModule) (O : Oracle) (t : Tree) : Prop :=
  ∀ {p : Ptr} {ps : List Ptr} {s : ExecState}, Own s.mem t p ps → WF s.mem → evalOperand s (reg 1) = .ptr p →
    ∃ m', Ends M O w.fn s (w.loop []) (.returned none m') ∧ Post s.mem m' (t.map w.g) p ps

theorem call_ok (w : Walk) {M : LLVMModule} {O : Oracle} (hL : w.Linked M) {t : Tree} (h : LoopOk w M O t) {p : Ptr}
    {ps : List Ptr} {st : ExecState} (ho : Own st.mem t p ps) (hm : WF st.mem) :
    ∃ m', Calls M O st none .void w.name [.ptr p] { st with mem := m' } ∧ Post st.mem m' (t.map w.g) p ps := by
  let s : ExecState := bindReg { mem := st.mem, globals := st.globals } (rn 0) (.ptr p)
  let s1 : ExecState := { s with prevBlock := some "entry" }
  have ph : commitPhis s1 (evalPhis s1 s1.prevBlock w.phis) = bindReg s1 (rn 1) (.ptr p) := by
    show bindReg s1 (rn 1) (evalOperand s1 (reg 0)) = _
    rw [show evalOperand s1 (reg 0) = .ptr p from eval_reg_bind _ _ _]
  obtain ⟨m', en, po⟩ := h (s := bindReg s1 (rn 1) (.ptr p)) ho hm (eval_reg_bind _ _ _)
  refine ⟨m', Calls.fn (st := st) (dst := none) (ty := .void) (args := [.ptr p]) (fn := w.fn) (entry := entry) (s := s)
    (rv := none) (m := m') hL.name hL.self rfl rfl rfl ?_, po⟩
  exact Ends.jump (b' := w.loop w.phis) rfl (.nil s) rfl rfl (Ends.phis (ph.symm ▸ en))

theorem loop_ok (w : Walk) {M : LLVMModule} {O : Oracle} (hL : w.Linked M) (t : Tree) : LoopOk w M O t := by
  induction t with
  | leaf v =>
    intro p ps s ho hm h1
    cases ho with
    | leaf hc =>
    obtain ⟨s1, f1, b1⟩ := tag_ok hm h1 hc (k := 0#8) (by simp) w
    let t1 : ExecState := { s1 with prevBlock := some "loop" }
    have m1 : t1.mem = s.mem := f1.mem
    obtain ⟨s2, r2, po⟩ := leaf_ok (M := M) (O := O) w (s := t1) (m1 ▸ hm) (m1 ▸ hc) (frame_reg (s' := s1) f1.frame (by decide) h1)
    rw [m1] at po
    exact ⟨s2.mem, Ends.cond (b' := w.leaf) rfl (.of_all f1.run) b1 rfl rfl (Ends.ret rfl r2 fun _ _ => rfl), po⟩
  | node k l r il ir =>
    intro p ps s ho hm h1
    cases ho with
    | @node _ _ _ _ a b as bs hc hk hl hr ha hb hd =>
    have le : 10 ≤ w.n := (code_ok w (s := bindReg {} (rn 6) (.bits .i32 0#32)) (eval_reg_bind _ _ _)).1
    obtain ⟨s1, f1, b1⟩ := tag_ok hm h1 hc (k := k) (by simp) w
    rw [show (k == 0#8) = false from beq_eq_false_iff_ne.mpr hk] at b1
    let t1 : ExecState := { s1 with prevBlock := some "loop" }
    have m1 : t1.mem = s.mem := f1.mem
    have a1 : evalOperand t1 (reg 1) = .ptr p := frame_reg (s' := s1) f1.frame (by decide) h1
    -- the first child
    obtain ⟨s2, f2, c2, b2⟩ := kid_ok (n := w.n) (i := 8) (m1 ▸ hm) a1 (m1 ▸ hc) (c := a) (by simp) (by decide) (m1 ▸ hl)
    let t2 : ExecState := { s2 with prevBlock := some "node" }
    have m2 : t2.mem = s.mem := f2.mem.trans m1
    obtain ⟨m3, ca, po⟩ := call_ok w hL il (st := t2) (m2 ▸ hl) (m2 ▸ hm)
    rw [m2] at po
    have hc3 : Node m3 p k a b := hc.congr hm po.touch ha
    have hr3 : Own m3 r b bs := hr.congr hm po.touch fun q hq h => hd q h hq
    let t3 : ExecState := { t2 with mem := m3, prevBlock := some "left" }
    have a3 : evalOperand t3 (reg 1) = .ptr p := frame_reg (s' := s2) f2.frame (by omega) a1
    -- the last child
    obtain ⟨s4, f4, c4, b4⟩ := kid_ok (s := t3) (n := w.n + 5) (i := 16) po.wf a3 hc3 (c := b) (by simp) (by decide) hr3
    let t4 : ExecState := { s4 with prevBlock := some "mid" }
    let t5 : ExecState := bindReg t4 (rn 1) (.ptr b)
    have m5 : t5.mem = m3 := f4.mem
    have ph : commitPhis t4 (evalPhis t4 t4.prevBlock w.phis) = t5 := by
      show bindReg t4 (rn 1) (evalOperand t4 (reg (w.n + 6))) = _
      rw [show evalOperand t4 (reg (w.n + 6)) = .ptr b from c4]
    obtain ⟨m6, en, pr⟩ := ir (s := t5) (m5 ▸ hr3) (m5 ▸ po.wf) (eval_reg_bind _ _ _)
    rw [m5] at pr
    refine ⟨m6, ?_, .node (hc3.congr po.wf pr.touch hb) hk (po.own.congr po.wf pr.touch hd) pr.own ha hb hd,
      po.touch.trans pr.touch (by simp +contextual) (by simp +contextual), pr.allocs.trans po.allocs, pr.next.trans po.next, pr.wf⟩
    refine Ends.cond (b' := w.node) rfl (.of_all f1.run) b1 rfl rfl ?_
    refine Ends.cond (b' := w.left) rfl (.of_all f2.run) b2 rfl rfl ?_
    refine Ends.jump (b' := w.mid) (st' := { t2 with mem := m3 }) rfl
      (Steps.call (st := t2) (args := [(ptrTy, reg (w.n + 1))]) (vs := [.ptr a]) (congrArg (fun x => [x]) c2) ca) rfl rfl ?_
    refine Ends.cond (b' := w.loop w.phis) rfl (.of_all f4.run) b4 rfl rfl ?_
    exact Ends.phis (ph.symm ▸ en)

/-- **Two children**: called with a tree all of whose objects have one owner, the emitted function returns its
argument; the result is there in the same objects, still with one owner each, no block is new or gone, and no other
live byte has changed. Nothing is assumed of other code. -/
theorem two_ok (w : Walk) {M : LLVMModule} {O : Oracle} (hL : w.Linked M) (st : ExecState) {t p ps}
    (h : Own st.mem t p ps) (hm : WF st.mem) (dst : RegName) :
    ∃ m', Calls M O st (some dst) ptrTy w.top [.ptr p] (bindReg { st with mem := m' } dst (.ptr p)) ∧
      Post st.mem m' (t.map w.g) p ps := by
  let s : ExecState := bindReg { mem := st.mem, globals := st.globals } (rn 0) (.ptr p)
  have a0 : evalOperand s (reg 0) = .ptr p := eval_reg_bind _ _ _
  obtain ⟨s1, f1, b1⟩ := one_ok (n := 1) (s := s) hm a0 h
  let t1 : ExecState := { s1 with prevBlock := some "entry" }
  have m1 : t1.mem = st.mem := f1.mem
  have a1 : evalOperand t1 (reg 0) = .ptr p := frame_reg (s' := s1) f1.frame (by decide) a0
  obtain ⟨m', ca, po⟩ := call_ok w hL (loop_ok w (O := O) hL t) (st := t1) (m1 ▸ h) (m1 ▸ hm)
  rw [m1] at po
  refine ⟨m', Calls.fn (st := st) (dst := some dst) (ty := ptrTy) (args := [.ptr p]) (fn := w.topFn) (entry := topEntry)
    (s := s) (rv := some (.ptr p)) (m := m') hL.topName hL.top rfl rfl rfl ?_, po⟩
  refine Ends.cond (b' := w.own) rfl (.of_all f1.run) b1 rfl rfl ?_
  exact Ends.ret (st' := { t1 with mem := m' }) rfl
    (Steps.call (st := t1) (args := [(ptrTy, reg 0)]) (vs := [.ptr p]) (congrArg (fun x => [x]) a1) ca)
    fun rc f => congrArg (fun x => CalleeRes.returned (some x) m') a1

end LeanNative.Loop.Tree.Two
