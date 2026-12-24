import LeanNative.Roadmap.Loop.WrapProof
import LeanNative.Roadmap.Loop.WrapCap

/-! # The wrapper is correct if the guard holds -/

set_option linter.unusedSimpArgs false

namespace LeanNative.Loop

open LeanNative.Backend.TargetIR LeanNative.Backend.LLVMAst
open LeanNative.LoopABI (Ptr offset Object)

/-! ## Giving back the owned arguments -/

/-- The owned object arguments. -/
def ownedPtrs : List PKind → List LLVMVal → List Ptr
  | p :: ps, .ptr q :: vs => if p.owned then q :: ownedPtrs ps vs else ownedPtrs ps vs
  | _ :: ps, _ :: vs => ownedPtrs ps vs
  | _, _ => []

/-- What a caller still finds after giving away the references `gone` and holding `rest`: every block
that is not the block of an object given away is as before; and an object to which the caller still has
a reference is there and unchanged, except perhaps for its count. -/
def Kept (m m' : ByteMem) (gone rest : List Ptr) : Prop :=
  ∀ k ∈ m.allocs,
    ((∀ q ∈ gone, q.toNat ≠ k.base) → k ∈ m'.allocs ∧ ∀ a, In a k → m'.readByte a = m.readByte a) ∧
    ((∃ q ∈ rest, q.toNat = k.base) →
      k ∈ m'.allocs ∧ ∀ a, In a k → k.base + 8 ≤ a → m'.readByte a = m.readByte a)

theorem WF.sub {m m' : ByteMem} (h : WF m) (hs : m'.allocs.Sublist m.allocs) : WF m' :=
  ⟨fun k hk => h.sane k (hs.subset hk), h.apart.sublist hs⟩

theorem release_step {A : Allocator} (R : Drops A) {m : ByteMem} {p : Ptr} {gone rest : List Ptr}
    (hm : WF m) (h : R.Refs m (p :: gone ++ rest)) {P : ByteMem → Prop}
    (next : ∀ m1, A.oracle decRef [.ptr p] m = some ⟨none, m1⟩ → WF m1 → R.Refs m1 (gone ++ rest) → ∃ m',
      P m' ∧ R.Refs m' rest ∧ m'.allocs.Sublist m1.allocs ∧ Kept m1 m' gone rest) :
    ∃ m', P m' ∧ R.Refs m' rest ∧ m'.allocs.Sublist m.allocs ∧ Kept m m' (p :: gone) rest := by
  obtain ⟨m1, h1, h2, h3, h4, h5⟩ := R.drop hm h
  obtain ⟨m', n1, n2, n3, n4⟩ := next m1 h1 (hm.sub h3) h2
  refine ⟨m', n1, n2, n3.trans h3, fun k hk => ⟨fun hq => ?_, fun ⟨q, hq, he⟩ => ?_⟩⟩
  · obtain ⟨a1, a2⟩ := h4 k hk fun e => hq p (List.mem_cons_self ..) e.symm
    obtain ⟨b1, b2⟩ := (n4 k a1).1 fun q h => hq q (List.mem_cons_of_mem _ h)
    exact ⟨b1, fun a ha => (b2 a ha).trans (a2 a ha)⟩
  · have a : k ∈ m1.allocs ∧ ∀ a, In a k → k.base + 8 ≤ a → m1.readByte a = m.readByte a := by
      by_cases e : k.base = p.toNat
      · obtain rfl : q = p := BitVec.eq_of_toNat_eq (he.trans e)
        exact h5 k hk e (List.mem_append_right _ hq)
      · obtain ⟨a1, a2⟩ := h4 k hk e
        exact ⟨a1, fun a ha _ => a2 a ha⟩
    obtain ⟨b1, b2⟩ := (n4 k a.1).2 ⟨q, hq, he⟩
    exact ⟨b1, fun x hx hx' => (b2 x hx hx').trans (a.2 x hx hx')⟩

theorem releases_ok {A : Allocator} (R : Drops A) {M : LLVMModule}
    (hf : M.fns.find? (fun f => f.name == decRef) = none) {rest : List Ptr} {m0 ps xs vs}
    (h : ObjRep m0 ps xs vs) : ∀ {j : Nat} {st : ExecState}, WF st.mem → Regs st j vs →
    R.Refs st.mem (ownedPtrs ps vs ++ rest) → ∃ m',
      Steps M A.oracle st (releases j ps) { st with mem := m' } ∧ R.Refs m' rest ∧
      m'.allocs.Sublist st.mem.allocs ∧ Kept st.mem m' (ownedPtrs ps vs) rest := by
  have hd : ∀ (o : Bool) (p : Ptr) (q : PKind), q.owned = o → ∀ {ps vs} {j : Nat} {st : ExecState},
      (∀ {st : ExecState}, WF st.mem → Regs st (j + 1) vs → R.Refs st.mem (ownedPtrs ps vs ++ rest) → ∃ m',
        Steps M A.oracle st (releases (j + 1) ps) { st with mem := m' } ∧ R.Refs m' rest ∧
        m'.allocs.Sublist st.mem.allocs ∧ Kept st.mem m' (ownedPtrs ps vs) rest) →
      WF st.mem → Regs st j (.ptr p :: vs) → R.Refs st.mem (ownedPtrs (q :: ps) (.ptr p :: vs) ++ rest) → ∃ m',
        Steps M A.oracle st (releases j (q :: ps)) { st with mem := m' } ∧ R.Refs m' rest ∧
        m'.allocs.Sublist st.mem.allocs ∧ Kept st.mem m' (ownedPtrs (q :: ps) (.ptr p :: vs)) rest := by
    intro o p q hq ps vs j st ih hm hr h
    cases o with
    | false =>
      simp only [ownedPtrs, releases, hq, Bool.false_eq_true, ite_false] at h ⊢
      exact ih hm hr.tail h
    | true =>
      simp only [ownedPtrs, releases, hq, ite_true] at h ⊢
      refine release_step R hm h fun m1 e hm1 h1 => ?_
      obtain ⟨m', a1, a2⟩ := ih (st := { st with mem := m1 }) hm1 hr.tail h1
      obtain ⟨i1, i2⟩ := intrinsic_none (g := decRef) (by decide) [.ptr p]
      refine ⟨m', ?_, a2⟩
      exact (Steps.call (args := [(ptrTy, reg j)]) (vs := [.ptr p]) (congrArg (· :: []) hr.head) (Calls.void i1 i2 hf e)).append a1
  induction h with
  | nil =>
    intro j st _ _ h
    exact ⟨st.mem, .nil _, h, .refl _, fun k hk => ⟨fun _ => ⟨hk, fun _ _ => rfl⟩, fun _ => ⟨hk, fun _ _ _ => rfl⟩⟩⟩
  | word w to v _ ih => intro j st hm hr h; exact ih hm hr.tail h
  | bytes o b p _ _ ih => exact hd o p (.bytes o) rfl ih
  | words o b p _ _ ih => exact hd o p (.words o) rfl ih

theorem ObjRep.owned {m ps xs vs} (h : ObjRep m ps xs vs) : ∀ q ∈ ownedPtrs ps vs,
    ∃ k ∈ m.allocs, k.base = q.toNat := by
  have hd : ∀ {q : PKind} {ps vs} {p : Ptr}, (∃ k ∈ m.allocs, k.base = p.toNat) →
      (∀ q ∈ ownedPtrs ps vs, ∃ k ∈ m.allocs, k.base = q.toNat) →
      ∀ x ∈ ownedPtrs (q :: ps) (.ptr p :: vs), ∃ k ∈ m.allocs, k.base = x.toNat := by
    intro q ps vs p hp ih x hx
    simp only [ownedPtrs] at hx
    split at hx
    · rcases List.mem_cons.mp hx with rfl | hx
      · exact hp
      · exact ih x hx
    · exact ih x hx
  induction h with
  | nil => intro q h; cases h
  | word w to v _ ih => exact ih
  | bytes o b p ho _ ih => exact hd (ho.live.imp fun k h => ⟨h.1, h.2.1⟩) ih
  | words o b p ho _ ih => exact hd (ho.live.imp fun k h => ⟨h.1, h.2.1⟩) ih

/-- An object stays an object if its block stays and keeps its bytes. -/
theorem object_move {m m' : ByteMem} {p : Ptr} {s n : Nat} {b : ByteArray} (o : Object m p s n b)
    (h : ∀ k ∈ m.allocs, k.base = p.toNat → k ∈ m'.allocs ∧ ∀ a, In a k → m'.readByte a = m.readByte a) :
    Object m' p s n b := by
  obtain ⟨k, hk, hb, hs⟩ := o.live
  obtain ⟨h1, h2⟩ := h k hk hb
  refine ⟨⟨k, h1, hb, hs⟩, o.aligned, ?_, o.stride_pos, o.size, fun i hi => ?_⟩
  · rw [readBytes_congr fun a x y => h2 a ⟨by omega, by omega⟩]; exact o.header
  · exact (h2 _ ⟨by omega, by omega⟩).trans (o.payload i hi)

/-! ## The kernel, seen from the wrapper -/

/-- As `FillsBuf`, for a kernel that returns a word. -/
def GivesWord (A : Allocator) (M : LLVMModule) (gl : List (GlobalSym × BitVec 64)) (g : GlobalSym)
    (ps : List PTy) (xs : List Arg) (r : Res) (w : IntWidth) (need : Nat) : Prop :=
  ∀ (st : ExecState) (us : List LLVMVal) (dst : RegName), WF st.mem → st.globals = gl →
    ArgsRep st.mem ps xs us → A.Room need st.mem →
    ∃ x m', r = .word w x ∧ m'.allocs = st.mem.allocs ∧ Keeps (fun _ => True) st.mem m' ∧
      Calls M A.oracle st (some dst) (.int w) g us (bindReg { st with mem := m' } dst (.bits w x))

/-- The kernel of `d` computes `r` for `xs`, with room `need`. -/
def Desc.Kernel (d : Desc) (A : Allocator) (M : LLVMModule) (gl : List (GlobalSym × BitVec 64))
    (xs : List Arg) (r : Res) (need : Nat) : Prop :=
  match d.ret with
  | .word w => GivesWord A M gl d.kernel (d.params.map PKind.pty) xs r w need
  | .upto _ => FillsCap A M gl d.kernel (d.params.map PKind.pty) xs r ((d.size xs).toNat / 8) need
  | _ => FillsBuf A M gl d.kernel (d.params.map PKind.pty) xs r (d.size xs) need

/-- The result has a size that an object can have. -/
def Desc.Sized (d : Desc) (xs : List Arg) : Prop :=
  match d.ret with
  | .word _ => True
  | .bytes _ => (d.size xs).toNat < 2 ^ 63
  | .words _ | .upto _ => (d.size xs).toNat < 2 ^ 63 ∧ (d.size xs).toNat % 8 = 0

/-- The cost of the result object. -/
def Desc.cost (d : Desc) (xs : List Arg) : Nat :=
  match d.ret with
  | .word _ => 0
  | _ => allocCost (24 + (d.size xs).toNat)

/-- `v`, in memory `m'` after a call in `m`, is the Lean value for the kernel result `r`: the word
itself, a new `ByteArray` with these bytes, or a new `Array` with these slots. -/
def Desc.Gives (d : Desc) (m m' : ByteMem) (r : Res) (v : LLVMVal) : Prop :=
  match d.ret with
  | .word w => ∃ x, r = .word w x ∧ v = .bits w x
  | .bytes _ => ∃ q b, r = .buf b ∧ v = .ptr q ∧ New m m' q 1 248 1 b.size b
  | .words _ => ∃ q b, r = .buf b ∧ v = .ptr q ∧ New m m' q 8 246 0 (b.size / 8) b
  | .upto _ => ∃ q b c, r = .buf b ∧ v = .ptr q ∧ NewCap m m' q 8 246 0 (b.size / 8) c b

theorem ofNat_self (x : BitVec 64) : BitVec.ofNat 64 x.toNat = x :=
  BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt x.isLt])

theorem slotCount_eval {e : Exp .i64} {env : Env} {z : Nat} (h : e.eval env = BitVec.ofNat 64 z)
    (hz : z < 2 ^ 64) : (slotCount e).eval env = BitVec.ofNat 64 (z / 8) := by
  show BinOp.eval .lshr (e.eval env) (BitVec.ofNat 64 3) = _
  rw [h]
  refine BitVec.eq_of_toNat_eq ((BitVec.toNat_ushiftRight (BitVec.ofNat 64 z) 3).trans ?_)
  refine Eq.trans ?_ (BitVec.toNat_ofNat (z / 8) 64).symm
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hz, Nat.shiftRight_eq_div_pow, Nat.mod_eq_of_lt (by omega)]

/-- What the fast block starts from. -/
structure Ready (d : Desc) (st s' : ExecState) (xs : List Arg) (vs : List LLVMVal) : Prop where
  mem : s'.mem = st.mem
  globals : s'.globals = st.globals
  regs : Regs s' 0 vs
  le : d.params.length ≤ d.testCode.n
  bound : VBound d.testCode.n d.args.vm
  rel : VRel d.args.vm (d.env xs) s'
  ops : OpsOK d.testCode.n d.args.ops
  args : d.hit xs = true → ArgsRep st.mem (d.params.map PKind.pty) xs (evals s' d.args.ops)

theorem Entered.ready {d : Desc} {st s s' : ExecState} {xs : List Arg} {vs : List LLVMVal}
    (h : Entered d st s s' xs vs) (hl : vs.length = d.params.length) (b : Option BlockLabel) :
    Ready d st { s' with prevBlock := b } xs vs := by
  have f : Frame d.testCode.n s' { s' with prevBlock := b } := fun _ _ => rfl
  exact ⟨h.mem, h.globals, h.regs.frame f (by have := h.le; omega), h.le, h.bound, h.rel.frame h.bound f, h.ops, fun hg => by
    rw [h.ops.frame f]; exact h.args hg⟩

/-- The fast block up to the releases. -/
theorem fastCode_ok {A : Allocator} (R : Runtime A) {d : Desc} {M : LLVMModule} (hL : d.Linked M)
    {st s' : ExecState} {xs : List Arg} {vs : List LLVMVal} (hm : WF st.mem)
    (hE : Ready d st s' xs vs) (hg : d.hit xs = true) {r : Res} {need : Nat}
    (hk : d.Kernel A M st.globals xs r need) (hz : d.Sized xs)
    (hr : A.Room (need + d.cost xs) st.mem) : ∃ t v,
    Steps M A.oracle s' d.fastCode.1 t ∧ Frame d.testCode.n s' t ∧
      evalTypedOperand t d.ret.ll (reg d.fastCode.2) = v ∧ d.Gives st.mem t.mem r v ∧ WF t.mem ∧
      (∀ k ∈ st.mem.allocs, k ∈ t.mem.allocs) ∧ Keeps (fun _ => True) st.mem t.mem := by
  have args := hE.args hg
  have mem := hE.mem
  have gl := hE.globals
  rw [← mem] at hm hr args ⊢
  rw [← gl] at hk
  have fill : ∀ (make : GlobalSym) (stride tag elem c : Nat) (size count : Exp .i64),
      size.eval (d.env xs) = d.size xs → count.eval (d.env xs) = BitVec.ofNat 64 c →
      (d.size xs).toNat = c * stride → 0 < stride → (d.size xs).toNat < 2 ^ 63 →
      Makes A make stride tag elem → (make = mkArray ∨ make = mkBytes) →
      FillsBuf A M s'.globals d.kernel (d.params.map PKind.pty) xs r (d.size xs) need →
      A.Room (need + allocCost (24 + (d.size xs).toNat)) s'.mem →
      ∃ t q b, r = .buf b ∧
        Steps M A.oracle s' (fillCode d.args.vm d.args.ops d.kernel make size count d.testCode.n).1 t ∧
        Frame d.testCode.n s' t ∧
        evalOperand t (reg (fillCode d.args.vm d.args.ops d.kernel make size count d.testCode.n).2) = .ptr q ∧
        New s'.mem t.mem q stride tag elem c b ∧ WF t.mem ∧ (∀ k ∈ s'.mem.allocs, k ∈ t.mem.allocs) ∧
        Keeps (fun _ => True) s'.mem t.mem := by
    intro make stride tag elem c size count e1 e2 e3 e4 e5 mk e6 hk hr
    have ez : BitVec.ofNat 64 (d.size xs).toNat = d.size xs := ofNat_self _
    refine fill_ok hE.bound hE.rel hE.ops (e1.trans ez.symm) e2 e3 e4 e5 mk ?_ (hL.ext make ?_) hr hm args ?_
    · rcases e6 with rfl | rfl <;> decide
    · rcases e6 with rfl | rfl <;> simp
    · rw [ez]; exact hk
  obtain ⟨name, old, kernel, params, guard, ret⟩ := d
  cases ret with
  | word w =>
    obtain ⟨x, m', h1, h2, h3, h4⟩ := hk s' _ (rn _) hm rfl args (A.room_mono hr (Nat.le_add_right _ _))
    refine ⟨_, .bits w x, Steps.call (hE.ops.typed _) h4, Frame.bind _ _ (Nat.le_refl _), ?_, ⟨x, h1, rfl⟩,
      hm.same h2, fun k hk => ?_, h3⟩
    · exact ((Op.reg (n := _ + 1) _ (Nat.lt_succ_self _)).typed _ w).trans (eval_reg_bind _ _ _)
    · show k ∈ m'.allocs
      rw [h2]; exact hk
  | bytes size =>
    obtain ⟨t, q, b, h1, h2, h3, h4, h5, h6⟩ := fill mkBytes 1 248 1 _ size size rfl
      (ofNat_self _).symm (Nat.mul_one _).symm (by decide) hz R.bytes (.inr rfl) hk hr
    have e : b.size = (Desc.size ⟨name, old, kernel, params, guard, .bytes size⟩ xs).toNat * 1 := h5.object.size
    rw [Nat.mul_one] at e
    exact ⟨t, .ptr q, h2, h3, h4, ⟨q, b, h1, rfl, by rw [e]; exact h5⟩, h6⟩
  | words size =>
    have hz1 : (Desc.size ⟨name, old, kernel, params, guard, .words size⟩ xs).toNat < 2 ^ 63 := hz.1
    have hz2 : (Desc.size ⟨name, old, kernel, params, guard, .words size⟩ xs).toNat % 8 = 0 := hz.2
    obtain ⟨t, q, b, h1, h2, h3, h4, h5, h6⟩ := fill mkArray 8 246 0 _ size (slotCount size) rfl
      (slotCount_eval (z := (Desc.size ⟨name, old, kernel, params, guard, .words size⟩ xs).toNat)
        (ofNat_self (Desc.size ⟨name, old, kernel, params, guard, .words size⟩ xs)).symm (by omega)) (by omega) (by decide) hz1 R.array (.inl rfl) hk hr
    have e := h5.object.size
    have e' : b.size / 8 = (Desc.size ⟨name, old, kernel, params, guard, .words size⟩ xs).toNat / 8 := by
      rw [e]; omega
    exact ⟨t, .ptr q, h2, h3, h4, ⟨q, b, h1, rfl, by rw [e']; exact h5⟩, h6⟩
  | upto size =>
    have hz1 : (Desc.size ⟨name, old, kernel, params, guard, .upto size⟩ xs).toNat < 2 ^ 63 := hz.1
    have hz2 : (Desc.size ⟨name, old, kernel, params, guard, .upto size⟩ xs).toNat % 8 = 0 := hz.2
    have e8 : 8 * ((Desc.size ⟨name, old, kernel, params, guard, .upto size⟩ xs).toNat / 8) =
        (Desc.size ⟨name, old, kernel, params, guard, .upto size⟩ xs).toNat := by omega
    obtain ⟨t, q, b, n', h1, h0, h2, h3, h4, h5, h6⟩ := cap_ok hE.bound hE.rel hE.ops (slotCount_eval
      (z := (Desc.size ⟨name, old, kernel, params, guard, .upto size⟩ xs).toNat)
        (ofNat_self (Desc.size ⟨name, old, kernel, params, guard, .upto size⟩ xs)).symm (by omega)) (by omega) R.array
        (by decide) (hL.ext mkArray (by simp)) (by rw [e8]; exact hr) hm args hk
    have e' : b.size / 8 = n' := by omega
    exact ⟨t, .ptr q, h2, h3, h4, ⟨q, b, _, h1, rfl, by rw [e']; exact h5⟩, h6⟩

/-- **If the guard holds, the wrapper returns what the kernel computes**, as a word or as a new object.
The caller gives away the references to the owned arguments and keeps those in `rest`. -/
theorem wrap_fast {A : Allocator} (R : Runtime A) {d : Desc} {M : LLVMModule} (hL : d.Linked M)
    (st : ExecState) {xs : List Arg} {vs : List LLVMVal} (hm : WF st.mem)
    (ha : ObjRep st.mem d.params xs vs) (hg : d.hit xs = true) {r : Res} {need : Nat}
    (hk : d.Kernel A M st.globals xs r need) (hz : d.Sized xs) {rest : List Ptr}
    (href : R.refs.Refs st.mem (ownedPtrs d.params vs ++ rest))
    (hr : A.Room (need + d.cost xs) st.mem) :
    ∃ v m', d.Gives st.mem m' r v ∧ Kept st.mem m' (ownedPtrs d.params vs) rest ∧
      R.refs.Refs m' rest ∧ WF m' ∧ ∃ F, ∀ f, F ≤ f → ∀ dst,
      runCallWith M f st (some dst) .ccc d.ret.ll d.name vs A.oracle =
        .inr (bindReg { st with mem := m' } dst v) := by
  obtain ⟨s, s', hb, hE⟩ := entry_ok (d := d) hm ha
  have hl := ha.length
  have hR := hE.ready hl (some "entry")
  obtain ⟨t, v, h1, h2, h3, h4, h5, h6, h7⟩ := fastCode_ok R hL hm hR hg hk hz hr
  have hrt : Regs t 0 vs := hR.regs.frame h2 (by have := hR.le; omega)
  obtain ⟨m', k1, k2, k3, k4⟩ := releases_ok R.refs (hL.ext decRef (by simp)) (rest := rest) ha h5 hrt
    (R.refs.keep href h6 h7)
  have hEnds : Ends M A.oracle (wrap d) { s' with prevBlock := some "entry" } d.fast
      (.returned (some v) m') := by
    refine Ends.ret (st' := { t with mem := m' }) (rv := some v) rfl (h1.append k1) fun rc f => ?_
    show CalleeRes.returned (some (evalTypedOperand { t with mem := m' } d.ret.ll (reg d.fastCode.2))) _ = _
    rw [← h3]
    cases d.ret <;> rfl
  obtain ⟨F, hF⟩ := hEnds
  refine ⟨v, m', ?_, fun k hk => ⟨fun hq => ?_, fun hq => ?_⟩, k2, h5.sub k3, F + 2, fun f hf dst => ?_⟩
  · -- the new object is not among those given back
    have move : ∀ {q stride tag elem n c b}, NewCap st.mem t.mem q stride tag elem n c b →
        NewCap st.mem m' q stride tag elem n c b := fun {q stride tag elem n c b} N => by
      obtain ⟨k, a1, a2, a3, a5, a4⟩ := N.block
      have key : ∀ k' ∈ t.mem.allocs, k'.base = q.toNat →
          k' ∈ m'.allocs ∧ ∀ a, In a k' → m'.readByte a = t.mem.readByte a := fun k' hk' hb => by
        refine (k4 k' hk').1 fun p hp he => ?_
        obtain rfl := h5.eq_of_base hk' a1 (hb.trans a2.symm)
        obtain ⟨k'', b1, b2⟩ := ha.owned p hp
        have s1 := (hm.sane k'' b1).1
        have s2 := (h5.sane _ a1).1
        exact (a4 k'' b1).not_in (a := k'.base) ⟨Nat.le_refl _, by omega⟩ ⟨by omega, by omega⟩
      obtain ⟨c1, c2⟩ := key k a1 a2
      obtain ⟨k0, d1, d2, d3⟩ := N.object.live
      obtain rfl := h5.eq_of_base a1 d1 (a2.trans d2.symm)
      exact ⟨object_move N.object key, N.head.congr (fun a x y => c2 a ⟨by omega, by omega⟩)
        fun a x y => c2 a ⟨by omega, by omega⟩, N.le, ⟨k, c1, a2, a3, a5, a4⟩⟩
    have move1 : ∀ {q stride tag elem n b}, New st.mem t.mem q stride tag elem n b →
        New st.mem m' q stride tag elem n b := fun N => (move (N.cap h5)).full
    revert h4
    unfold Desc.Gives
    cases d.ret with
    | word w => exact id
    | bytes _ => exact fun ⟨q, b, x, y, z⟩ => ⟨q, b, x, y, move1 z⟩
    | words _ => exact fun ⟨q, b, x, y, z⟩ => ⟨q, b, x, y, move1 z⟩
    | upto _ => exact fun ⟨q, b, c, x, y, z⟩ => ⟨q, b, c, x, y, move z⟩
  · obtain ⟨a1, a2⟩ := (k4 k (h6 k hk)).1 hq
    exact ⟨a1, fun a ha => (a2 a ha).trans (h7 k hk trivial a ha)⟩
  · obtain ⟨a1, a2⟩ := (k4 k (h6 k hk)).2 hq
    exact ⟨a1, fun a ha hb => (a2 a ha hb).trans (h7 k hk trivial a ha)⟩
  · obtain ⟨f, rfl⟩ : ∃ g, f = g + 2 := ⟨f - 2, by omega⟩
    refine wrap_enter hL hb hE f dst (res := .returned (some v) m') ?_
    rw [hg]
    exact hF (f + 1) (f + 1) (by omega) (by omega)

end LeanNative.Loop
