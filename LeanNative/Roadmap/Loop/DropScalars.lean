import LeanNative.Roadmap.Loop.WrapWitness

/-!
# Giving back an array of scalars without walking over it

`lean_dec_ref` on the last reference to an `Array` looks at every element, to give it back too. For an
`Array UInt32` that is a walk over boxed numbers with nothing to do. `dropFn` avoids it: if the count
is 1, it sets the size field to 0 before the call.

`Drops` does not allow this: it says nothing about the count, nor that the size field may be written.
`Drops.Sized` is the **additional assumption** about the runtime. In words, for an `Array` (tag 246)
without pointers in it to which the caller holds a reference:

* `count`: its header is readable, with a count of 32 bits; if the count is 1, the block may be written, and
  the caller holds no second reference to the object;
* `resize`: if the count is 1, the caller may write 0 into the size field, and still holds the same references.

With it, `drop_correct`: a call of `dropFn` does what `Drops.drop` says of a call of `lean_native_rt_dec_ref`.
`sizedModel` shows that the assumption is consistent with the others. It is no proof about the C code.
Nothing in the driver uses this file.
-/

set_option linter.unusedSimpArgs false

namespace LeanNative.Loop

open LeanNative.Backend.TargetIR LeanNative.Backend.LLVMAst
open LeanNative.LoopABI (Ptr offset Object)

/-- The tag of an `Array` in the header. -/
def IsArray (m : ByteMem) (p : Ptr) : Prop := m.readByte (p.toNat + 7) = .init (BitVec.ofNat 8 246)

/-- The memory after writing 0 into the size field of the object at `p`. -/
def cleared (m : ByteMem) (p : Ptr) : ByteMem := m.writeBytesAt (p.toNat + 8) (word8 0)

/-- **Assumption**, besides `Drops`: see above. -/
structure Drops.Sized {A : Allocator} (R : Drops A) : Prop where
  count : ∀ {m p ps}, WF m → R.Refs m (p :: ps) → IsArray m p →
    ∃ k ∈ m.allocs, k.base = p.toNat ∧ 24 ≤ k.size ∧
      ∃ c, refCount m p.toNat = some c ∧ c < 2 ^ 32 ∧ (c = 1 → k.writable = true ∧ p ∉ ps)
  resize : ∀ {m p ps}, WF m → R.Refs m (p :: ps) → IsArray m p → refCount m p.toNat = some 1 →
    R.Refs (cleared m p) (p :: ps)

/-! ## The function -/

def dropName : GlobalSym := "lean_native_drop_scalars"

/-- Give back an array of scalars. -/
def dropFn : LLVMFn :=
  { name := dropName, retTy := .void, params := [⟨rn 0, ptrTy, []⟩]
    blocks := [
      ⟨"entry", [], [.load (rn 1) false (.int .i32) (reg 0) 1,
        .icmp (rn 2) .eq (.int .i32) (reg 1) (.constInt .i32 1)], .condBr (reg 2) "last" "done"⟩,
      ⟨"last", [], [gep 3 (reg 0) (c64 8), .store false (.int .i64) (c64 0) (reg 3) 1], .br "done"⟩,
      ⟨"done", [], [.call none .void decRef [(ptrTy, reg 0)]], .ret none⟩] }

/-! ## It does what `lean_native_rt_dec_ref` does -/

theorem cleared_outside (m : ByteMem) (p : Ptr) (a : Nat) (h : a < p.toNat + 8 ∨ p.toNat + 16 ≤ a) :
    (cleared m p).readByte a = m.readByte a :=
  readByte_writeBytes_outside _ _ _ _ (by rw [word8, word_length]; omega)

/-- What `Drops.drop` says about the memory after giving back `p`. -/
def Dropped (m m' : ByteMem) (p : Ptr) (ps : List Ptr) : Prop :=
  m'.allocs.Sublist m.allocs ∧
  (∀ k ∈ m.allocs, k.base ≠ p.toNat → k ∈ m'.allocs ∧ ∀ a, In a k → m'.readByte a = m.readByte a) ∧
  (∀ k ∈ m.allocs, k.base = p.toNat → p ∈ ps →
    k ∈ m'.allocs ∧ ∀ a, In a k → k.base + 8 ≤ a → m'.readByte a = m.readByte a)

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

/-- The last block. -/
theorem done_ok {A : Allocator} {M : LLVMModule} (hd : M.fns.find? (fun f => f.name == decRef) = none)
    {s : ExecState} {p : Ptr} {m' : ByteMem} (hr : evalOperand s (reg 0) = .ptr p)
    (h : A.oracle decRef [.ptr p] s.mem = some ⟨none, m'⟩) :
    Ends M A.oracle dropFn s ⟨"done", [], [.call none .void decRef [(ptrTy, reg 0)]], .ret none⟩
      (.returned none m') := by
  obtain ⟨i1, i2⟩ := intrinsic_none (g := decRef) (by decide) [.ptr p]
  exact Ends.ret (st' := { s with mem := m' }) rfl
    (Steps.call (vs := [.ptr p]) (congrArg (· :: []) hr) (Calls.void i1 i2 hd h)) fun _ _ => rfl

/-- **A call of `dropFn` gives back one reference**, with the same guarantee as `Drops.drop`. -/
theorem drop_correct {A : Allocator} {R : Drops A} (S : R.Sized) {M : LLVMModule}
    (hf : M.fns.find? (fun f => f.name == dropName) = some dropFn)
    (hd : M.fns.find? (fun f => f.name == decRef) = none) {st : ExecState} {p : Ptr} {ps : List Ptr}
    (hm : WF st.mem) (h : R.Refs st.mem (p :: ps)) (ht : IsArray st.mem p) :
    ∃ m', Calls M A.oracle st none .void dropName [.ptr p] { st with mem := m' } ∧
      R.Refs m' ps ∧ Dropped st.mem m' p ps := by
  obtain ⟨k, hk, hb, hs, c, hc, hc32, h1⟩ := S.count hm h ht
  have hend := (hm.sane k hk).2.2
  let s0 : ExecState := bindReg { mem := st.mem, globals := st.globals } (rn 0) (.ptr p)
  let s1 := bindReg s0 (rn 1) (.bits .i32 (BitVec.ofNat 32 c))
  let s2 := bindReg s1 (rn 2) (.bits .i1 (BitVec.ofBool (CmpOp.eq.eval (BitVec.ofNat 32 c) 1#32)))
  have p0 : evalOperand s0 (reg 0) = .ptr p := eval_reg_bind _ 0 _
  have p2 : evalOperand s2 (reg 0) = .ptr p :=
    (eval_reg_bind_ne _ _ (by decide)).trans ((eval_reg_bind_ne _ _ (by decide)).trans p0)
  have b1 : Steps M A.oracle s0 [.load (rn 1) false (.int .i32) (reg 0) 1,
      .icmp (rn 2) .eq (.int .i32) (reg 1) (.constInt .i32 1)] s2 :=
    .cons (fun rc => step_load rc s0 1 .i32 p0
      (access_ok hm hk (by decide) (by omega) (by show p.toNat + 4 ≤ _; omega) _ (fun h => nomatch h)) hc)
      (.one fun rc => step_icmp rc s1 _ .eq .i32 (eval_reg_bind _ 1 _) rfl)
  have call : ∀ m', Ends M A.oracle dropFn s0
      ⟨"entry", [], [.load (rn 1) false (.int .i32) (reg 0) 1,
        .icmp (rn 2) .eq (.int .i32) (reg 1) (.constInt .i32 1)], .condBr (reg 2) "last" "done"⟩
      (.returned none m') → Calls M A.oracle st none .void dropName [.ptr p] { st with mem := m' } := fun m' h =>
    Calls.fn (fn := dropFn) (s := s0) (rv := none) (by decide) hf rfl rfl rfl h
  by_cases h' : c = 1
  · subst h'
    obtain ⟨hw, hn⟩ := h1 rfl
    have hb8 : (BitVec.ofNat 64 (p.toNat + 8)).toNat = p.toNat + 8 := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    obtain ⟨m', d1, d2, d3, d4, _⟩ := R.drop (hm.sub (m' := cleared st.mem p)
      (by rw [cleared, (writeBytes_allocs _ _ _).1]; exact .refl _)) (S.resize hm h ht hc)
    have ha : (cleared st.mem p).allocs = st.mem.allocs := (writeBytes_allocs _ _ _).1
    rw [ha] at d3 d4
    refine ⟨m', call m' ?_, d2, d3, fun k' hk' hne => ?_, fun _ _ _ hp => (hn hp).elim⟩
    · let t : ExecState := { s2 with prevBlock := some "entry" }
      let t1 := bindReg t (rn 3) (.ptr (BitVec.ofNat 64 (p.toNat + 8)))
      let t2 : ExecState := { t1 with mem := cleared st.mem p }
      have b2 : Steps M A.oracle t [gep 3 (reg 0) (c64 8), .store false (.int .i64) (c64 0) (reg 3) 1] t2 := by
        refine .cons (fun rc => step_gep rc t 3 (v := 8#64) p2 rfl (by decide)) (.one fun rc => ?_)
        have := step_store rc t1 .i64 (n := 0) (e := c64 0) (v := 0#64) (eval_reg_bind t 3 _) (.const _ _) rfl
          (access_ok hm hk (by decide) (by omega) (by rw [hb8]; show p.toNat + 8 + 8 ≤ _; omega) _ fun _ => hw)
        rw [hb8] at this
        exact this
      refine Ends.cond rfl b1 (eval_reg_bind s1 2 _) rfl rfl (Ends.jump rfl b2 rfl rfl ?_)
      exact done_ok hd ((eval_reg_bind_ne t (i := 0) _ (by decide)).trans p2) d1
    · obtain ⟨g1, g2⟩ := d4 k' hk' hne
      refine ⟨g1, fun a ha' => (g2 a ha').trans (cleared_outside _ _ _ ?_)⟩
      have := base_unique hm hk' hk (by omega)
      unfold Apart at this; unfold In at ha'; omega
  · obtain ⟨m', d1, d2, d3⟩ := R.drop hm h
    have hx : BitVec.ofBool (CmpOp.eq.eval (BitVec.ofNat 32 c) 1#32) = 0#1 := by
      have : BitVec.ofNat 32 c ≠ 1#32 := fun e => h' (by
        have := congrArg BitVec.toNat e
        rwa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hc32] at this)
      show BitVec.ofBool (BitVec.ofNat 32 c == 1#32) = 0#1
      rw [beq_eq_false_iff_ne.mpr this]; rfl
    refine ⟨m', call m' ?_, d2, d3⟩
    refine Ends.cond rfl b1 ((eval_reg_bind s1 2 _).trans (congrArg _ hx)) rfl rfl ?_
    exact done_ok (s := { s2 with prevBlock := some "entry" }) hd p2 d1

/-! ## The assumption can be met -/

/-- `CountRefs`, and the blocks may be written. -/
def WriteRefs (m : ByteMem) (ps : List Ptr) : Prop :=
  CountRefs m ps ∧ ∀ p ∈ ps, ∃ k ∈ m.allocs, k.base = p.toNat ∧ k.writable = true

/-- The model of `runtimeModel`, with these references. -/
def sizedModel (A : Allocator) (hR : A.Room = BumpRoom) : Runtime (withRt A) :=
  { runtimeModel A hR with
    refs := {
      Refs := WriteRefs
      keep := fun h h1 h2 => ⟨h.1.keep h1 h2, fun p hp =>
        (h.2 p hp).imp fun k g => ⟨h1 k g.1, g.2⟩⟩
      drop := fun {m p ps} hm h => by
        obtain ⟨m', d1, d2, d3, d4, d5⟩ := decObj_ok hm h.1
        refine ⟨m', d1, ⟨d2, fun q hq => ?_⟩, d3, d4, d5⟩
        obtain ⟨k, g1, g2, g3⟩ := h.2 q (List.mem_cons_of_mem _ hq)
        refine ⟨k, ?_, g2, g3⟩
        by_cases e : k.base = p.toNat
        · exact (d5 k g1 e (BitVec.eq_of_toNat_eq (g2.symm.trans e) ▸ hq)).1
        · exact (d4 k g1 e).1 } }

theorem sizedModel_sized (A : Allocator) (hR : A.Room = BumpRoom) : (sizedModel A hR).refs.Sized where
  count := by
    intro m p ps hm h _
    obtain ⟨⟨k, k1, k2, k3⟩, c, c1, c2, c3⟩ := h.1 p (List.mem_cons_self ..)
    obtain ⟨k', g1, g2, g3⟩ := h.2 p (List.mem_cons_self ..)
    refine ⟨k, k1, k2, k3, c, c1, c2, fun e => ⟨hm.eq_of_base g1 k1 (g2.trans k2.symm) ▸ g3, ?_⟩⟩
    rw [List.count_cons_self] at c3
    exact List.count_eq_zero.mp (by omega)
  resize := by
    intro m p ps hm h _ _
    have ha : (cleared m p).allocs = m.allocs := (writeBytes_allocs _ _ _).1
    refine ⟨fun q hq => ?_, fun q hq => by rw [ha]; exact h.2 q hq⟩
    obtain ⟨⟨k, k1, k2, k3⟩, c, c1, c2⟩ := h.1 q hq
    obtain ⟨⟨k', j1, j2, j3⟩, _⟩ := h.1 p (List.mem_cons_self ..)
    refine ⟨⟨k, by rw [ha]; exact k1, k2, k3⟩, c, ?_, c2⟩
    refine (refCount_congr fun a x y => cleared_outside _ _ _ ?_).trans c1
    by_cases e : k.base = k'.base
    · omega
    · have := base_unique hm k1 j1 e
      unfold Apart at this; omega

end LeanNative.Loop
