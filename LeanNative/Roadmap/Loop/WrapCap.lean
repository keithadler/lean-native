import LeanNative.Roadmap.Loop.WrapFill

/-!
# The fast block for a result of unknown length

`capCode` makes an array object whose capacity is a bound of the length and hands the object, without its first
eight bytes, to the kernel. The kernel writes the size, the capacity and the elements; nothing is cleared.
-/

set_option linter.unusedSimpArgs false

namespace LeanNative.Loop

open LeanNative.Backend.TargetIR LeanNative.Backend.LLVMAst
open LeanNative.LoopABI (Ptr offset Object)

/-- As `New`, for an object that may have room for more than its `n` elements: the capacity is `cap`, and the block
has the room that the capacity promises. -/
structure NewCap (m m' : ByteMem) (q : Ptr) (stride tag elem n cap : Nat) (b : ByteArray) : Prop where
  object : Object m' q stride n b
  head : Head m' q.toNat tag elem cap
  le : n ≤ cap
  block : ∃ k ∈ m'.allocs, k.base = q.toNat ∧ k.writable = true ∧ 24 + stride * cap ≤ k.size ∧
    ∀ k' ∈ m.allocs, Apart k k'

theorem New.cap {m m' : ByteMem} {q : Ptr} {stride tag elem n : Nat} {b : ByteArray}
    (h : New m m' q stride tag elem n b) (wf : WF m') : NewCap m m' q stride tag elem n n b := by
  obtain ⟨k, a1, a2, a3, a4⟩ := h.block
  obtain ⟨k0, d1, d2, d3⟩ := h.object.live
  obtain rfl := wf.eq_of_base a1 d1 (a2.trans d2.symm)
  refine ⟨h.object, h.head, Nat.le_refl _, k, a1, a2, a3, ?_, a4⟩
  rw [Nat.mul_comm, ← h.object.size]; exact d3

theorem NewCap.full {m m' : ByteMem} {q : Ptr} {stride tag elem n : Nat} {b : ByteArray}
    (h : NewCap m m' q stride tag elem n n b) : New m m' q stride tag elem n b :=
  ⟨h.object, h.head, let ⟨k, a1, a2, a3, _, a4⟩ := h.block; ⟨k, a1, a2, a3, a4⟩⟩

/-- **What the wrapper needs of a kernel that fills an array object of capacity `c`**: called with arguments for `xs`
in any memory with room `need`, and `16 + 8 * c` lent bytes of any content, it puts there the number of elements, the
capacity, and the slots `r`. -/
def FillsCap (A : Allocator) (M : LLVMModule) (gl : List (GlobalSym × BitVec 64)) (g : GlobalSym)
    (ps : List PTy) (xs : List Arg) (r : Res) (c : Nat) (need : Nat) : Prop :=
  ∀ (st : ExecState) (us : List LLVMVal) (p : BitVec 64) (dst : RegName), WF st.mem → st.globals = gl →
    ArgsRep st.mem ps xs us → A.Room need st.mem →
    (∃ k ∈ st.mem.allocs, k.writable = true ∧ k.base ≤ p.toNat ∧ p.toNat + (16 + 8 * c) ≤ k.base + k.size ∧
      ∀ q ∈ inputPtrs xs us, ¬ In q.toNat k) →
    ∃ m' b n, r = .buf b ∧ b.size = n * 8 ∧ n ≤ c ∧ m'.allocs = st.mem.allocs ∧
      (∀ k ∈ st.mem.allocs, ∀ a, In a k → ¬ (p.toNat ≤ a ∧ a < p.toNat + (16 + 8 * c)) →
        m'.readByte a = st.mem.readByte a) ∧
      ByteMem.bytesToNat? (m'.readBytesAt p.toNat 8) = some n ∧
      ByteMem.bytesToNat? (m'.readBytesAt (p.toNat + 8) 8) = some c ∧ Holds m' (p.toNat + 16) b ∧
      Calls M A.oracle st (some dst) ptrTy g (us ++ [.ptr p, .bits .i64 0])
        (bindReg { st with mem := m' } dst (.ptr p))

theorem cap_ok {A : Allocator} {M : LLVMModule} {st : ExecState} {n : Nat} {vm : VMap} {env : Env}
    {ops : List (LLVMType × Operand)} {ps : List PTy} {xs : List Arg} {r : Res} {need : Nat}
    {g make : GlobalSym} {tag elem c : Nat} {count : Exp .i64}
    (hb : VBound n vm) (hv : VRel vm env st) (ho : OpsOK n ops)
    (hc : count.eval env = BitVec.ofNat 64 c) (small : 8 * c < 2 ^ 63) (mk : Makes A make 8 tag elem)
    (hr : reserved.contains make = false) (hf : M.fns.find? (fun f => f.name == make) = none)
    (room : A.Room (need + allocCost (24 + 8 * c)) st.mem) (hm : WF st.mem)
    (ha : ArgsRep st.mem ps xs (evals st ops)) (hk : FillsCap A M st.globals g ps xs r c need) :
    ∃ st' q b n', r = .buf b ∧ b.size = n' * 8 ∧ Steps M A.oracle st (capCode vm ops g make count n).1 st' ∧
      Frame n st st' ∧ evalOperand st' (reg (capCode vm ops g make count n).2) = .ptr q ∧
      NewCap st.mem st'.mem q 8 tag elem n' c b ∧ WF st'.mem ∧ (∀ k ∈ st.mem.allocs, k ∈ st'.mem.allocs) ∧
      Keeps (fun _ => True) st.mem st'.mem := by
  obtain ⟨q, eq⟩ : ∃ q, q = (lowerE vm (boxE count) n).n := ⟨_, rfl⟩
  have r3 := lowerE_ok (boxE count) hb hv
  rw [boxE_eval hc] at r3
  obtain ⟨s3, f3, e3⟩ := r3.fresh
  have l3 := r3.le
  rw [← eq] at l3
  let s4 := bindReg s3 (rn q) (.ptr (BitVec.ofNat 64 (2 * c + 1)))
  have f4 : Fresh' q s3 [.inttoptr (rn q) .i64 (lowerE vm (boxE count) n).op 0] s4 :=
    .one (Nat.le_refl _) fun rc => step_inttoptr rc s3 _ e3
  have fr4 : Frame n st s4 := (f3.append f4 l3).frame
  have m4 : s4.mem = st.mem := (f3.append f4 l3).mem
  have g4 : s4.globals = st.globals := (f3.append f4 l3).globals
  obtain ⟨k, m5, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10⟩ := mk.make st.mem c need hm small room
  have hkb := base_toNat c2
  have hks := c2.2.2
  have hk0 := c2.2.1
  obtain ⟨qv, eqv⟩ : ∃ qv, qv = BitVec.ofNat 64 k.base := ⟨_, rfl⟩
  rw [← eqv] at c1 hkb
  let s5 := bindReg { s4 with mem := m5 } (rn (q + 1)) (.ptr qv)
  obtain ⟨i1, i2⟩ := intrinsic_none hr [.ptr (BitVec.ofNat 64 (2 * c + 1))]
  have st5 : Steps M A.oracle s4 [.call (some (rn (q + 1))) ptrTy make [(ptrTy, reg q)]] s5 := by
    refine Steps.call (vs := [.ptr (BitVec.ofNat 64 (2 * c + 1))]) ?_
      (Calls.ext i1 i2 hf (v := .ptr qv) (by rw [m4]; exact c1))
    exact congrArg (· :: []) (eval_reg_bind s3 q _)
  have wf5 : WF m5 := by
    refine ⟨fun k' h => ?_, ?_⟩
    · rw [c7] at h
      rcases List.mem_cons.mp h with rfl | h
      · exact c2
      · exact hm.sane k' h
    · rw [c7]; exact List.pairwise_cons.mpr ⟨c6, hm.apart⟩
  have hkm : k ∈ m5.allocs := by rw [c7]; exact List.mem_cons_self ..
  let s6 := bindReg s5 (rn (q + 2)) (.ptr (offset qv 8))
  have st6 : Steps M A.oracle s5 [gep (q + 2) (reg (q + 1)) (c64 8)] s6 :=
    .one fun rc => gep_const rc s5 (q + 2) (by decide) (eval_reg_bind _ _ _)
  have fr45 : Frame (q + 1) s4 s5 := Frame.bind { s4 with mem := m5 } (.ptr qv) (Nat.le_refl _)
  have fr46 : Frame (q + 1) s4 s6 := fr45.trans (Frame.bind s5 _ (by omega)) (Nat.le_refl _)
  have hp : (offset qv 8).toNat = k.base + 8 := by
    rw [offset, hkb, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hops : evals s6 ops = evals st ops := ho.frame (fr4.trans fr46 (by omega))
  have ha6 : ArgsRep s6.mem ps xs (evals st ops) :=
    ha.congr (m' := m5) (fun k' h => by rw [c7]; exact List.mem_cons_of_mem _ h) fun a h => by
      obtain ⟨k', h1, h2, _⟩ := ha.touch h
      exact c9 k' h1 trivial a h2
  obtain ⟨m7, b, n', d1, d2, d3, d4, d5, d6, d7, d8, d9⟩ := hk s6 (evals st ops) (offset qv 8) (rn (q + 3)) wf5 g4 ha6 c10
    ⟨k, hkm, c4, by rw [hp]; omega, by rw [hp]; omega, fun p' h' h2 => by
      obtain ⟨k', h3, h4⟩ := ha.ptr h'
      exact (c6 k' h3).not_in h2 h4⟩
  rw [hp] at d5 d6 d7 d8
  let s7 := bindReg { s6 with mem := m7 } (rn (q + 3)) (.ptr (offset qv 8))
  have st7 : Steps M A.oracle s6
      [.call (some (rn (q + 3))) ptrTy g (ops ++ [(ptrTy, reg (q + 2)), (.int .i64, c64 0)])] s7 := by
    refine Steps.call ?_ d9
    rw [typedArgs (n := n) (st := s6) (p := offset qv 8) (n' := 0) (z := 0) (s := c64 0) ho (eval_reg_bind _ _ _)
      (.const _ _) rfl, hops]
    rfl
  have fr57 : Frame (q + 2) s5 s7 := (Frame.bind s5 (.ptr (offset qv 8)) (Nat.le_refl _)).trans
    (Frame.bind { s6 with mem := m7 } (.ptr (offset qv 8)) (by omega)) (Nat.le_refl _)
  have hq7 : evalOperand s7 (reg (q + 1)) = .ptr qv :=
    ((Op.reg (n := q + 2) (q + 1) (by omega)).eval fr57).trans (eval_reg_bind _ _ _)
  have wf7 : WF m7 := wf5.same d4
  have a7 : m7.allocs = k :: st.mem.allocs := d4.trans c7
  have hkm7 : k ∈ m7.allocs := by rw [a7]; exact List.mem_cons_self ..
  have old : Keeps (fun _ => True) st.mem m7 := fun k' h _ a ha' => by
    have hn := fun h' => (c6 k' h).not_in h' ha'
    have hn' : ¬ (k.base ≤ a ∧ a < k.base + k.size) := hn
    refine (d5 k' ?_ a ha' (by omega)).trans (c9 k' h trivial a ha')
    show k' ∈ m5.allocs
    rw [c7]; exact List.mem_cons_of_mem _ h
  refine ⟨s7, qv, b, n', d1, d2, ?_, fr4.trans (fr45.trans fr57 (by omega)) (by omega), ?_,
    ⟨⟨⟨k, hkm7, hkb.symm, by omega⟩, by rw [hkb]; exact c3, ?_, by decide, d2, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, d3,
      ⟨k, hkm7, hkb.symm, c4, c5, c6⟩⟩, wf7, fun k' h => ?_, old⟩
  · unfold capCode
    simp only [← eq]
    exact (Steps.fresh f3).append ((Steps.fresh f4).append (st5.append (st6.append st7)))
  · unfold capCode
    simp only [← eq]
    exact hq7
  · rw [hkb]; exact d6
  · rw [hkb]; exact d8
  · rw [hkb]
    show ByteMem.bytesToNat? (m7.readBytesAt k.base 4) = _
    rw [readBytes_congr (m := m5) fun a x y => d5 k hkm a ⟨x, by omega⟩ (by omega)]; exact c8.rc
  · rw [hkb]; exact (d5 k hkm _ ⟨by omega, by omega⟩ (by omega)).trans c8.elem
  · rw [hkb]; exact (d5 k hkm _ ⟨by omega, by omega⟩ (by omega)).trans c8.tag
  · rw [hkb]; exact d7
  · rw [show s7.mem.allocs = _ from a7]; exact List.mem_cons_of_mem _ h

end LeanNative.Loop
