import LeanNative.Roadmap.Loop.Main

/-!
# The consuming mode: a kernel that works in a buffer with content

`lower_into_correct` is about a caller that lends a buffer of any content: `lower k` clears it first, and
no input may lie in the same block. Here the caller hands over a buffer that holds `b`, and the program
`k` (with `Out.into`) starts from `b` instead of zeros (`K.runOn`). The code is the same function
`lower k`; the caller passes the clear extent 0, so the loop that clears ends at once.

A program that reads its message from the buffer that it writes is such a `k`: the message is no input of
`k` but the content of buffer 0, so reading after writing has its true meaning, and what has not been
written still equals the message by the meaning of `Stmt.exec`, not by a premise.
`lower_into_correct` is not changed.
-/

set_option linter.unusedSimpArgs false

namespace LeanNative.Loop

open LeanNative.Backend.TargetIR LeanNative.Backend.LLVMAst

/-- The state after the arguments are read, with `b` in buffer 0. -/
def K.startOn (k : K) (xs : List Arg) (b : ByteArray) : St :=
  let s := argSt k.params xs
  { s with bufs := s.bufs.put 0 b, ok := s.ok && decide (b.size < 2 ^ 63) }

/-- The run of the body on the buffer `b`. -/
def K.runOn (k : K) (xs : List Arg) (b : ByteArray) : St := k.body.exec (inputBuf xs) (k.startOn xs b)

/-- The content of the buffer at the end. -/
def K.denoteOn (k : K) (xs : List Arg) (b : ByteArray) : ByteArray := (k.runOn xs b).bufs.get 0

theorem K.denoteOn_size (k : K) (xs : List Arg) (b : ByteArray) : (k.denoteOn xs b).size = b.size := by
  unfold K.denoteOn K.runOn
  rw [exec_size]
  simp only [K.startOn, Bufs.get_put_same]

/-- The caller hands over the bytes at `p`, which are `b`: they lie in one live writable block, in which
no byte array of the arguments lies. -/
def Handed (m : ByteMem) (xs : List Arg) (vals : List LLVMVal) (p : BitVec 64) (b : ByteArray) : Prop :=
  Holds m p.toNat b ∧ (b.size ≠ 0 → ∃ k ∈ m.allocs, k.writable = true ∧ k.base ≤ p.toNat ∧
    p.toNat + b.size ≤ k.base + k.size ∧ ∀ q ∈ inputPtrs xs vals, ¬ In q.toNat k)

/-- `Handed`, for a buffer whose content the machine does not know where it equals `q` (see `HoldsS`). -/
def HandedS (q : Option ByteArray) (m : ByteMem) (xs : List Arg) (vals : List LLVMVal) (p : BitVec 64)
    (b : ByteArray) : Prop :=
  HoldsS q m p.toNat b ∧ (b.size ≠ 0 → ∃ k ∈ m.allocs, k.writable = true ∧ k.base ≤ p.toNat ∧
    p.toNat + b.size ≤ k.base + k.size ∧ ∀ q ∈ inputPtrs xs vals, ¬ In q.toNat k)

/-- `Fills` for such a buffer. -/
def FillsS (q : Option ByteArray) (m : ByteMem) (b : ByteArray) (p : BitVec 64) (m' : ByteMem) : Prop :=
  m'.allocs = m.allocs ∧
  (∀ k ∈ m.allocs, ∀ a, In a k → ¬ (p.toNat ≤ a ∧ a < p.toNat + b.size) → m'.readByte a = m.readByte a) ∧
  HoldsS q m' p.toNat b

theorem hand_enter {q : Option ByteArray} {A : Allocator} {inp : Nat → ByteArray} {R : Nat} {m : ByteMem}
    {ik : Nat → AllocBlock} {ip : Nat → BitVec 64} (hG : Geo.OK ⟨A, inp, R, m, fun _ => none, ik, ip, none⟩)
    {pm : Nat → Operand} {vm : VMap} {n n' : Nat} {st st' : ExecState} {s : St}
    (hs : SRel ⟨A, inp, R, m, fun _ => none, ik, ip, none⟩ pm vm n st s) (hm : st.mem = m)
    (hf : Frame n st st') (hn : n ≤ n') {k : AllocBlock} {p : BitVec 64} {b : ByteArray}
    (hz : b.size < 2 ^ 63)
    (hk : b.size ≠ 0 → k ∈ m.allocs ∧ k.writable = true ∧ k.base ≤ p.toNat ∧
      p.toNat + b.size ≤ k.base + k.size ∧ ∀ j, (inp j).size ≠ 0 → k ≠ ik j)
    (hb : HoldsS q m p.toNat b)
    (hc : Cleared m p.toNat 0 st'.mem) {o : Operand} (oo : Op n' o)
    (eo : evalOperand st' o = .ptr p) :
    Geo.OK ⟨A, inp, R, st'.mem, lentLay k p.toNat b.size, ik, ip, q⟩ ∧
    SRel ⟨A, inp, R, st'.mem, lentLay k p.toNat b.size, ik, ip, q⟩ (pushPtr pm 0 o) vm n' st'
      { s with bufs := s.bufs.put 0 b, ok := s.ok && decide (b.size < 2 ^ 63) } := by
  have lay : ∀ {c r}, lentLay k p.toNat b.size c = some r →
      c = 0 ∧ b.size ≠ 0 ∧ r = ⟨k, p.toNat, b.size⟩ := fun {c r} h => by
    unfold lentLay at h
    split at h
    · rename_i e; exact ⟨e.1, e.2, (Option.some.inj h).symm⟩
    · cases h
  have wf : WF st'.mem := ⟨fun k hk => hG.wf.sane k (hc.allocs ▸ hk), hc.allocs ▸ hG.wf.apart⟩
  have same : ∀ a, st'.mem.readByte a = m.readByte a := fun a => hc.other a (by omega)
  refine ⟨⟨wf, fun h => ?_, fun h h' _ => ?_, fun {j} hj => ?_⟩, ?_⟩
  · obtain ⟨_, h0, rfl⟩ := lay h
    obtain ⟨h1, h2, h3, h4, _⟩ := hk h0
    exact ⟨hc.allocs ▸ h1, h2, h3, h4⟩
  · rw [(lay h).1, (lay h').1]
  · obtain ⟨h1, _, h3, h4, h5, h6⟩ := hG.inp hj
    refine ⟨hc.allocs ▸ h1, fun c r h => ?_, h3, h4, fun i hi => (same _).trans (h5 i hi), h6⟩
    obtain ⟨_, h0, rfl⟩ := lay h
    exact (hk h0).2.2.2.2 j hj
  · refine ⟨hs.vb.mono hn, hs.vr.frame hs.vb hf, fun {c r} h => ?_, fun hj => ?_, ?_⟩
    · obtain ⟨rfl, _, rfl⟩ := lay h
      refine ⟨oo, eo.trans ?_⟩
      rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
    · exact ⟨Nat.lt_of_lt_of_le (hs.ib hj).1 hn,
        ((Op.reg _ (hs.ib hj).1).eval hf).trans (hs.ib hj).2⟩
    · refine ⟨rfl, fun {c r} h => ?_, fun {c} h => ?_, fun _ _ _ _ _ => rfl, ?_⟩
      · obtain ⟨rfl, _, rfl⟩ := lay h
        simp only [Bufs.get_put_same]
        exact ⟨Nat.le_refl _, hz, hb.frame fun i _ => same _⟩
      · by_cases e : c = 0
        · subst e
          simp only [Bufs.get_put_same]
          apply Decidable.byContradiction; intro h0
          have h' : lentLay k p.toNat b.size 0 = none := h
          rw [lentLay, ite_eq_left ⟨rfl, h0⟩] at h'; cases h'
        · simp only [Bufs.get_put_ne _ _ e]
          exact hs.mi.none rfl
      · exact A.room_cells (hm ▸ hs.mi.room) hc.allocs hc.next

theorem lower_soft_runs (q : Option ByteArray) (A : Allocator) (k : K) {xs : List Arg} {vals : List LLVMVal} {m : ByteMem}
    (hm : WF m) (ha : ArgsRep m k.params xs vals) {b : ByteArray} (hb : (k.runOn xs b).ok = true)
    (hr : A.Room (k.runOn xs b).used m) {st : ExecState} (hst : st.mem = m) (ho : k.out.isInto = true)
    {p : BitVec 64} (hl : HandedS q m xs vals p b) (hpl : k.body.check = true)
    (hq : q = none ∨ k.body.inputsOnly = true) :
    ∃ st' m', bindArgs st (lower k).params (vals ++ [.ptr p, .bits .i64 0]) = some st' ∧
      FillsS q m (k.denoteOn xs b) p m' ∧
      Runs A.oracle (lower k) (retT k) (lowerItems k).items st' 0 (.returned (some (.ptr p)) m') := by
  obtain ⟨name, params, body, out⟩ := k
  cases out with
  | word w e => cases ho
  | buf size => cases ho
  | into size =>
  obtain ⟨st0, ik, ip, h1, hG, hs, hip⟩ := enter_ok hm ha hr hst
  let vm0 : VMap := paramVars 0 params fun v => v.1.zeroOp
  let n0 := 2 * params.length
  let k : K := ⟨name, params, body, .into size⟩
  let st1 := bindReg st0 (rn n0) (.ptr p)
  let st2 := bindReg st1 (rn (n0 + 1)) (.bits .i64 0)
  have f2 : Frame n0 st0 st2 := Frame.trans (.bind st0 _ (Nat.le_refl _))
    (.bind st1 _ (Nat.le_succ _)) (Nat.le_refl _)
  have e2 : evalOperand st2 (reg n0) = .ptr p :=
    (eval_reg_bind_ne st1 _ (by omega)).trans (eval_reg_bind _ _ _)
  have hm0 : st0.mem = m := by
    obtain ⟨st', h, h', _⟩ := bind_ok ha (j := 0) (st := st) (zero_bound _) (zero_rel st)
    obtain rfl := Option.some.inj (h.symm.trans h1)
    exact h'.trans hst
  let s1 := k.startOn xs b
  have hlat := exec_later (inputBuf xs) body s1
  have hok : (body.exec (inputBuf xs) s1).ok = true := hb
  have huse : (body.exec (inputBuf xs) s1).used ≤ (k.runOn xs b).used := Nat.le_refl _
  have hz63 : b.size < 2 ^ 63 := of_decide_eq_true (Bool.and_eq_true_iff.mp (hlat.1 hok)).2
  have zn : (BitVec.ofNat 64 b.size).toNat = b.size := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  obtain ⟨hold, hl⟩ := hl
  obtain ⟨kb, hkb⟩ : ∃ kb : AllocBlock, b.size ≠ 0 → kb ∈ m.allocs ∧ kb.writable = true ∧
      kb.base ≤ p.toNat ∧ p.toNat + b.size ≤ kb.base + kb.size ∧
      ∀ q ∈ inputPtrs xs vals, ¬ In q.toNat kb := by
    by_cases h0 : b.size = 0
    · exact ⟨⟨0, 0, 1, false⟩, fun h => absurd h0 h⟩
    · obtain ⟨kb, h⟩ := hl h0
      exact ⟨kb, fun _ => h⟩
  let pm := pushPtr (fun _ => .constNull) 0 (reg n0)
  let c := lowerS body pm vm0 (n0 + 6) 4 3
  have hitems : (lowerItems k).items =
      clearItems (reg n0) (reg (n0 + 1)) (n0 + 2) ++ (c.items ++ []) := by
    rw [List.append_nil]; rfl
  have sb := lowerS_static body (pm := pm) (n := n0 + 6) (vm := vm0) 4 3 (hs.vb.mono (Nat.le_add_right _ 6))
  have here := here_lower k (l' := (lowerS body pm vm0 (n0 + 6) 4 3).l) (by
    rw [hitems, labs_append, List.append_nil]
    show Fresh 1 (lowerS body pm vm0 (n0 + 6) 4 3).l (bn 1 :: bn 2 :: bn 3 :: labs c.items)
    have h4 : 4 ≤ (lowerS body pm vm0 (n0 + 6) 4 3).l := sb.hl
    exact ((sb.fresh.cons (i := 3) (m := 3) (.inl (by omega)) (by omega) (by omega) (by omega)
      (Nat.le_refl _)).cons (i := 2) (m := 2) (.inl (by omega)) (by omega) (by omega) (by omega)
      (Nat.le_refl _)).cons (i := 1) (m := 1) (.inl (by omega)) (by omega) (by omega) (by omega)
      (Nat.le_refl _))
  rw [hitems] at here
  obtain ⟨st3, f3, hc, run3⟩ := clear_ok (A := A) (p := p) (z := 0) (st0 := st2) (n := n0 + 2)
    (.reg n0 (by omega)) (.reg (n0 + 1) (by omega)) e2 (eval_reg_bind _ _ _) (by decide)
    (fun h0 => absurd rfl h0) (fun m' h a h2 h3 => by
      have h3 : a.toNat < p.toNat + 0 := h3
      omega) here
  have hc : Cleared m p.toNat 0 st3.mem := by rw [← hm0]; exact hc
  obtain ⟨hG', hs3⟩ := hand_enter hG (n' := n0 + 6) hs hm0 (f2.trans f3 (by omega))
    (by omega : n0 ≤ n0 + 6) (k := kb) hz63 (fun h0 => by
      obtain ⟨g1, g2, g3, g4, g5⟩ := hkb h0
      refine ⟨g1, g2, g3, g4, fun j hj e => ?_⟩
      obtain ⟨_, _, i3, i4, _⟩ := hG.inp hj
      have hj : (inputBuf xs j).size ≠ 0 := hj
      have i4 : (ip j).toNat + (inputBuf xs j).size ≤ (ik j).base + (ik j).size := i4
      have i3 : (ik j).base ≤ (ip j).toNat := i3
      exact g5 _ (hip j hj) (e ▸ ⟨i3, by omega⟩)) hold hc
    (o := reg n0) (.reg n0 (by omega))
    (((Op.reg (n := n0 + 2) n0 (by omega)).eval f3).trans e2)
  obtain ⟨st4, hs4, f4, run4⟩ := lowerS_ok body hpl hG' hq hs3 (by omega : 3 < 4) hok huse here.right
  have op : Op (n0 + 6) (reg n0) := .reg n0 (by omega)
  have e4 : evalOperand st4 (reg n0) = .ptr p :=
    (op.eval f4).trans (((Op.reg (n := n0 + 2) n0 (by omega)).eval f3).trans e2)
  have hret : Runs A.oracle (lower k) (retT k) (lowerItems k).items st2 0
      (.returned (some (evalOperand st4 (reg n0))) st4.mem) := by
    rw [hitems]
    exact run3 _ (run4 _ (.ret op.typedPtr))
  rw [e4] at hret
  refine ⟨st2, st4.mem, ?_, ?_, hret⟩
  · show bindArgs st (lowerParams 0 params ++ _) _ = _
    rw [bindArgs_append h1]; rfl
  · refine ⟨hs4.mi.allocs.trans hc.allocs, fun k' hk' a ha hn => ?_, ?_⟩
    · refine (hs4.mi.kept k' (hc.allocs ▸ hk') a ha fun c r h => ?_).trans (hc.other a (by omega))
      have h : lentLay kb p.toNat b.size c = some r := h
      unfold lentLay at h
      split at h
      · obtain rfl := Option.some.inj h
        rw [K.denoteOn_size] at hn; exact hn
      · cases h
    · by_cases h0 : b.size = 0
      · intro i hi
        rw [K.denoteOn_size] at hi
        omega
      · exact (hs4.mi.priv (b := 0) (k := ⟨kb, p.toNat, b.size⟩) (ite_eq_left ⟨rfl, h0⟩)).2.2

theorem lower_on_runs (A : Allocator) (k : K) {xs : List Arg} {vals : List LLVMVal} {m : ByteMem}
    (hm : WF m) (ha : ArgsRep m k.params xs vals) {b : ByteArray} (hb : (k.runOn xs b).ok = true)
    (hr : A.Room (k.runOn xs b).used m) {st : ExecState} (hst : st.mem = m) (ho : k.out.isInto = true)
    {p : BitVec 64} (hl : Handed m xs vals p b) (hpl : k.body.check = true) :
    ∃ st' m', bindArgs st (lower k).params (vals ++ [.ptr p, .bits .i64 0]) = some st' ∧
      Fills m (.buf (k.denoteOn xs b)) p (BitVec.ofNat 64 b.size) m' ∧
      Runs A.oracle (lower k) (retT k) (lowerItems k).items st' 0 (.returned (some (.ptr p)) m') := by
  obtain ⟨st', m', h1, ⟨h2, h3, h4⟩, h5⟩ :=
    lower_soft_runs none A k hm ha hb hr hst ho ⟨hl.1.soft, hl.2⟩ hpl (.inl rfl)
  have hz : b.size < 2 ^ 63 := of_decide_eq_true (Bool.and_eq_true_iff.mp
    ((exec_later (inputBuf xs) k.body (k.startOn xs b)).1 hb)).2
  have zn : (BitVec.ofNat 64 b.size).toNat = b.size := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  refine ⟨st', m', h1, ⟨h2, fun k' hk' a ha hn => h3 k' hk' a ha ?_, _, rfl, ?_, h4.hard rfl⟩, h5⟩
  · rw [K.denoteOn_size, ← zn]; exact hn
  · rw [zn]; exact K.denoteOn_size k xs b

/-- **Correctness of the consuming mode.** The buffer at `p` holds `b`. A call of `lower k` with `p` and
the clear extent 0 returns `p`, leaves there what `k` makes of `b`, and changes nothing else: no block is
left over, and all other live bytes are as before. -/
theorem lower_on_correct (A : Allocator) (k : K) (M : LLVMModule) (hc : k.check = true)
    (hM : Hosts M k) {xs : List Arg} {vals : List LLVMVal} (st : ExecState) (hm : WF st.mem)
    (ha : ArgsRep st.mem k.params xs vals) {b : ByteArray} (hb : (k.runOn xs b).ok = true)
    (hr : A.Room (k.runOn xs b).used st.mem) (ho : k.out.isInto = true) {p : BitVec 64}
    (hl : Handed st.mem xs vals p b) :
    ∃ F m', Fills st.mem (.buf (k.denoteOn xs b)) p (BitVec.ofNat 64 b.size) m' ∧ ∀ f, F ≤ f → ∀ dst,
      runCallWith M f st (some dst) .ccc k.out.ty k.name (vals ++ [.ptr p, .bits .i64 0]) A.oracle =
        .inr (bindReg { st with mem := m' } dst (.ptr p)) := by
  obtain ⟨st', m', h1, h2, h3⟩ := lower_on_runs A k hm ha hb hr
    (st := { mem := st.mem, globals := st.globals }) rfl ho hl (K.check_body hc)
  obtain ⟨F, h⟩ := Runs.call hc hM h1 h3
  exact ⟨F, m', h2, h⟩

/-- `n` bytes `c`. -/
def fillB (n : Nat) (c : UInt8) : ByteArray := ⟨Array.replicate n c⟩

theorem fillB_size (n : Nat) (c : UInt8) : (fillB n c).size = n := Array.size_replicate

theorem getB_fillB {n i : Nat} (c : UInt8) (hi : i < n) : getB (fillB n c) i = c := by
  have h : i < (fillB n c).size := by rw [fillB_size]; exact hi
  rw [getB, dite_eq_left h]
  exact Array.getElem_replicate h

/-- **A result buffer of unknown content.** The caller lends `z` bytes at `p`, and nothing is known about what they
hold: they may even be undefined. The clear extent is 0, so nothing is cleared. `k` never reads the buffer
(`inputsOnly`). Suppose that for every start content the run is in order and the bytes `i` with `D i` end as `r i`.
Then a call returns `p`, those bytes are defined and are `r i`, and nothing outside the buffer has changed. The
theorem says nothing about the other bytes. -/
theorem lower_any_correct (A : Allocator) (k : K) (M : LLVMModule) (hc : k.check = true)
    (hM : Hosts M k) {xs : List Arg} {vals : List LLVMVal} (st : ExecState) (hm : WF st.mem)
    (ha : ArgsRep st.mem k.params xs vals) (ho : k.out.isInto = true) (hi : k.body.inputsOnly = true)
    {p : BitVec 64} {z : Nat} (D : Nat → Prop) (r : Nat → UInt8)
    (hl : z ≠ 0 → ∃ k ∈ st.mem.allocs, k.writable = true ∧ k.base ≤ p.toNat ∧
      p.toNat + z ≤ k.base + k.size ∧ ∀ q ∈ inputPtrs xs vals, ¬ In q.toNat k)
    (h : ∀ q : ByteArray, q.size = z → (k.runOn xs q).ok = true ∧ A.Room (k.runOn xs q).used st.mem ∧
      ∀ i, i < z → D i → getB (k.denoteOn xs q) i = r i) :
    ∃ F m', m'.allocs = st.mem.allocs ∧
      (∀ k ∈ st.mem.allocs, ∀ a, In a k → ¬ (p.toNat ≤ a ∧ a < p.toNat + z) →
        m'.readByte a = st.mem.readByte a) ∧
      (∀ i, i < z → D i → m'.readByte (p.toNat + i) = .init (r i).toBitVec) ∧ ∀ f, F ≤ f → ∀ dst,
      runCallWith M f st (some dst) .ccc k.out.ty k.name (vals ++ [.ptr p, .bits .i64 0]) A.oracle =
        .inr (bindReg { st with mem := m' } dst (.ptr p)) := by
  have run : ∀ q : ByteArray, q.size = z → ∃ F m', FillsS (some q) st.mem (k.denoteOn xs q) p m' ∧
      ∀ f, F ≤ f → ∀ dst,
        runCallWith M f st (some dst) .ccc k.out.ty k.name (vals ++ [.ptr p, .bits .i64 0]) A.oracle =
          .inr (bindReg { st with mem := m' } dst (.ptr p)) := by
    intro q hq
    obtain ⟨h1, h2, _⟩ := h q hq
    obtain ⟨st', m', g1, g2, g3⟩ := lower_soft_runs (some q) A k hm ha h1 h2
      (st := { mem := st.mem, globals := st.globals }) rfl ho
      ⟨fun i _ => .inr ⟨q, rfl, rfl⟩, by rw [hq]; exact hl⟩ (K.check_body hc) (.inr hi)
    obtain ⟨F, g⟩ := Runs.call hc hM g1 g3
    exact ⟨F, m', g2, g⟩
  obtain ⟨F, m', ⟨h1, h2, _⟩, h4⟩ := run (fillB z 0) (fillB_size z 0)
  rw [K.denoteOn_size, fillB_size] at h2
  refine ⟨F, m', h1, h2, fun i hz hd => ?_, h4⟩
  -- the run does not depend on the content we imagine, so imagine one that differs from the result here
  obtain ⟨F', m2, ⟨_, _, g3⟩, g4⟩ := run (fillB z (r i + 1)) (fillB_size z _)
  have e := (h4 (max F F') (Nat.le_max_left ..) "").symm.trans (g4 (max F F') (Nat.le_max_right ..) "")
  have e : m' = m2 := congrArg ExecState.mem (Sum.inr.inj e)
  subst e
  have ri := (h _ (fillB_size z (r i + 1))).2.2 i hz hd
  rcases g3 i (by rw [K.denoteOn_size, fillB_size]; exact hz) with g | ⟨d, g, g'⟩
  · rw [g, ri]
  · obtain rfl := Option.some.inj g
    rw [ri, getB_fillB _ hz] at g'
    have g' := congrArg UInt8.toNat g'
    rw [UInt8.toNat_add] at g'
    have := (r i).toNat_lt
    have : (1 : UInt8).toNat = 1 := rfl
    omega

end LeanNative.Loop
