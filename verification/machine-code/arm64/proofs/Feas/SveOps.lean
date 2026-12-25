import Feas.Lanes
import Feas.Words

/-! One lemma per SVE instruction of the compaction loop: its lane-level meaning over a list, for any vector length. -/

set_option linter.unusedSimpArgs false
set_option linter.deprecated false

namespace Feas
open Arm64 AsmCore Arm64.Sve Arm64.Sve.Arith

/-- A `u32` list element, `0` past the end (what a zeroing load or a compacted register shows). -/
abbrev elt (xs : List (BitVec 32)) (j : Nat) : BitVec 64 := ((xs[j]?).getD 0#32).zeroExtend 64

theorem elt_and (xs : List (BitVec 32)) (j : Nat) : elt xs j &&& 0xffffffff#64 = elt xs j := zext_and _

/-- `xs` sits at `p` as little-endian `u32`s and is readable. -/
def Words (m : Mem) (p : BitVec 64) (xs : List (BitVec 32)) : Prop :=
  ∀ (j : Nat) (x : BitVec 32), xs[j]? = some x →
    m.canRead (p + BitVec.ofNat 64 (4 * j)) 4 = true ∧ m.read32 (p + BitVec.ofNat 64 (4 * j)) = x

section
variable (s : St)

theorem x_dup : execInstPure (.sve (.dupGpr .S32 3#5 3#5)) s =
    (s.writeZReg 3#5 (replicateLane 32 (lanesS s.sve) (s.regs.regs 3#5))).advancePC := rfl

theorem x_while : execInstPure (.sve (.whileCmp .S32 .lo true 4#5 2#5 0#4)) s =
    ((s.setPState (predTestPState s.sve.pMask
        (evalWhileBits .S32 .lo (s.regs.regs 4#5) (s.regs.regs 2#5) (lanesS s.sve)) (lanesS s.sve) 4)).writePReg 0#4
      (evalWhileBits .S32 .lo (s.regs.regs 4#5) (s.regs.regs 2#5) (lanesS s.sve))).advancePC := rfl

theorem x_incp : execInstPure (.sve (.incDecPScalar .S32 .wrap false false 1#4 5#5)) s =
    { s with regs := s.regs.write 5#5 (s.regs.regs 5#5 + BitVec.ofNat 64 (countActivePred (s.readPReg 1#4) (lanesS s.sve) 4)),
             pc := s.pc + 4#64 } := rfl

theorem x_incw : execInstPure (.sve (.incDecScalar .S32 .wrap false false 4#5 31#5 0#4)) s =
    { s with regs := s.regs.write 4#5 (s.regs.regs 4#5 + BitVec.ofNat 64 (lanesS s.sve * 1)), pc := s.pc + 4#64 } := rfl

theorem x_bEQ (o : BitVec 64) : execInstPure (.bCond .EQ o) s =
    { s with pc := if s.pstate.z then s.pc + o else s.pc + 4#64 } := by
  by_cases h : s.pstate.z <;> simp [execInstPure, ConditionHolds, h, CpuState.setPC, CpuState.advancePC]

theorem x_bNE (o : BitVec 64) : execInstPure (.bCond .NE o) s =
    { s with pc := if s.pstate.z then s.pc + 4#64 else s.pc + o } := by
  by_cases h : s.pstate.z <;> simp [execInstPure, ConditionHolds, h, CpuState.setPC, CpuState.advancePC]
end

theorem dup_lane (n : Nat) (hn : n ≤ 64) (val : BitVec 64) (e : Nat) (he : e < n) :
    lane (replicateLane 32 n val) e = (val.setWidth 32).zeroExtend 64 := by
  have key : val &&& laneMask64 32 = (val.setWidth 32).zeroExtend 64 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    rw [show laneMask64 32 = 0xffffffff#64 from allOnes32, BitVec.getLsbD_and, getLsbD_m32]
    simp only [BitVec.zeroExtend, BitVec.getLsbD_setWidth]
    by_cases h : i < 32 <;> simp [h, hi]
  have := foldNat_ind (fun i z => ∀ j, j < i → lane z j = (val.setWidth 32).zeroExtend 64)
    (fun e acc => setZLane64 acc e 32 (val &&& laneMask64 32)) n 0#2048 (fun j hj => by omega) (by
      intro i z hi ih j hj
      rw [lane_set _ _ _ _ (by omega)]
      by_cases h : j = i
      · rw [if_pos h, key, zext_and]
      · rw [if_neg h]; exact ih j (by omega))
  exact this e he

/-- `ld1w {z0.s}, p0/z`: active lanes hold the next elements, the others zero; no fault. -/
theorem x_ld1 (s : St) (src : BitVec 64) (xs : List (BitVec 32)) (i : Nat)
    (h1 : s.regs.regs 1#5 = src) (h4 : s.regs.regs 4#5 = BitVec.ofNat 64 i)
    (hw : Words s.mem src xs) (hp : ∀ e, e < lanesS s.sve → act (s.readPReg 0#4) e = decide (i + e < xs.length)) :
    ∃ v, execInstPure (.sve (.ld1Reg .normal .S32 .S32 false 0#3 1#5 4#5 0#5)) s = (s.writeZReg 0#5 v).advancePC ∧
      ∀ e, e < lanesS s.sve → lane v e = elt xs (i + e) := by
  have hL := lanesS_le s.sve
  have go : ∀ rem e acc, e + rem = lanesS s.sve →
      (∀ j, j < 64 → lane acc j = if j < e then elt xs (i + j) else 0#64) →
      ∃ v, execLd1Normal.go .S32 .S32 false s (s.readPReg 0#4) 4#64 rem e (src + BitVec.ofNat 64 (4 * (i + e))) acc = some v ∧
        ∀ j, j < lanesS s.sve → lane v j = elt xs (i + j) := by
    intro rem; induction rem with
    | zero =>
      intro e acc h ha
      exact ⟨acc, rfl, fun j hj => by rw [ha j (by omega), if_pos (by omega)]⟩
    | succ k ih =>
      intro e acc h ha
      have hadd : src + BitVec.ofNat 64 (4 * (i + e)) + 4#64 = src + BitVec.ofNat 64 (4 * (i + (e + 1))) :=
        add_ofNat src (4 * (i + e)) 4
      have hpe : activePredElem (s.readPReg 0#4) e SveElemSize.S32.bytes = decide (i + e < xs.length) := hp e (by omega)
      simp only [execLd1Normal.go, hpe, hadd]
      by_cases hlt : i + e < xs.length
      · obtain ⟨hr, hv⟩ := hw (i + e) xs[i + e] (List.getElem?_eq_getElem hlt)
        have hr' : s.mem.canRead (src + BitVec.ofNat 64 (4 * (i + e))) SveElemSize.S32.bytes = true := hr
        have hx : readMemElem s.mem .S32 false (src + BitVec.ofNat 64 (4 * (i + e))) = elt xs (i + e) := by
          show BitVec.zeroExtend 64 (s.mem.read32 _) = _
          rw [hv, elt, List.getElem?_eq_getElem hlt]; rfl
        simp only [hlt, decide_true, if_true, hr', Bool.not_true, Bool.false_eq_true, if_false, hx]
        refine ih (e + 1) _ (by omega) fun j hj => ?_
        rw [show SveElemSize.S32.bits = 32 from rfl, lane_set _ _ _ _ hj, elt_and]
        by_cases hje : j = e
        · rw [if_pos hje, hje, if_pos (by omega)]
        · rw [if_neg hje, ha j hj]
          by_cases hl : j < e
          · rw [if_pos hl, if_pos (by omega)]
          · rw [if_neg hl, if_neg (by omega)]
      · simp only [hlt, decide_false, Bool.false_eq_true, if_false]
        refine ih (e + 1) _ (by omega) fun j hj => ?_
        rw [ha j hj]
        by_cases hje : j = e
        · rw [if_neg (by omega), if_pos (by omega), elt, List.getElem?_eq_none (by omega)]; rfl
        · by_cases hl : j < e
          · rw [if_pos hl, if_pos (by omega)]
          · rw [if_neg hl, if_neg (by omega)]
  obtain ⟨v, hv, hl⟩ := go (lanesS s.sve) 0 0#2048 (by omega) (fun j hj => by rw [lane_zero, if_neg (by omega)])
  refine ⟨v, ?_, hl⟩
  have haddr : s.regs.regs 1#5 + s.regs.regs 4#5 <<< 2 = src + BitVec.ofNat 64 (4 * (i + 0)) := by
    rw [h1, h4]; congr 1; apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]; omega
  show (match execLd1Normal.go .S32 .S32 false s (s.readPReg 0#4) 4#64 (lanesS s.sve) 0
      (s.regs.regs 1#5 + s.regs.regs 4#5 <<< 2) 0#2048 with
    | none => s.setStatus (.Exception "permission fault")
    | some res => (s.writeZReg 0#5 res).advancePC) = _
  rw [haddr, hv]

/-- `cmphi p1.s, p0/z, z0.s, z3.s`. -/
theorem x_cmphi (s : St) : ∃ c ps, execInstPure (.sve (.intCmpVec .S32 .hi 0#3 0#5 3#5 1#4)) s =
      ((s.writePReg 1#4 c).setPState ps).advancePC ∧
      ∀ e, e < lanesS s.sve → act c e =
        (act (s.readPReg 0#4) e && decide ((lane (s.readZReg 3#5) e).toNat < (lane (s.readZReg 0#5) e).toNat)) := by
  have hL := lanesS_le s.sve
  refine ⟨_, _, rfl, ?_⟩
  intro e he
  refine foldNat_ind (fun i c => ∀ j, j < i → act c j =
      (act (s.readPReg 0#4) j && decide ((lane (s.readZReg 3#5) j).toNat < (lane (s.readZReg 0#5) j).toNat)))
    _ (lanesS s.sve) 0#256 (fun j hj => by omega) ?_ e he
  intro i c hi ih j hj
  rw [show SveElemSize.S32.bytes = 4 from rfl, act_set _ _ _ _ (by omega)]
  by_cases h : j = i
  · subst h
    rw [if_pos rfl]
    have hu : ∀ z, laneUInt SveElemSize.S32.bits (getZLane64 z j SveElemSize.S32.bits) = (lane z j).toNat := by
      intro z; show (lane z j &&& laneMask64 32).toNat = _
      rw [show laneMask64 32 = 0xffffffff#64 from allOnes32, lane_and]
    simp only [show isUnsignedCmp .hi = true from rfl, if_true, hu, evalIntCmpCond]
    show (if act (s.readPReg 0#4) j = true then _ else false) = _
    cases act (s.readPReg 0#4) j <;> simp
  · rw [if_neg h]; exact ih j (by omega)

/-- Elements kept among the first `e` of the chunk starting at `i`. -/
abbrev kept (q : BitVec 32 → Bool) (xs : List (BitVec 32)) (i e : Nat) : List (BitVec 32) :=
  ((xs.drop i).take e).filter q

theorem kept_succ (q : BitVec 32 → Bool) (xs : List (BitVec 32)) (i e : Nat) :
    kept q xs i (e + 1) = kept q xs i e ++ ((xs[i + e]?).toList.filter q) := by
  simp only [kept, List.take_succ, List.filter_append, List.getElem?_drop]

theorem kept_len (q : BitVec 32 → Bool) (xs : List (BitVec 32)) (i e : Nat) : (kept q xs i e).length ≤ e := by
  refine Nat.le_trans (List.length_filter_le _ _) ?_
  simp only [List.length_take]; omega

/-- `compact z1.s, p1, z0.s`: the selected elements packed at the bottom in order, zero above. -/
theorem x_compact (s : St) (q : BitVec 32 → Bool) (xs : List (BitVec 32)) (i : Nat)
    (hz : ∀ e, e < lanesS s.sve → lane (s.readZReg 0#5) e = elt xs (i + e))
    (hp : ∀ e, e < lanesS s.sve → act (s.readPReg 1#4) e = (xs[i + e]?).any q) :
    ∃ v, execInstPure (.sve (.compact false 1#3 0#5 1#5)) s = (s.writeZReg 1#5 v).advancePC ∧
      ∀ j, j < 64 → lane v j = elt (kept q xs i (lanesS s.sve)) j := by
  have hL := lanesS_le s.sve
  refine ⟨_, rfl, ?_⟩
  refine (foldNat_ind (fun e (st : BitVec 2048 × Nat) => st.2 = (kept q xs i e).length ∧
      ∀ j, j < 64 → lane st.1 j = elt (kept q xs i e) j) _ (lanesS s.sve) (0#2048, 0) ?_ ?_).2
  · exact ⟨by simp [kept], fun j _ => by rw [lane_zero]; simp [elt, kept]⟩
  · rintro e ⟨acc, x⟩ he ⟨hx, hl⟩
    simp only at hx hl
    have hpe : activePredElem (s.readPReg (BitVec.zeroExtend 4 1#3)) e SveElemSize.S32.bytes = (xs[i + e]?).any q := hp e he
    have hze : getZLane64 (s.readZReg 0#5) e SveElemSize.S32.bits = elt xs (i + e) := hz e he
    have hb := kept_len q xs i e
    simp only [Bool.false_eq_true, if_false, hpe, hze, kept_succ]
    cases hy : xs[i + e]? with
    | none => simpa using ⟨hx, hl⟩
    | some y =>
      have hey : elt xs (i + e) = y.zeroExtend 64 := by simp [elt, hy]
      cases hq : q y with
      | false => simpa [hq] using ⟨hx, hl⟩
      | true =>
        simp only [Option.any_some, hq, if_true, Option.toList_some, List.filter_cons_of_pos, List.filter_nil]
        refine ⟨by simp [hx], fun j hj => ?_⟩
        rw [show SveElemSize.S32.bits = 32 from rfl, lane_set _ _ _ _ hj, elt_and, hey]
        by_cases hjx : j = x
        · rw [if_pos hjx, hjx, hx]; simp [elt]
        · rw [if_neg hjx, hl j hj]
          by_cases hlt : j < (kept q xs i e).length
          · simp only [elt, List.getElem?_append_left hlt]
          · simp only [elt]
            rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by simp only [List.length_append, List.length_singleton]; omega)]

/-- `incp x5, p1.s` adds the number of kept elements. -/
theorem count_kept (p : BitVec 256) (q : BitVec 32 → Bool) (xs : List (BitVec 32)) (i n : Nat)
    (hp : ∀ e, e < n → act p e = (xs[i + e]?).any q) : countActivePred p n 4 = (kept q xs i n).length := by
  refine countActive_eq p (fun e => (kept q xs i e).length) n (by simp [kept]) fun e he => ?_
  simp only [kept_succ, hp e he]
  cases xs[i + e]? with
  | none => simp
  | some y => cases hq : q y <;> simp [hq]

/-- `st1w {z1.s}, p0` with the first `k` lanes active: `k` consecutive words stored; no fault. -/
theorem x_st1 (s : St) (dst : BitVec 64) (c k : Nat) (f : Nat → BitVec 32) (hk : k ≤ lanesS s.sve)
    (h0 : s.regs.regs 0#5 = dst) (h5 : s.regs.regs 5#5 = BitVec.ofNat 64 c)
    (hp : ∀ e, e < lanesS s.sve → act (s.readPReg 0#4) e = decide (e < k))
    (hz : ∀ e, e < lanesS s.sve → lane (s.readZReg 1#5) e = (f e).zeroExtend 64)
    (hw : ∀ e, e < k → s.mem.canWrite (dst + BitVec.ofNat 64 (4 * c) + BitVec.ofNat 64 (4 * e)) 4 = true) :
    execInstPure (.sve (.st1Reg false .S32 .S32 0#3 0#5 5#5 1#5)) s =
      (s.setMem (wr s.mem (dst + BitVec.ofNat 64 (4 * c)) f k)).advancePC := by
  have go : ∀ rem e, e + rem = lanesS s.sve →
      execSt1.go .S32 .S32 (s.readPReg 0#4) (s.readZReg 1#5) 4#64 rem e
        (dst + BitVec.ofNat 64 (4 * c) + BitVec.ofNat 64 (4 * e)) (wr s.mem (dst + BitVec.ofNat 64 (4 * c)) f (min e k)) =
      some (wr s.mem (dst + BitVec.ofNat 64 (4 * c)) f k) := by
    intro rem; induction rem with
    | zero => intro e h; simp only [execSt1.go]; rw [Nat.min_eq_right (by omega)]
    | succ r ih =>
      intro e h
      have hadd : dst + BitVec.ofNat 64 (4 * c) + BitVec.ofNat 64 (4 * e) + 4#64 =
          dst + BitVec.ofNat 64 (4 * c) + BitVec.ofNat 64 (4 * (e + 1)) := add_ofNat _ (4 * e) 4
      have hpe : activePredElem (s.readPReg 0#4) e SveElemSize.S32.bytes = decide (e < k) := hp e (by omega)
      have hze : getZLane64 (s.readZReg 1#5) e SveElemSize.S32.bits = (f e).zeroExtend 64 := hz e (by omega)
      simp only [execSt1.go, hpe, hadd, hze]
      by_cases hlt : e < k
      · have hcw : (wr s.mem (dst + BitVec.ofNat 64 (4 * c)) f (min e k)).canWrite
            (dst + BitVec.ofNat 64 (4 * c) + BitVec.ofNat 64 (4 * e)) SveElemSize.S32.bytes = true := by
          have := hw e hlt
          rw [canWrite_iff] at this
          exact (canWrite_iff _ _ _).mpr fun i hi => by rw [wr_perm]; exact this i hi
        have hwe : ∀ (m : Mem) (a : BitVec 64), writeMemElem m .S32 a ((f e).zeroExtend 64) = Mem.write32 m a (f e) := by
          intro m a; show Mem.write32 m a (((f e).zeroExtend 64).truncate 32) = _
          congr 1; simp
        simp only [hlt, decide_true, if_true, hcw, Bool.not_true, Bool.false_eq_true, if_false, hwe]
        rw [← ih (e + 1) (by omega), Nat.min_eq_left (by omega : e ≤ k), Nat.min_eq_left (by omega : e + 1 ≤ k)]; rfl
      · simp only [hlt, decide_false, Bool.false_eq_true, if_false]
        rw [← ih (e + 1) (by omega), Nat.min_eq_right (by omega : k ≤ e), Nat.min_eq_right (by omega : k ≤ e + 1)]
  have haddr : s.regs.regs 0#5 + s.regs.regs 5#5 <<< 2 = dst + BitVec.ofNat 64 (4 * c) + BitVec.ofNat 64 (4 * 0) := by
    rw [h0, h5, add_ofNat]; congr 1; apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]; omega
  have hx : execInstPure (.sve (.st1Reg false .S32 .S32 0#3 0#5 5#5 1#5)) s =
      execSt1 .S32 .S32 0#3 1#5 (s.regs.regs 0#5 + s.regs.regs 5#5 <<< 2) s := rfl
  have := go (lanesS s.sve) 0 (by omega)
  rw [Nat.zero_min] at this
  have hg : execSt1.go .S32 .S32 (s.readPReg (BitVec.zeroExtend 4 0#3)) (s.readZReg 1#5)
      (BitVec.ofNat 64 SveElemSize.S32.bytes) (SveElemSize.S32.lanes s.sve.vlBytes) 0
      (dst + BitVec.ofNat 64 (4 * c) + BitVec.ofNat 64 (4 * 0)) s.mem =
      some (wr s.mem (dst + BitVec.ofNat 64 (4 * c)) f k) := this
  rw [hx, haddr]
  simp only [execSt1, hg]

end Feas
