import LeanNative.Proofs.Par.LL.LoopCode
import LeanNative.Proofs.Par.LL.Calc
import LeanNative.Proofs.Par.LoopChunks

/-!
# Running the blocks of a word loop gives the value of the loop
-/

set_option autoImplicit false

namespace ThreadRules.LL

open LeanNative.Backend.TargetIR LeanNative.Backend.LLVMAst LeanNative.Backend.LLVMLower
open LeanNative.Proofs.Lowering.LowerSim (blkLabel_inj entry_ne entry_ne_jpLabel blkLabel_ne_jpLabel)
open LeanNative.Replace (K Exp)
open LeanNative.IR LeanNative.IR.LNIR0

variable {M : LLVMModule} {O : Oracle}

/-- The state after the phi nodes of `b`. -/
abbrev inside (st : ExecState) (b : LLVMBlock) : ExecState := commitPhis st (evalPhis st st.prevBlock b.phis)

theorem Ends.term {fn : LLVMFn} {st st' : ExecState} {b : LLVMBlock} {res : CalleeRes}
    (h : Steps M O (inside st b) b.body st')
    (ht : ∃ F, ∀ f k, F ≤ f → F ≤ k → stepTerm (RC M O f) fn k b.label b.term st' = res) : Ends M O fn st b res := by
  obtain ⟨F, h⟩ := h
  obtain ⟨F', h'⟩ := ht
  refine ⟨max F F' + 1, fun f k h1 h2 => ?_⟩
  obtain ⟨k, rfl⟩ : ∃ g, k = g + 1 := ⟨k - 1, by omega⟩
  rw [execBlock_eq (st' := st') (h f (by omega))]
  exact h' f k (by omega) (by omega)

theorem Ends.br {fn : LLVMFn} {st st' : ExecState} {b b' : LLVMBlock} {res : CalleeRes} {l : BlockLabel}
    (h : Steps M O (inside st b) b.body st') (ht : b.term = .br l) (hf : findBlock fn l = some b')
    (h' : Ends M O fn { st' with prevBlock := some b.label } b' res) : Ends M O fn st b res := by
  obtain ⟨F, h'⟩ := h'
  refine .term h ⟨F, fun f k h1 h2 => ?_⟩
  rw [ht]
  simp only [stepTerm, hf]
  exact h' f k h1 h2

theorem Ends.condBr {fn : LLVMFn} {st st' : ExecState} {b b' : LLVMBlock} {res : CalleeRes}
    {c : Operand} {x : BitVec 1} {t e : BlockLabel}
    (h : Steps M O (inside st b) b.body st') (hc : evalOperand st' c = .bits .i1 x)
    (ht : b.term = .condBr c t e) (hf : findBlock fn (if x == 1#1 then t else e) = some b')
    (h' : Ends M O fn { st' with prevBlock := some b.label } b' res) : Ends M O fn st b res := by
  obtain ⟨F, h'⟩ := h'
  refine .term h ⟨F, fun f k h1 h2 => ?_⟩
  rw [ht]
  simp only [stepTerm, hc]
  have go : ∀ o : Option LLVMBlock, o = some b' → (match o with
      | none => CalleeRes.ub "branch to missing block"
      | some next => execBlockBy (RC M O f) fn k { st' with prevBlock := some b.label } next) = res :=
    fun _ e => e ▸ h' f k h1 h2
  exact go _ hf

abbrev entryB (P : Pieces) (pre : List LLVMInstr) : LLVMBlock :=
  { label := "entry", phis := [], body := pre ++ P.pre, term := .br (jpLabel 0) }
abbrev headB (P : Pieces) : LLVMBlock :=
  { label := jpLabel 0,
    phis := [{ dst := P.iv, ty := .int .i64, incomings := [(P.zero, "entry"), (P.next, blkLabel 0)] },
      { dst := P.av, ty := .int .i64, incomings := [(P.init, "entry"), (P.acc, blkLabel 0)] }],
    body := [.icmp P.bit .ult (.int .i64) (.reg P.iv) P.count], term := .condBr (.reg P.bit) (blkLabel 0) (blkLabel 1) }
abbrev stepB (P : Pieces) : LLVMBlock := { label := blkLabel 0, phis := [], body := P.step, term := .br (jpLabel 0) }
abbrev finB (P : Pieces) : LLVMBlock :=
  { label := blkLabel 1, phis := [], body := P.fin, term := .ret (some (.int .i64, P.res)) }

/-- The accumulator before turn `j`. -/
def accAt (k : K) (vs : List LeanNative.Replace.Val) (j : Nat) : UInt64 :=
  j.fold (fun i _ a => k.step.eval vs (UInt64.ofNat i) a) (k.init.eval vs 0 0)

theorem loop_ends {fn : LLVMFn} {k : K} {vs : List LeanNative.Replace.Val} {P : Pieces} {σ σ0 : ExecState}
    {pre : List LLVMInstr} {Good : ExecState → Prop} (hw : k.wf = true)
    (hb : fn.blocks = blocksOf P pre) (hpre : Steps M O σ pre σ0) (R : Runs k vs P σ0 Good) (hk : k.Runs vs) :
    Ends M O fn σ (entryB P pre) (.returned (some (.bits .i64 (k.run vs).toBitVec)) σ0.mem) := by
  have w4 : k.result.wf k.params false true = true := by
    simp only [K.wf, Bool.and_eq_true] at hw; exact hw.2
  let N : UInt64 := k.count.eval vs 0 0
  have f0 : findBlock fn (jpLabel 0) = some (headB P) := by
    simp [findBlock, hb, blocksOf, (entry_ne_jpLabel 0)]
  have f1 : findBlock fn (blkLabel 0) = some (stepB P) := by
    simp [findBlock, hb, blocksOf, (entry_ne 0), (blkLabel_ne_jpLabel 0 0).symm]
  have f2 : findBlock fn (blkLabel 1) = some (finB P) := by
    have : ¬ blkLabel 0 = blkLabel 1 := fun e => absurd (blkLabel_inj e) (by decide)
    simp [findBlock, hb, blocksOf, (entry_ne 1), (blkLabel_ne_jpLabel 1 0).symm, this]
  have head : ∀ d j, j + d = N.toNat → ∀ τ, Good τ →
      evalPhis τ τ.prevBlock (headB P).phis =
        [(P.iv, .bits .i64 (UInt64.ofNat j).toBitVec), (P.av, .bits .i64 (accAt k vs j).toBitVec)] →
      Ends M O fn τ (headB P) (.returned (some (.bits .i64 (k.run vs).toBitVec)) σ0.mem) := by
    intro d
    induction d with
    | zero =>
      intro j hj τ G hp
      obtain ⟨σ2, q2, v2, -, last⟩ := R.turn τ (UInt64.ofNat j) (accAt k vs j) G ((runs_free vs (ui := false) (ua := true) (fun h => absurd h (by decide)) (fun _ => rfl) k.result w4).mp (hk.result _))
      obtain ⟨σ4, q4, m4, v4⟩ := last (some (jpLabel 0))
      have hlt : ¬ UInt64.ofNat j < N := by
        rw [UInt64.lt_iff_toNat_lt, show j = N.toNat by omega, UInt64.ofNat_toNat]; omega
      refine .condBr (st' := σ2) (x := BitVec.ofBool (decide (UInt64.ofNat j < N))) ?_ v2 rfl
        (b' := (finB P)) (by rw [decide_eq_false hlt]; exact f2) ?_
      · unfold inside; rw [hp]; exact .of_all q2
      · rw [← m4]
        refine .term (st' := σ4) (.of_all q4) ⟨0, fun f k' _ _ => ?_⟩
        show CalleeRes.returned (some (evalTypedOperand σ4 (.int .i64) P.res)) σ4.mem = _
        rw [v4, eval_free vs (i' := 0) (a' := accAt k vs j) (ui := false) (ua := true) (fun h => absurd h (by decide)) (fun _ => rfl) k.result w4]
        have : j = N.toNat := by omega
        subst this
        rfl
    | succ d ih =>
      intro j hj τ G hp
      obtain ⟨σ2, q2, v2, step, -⟩ := R.turn τ (UInt64.ofNat j) (accAt k vs j) G ((runs_free vs (ui := false) (ua := true) (fun h => absurd h (by decide)) (fun _ => rfl) k.result w4).mp (hk.result _))
      have hN := N.toNat_lt
      obtain ⟨σ3, q3, v3⟩ := step (hk.step j _ (by show j < N.toNat; omega)) (some (jpLabel 0))
      have hlt : UInt64.ofNat j < N := by
        rw [UInt64.lt_iff_toNat_lt, UInt64.toNat_ofNat_of_lt' (by simp only [UInt64.size]; omega)]; omega
      refine .condBr (st' := σ2) (x := BitVec.ofBool (decide (UInt64.ofNat j < N))) ?_ v2 rfl
        (b' := (stepB P)) (by rw [decide_eq_true hlt]; exact f1) ?_
      · unfold inside; rw [hp]; exact .of_all q2
      · refine .br (st' := σ3) (.of_all q3) rfl f0 ?_
        obtain ⟨g, e1, e2⟩ := v3 (some (blkLabel 0))
        refine ih (j + 1) (by omega) _ g ?_
        have ne : ("entry" == blkLabel 0) = false := beq_eq_false_iff_ne.mpr (entry_ne 0)
        have a1 : UInt64.ofNat (j + 1) = UInt64.ofNat j + 1 := by simp [UInt64.ofNat_add]
        have a2 : accAt k vs (j + 1) = k.step.eval vs (UInt64.ofNat j) (accAt k vs j) := by
          simp only [accAt, Nat.fold_succ]
        rw [a1, a2]
        simp only [evalPhis, List.map_cons, List.map_nil, resolvePhi,
          List.find?_cons, ne, beq_self_eq_true]
        exact congr (congrArg _ (congrArg _ e1)) (congrArg (fun v => [(P.av, v)]) e2)
  obtain ⟨σ', q, h⟩ := R.enter
  obtain ⟨g, e1, e2⟩ := h (some "entry")
  refine .br (st' := σ') ?_ rfl f0 (head N.toNat 0 (by omega) _ g ?_)
  · exact hpre.append (.of_all q)
  · simp only [evalPhis, List.map_cons, List.map_nil, resolvePhi,
      List.find?_cons, beq_self_eq_true]
    exact congr (congrArg _ (congrArg _ e1)) (congrArg (fun v => [(P.av, v)]) e2)

/-- The code of a loop, and its run: `loop_code` and `loop_ends`. `pre` is what comes before the loop, `pre'` the same
after later rewriting. -/
theorem loop_fn {st s1 s2 : LowerState} {k : K} (hps : ∀ x ∈ k.params, x = .u64 ∨ x = .bytes) (hw : k.wf = true)
    (h0 : 0 < k.params.length) (hf : Fresh st) (hs : .bytes ∈ k.params → Sig st) (hv : ∀ p, p < k.params.length → ∃ o, Look st i64 p o)
    {F B C : Nat} {pre : List LLVMInstr} {bs : List LLVMBlock}
    (h1 : lowerCodeCFG (.int .i64) F "entry" [] pre st k.body = some s1)
    (h2 : drainDeferredJPs (.int .i64) B C s1 = some s2) (h3 : attachJPPhis s2 = some bs) :
    latchPreds s2.allJps = [] ∧ ∃ P, bs = blocksOf P pre ∧ (∀ i ∈ P.low.pre, isCall i = false) ∧
      (∀ i ∈ P.low.step, isCall i = false) ∧ (∀ i ∈ P.low.fin, isCall i = false) ∧
      ∀ {fn : LLVMFn} {pre' : List LLVMInstr} {vs ws} {σ σ0 : ExecState}, fn.blocks = blocksOf P.low pre' → Steps M O σ pre' σ0 →
        (∀ p, p < k.params.length → Is st σ0 p (ws p)) → Fits k.params vs ws σ0.mem → k.Runs vs →
        Ends M O fn σ (entryB P.low pre') (.returned (some (.bits .i64 (k.run vs).toBitVec)) σ0.mem) := by
  obtain ⟨hl, P, e, q1, q2, q3, R⟩ := loop_code hps hw h0 hf hs hv h1 h2 h3
  refine ⟨hl, P, e, q1, q2, q3, fun hb hp hi hm hr => ?_⟩
  have hw' := hw
  simp only [K.wf, Bool.and_eq_true] at hw'
  have no : ∀ {x y : UInt64}, false = true → x = y := fun h => nomatch h
  obtain ⟨Good, R⟩ := R _ _ _ hi hm (fun i a => (runs_free _ no no _ hw'.1.1.1).mp hr.count) fun i a => (runs_free _ no no _ hw'.1.1.2).mp hr.init
  exact loop_ends hw hb hp R hr

end ThreadRules.LL
