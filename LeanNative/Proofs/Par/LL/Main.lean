import LeanNative.Proofs.Par.LL.ParentCollect
import LeanNative.Proofs.Par.LL.WorkerFn

/-!
# An accepted module: the parent function gives the value of the sequential function

`threads_ok` is about the module that `threadsOk` accepts, not about the code generator. Assumed:
`Names` (two facts `threadsOk` does not check), `Runtime` (the four functions of the runtime) and
`Threads` (`pthread_create` and `pthread_join`).
-/

set_option autoImplicit false

namespace ThreadRules.LL

open LeanNative.IR LeanNative.IR.LNIR0 LeanNative.Backend.TargetIR LeanNative.Backend.LLVMAst LeanNative.Backend.LLVMLower
open LeanNative.Proofs.Lowering.LowerSim LeanNative.Proofs.Lowering
open LeanNative.Replace (Exp)

/-- The value of chunk `j` of `W`. -/
def chunk (e : Exp) (n : BitVec 64) (W j : Nat) : BitVec 64 :=
  ((chunkK (.sum e)).run [.u64 (UInt64.ofBitVec n), .u64 (UInt64.ofNat W), .u64 (UInt64.ofNat j)]).toBitVec

/-- What `threadsOk` says, as far as it is needed here. -/
structure Accepted (ll : LLVMModule) (f : String) (e : Exp) (W minN : Nat) : Prop where
  own : ownE e = true
  plan : (Plan.sum e).ok = true
  pos : 0 < W
  ltW : W < 2 ^ 64
  ltN : minN < 2 ^ 64
  start : ll.fns.find? (fun g => g.name == startName f) = some (startFn f)
  spawn : ll.fns.find? (fun g => g.name == spawnName f) = some (spawnFn f)
  join : ll.fns.find? (fun g => g.name == joinName f) = some (joinFn f)
  create : ll.fns.find? (fun g => g.name == "pthread_create") = none
  wait : ll.fns.find? (fun g => g.name == "pthread_join") = none
  only : onlyJoins ll = true
  loads : ∃ g, ll.fns.find? (·.name == workerName f) = some g ∧ workerFnOk false g = true
  worker : ∃ sigs exts g0 g xs, ll.fns.find? (·.name == workerName f) = some g ∧
    lowerDeclToFn sigs (loopWorker (workerName f) (chunkK (.sum e))) (externSigs := exts) = some (g0, xs) ∧ pureWorker (onBlocks readOp g0) = some g
  seq : ∃ sigs exts g0 g xs, ll.fns.find? (·.name == seqName f) = some g ∧
    lowerDeclToFn sigs (LeanNative.Replace.lower (seqName f) (seqK (.sum e))) (externSigs := exts) = some (g0, xs) ∧ onBlocks readOp g0 = g
  parent : ll.fns.find? (·.name == f) =
    some { retTy := .int .i64, name := f, params := [{ ty := .int .i64, name := varReg 0 0 }], blocks := parentBlocks f W minN }

theorem extern_free {ll : LLVMModule} {x : LLVMExtern} {r : List String}
    (h : (ll.fns.map (·.name) ++ ll.externs.map (·.name) ++ r).Nodup) (hx : x ∈ ll.externs) :
    ll.fns.find? (fun g => g.name == x.name) = none := by
  rw [List.find?_eq_none]
  intro g hg e
  rw [List.append_assoc, List.nodup_append] at h
  exact h.2.2 g.name (List.mem_map_of_mem hg) x.name (List.mem_append.mpr (.inl (List.mem_map_of_mem hx))) (beq_iff_eq.mp e)

theorem accepted {m : Module} {ll : LLVMModule} {f : String} {e : Exp} {W minN : Nat}
    (h : threadsOk m ll f (.sum e) W minN = true) : Accepted ll f e W minN := by
  unfold threadsOk at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, h5⟩, h6⟩, h7⟩, -⟩, h8⟩ := h
  have h2 := of_decide_eq_true h2
  simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, beq_iff_eq] at h3
  obtain ⟨s1, s2, s3⟩ := h3
  have ext : ∀ x ∈ threadExterns, x ∈ ll.externs := fun x hx => by
    simpa using List.all_eq_true.mp h4 x hx
  have p : ownE e = true ∧ (Plan.sum e).ok = true ∧ 0 < W ∧ W < 2 ^ 64 ∧ minN < 2 ^ 64 := by
    simp only [parOk, Bool.and_eq_true, decide_eq_true_eq] at h1
    exact ⟨by have := h1.1.1.1.1.1.1.1; simp only [Plan.ok, Bool.and_eq_true] at this; exact this.1, h1.1.1.1.1.1.1.1, h1.1.1.1.1.1.2, h1.1.1.1.1.2, h1.1.1.1.2⟩
  refine ⟨p.1, p.2.1, p.2.2.1, p.2.2.2.1, p.2.2.2.2, s1, s2, s3, extern_free h2 (ext _ (List.mem_cons_self ..)),
    extern_free h2 (ext _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))), ?_, ?_, ?_, ?_, ?_⟩
  · rw [rtOk, Bool.and_eq_true, Bool.and_eq_true] at h8; exact h8.1.1
  · split at h5
    · rename_i g g0 xs e1 e2
      rw [Bool.and_eq_true] at h5
      exact ⟨g, e1, h5.1⟩
    · cases h5
  · split at h5
    · rename_i g g0 xs e1 e2
      rw [Bool.and_eq_true, beq_iff_eq] at h5
      exact ⟨_, _, g0, g, xs, e1, e2, h5.2⟩
    · cases h5
  · split at h6
    · rename_i g g0 xs e1 e2
      rw [Bool.and_eq_true, beq_iff_eq] at h6
      exact ⟨_, _, g0, g, xs, e1, e2, h6.1⟩
    · cases h6
  · split at h7
    · rename_i g g0 xs e1 e2
      rw [Bool.and_eq_true, beq_iff_eq] at h7
      obtain ⟨q, c⟩ := parent_code e2
      rw [q] at h7
      rw [e1, ← h7.1]
      exact congrArg some c
    · cases h7

/-- The instructions that the worker may have: no call and no `alloca`. -/
theorem worker_quiet {a : String} {is : List LLVMInstr} {ps : List String} (h : (is.foldlM (wordInstr a false) ps).isSome = true) :
    ∀ i ∈ is, ∃ ps ps', wordInstr a false ps i = some ps' := by
  induction is generalizing ps with
  | nil => exact fun _ h => nomatch h
  | cons i is ih =>
    intro j hj
    rw [List.foldlM_cons] at h
    cases e : wordInstr a false ps i with
    | none => rw [e] at h; cases h
    | some ps' =>
      rw [e] at h
      rcases List.mem_cons.mp hj with rfl | hj
      · exact ⟨_, _, e⟩
      · exact ih h j hj

theorem Accepted.plain {ll : LLVMModule} {f : String} {e : Exp} {W minN : Nat} (h : Accepted ll f e W minN) :
    Plain ll (startName f) := by
  refine ⟨h.only, ?_⟩
  obtain ⟨g, h1, h2⟩ := h.loads
  have : shallow ll 2 (workerName f) = true := by
    simp only [shallow, h1, List.all_eq_true]
    intro b hb i hi
    unfold workerFnOk at h2
    split at h2
    · simp only [Bool.and_eq_true, List.all_eq_true] at h2
      obtain ⟨p, p', hp⟩ := worker_quiet (h2.2 b hb).1.1.1 i hi
      cases i <;> first | rfl | (simp [wordInstr] at hp; done)
    · cases h2
  simp only [shallow, h.start]
  simpa [startFn, shallow] using this

theorem seq_ok {m : Module} {ll : LLVMModule} {f : String} {e : Exp} {W minN : Nat}
    (h : threadsOk m ll f (.sum e) W minN = true) (O : Oracle) (gl : List (GlobalSym × BitVec 64)) (n : BitVec 64) (μ : ByteMem) :
    Gives ll O gl w64 (seqName f) [.bits .i64 n] μ (.bits .i64 (value e n)) μ := by
  obtain ⟨_, _, g0, g, xs, h1, h2, h3⟩ := (accepted h).seq
  have hi : Input Arrays.none (.sum e) (UInt64.ofBitVec n) [] [] := .sum e _
  exact seq_gives (accepted h).plan h1 h2 h3 (fun h => by simp [Plan.extra] at h) O gl (as := [n]) rfl (vs := [.u64 (UInt64.ofBitVec n)])
    ⟨fun q hq => by match q, hq with | 0, _ => rfl, fun q hq => by match q, hq with | 0, hq => simp [seqK] at hq⟩
    (seqK_runs (accepted h).plan hi).2

theorem step_less (rc : RunCall) {st : ExecState} {d r : RegName} {a b : BitVec 64} (h : evalOperand st (.reg r) = .bits .i64 a) :
    stepInstrBy rc st (.icmp d .ult (.int .i64) (.reg r) (.constInt .i64 b)) =
      .inr (bindReg st d (.bits .i1 (if a.toNat < b.toNat then 1#1 else 0#1))) := by
  have h2 : evalOperand st (.constInt .i64 b) = .bits .i64 b := rfl
  simp only [stepInstrBy, h, h2, ↓reduceDIte]
  have : icmpEval .ult .i64 a b = decide (a.toNat < b.toNat) := rfl
  show Sum.inr (bindReg st d (.bits .i1 (if icmpEval .ult .i64 a b = true then 1#1 else 0#1))) = _
  rw [this]; simp only [decide_eq_true_eq]

/-- **Main theorem.** `threadsOk` accepted the module; then every call of `f` returns the value of the
sequential loop, whichever starts are refused, and leaves the memory of the caller as it was. -/
theorem threads_ok {m : Module} {ll : LLVMModule} {f : String} {e : Exp} {W minN : Nat}
    (h : threadsOk m ll f (.sum e) W minN = true) (hn : Names ll f)
    {O : Oracle} (R : Runtime O) {gl : List (GlobalSym × BitVec 64)} {a : BitVec 64}
    (ha : gl.lookup (startName f) = some a) (T : Threads O R.Room rtNames ll gl (startName f) a)
    (n : BitVec 64) {μ : ByteMem} (hm : Heap μ) (hr : R.Room ((2 + T.cost) * W) μ) :
    ∃ μ', μ'.allocs = μ.allocs ∧ Keeps (fun _ => True) μ μ' ∧
      Gives ll O gl w64 f [.bits .i64 n] μ (.bits .i64 (value e n)) μ' := by
  have A := accepted h
  have hN : (BitVec.ofNat 64 minN).toNat = minN := ofNat_toNat A.ltN
  let fn : LLVMFn := { retTy := .int .i64, name := f, params := [{ ty := .int .i64, name := varReg 0 0 }], blocks := parentBlocks f W minN }
  let s0 : ExecState := bindReg { mem := μ, globals := gl } (varReg 0 0) (.bits .i64 n)
  have r0 : evalOperand s0 nReg = .bits .i64 n := upd_plain.new
  let s1 := bindReg s0 (tmpReg 1) (.bits .i1 (if n.toNat < (BitVec.ofNat 64 minN).toNat then 1#1 else 0#1))
  have u1 : Upd s0 s1 (tmpReg 1) _ := upd_plain
  have r1 : evalOperand s1 nReg = .bits .i64 n := (u1.other _ (varReg_ne_tmpReg _ _ _)).trans r0
  have S1 : Steps ll O s0 (firstB minN).body s1 := Steps.one fun rc => step_less rc r0
  -- it is enough to run the blocks
  suffices ∃ μ', μ'.allocs = μ.allocs ∧ Keeps (fun _ => True) μ μ' ∧
      Ends ll O fn s0 (firstB minN) (.returned (some (.bits .i64 (value e n))) μ') by
    obtain ⟨μ', h1, h2, h3⟩ := this
    refine ⟨μ', h1, h2, fun st dst e1 e2 => ?_⟩
    subst e1; subst e2
    exact Calls.fn (fn := fn) (s := s0) hn.intr A.parent rfl rfl rfl h3
  have e0 : ("entry" == blkLabel 0) = false := beq_eq_false_iff_ne.mpr (entry_ne 0)
  by_cases hlt : n.toNat < (BitVec.ofNat 64 minN).toNat
  · refine ⟨μ, rfl, fun _ _ _ _ _ => rfl, ?_⟩
    have fb : findBlock fn (blkLabel 0) = some (seqB f) := by
      show (parentBlocks f W minN).find? _ = _
      simp only [parentBlocks, firstB, seqB, List.find?_cons, e0, beq_self_eq_true]
    refine Ends.condBr (b := firstB minN) (x := 1#1) S1 (u1.new.trans (congrArg (LLVMVal.bits .i1) (ite_eq_left hlt))) rfl fb ?_
    let s2 : ExecState := { s1 with prevBlock := some "entry" }
    have r2 : evalOperand s2 nReg = .bits .i64 n := r1
    have hc := seq_ok h O gl n μ s2 (some (varReg 4 2)) rfl rfl
    refine Ends.term (Steps.call (vs := [.bits .i64 n]) (by rw [← r2]; rfl) hc) ⟨0, fun _ _ _ _ => ?_⟩
    show CalleeRes.returned (some (evalOperand (bindReg { s2 with mem := μ } (varReg 4 2) (.bits .i64 (value e n))) (.reg (varReg 4 2)))) μ = _
    rw [upd_bind.new]
  · have P : Par ll f gl a n (BitVec.ofNat 64 W) (chunk e n W) := by
      refine ⟨hn.rt, A.start, A.spawn, A.join, A.create, A.wait, A.plain, ha, ?_⟩
      obtain ⟨_, _, g0, g, xs, h1, h2, h3⟩ := A.worker
      intro O m k j hm hk h8 hs w0 w1 w2
      refine worker_gives A.plan h1 h2 h3 (fun h => by simp [Plan.extra] at h) O gl hm hk h8 hs (as := [n, BitVec.ofNat 64 W, BitVec.ofNat 64 j])
        (vs := [.u64 (UInt64.ofBitVec n), .u64 (UInt64.ofNat W), .u64 (UInt64.ofNat j)]) (fun q hq => ?_)
        ⟨fun q hq => ?_, fun q hq => ?_⟩ (LeanNative.Replace.K.runs_scalar (chunkK_wf A.plan) rfl)
      · match q, hq with
        | 0, _ => exact w0
        | 1, _ => exact w1
        | 2, _ => exact w2
      · match q, hq with
        | 0, _ | 1, _ | 2, _ => rfl
      · match q, hq with
        | 0, hq | 1, hq | 2, hq => simp [chunkK, three] at hq
    have H0 : Hp R T n (BitVec.ofNat 64 W) (chunk e n W) μ μ (blks [] ++ μ.allocs) [] [] (0 + (2 + T.cost) * W) :=
      ⟨hm, rfl, fun _ hk => hk, fun _ _ _ _ => rfl, fun _ hx => (by cases hx), fun _ hx => (by cases hx), T.none μ, by rw [Nat.zero_add]; exact hr⟩
    let s2 : ExecState := { s1 with prevBlock := some "entry" }
    obtain ⟨l, s3, t3, g3, l3, r3, h3⟩ := start_run P (r := 0) W 0 (st := s2) (l := []) rfl r1 rfl (fun _ hx => (by cases hx)) H0
    rw [Nat.zero_add] at l3
    obtain ⟨b, rest, μ', e1, e2, e3, e4, e5⟩ := collect_run P (fn := fn) W 0 (3 + 3 * W) (lbl := blkLabel 1) (phis := []) (o := .constInt .i64 0) (z := 0)
      (st := s2) l3 r3 g3 (.inl rfl) rfl h3 t3 (fun l hl => by
        have n0 : ("entry" == l) = false := by
          rw [beq_eq_false_iff_ne]
          rcases hl with ⟨q, -, rfl⟩ | ⟨q, -, rfl⟩
          · exact entry_ne _
          · exact entry_ne_jpLabel _
        have n1 : ∀ i, i < 2 → (blkLabel i == l) = false := by
          intro i hi
          rw [beq_eq_false_iff_ne]
          rcases hl with ⟨q, h1, rfl⟩ | ⟨q, -, rfl⟩
          · intro h; have := blkLabel_inj h; omega
          · exact blkLabel_ne_jpLabel _ _
        show (parentBlocks f W minN).find? _ = _
        simp only [parentBlocks, firstB, seqB, List.find?_cons, n0, n1 0 (by decide)]
        cases W <;> simp only [stage, testB, List.tail_cons, List.find?_cons, n1 1 (by decide)])
    refine ⟨μ', e3, e4, ?_⟩
    have fb : findBlock fn (blkLabel 1) = some b := by
      show (parentBlocks f W minN).find? _ = _
      have e0 : ("entry" == blkLabel 1) = false := beq_eq_false_iff_ne.mpr (entry_ne 1)
      have e7 : (blkLabel 0 == blkLabel 1) = false := beq_eq_false_iff_ne.mpr fun h => by have := blkLabel_inj h; omega
      simp only [parentBlocks, e1, firstB, seqB, List.find?_cons, e0, e7, e2, beq_self_eq_true]
    refine Ends.condBr (b := firstB minN) (x := 0#1) S1 (u1.new.trans (congrArg (LLVMVal.bits .i1) (ite_eq_right hlt))) rfl fb ?_
    have : value e n = sumFrom (chunk e n W) 0 W 0 := by
      have hi : Input Arrays.none (.sum e) (UInt64.ofBitVec n) [] [] := .sum e _
      unfold value seqVal sumFrom
      rw [← cuts_ok A.plan hi A.pos A.ltW, total, List.range_eq_range']
      exact (List.foldl_hom UInt64.toBitVec (init := (0 : UInt64)) fun _ _ => rfl).symm
    rw [this]
    exact e5

end ThreadRules.LL
