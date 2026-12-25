import LeanNative.Proofs.Par.LL.SeqFn

/-!
# The worker of an accepted module computes the value of its chunk
-/

set_option autoImplicit false

namespace ThreadRules.LL

open LeanNative.IR LeanNative.IR.LNIR0 LeanNative.Backend.TargetIR LeanNative.Backend.LLVMAst LeanNative.Backend.LLVMLower
open LeanNative.Proofs.Lowering.LowerSim LeanNative.Proofs.Lowering
open LeanNative.Replace (K Exp lower)

/-- One underscore only. -/
theorem varReg_us (v u : Nat) : (varReg v u).toList.count '_' = 1 := by
  rw [varReg_toList]
  have h : ∀ n, (natDigits n).count '_' = 0 := fun n => List.count_eq_zero.mpr (natDigits_no_us n)
  simp [List.count_append, h]

theorem varReg_ne_p (v u v' u' : Nat) : varReg v u ≠ varReg v' u' ++ "_p" := by
  intro h
  have := congrArg (fun s : String => s.toList.count '_') h
  simp only [String.toList_append, List.count_append, varReg_us] at this
  exact absurd this (by decide)

theorem p_inj {v u v' u' : Nat} (h : varReg v u ++ "_p" = varReg v' u' ++ "_p") : varReg v u = varReg v' u' := by
  have := congrArg String.toList h
  simp only [String.toList_append] at this
  exact String.toList_injective (List.append_cancel_right this)

theorem lookup_extern (st : LowerState) (s : String) (x : VarId) : (st.needExtern s).lookupVar? x = st.lookupVar? x := by
  unfold LowerState.needExtern; split <;> rfl

theorem Fresh.extern {st : LowerState} (h : Fresh st) (s : String) : Fresh (st.needExtern s) := by
  unfold LowerState.needExtern
  split
  · exact h
  · exact ⟨h.jps, h.act, h.blocks, h.blk, h.uid, h.arm, h.watch, h.fast⟩

theorem tmp_extern (st : LowerState) (s : String) : (st.needExtern s).nextTmp = st.nextTmp ∧ (st.needExtern s).nextJpUid = st.nextJpUid := by
  unfold LowerState.needExtern; split <;> exact ⟨rfl, rfl⟩

def getSym : String := "lean_native_rt_ctor_get_uint64"

/-- The read of one argument word, as the code generator emits it. -/
def getAt (r : RegName) (x : RegName) (n : Nat) : LLVMInstr :=
  .call (some r) (.int .i64) getSym [(.ptr 0, .reg x), (.int .i32, .constInt .i32 (BitVec.ofNat 32 n))]

/-- The state after that read. -/
def got (st : LowerState) (j : VarId) : LowerState :=
  ({ st with nextTmp := st.nextTmp + 1 }.needExtern getSym).bindVar j i64 (.reg (varReg j st.nextTmp))

theorem get_op {st : LowerState} {a j : VarId} {x : RegName} {n : Nat} (h : st.lookupVar? a = some (.obj, .reg x)) (hn : n < 2 ^ 31) :
    lowerPrimOp st j i64 (.projScalar n .i64) [a] = some ([getAt (varReg j st.nextTmp) x n], got st j) := by
  have : ¬ 2 ^ 31 ≤ n := by omega
  simp [lowerPrimOp, h, this, ctorGetScalarShim?, emitRtCall, LowerState.freshVarReg, getAt, got, getSym]
  first | done | decide | rfl

theorem got_look (st : LowerState) (j x : VarId) :
    (got st j).lookupVar? x = if x = j then some (i64, .reg (varReg j st.nextTmp)) else st.lookupVar? x := by
  unfold got
  rw [lookupVar_bindVar, lookup_extern]; rfl

theorem got_tmp (st : LowerState) (j : VarId) : (got st j).nextTmp = st.nextTmp + 1 :=
  (tmp_extern { st with nextTmp := st.nextTmp + 1 } getSym).1

theorem got_fresh {st : LowerState} (h : Fresh st) (j : VarId) : Fresh (got st j) := by
  have := Fresh.extern (st := { st with nextTmp := st.nextTmp + 1 }) ⟨h.jps, h.act, h.blocks, h.blk, h.uid, h.arm, h.watch, h.fast⟩ getSym
  exact ⟨this.jps, this.act, this.blocks, this.blk, this.uid, this.arm, this.watch, this.fast⟩

theorem loadArg_get (r x : RegName) {n : Nat} (h : n % 8 = 0) (h' : n < 32) :
    loadArg (getAt r x n) = [at_ (r ++ "_p") x (8 + n), .load r false w64 (.reg (r ++ "_p")) 8] := by
  have e : (BitVec.ofNat 32 n).toNat = n := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  show (if (BitVec.ofNat 32 n).toNat % 8 = 0 ∧ (BitVec.ofNat 32 n).toNat < 32 then
      [at_ (r ++ "_p") x (8 + (BitVec.ofNat 32 n).toNat), .load r false w64 (.reg (r ++ "_p")) 8] else []) = _
  rw [e, ite_eq_left ⟨h, h'⟩]

theorem loadArg_id {is : List LLVMInstr} (h : ∀ i ∈ is, isCall i = false) : is.flatMap loadArg = is := by
  induction is with
  | nil => rfl
  | cons i is ih =>
    rw [List.flatMap_cons, ih fun j hj => h j (List.mem_cons_of_mem _ hj)]
    have := h i List.mem_cons_self
    have : loadArg i = [i] := by cases i <;> first | rfl | cases this
    rw [this]; rfl

/-- One load of the worker. -/
theorem get_steps {M : LLVMModule} {O : Oracle} {st : ExecState} {k : AllocBlock} {r x : RegName} {n : Nat} {v : LLVMVal}
    (hx : evalOperand st (.reg x) = .ptr (BitVec.ofNat 64 k.base)) (hm : Heap st.mem) (hk : k ∈ st.mem.allocs) (h8 : k.base % 8 = 0)
    (hs : 32 ≤ k.size) (h : n % 8 = 0) (h' : n < 24) (hv : word st.mem (k.base + (8 + n)) = v) :
    Steps M O st (loadArg (getAt r x n)) (bindReg (bindReg st (r ++ "_p") (.ptr (BitVec.ofNat 64 (k.base + (8 + n))))) r v) := by
  rw [loadArg_get r x h (by omega), ← hv]
  exact Steps.cons (fun rc => step_at rc hx (by omega))
    (Steps.one fun rc => load8 rc r (st := bindReg st _ _) hm (eval_bind ..) (by omega) hk (by omega) (by omega))

theorem eval_ne {σ : ExecState} {r r' : RegName} {v : LLVMVal} (h : r' ≠ r) :
    evalOperand (bindReg σ r v) (.reg r') = evalOperand σ (.reg r') := by
  simp only [evalOperand, lookup_bind_ne σ v h]

theorem sumChunk_wf {e : Exp} (h : ownE e = true) : (chunkK (.sum e)).wf = true := by
  have : (shift e).wf three true true = true := by
    unfold ownE at h
    induction e with
    | acc => rfl
    | lit => exact h
    | idx => rfl
    | param p => match p, h with
      | 0, _ => rfl
      | p + 1, h => simp [Exp.wf] at h
    | size p => match p, h with
      | 0, h => simp [Exp.wf] at h
      | p + 1, h => simp [Exp.wf] at h
    | read p j => match p, h with
      | 0, h => simp [Exp.wf] at h
      | p + 1, h => simp [Exp.wf] at h
    | bin op a b iha ihb => simp only [shift, Exp.wf, Bool.and_eq_true] at h ⊢; exact ⟨iha h.1, ihb h.2⟩
    | ite c a b t e iha ihb iht ihe =>
      simp only [shift, Exp.wf, Bool.and_eq_true] at h ⊢; exact ⟨⟨⟨iha h.1.1.1, ihb h.1.1.2⟩, iht h.1.2⟩, ihe h.2⟩
  simp only [K.wf, chunkK, Exp.wf, Plan.step, Plan.extra, shift, List.append_nil, this]; rfl

theorem worker_gives {ll : LLVMModule} {f : String} {e : Exp} {sigs exts : Sigs} {g0 g : LLVMFn} {xs : List String} (he : ownE e = true)
    (hf : ll.fns.find? (·.name == workerName f) = some g)
    (h : lowerDeclToFn sigs (loopWorker (workerName f) (chunkK (.sum e))) (externSigs := exts) = some (g0, xs)) (hp : pureWorker (onBlocks readOp g0) = some g)
    (O : Oracle) (gl : List (GlobalSym × BitVec 64)) {μ : ByteMem} {k : AllocBlock} (hm : Heap μ) (hk : k ∈ μ.allocs)
    (h8 : k.base % 8 = 0) (hs : 32 ≤ k.size) {n w j : BitVec 64} (w0 : word μ (k.base + 8) = .bits .i64 n)
    (w1 : word μ (k.base + 16) = .bits .i64 w) (w2 : word μ (k.base + 24) = .bits .i64 j) :
    Gives ll O gl w64 (workerName f) [.ptr (BitVec.ofNat 64 k.base)] μ
      (.bits .i64 ((chunkK (.sum e)).run [.u64 (UInt64.ofBitVec n), .u64 (UInt64.ofBitVec w), .u64 (UInt64.ofBitVec j)]).toBitVec) μ := by
  obtain ⟨a, ha, hd⟩ : ∃ a : Nat, (∀ i, i < 3 → a ≠ i) ∧ loopWorker (workerName f) (chunkK (.sum e)) =
      { name := workerName f, params := [{ id := a, ty := .obj, borrow := true }], retTy := i64,
        body := .letOp 0 i64 (.projScalar 0 .i64) [a] <| .letOp 1 i64 (.projScalar 8 .i64) [a] <|
          .letOp 2 i64 (.projScalar 16 .i64) [a] (chunkK (.sum e)).body } :=
    ⟨_, fun i hi => Nat.ne_of_gt (Nat.lt_of_lt_of_le hi (Nat.le_add_right _ _)), rfl⟩
  rw [hd] at h
  let p : LNIR0.Param := { id := a, ty := .obj, borrow := true }
  let x := varReg a 0
  obtain ⟨s1, s2, bs, h1, h2, h3, e'⟩ := lower_one (p := p) rfl rfl h
  have hw := sumChunk_wf he
  let t0 := start sigs exts p
  let t1 := got t0 0
  let t2 := got t1 1
  let t3 := got t2 2
  have l0 : t0.lookupVar? a = some (.obj, .reg x) := (look_start sigs exts p).look
  have l1 : t1.lookupVar? a = some (.obj, .reg x) := by rw [got_look, ite_eq_right (ha 0 (by decide))]; exact l0
  have l2 : t2.lookupVar? a = some (.obj, .reg x) := by rw [got_look, ite_eq_right (ha 1 (by decide))]; exact l1
  have n1 : t1.nextTmp = 2 := got_tmp _ _
  have n2 : t2.nextTmp = 3 := (got_tmp _ _).trans (congrArg (· + 1) n1)
  have n3 : t3.nextTmp = 4 := (got_tmp _ _).trans (congrArg (· + 1) n2)
  have c0 := cfg_letOp (get_op (j := 0) (n := 0) l0 (by decide))
  have c1 := cfg_letOp (get_op (j := 1) (n := 8) l1 (by decide))
  have c2 := cfg_letOp (get_op (j := 2) (n := 16) l2 (by decide))
  let pre : List LLVMInstr := [getAt (varReg 0 1) x 0, getAt (varReg 1 2) x 8, getAt (varReg 2 3) x 16]
  replace h1 : lowerCodeCFG (.int .i64) (4096 - 1 - 1 - 1) "entry" [] pre t3 (chunkK (.sum e)).body = some s1 := by
    rw [← h1]
    show _ = lowerCodeCFG _ _ _ _ _ t0 (.letOp 0 i64 (.projScalar 0 .i64) [a] <| .letOp 1 i64 (.projScalar 8 .i64) [a] <|
      .letOp 2 i64 (.projScalar 16 .i64) [a] (chunkK (.sum e)).body)
    rw [c0, c1, c2, n1, n2]
    rfl
  have L0 : Look t3 i64 0 (.reg (varReg 0 1)) :=
    ⟨by rw [got_look, ite_eq_right (by decide), got_look, ite_eq_right (by decide), got_look, ite_eq_left rfl]; rfl,
      .inl ⟨_, rfl, .inl (.inl ⟨0, 1, by rw [n3]; decide, rfl⟩)⟩⟩
  have L1 : Look t3 i64 1 (.reg (varReg 1 2)) :=
    ⟨by rw [got_look, ite_eq_right (by decide), got_look, ite_eq_left rfl, n1], .inl ⟨_, rfl, .inl (.inl ⟨1, 2, by rw [n3]; decide, rfl⟩)⟩⟩
  have L2 : Look t3 i64 2 (.reg (varReg 2 3)) :=
    ⟨by rw [got_look, ite_eq_left rfl, n2], .inl ⟨_, rfl, .inl (.inl ⟨2, 3, by rw [n3]; decide, rfl⟩)⟩⟩
  obtain ⟨hl, P, rfl, q1, q2, q3, R⟩ := loop_code (k := chunkK (.sum e)) (by simp [chunkK, three, Plan.extra]) hw (by simp [chunkK, three, Plan.extra])
    (got_fresh (got_fresh (got_fresh (fresh_start sigs exts p) 0) 1) 2)
    (by intro q hq
        match q, hq with
        | 0, _ => exact ⟨_, L0⟩
        | 1, _ => exact ⟨_, L1⟩
        | 2, _ => exact ⟨_, L2⟩) h1 h2 h3
  rw [hl, applyLatchMarks_nil] at e'
  let pre' := pre.flatMap loadArg
  have hg : g = { g0 with blocks := blocksOf P pre' } := by
    simp only [pureWorker, Option.bind_eq_bind, Option.bind_eq_some_iff] at hp
    obtain ⟨_, -, hp⟩ := hp
    cases hp
    have q : onBlocks readOp g0 = g0 := by
      refine onBlocks_id fun b hb => ?_
      rw [e'] at hb
      simp only [blocksOf, List.mem_cons, List.not_mem_nil, or_false] at hb
      rcases hb with rfl | rfl | rfl | rfl <;> first
        | rfl
        | (rw [List.flatMap_append, readOp_id q1]; rfl)
        | exact readOp_id q2
        | exact readOp_id q3
    rw [q, e']
    simp only [onBlocks, blocksOf, List.map_cons, List.map_nil, List.flatMap_append, loadArg_id q1, loadArg_id q2, loadArg_id q3]
    rfl
  have hgn : g.name = workerName f := by rw [hg, e']
  intro st dst e1 e2
  subst e1
  let s : ExecState := bindReg { mem := st.mem, globals := st.globals } x (.ptr (BitVec.ofNat 64 k.base))
  let σ1 := bindReg (bindReg s (varReg 0 1 ++ "_p") (.ptr (BitVec.ofNat 64 (k.base + (8 + 0))))) (varReg 0 1) (.bits .i64 n)
  let σ2 := bindReg (bindReg σ1 (varReg 1 2 ++ "_p") (.ptr (BitVec.ofNat 64 (k.base + (8 + 8))))) (varReg 1 2) (.bits .i64 w)
  let σ3 := bindReg (bindReg σ2 (varReg 2 3 ++ "_p") (.ptr (BitVec.ofNat 64 (k.base + (8 + 16))))) (varReg 2 3) (.bits .i64 j)
  have nx : ∀ i u, 0 < u → x ≠ varReg i u := fun i u hu e => absurd (varReg_inj e).2 (Nat.ne_of_lt hu)
  have x0 : evalOperand s (.reg x) = .ptr (BitVec.ofNat 64 k.base) := eval_bind ..
  have x1 : evalOperand σ1 (.reg x) = .ptr (BitVec.ofNat 64 k.base) := by
    rw [eval_ne (nx _ _ (by decide)), eval_ne (varReg_ne_p _ _ _ _)]; exact x0
  have x2 : evalOperand σ2 (.reg x) = .ptr (BitVec.ofNat 64 k.base) := by
    rw [eval_ne (nx _ _ (by decide)), eval_ne (varReg_ne_p _ _ _ _)]; exact x1
  have S : Steps ll O s pre' σ3 := by
    have ep : pre' = loadArg (getAt (varReg 0 1) x 0) ++ (loadArg (getAt (varReg 1 2) x 8) ++ (loadArg (getAt (varReg 2 3) x 16) ++ [])) := by
      simp only [pre', pre, List.flatMap_cons, List.flatMap_nil]
    rw [ep]
    exact (get_steps (st := s) (n := 0) x0 hm hk h8 hs (by decide) (by decide) w0).append
      ((get_steps (st := σ1) (n := 8) x1 hm hk h8 hs (by decide) (by decide) w1).append
        ((get_steps (st := σ2) (n := 16) x2 hm hk h8 hs (by decide) (by decide) w2).append (.nil _)))
  have nv : ∀ {i u i' u' : Nat}, u ≠ u' → varReg i u ≠ varReg i' u' := fun hu e => hu (varReg_inj e).2
  have v0 : evalOperand σ3 (.reg (varReg 0 1)) = .bits .i64 n := by
    rw [eval_ne (nv (by decide)), eval_ne (varReg_ne_p _ _ _ _), eval_ne (nv (by decide)), eval_ne (varReg_ne_p _ _ _ _)]; exact eval_bind ..
  have v1 : evalOperand σ3 (.reg (varReg 1 2)) = .bits .i64 w := by
    rw [eval_ne (nv (by decide)), eval_ne (varReg_ne_p _ _ _ _)]; exact eval_bind ..
  have is : ∀ {i : VarId} {o : Operand} {v : BitVec 64}, Look t3 i64 i o → evalOperand σ3 o = .bits .i64 v → Is t3 σ3 i (UInt64.ofBitVec v) := by
    intro i o v l hv o' l'
    have e := l'.look
    rw [l.look] at e
    cases e
    exact hv
  obtain ⟨Good, R⟩ := R [.u64 (UInt64.ofBitVec n), .u64 (UInt64.ofBitVec w), .u64 (UInt64.ofBitVec j)] σ3 (by
    intro q hq
    match q, hq with
    | 0, _ => exact is L0 v0
    | 1, _ => exact is L1 v1
    | 2, _ => exact is L2 (eval_bind ..))
  have hb : g.blocks = blocksOf P pre' := by rw [hg]
  have E := loop_ends (M := ll) (O := O) hw hb S R
  rw [← hgn] at hf ⊢
  exact Calls.fn (s := s) (hgn ▸ worker_ni f) hf (by rw [hg, e']) (by rw [hb]; rfl) (by rw [hg, e']; rfl) E

end ThreadRules.LL
