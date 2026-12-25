import LeanNative.Proofs.Par.LL.SeqFn

/-!
# The worker of an accepted module computes the value of its chunk
-/

set_option autoImplicit false

namespace ThreadRules.LL

open LeanNative.IR LeanNative.IR.LNIR0 LeanNative.Backend.TargetIR LeanNative.Backend.LLVMAst LeanNative.Backend.LLVMLower
open LeanNative.Proofs.Lowering.LowerSim LeanNative.Proofs.Lowering
open LeanNative.Replace (K Exp Ty lower)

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
    (h : n % 8 = 0) (h' : 16 + n ≤ k.size) (h'' : n < 32) (hv : word st.mem (k.base + (8 + n)) = v) :
    Steps M O st (loadArg (getAt r x n)) (bindReg (bindReg st (r ++ "_p") (.ptr (BitVec.ofNat 64 (k.base + (8 + n))))) r v) := by
  rw [loadArg_get r x h (by omega), ← hv]
  exact Steps.cons (fun rc => step_at rc hx (by omega))
    (Steps.one fun rc => load8 rc r (st := bindReg st _ _) hm (eval_bind ..) (by omega) hk (by omega) (by omega))

theorem eval_ne {σ : ExecState} {r r' : RegName} {v : LLVMVal} (h : r' ≠ r) :
    evalOperand (bindReg σ r v) (.reg r') = evalOperand σ (.reg r') := by
  simp only [evalOperand, lookup_bind_ne σ v h]

/-! ## Loading the arguments -/

/-- The state of the code generator after loading `c` words into the variables from `i` on. -/
def gots (st : LowerState) : Nat → Nat → LowerState
  | _, 0 => st
  | i, c + 1 => gots (got st i) (i + 1) c

/-- Its code: the object is in the register `x`, the next register has number `t`. -/
def gets (x : RegName) : Nat → Nat → Nat → List LLVMInstr
  | _, _, 0 => []
  | i, t, c + 1 => getAt (varReg i t) x (8 * i) :: gets x (i + 1) (t + 1) c

theorem gots_fresh {st : LowerState} (h : Fresh st) : ∀ c i, Fresh (gots st i c)
  | 0, _ => h
  | c + 1, i => gots_fresh (got_fresh h i) c (i + 1)

theorem got_sig {st : LowerState} (h : Sig st) (j : VarId) : Sig (got st j) := by
  unfold got LowerState.needExtern
  split <;> exact ⟨h.loc, h.ext⟩

theorem gots_sig {st : LowerState} (h : Sig st) : ∀ c i, Sig (gots st i c)
  | 0, _ => h
  | c + 1, i => gots_sig (got_sig h i) c (i + 1)

theorem gots_tmp : ∀ (c i : Nat) (st : LowerState), (gots st i c).nextTmp = st.nextTmp + c
  | 0, _, _ => rfl
  | c + 1, i, st => by rw [gots, gots_tmp c, got_tmp]; omega

theorem gots_look : ∀ (c i : Nat) (st : LowerState) (q : Nat), (gots st i c).lookupVar? q =
    if i ≤ q ∧ q < i + c then some (i64, .reg (varReg q (st.nextTmp + (q - i)))) else st.lookupVar? q
  | 0, i, st, q => by rw [ite_eq_right (by omega)]; rfl
  | c + 1, i, st, q => by
    rw [gots, gots_look c, got_tmp]
    by_cases h : i + 1 ≤ q ∧ q < i + 1 + c
    · rw [ite_eq_left h, ite_eq_left (by omega), show st.nextTmp + 1 + (q - (i + 1)) = st.nextTmp + (q - i) by omega]
    · rw [ite_eq_right h, got_look]
      split
      · next e => subst e; rw [ite_eq_left (by omega), Nat.sub_self]; rfl
      · next e => rw [ite_eq_right (by have : ¬ q = i := e; omega)]

/-- Lowering the loads. -/
theorem loads_code {a : VarId} {x : RegName} {ty lbl phis} {k : Code} : ∀ (c i : Nat) {F acc} {st : LowerState}, i + c ≤ a → i + c < 2 ^ 27 →
    st.lookupVar? a = some (.obj, .reg x) →
    lowerCodeCFG ty F lbl phis acc st (loadWords a c i k) = lowerCodeCFG ty (F - c) lbl phis (acc ++ gets x i st.nextTmp c) (gots st i c) k
  | 0, i, F, acc, st, _, _, _ => by simp [loadWords, gets, gots]
  | c + 1, i, F, acc, st, h, hb, l => by
    rw [loadWords, cfg_letOp (get_op (j := i) (n := 8 * i) l (by omega)), loads_code c (i + 1) (by omega) (by omega)
      (by rw [got_look, ite_eq_right (Nat.ne_of_gt (Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (Nat.succ_pos c)) h))]; exact l), got_tmp]
    rw [gets, gots, List.append_assoc]
    congr 1
    omega

/-- Running them. The registers with smaller numbers keep their values. -/
theorem gets_steps {M : LLVMModule} {O : Oracle} {k : AllocBlock} {a : VarId} {w : Nat → BitVec 64} (h8 : k.base % 8 = 0) :
    ∀ (c i t : Nat) {st : ExecState}, 0 < t → evalOperand st (.reg (varReg a 0)) = .ptr (BitVec.ofNat 64 k.base) → Heap st.mem → k ∈ st.mem.allocs →
      16 + 8 * (i + c) ≤ k.size + 8 → i + c ≤ 4 → (∀ q, i ≤ q → q < i + c → word st.mem (k.base + (8 + 8 * q)) = .bits .i64 (w q)) →
      ∃ st', Steps M O st ((gets (varReg a 0) i t c).flatMap loadArg) st' ∧ st'.mem = st.mem ∧
        (∀ q, i ≤ q → q < i + c → evalOperand st' (.reg (varReg q (t + (q - i)))) = .bits .i64 (w q)) ∧
        ∀ v u, u < t → evalOperand st' (.reg (varReg v u)) = evalOperand st (.reg (varReg v u))
  | 0, i, t, st, _, _, _, _, _, _, _ => ⟨st, .nil st, rfl, fun q h1 h2 => absurd h2 (by omega), fun _ _ _ => rfl⟩
  | c + 1, i, t, st, ht, hx, hm, hk, hs, h4, hw => by
    let s1 := bindReg (bindReg st (varReg i t ++ "_p") (.ptr (BitVec.ofNat 64 (k.base + (8 + 8 * i))))) (varReg i t) (.bits .i64 (w i))
    have S : Steps M O st (loadArg (getAt (varReg i t) (varReg a 0) (8 * i))) s1 :=
      get_steps hx hm hk h8 (by omega) (by omega) (by omega) (hw i (Nat.le_refl _) (by omega))
    have keep : ∀ v u, u < t → evalOperand s1 (.reg (varReg v u)) = evalOperand st (.reg (varReg v u)) := fun v u hu => by
      rw [eval_ne fun e => absurd (varReg_inj e).2 (Nat.ne_of_lt hu), eval_ne (varReg_ne_p _ _ _ _)]
    obtain ⟨st', S', m', v', k'⟩ := gets_steps (M := M) (O := O) (w := w) h8 c (i + 1) (t + 1) (st := s1) (Nat.succ_pos _) ((keep a 0 ht).trans hx) hm hk (by omega) (by omega)
      fun q h1 h2 => hw q (by omega) (by omega)
    refine ⟨st', ?_, m', fun q h1 h2 => ?_, fun v u hu => (k' v u (by omega)).trans (keep v u hu)⟩
    · rw [gets, List.flatMap_cons]; exact S.append S'
    · by_cases e : q = i
      · subst e
        rw [Nat.sub_self]
        exact (k' q t (by omega)).trans (eval_bind ..)
      · have := v' q (by omega) (by omega)
        rwa [show t + 1 + (q - (i + 1)) = t + (q - i) by omega] at this

theorem chunkK_wf {p : Plan} (h : p.ok = true) : (chunkK p).wf = true := by
  obtain ⟨hw, hr⟩ := Plan.ok_step h
  -- the sizes do not matter here: any arguments with empty arrays do
  have s0 := (shift_runs (X := p.extra) (ex := []) (n := 0) (w := 0) (k := 0) (i := 0) (a := 0) (extra_ty p) (fun q _ => rfl) _ hw hr).1
  simp only [K.wf, chunkK, s0.1]; rfl

/-- The worker returns the value of its chunk. In memory are its arguments `as` and the arrays they point to. -/
theorem worker_gives {ll : LLVMModule} {f : String} {p : Plan} {sigs exts : Sigs} {g0 g : LLVMFn} {xs : List String} (hp : p.ok = true)
    (hf : ll.fns.find? (·.name == workerName f) = some g)
    (h : lowerDeclToFn sigs (loopWorker (workerName f) (chunkK p)) (externSigs := exts) = some (g0, xs)) (ho : pureWorker (onBlocks readOp g0) = some g)
    (hs : .bytes ∈ p.extra → SigsOk sigs exts)
    (O : Oracle) (gl : List (GlobalSym × BitVec 64)) {μ : ByteMem} {k : AllocBlock} (hm : Heap μ) (hk : k ∈ μ.allocs)
    (h8 : k.base % 8 = 0) (hz : 8 + 8 * (chunkK p).params.length ≤ k.size) {as : List (BitVec 64)}
    (hw : ∀ q, q < (chunkK p).params.length → word μ (k.base + (8 + 8 * q)) = .bits .i64 (as.getD q 0)) {vs : List LVal}
    (hv : Fits (chunkK p).params vs (wordsOf as) μ) (hr : (chunkK p).Runs vs) :
    Gives ll O gl w64 (workerName f) [.ptr (BitVec.ofNat 64 k.base)] μ (.bits .i64 ((chunkK p).run vs).toBitVec) μ := by
  let c := (chunkK p).params.length
  have hc : c ≤ 4 := by show (chunkK p).params.length ≤ 4; cases p <;> simp [chunkK, Plan.extra, three]
  have hc0 : 0 < c := by show 0 < (chunkK p).params.length; cases p <;> simp [chunkK, Plan.extra, three]
  let a := (chunkK p).params.length + (LeanNative.Replace.binders (chunkK p).body).1.length
  let q0 : LNIR0.Param := { id := a, ty := .obj, borrow := true }
  let x := varReg a 0
  have gc : guardedCountdown (loopWorker (workerName f) (chunkK p)).body = false := by
    show guardedCountdown (loadWords a c 0 (chunkK p).body) = false
    obtain ⟨c', e⟩ : ∃ c', c = c' + 1 := ⟨c - 1, by omega⟩
    rw [e]; rfl
  obtain ⟨s1, s2, bs, h1, h2, h3, e'⟩ := lower_one (p := q0) rfl gc h
  let t0 := start sigs exts q0
  let t1 := gots t0 0 c
  have l0 : t0.lookupVar? a = some (.obj, .reg x) := (look_start sigs exts q0).look
  replace h1 : lowerCodeCFG (.int .i64) (4096 - c) "entry" [] ([] ++ gets x 0 1 c) t1 (chunkK p).body = some s1 := by
    rw [← h1]
    exact (loads_code c 0 (by rw [Nat.zero_add]; exact Nat.le_add_right _ _) (by omega) l0).symm
  have L : ∀ q, q < c → Look t1 i64 q (.reg (varReg q (1 + q))) := fun q hq => by
    refine ⟨?_, .inl ⟨_, rfl, .inl (.inl ⟨q, 1 + q, ?_, rfl⟩)⟩⟩
    · rw [gots_look, ite_eq_left (by omega)]; rfl
    · rw [gots_tmp]; exact Nat.add_lt_add_left hq 1
  obtain ⟨hl, P, rfl, q1, q2, q3, R⟩ := loop_fn (M := ll) (O := O) (chunk_ps_ok p) (chunkK_wf hp) hc0
    (gots_fresh (fresh_start sigs exts q0) c 0) (fun m => gots_sig (by
      have m : .bytes ∈ p.extra := by simpa [chunkK, three] using m
      exact ⟨(hs m).1, (hs m).2⟩) c 0) (fun q hq => ⟨_, L q hq⟩) h1 h2 h3
  rw [hl, applyLatchMarks_nil] at e'
  let pre' := (gets x 0 1 c).flatMap loadArg
  have lg : ∀ c i t, LL.low (gets x i t c) = gets x i t c := by
    intro c
    induction c with
    | zero => intros; rfl
    | succ c ih => intro i t; simp only [gets, LL.low, List.flatMap_cons] at ih ⊢; rw [ih]; rfl
  have hg : g = { g0 with blocks := blocksOf P.low pre' } := by
    simp only [pureWorker, Option.bind_eq_bind, Option.bind_eq_some_iff] at ho
    obtain ⟨_, -, ho⟩ := ho
    cases ho
    rw [e']
    simp only [onBlocks]
    rw [blocks_low, List.nil_append, lg]
    simp only [blocksOf, List.map_cons, List.map_nil, List.flatMap_append, loadArg_id q1, loadArg_id q2, loadArg_id q3]
    rfl
  have hgn : g.name = workerName f := by rw [hg, e']; rfl
  intro st dst e1 e2
  subst e1
  let s : ExecState := bindReg { mem := st.mem, globals := st.globals } x (.ptr (BitVec.ofNat 64 k.base))
  obtain ⟨σ, S, mσ, v, -⟩ := gets_steps (M := ll) (O := O) (a := a) (w := fun q => as.getD q 0) h8 c 0 1 (st := s) Nat.one_pos (eval_bind ..) hm hk (by omega) (by omega)
    fun q _ hq => hw q (by omega)
  have E := R (fn := g) (pre' := pre') (σ := s) (σ0 := σ) (vs := vs) (ws := wordsOf as) (by rw [hg]) S (fun q hq o ho => by
    have e := ho.look
    rw [(L q hq).look] at e
    cases e
    exact v q (Nat.zero_le _) (by omega)) (by rw [mσ]; exact hv) hr
  rw [mσ] at E
  rw [← hgn] at hf ⊢
  exact Calls.fn (s := s) (hgn ▸ worker_ni f) hf (by rw [hg, e']) (by rw [hg]; rfl) (by rw [hg, e']; rfl) E

end ThreadRules.LL
