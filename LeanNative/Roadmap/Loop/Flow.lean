import LeanNative.Roadmap.Loop.ExprProof
import LeanNative.Roadmap.Loop.Alloc

/-! # Running a stream of items: blocks, jumps, phis -/

set_option linter.unusedSimpArgs false

namespace LeanNative.Loop

open LeanNative.Backend.TargetIR LeanNative.Backend.LLVMAst

/-- A call that is left to the oracle, as at the end of `runCallWith`. -/
def extCall (O : Oracle) (st : ExecState) (dst? : Option RegName) (retTy : LLVMType)
    (callee : GlobalSym) (args : List LLVMVal) : ExecOutcome ⊕ ExecState :=
  match O callee args st.mem with
  | some er =>
    let st' := { st with mem := er.mem }
    match dst? with
    | none => .inr st'
    | some dst =>
      match er.dst with
      | some v => .inr (bindReg st' dst v)
      | none => if retTy == .void then .inr st' else .inl (.ub "unmodeled external call")
  | none => .inl (.ub "unmodeled external call")

/-- The call handler sends `calloc` and `free` to the oracle. -/
def CallOk (O : Oracle) (rc : RunCall) : Prop :=
  ∀ st d cc ty g args, g = "calloc" ∨ g = "free" → rc.1 st d cc ty g args = extCall O st d ty g args

/-- The end of a block, as in `execBlockBy`. -/
def stepTerm (rc : RunCall) (fn : LLVMFn) (k : Nat) (cur : BlockLabel) (t : Terminator)
    (st' : ExecState) : CalleeRes :=
  match t with
  | .br lbl | .brNoUnroll lbl =>
    match findBlock fn lbl with
    | none => .ub "branch to missing block"
    | some next => execBlockBy rc fn k { st' with prevBlock := some cur } next
  | .condBr condOp tLbl eLbl =>
    match evalOperand st' condOp with
    | .poison => .ub "conditional branch on poison"
    | .bits .i1 c =>
      let lbl := if c == 1#1 then tLbl else eLbl
      match findBlock fn lbl with
      | none => .ub "branch to missing block"
      | some next => execBlockBy rc fn k { st' with prevBlock := some cur } next
    | _ => .ub "conditional branch on non-i1"
  | .switch w scrutOp defLbl cases =>
    match evalOperand st' scrutOp with
    | .poison => .ub "switch on poison"
    | .bits ws sv =>
      if h : ws = w then
        let key : BitVec w.bits := h ▸ sv
        let lbl := (cases.find? (fun pair => pair.fst == key)).map (·.snd) |>.getD defLbl
        match findBlock fn lbl with
        | none => .ub "switch to missing block"
        | some next => execBlockBy rc fn k { st' with prevBlock := some cur } next
      else .ub "switch width mismatch"
    | _ => .ub "switch on non-integer"
  | .ret none => .returned none st'.mem
  | .ret (some (ty, op)) => .returned (some (evalTypedOperand st' ty op)) st'.mem
  | .unreachable => .ub "unreachable"

/-- The state after the jump from block `cur` to a block with phis `ph`. -/
def jump (st : ExecState) (cur : Nat) (ph : List PhiNode) : ExecState :=
  let s : ExecState := { st with prevBlock := some (bn cur) }
  commitPhis s (evalPhis s s.prevBlock ph)

theorem execBlock_eq {rc : RunCall} {fn : LLVMFn} {k : Nat} {st st' : ExecState} {blk : LLVMBlock}
    (h : execInstrsBy rc (commitPhis st (evalPhis st st.prevBlock blk.phis)) blk.body = .inr st') :
    execBlockBy rc fn (k + 1) st blk = stepTerm rc fn k blk.label blk.term st' := by
  simp only [execBlockBy, h]
  cases blk.term <;> rfl

section

variable (O : Oracle) (fn : LLVMFn) (T : Terminator)

/-- With enough fuel, the items `r`, reached inside block `cur` in state `st`, end with `res`. -/
def Runs (r : List Item) (st : ExecState) (cur : Nat) (res : CalleeRes) : Prop :=
  ∃ f0, ∀ f, f0 ≤ f → ∀ rc, CallOk O rc → ∃ st',
    execInstrsBy rc st (split r T).1 = .inr st' ∧
    stepTerm rc fn f (bn cur) (split r T).2.1 st' = res

/-- Block `l` of `fn` has phis `ph` and goes on with `r`. -/
def Target (l : Nat) (ph : List PhiNode) (r : List Item) : Prop :=
  findBlock fn (bn l) = some ⟨bn l, ph, (split r T).1, (split r T).2.1⟩

/-- `r` is a suffix of a stream all of whose blocks are in `fn`. -/
def Here (r : List Item) : Prop :=
  ∀ pre t l ph r', r = pre ++ .blk t (bn l) ph :: r' → Target fn T l ph r'

variable {O fn T}

theorem Here.right {a r : List Item} (h : Here fn T (a ++ r)) : Here fn T r :=
  fun pre t l ph r' e => h (a ++ pre) t l ph r' (by rw [e, List.append_assoc])

theorem Here.tail {i : Item} {r : List Item} (h : Here fn T (i :: r)) : Here fn T r :=
  Here.right (a := [i]) h

theorem Here.head {t : Terminator} {l : Nat} {ph : List PhiNode} {r : List Item}
    (h : Here fn T (.blk t (bn l) ph :: r)) : Target fn T l ph r :=
  h [] t l ph r rfl

theorem Runs.ins {i : LLVMInstr} {r : List Item} {st st' : ExecState} {cur : Nat} {res : CalleeRes}
    (hs : ∀ rc, CallOk O rc → stepInstrBy rc st i = .inr st') (h : Runs O fn T r st' cur res) :
    Runs O fn T (.ins i :: r) st cur res := by
  obtain ⟨f0, h⟩ := h
  refine ⟨f0, fun f hf rc ok => ?_⟩
  obtain ⟨s, e, t⟩ := h f hf rc ok
  exact ⟨s, by simp only [split, execInstrsBy, hs rc ok, e], t⟩

theorem Runs.instrs {is : List LLVMInstr} {r : List Item} {st st' : ExecState} {cur : Nat}
    {res : CalleeRes} (hs : ∀ rc : RunCall, execInstrsBy rc st is = .inr st')
    (h : Runs O fn T r st' cur res) : Runs O fn T (is.map .ins ++ r) st cur res := by
  have key : ∀ is : List LLVMInstr, split (is.map .ins ++ r) T =
      (is ++ (split r T).1, (split r T).2.1, (split r T).2.2) := by
    intro is
    induction is with
    | nil => rfl
    | cons i is ih => simp only [List.map_cons, List.cons_append, split, ih]
  obtain ⟨f0, h⟩ := h
  refine ⟨f0, fun f hf rc ok => ?_⟩
  obtain ⟨s, e, t⟩ := h f hf rc ok
  refine ⟨s, ?_, by rw [key]; exact t⟩
  rw [key, execInstrs_append rc _ _ _ _ (hs rc), e]

theorem Runs.enter {l cur : Nat} {ph : List PhiNode} {r : List Item} {st : ExecState}
    {res : CalleeRes} (ht : Target fn T l ph r) (h : Runs O fn T r (jump st cur ph) l res) :
    ∃ f0, ∀ f, f0 ≤ f → ∀ rc, CallOk O rc → ∃ next, findBlock fn (bn l) = some next ∧
      execBlockBy rc fn f { st with prevBlock := some (bn cur) } next = res := by
  obtain ⟨f0, h⟩ := h
  refine ⟨f0 + 1, fun f hf rc ok => ⟨_, ht, ?_⟩⟩
  obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by omega⟩
  obtain ⟨s, e, t⟩ := h g (by omega) rc ok
  rw [execBlock_eq (st' := s) (by exact e)]
  exact t

theorem Runs.br {l cur : Nat} {ph ph' : List PhiNode} {r r' : List Item} {st : ExecState}
    {res : CalleeRes} {lb : BlockLabel} (ht : Target fn T l ph r)
    (h : Runs O fn T r (jump st cur ph) l res) :
    Runs O fn T (.blk (.br (bn l)) lb ph' :: r') st cur res := by
  obtain ⟨f0, h⟩ := Runs.enter ht h
  refine ⟨f0, fun f hf rc ok => ⟨st, rfl, ?_⟩⟩
  obtain ⟨next, e, x⟩ := h f hf rc ok
  simp only [split, stepTerm, e, x]

theorem Runs.condBr {l l' cur : Nat} {ph ph' : List PhiNode} {r r' : List Item} {st : ExecState}
    {res : CalleeRes} {lb : BlockLabel} {c : Operand} {t : BitVec 1}
    (hc : evalOperand st c = .bits .i1 t)
    (ht : Target fn T (if truth t then l else l') ph r)
    (h : Runs O fn T r (jump st cur ph) (if truth t then l else l') res) :
    Runs O fn T (.blk (.condBr c (bn l) (bn l')) lb ph' :: r') st cur res := by
  obtain ⟨f0, h⟩ := Runs.enter ht h
  refine ⟨f0, fun f hf rc ok => ⟨st, rfl, ?_⟩⟩
  obtain ⟨next, e, x⟩ := h f hf rc ok
  simp only [split, stepTerm, hc]
  rcases BitVec.eq_zero_or_eq_one t with rfl | rfl
  · change (match findBlock fn (bn l') with | none => _ | some next => _) = _
    rw [show findBlock fn (bn l') = some next from e]
    exact x
  · change (match findBlock fn (bn l) with | none => _ | some next => _) = _
    rw [show findBlock fn (bn l) = some next from e]
    exact x

end

/-! ## Phis -/

/-- The registers `n, n+1, ...` with the values `g v`. -/
def binds (g : Var → LLVMVal) : Nat → List Var → List (RegName × LLVMVal)
  | _, [] => []
  | n, v :: vs => (rn n, g v) :: binds g (n + 1) vs

theorem binds_congr {g g' : Var → LLVMVal} {vs : List Var} (h : ∀ v ∈ vs, g v = g' v) (n : Nat) :
    binds g n vs = binds g' n vs := by
  induction vs generalizing n with
  | nil => rfl
  | cons v vs ih =>
    simp only [binds, h v (List.mem_cons_self ..), ih fun u hu => h u (List.mem_cons_of_mem _ hu)]

theorem commit_mem (st : ExecState) (bs : List (RegName × LLVMVal)) :
    (commitPhis st bs).mem = st.mem := by
  unfold commitPhis
  induction bs generalizing st with
  | nil => rfl
  | cons b bs ih => rw [List.foldl_cons, ih]; rfl

theorem commit_frame (g : Var → LLVMVal) (vs : List Var) (n : Nat) (st : ExecState) :
    Frame n st (commitPhis st (binds g n vs)) := by
  induction vs generalizing n st with
  | nil => exact fun _ _ => rfl
  | cons v vs ih =>
    exact (Frame.bind st (g v) (Nat.le_refl n)).trans (ih (n + 1) _) (Nat.le_succ n)

theorem setRegs_notin {vm : VMap} {vs : List Var} {v : Var} (h : v ∉ vs) (n : Nat) :
    vm.setRegs n vs v = vm v := by
  induction vs generalizing n with
  | nil => rfl
  | cons u vs ih =>
    simp only [List.mem_cons, not_or] at h
    simp only [VMap.setRegs, VMap.set, ite_eq_right h.1, ih h.2]

theorem commit_setRegs (g : Var → LLVMVal) (vm : VMap) {vs : List Var} {v : Var} (h : v ∈ vs)
    (n : Nat) (st : ExecState) :
    evalOperand (commitPhis st (binds g n vs)) (vm.setRegs n vs v) = g v := by
  induction vs generalizing n st with
  | nil => cases h
  | cons u vs ih =>
    simp only [VMap.setRegs, VMap.set]
    split
    · rename_i e; subst e
      have := commit_frame g vs (n + 1) (bindReg st (rn n) (g v)) n (Nat.lt_succ_self n)
      simp only [reg, evalOperand]
      show (lookupReg (commitPhis (bindReg st (rn n) (g v)) (binds g (n + 1) vs)) (rn n)).getD _ = _
      rw [this, lookup_bind_same]; rfl
    · rename_i e
      exact ih ((List.mem_cons.mp h).resolve_left e) (n + 1) _

theorem setRegs_bound {n m : Nat} {vm : VMap} (h : VBound n vm) (vs : List Var) (hle : n ≤ m) :
    VBound (m + vs.length) (vm.setRegs m vs) := by
  induction vs generalizing m with
  | nil => exact h.mono hle
  | cons u vs ih =>
    intro v
    simp only [VMap.setRegs, VMap.set, List.length_cons]
    split
    · exact .reg _ _ (by omega)
    · exact (ih (m := m + 1) (by omega) v).mono (by omega)

theorem evalPhis_mk (st : ExecState) {f g : VMap} {l l' cur : Nat} (vs : List Var) (n : Nat)
    {nf ng : Nat} (hf : VBound nf f) (hg : VBound ng g)
    (hc : cur = l ∨ (cur = l' ∧ l ≠ l')) :
    evalPhis st (some (bn cur)) (mkPhis f g (bn l) (bn l') n vs) =
      binds (fun v => evalOperand st ((if cur = l then f else g) v)) n vs := by
  induction vs generalizing n with
  | nil => rfl
  | cons v vs ih =>
    have h1 : resolvePhi st v.1.ll (some (bn cur)) [(f v, bn l), (g v, bn l')] =
        evalOperand st ((if cur = l then f else g) v) := by
      rcases hc with rfl | ⟨rfl, hne⟩
      · simp [resolvePhi, List.find?, (hf v).typed]
      · have : (bn l == bn cur) = false := beq_eq_false_iff_ne.mpr fun e => hne (bn_inj e)
        simp [resolvePhi, List.find?, this, (hg v).typed, Ne.symm hne]
    show (_, _) :: evalPhis _ _ _ = _
    rw [ih (n + 1)]
    simp only [binds, h1]

end LeanNative.Loop
