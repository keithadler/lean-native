import LeanNative.Roadmap.Replace.LowerProof
import LeanNative.Roadmap.Par.ManyChunks
/-! From a loop to its chunks: a worker that contains a loop, cuts, and the proof that the sum of the
chunks is the sequential loop. The loops are data (`K`), their code is `lower` from perf step 2a. -/
namespace ThreadRules
open LeanNative.IR LeanNative.IR.LNIR0 LeanNative.Semantics
open LeanNative.Replace (K Exp Ty)

/-! ## A worker with a loop -/

/-- Loads n, w and k into the variables 0, 1, 2 and then runs the loop. `args` gets the first number
    that the loop does not use. -/
def loopWorker (name : String) (k : K) : Decl :=
  let a := 3 + (LeanNative.Replace.binders k.body).1.length
  { name, params := [{ id := a, ty := .obj, borrow := true }], retTy := i64,
    body := .letOp 0 i64 (.projScalar 0 .i64) [a] <| .letOp 1 i64 (.projScalar 8 .i64) [a] <|
      .letOp 2 i64 (.projScalar 16 .i64) [a] k.body }

def three : List Ty := [.u64, .u64, .u64]

/-- Word-only code without a load is accepted as it stands. -/
theorem workerCode_of_word {args w vars c} (h : LeanNative.Replace.wordCode vars [] c = true) :
    workerCode args w vars c = true := by
  unfold workerCode
  split
  · simp [LeanNative.Replace.wordCode, LeanNative.Replace.wordOp] at h
  · exact h

theorem loopWorker_ok (name : String) {k : K} (hw : k.wf = true) (hp : k.params = three) :
    workerOk 3 (loopWorker name k) = true := by
  have hs : k.scalar = true := by simp [K.scalar, hp, three]
  obtain ⟨m, hm⟩ := LeanNative.Replace.body_binders k
  have ht : LeanNative.Replace.wordCode [(2, .i64), (1, .i64), (0, .i64)] [] k.body = true := by
    refine LeanNative.Replace.body_typed hw hs ⟨fun p h => ?_, nofun, nofun⟩
    rw [hp] at h ⊢
    have : p < 3 := (List.getElem?_eq_some_iff.mp h).1
    refine ⟨this, ?_⟩
    match p, this with
    | 0, _ => rfl
    | 1, _ => rfl
    | 2, _ => rfl
  have hl : (LeanNative.Replace.binders k.body).1.length = m := by rw [hm]; simp
  have h3 : k.params.length = 3 := by rw [hp]; rfl
  rw [h3] at hm
  simp only [loopWorker, workerOk, workerCode, workerCode_of_word ht, LeanNative.Replace.binders, hm, List.length_range']
  simp [List.nodup_cons, List.mem_range', List.nodup_range']
  have f : ∀ {i x : Nat}, i < 3 → ¬ i = 3 + x := by omega
  exact ⟨⟨rfl, rfl⟩, ⟨fun e => f (i := 1) (by decide) (Eq.symm e), fun e => f (i := 2) (by decide) (Eq.symm e)⟩,
    fun _ _ => f (i := 0) (by decide), fun _ _ => f (i := 1) (by decide), fun _ _ => f (i := 2) (by decide)⟩

theorem loopWorker_yields (name : String) {k : K} (hw : k.wf = true) (hp : k.params = three) (n w : UInt64) (j : Nat) (a : Addr) :
    Yields (loopWorker name k) a (argsObj (words n.toBitVec w.toBitVec j))
      (k.run [.u64 n, .u64 w, .u64 (UInt64.ofNat j)]).toBitVec := by
  have hs : k.scalar = true := by simp [K.scalar, hp, three]
  refine ⟨loopWorker_ok name hw hp, [(_, .ptr a)], rfl, ?_⟩
  have hne : ∀ {i : Nat}, i < 3 → (i : VarId) ≠ (3 + (LeanNative.Replace.binders k.body).1.length : Nat) := by
    intro i h e; have : i = 3 + (LeanNative.Replace.binders k.body).1.length := e; omega
  have look : ∀ (e : VarEnv) (i : Nat) (v u : Val), i < 3 →
      e.lookup? (3 + (LeanNative.Replace.binders k.body).1.length : Nat) = some u →
      (e.bind i v).lookup? (3 + (LeanNative.Replace.binders k.body).1.length : Nat) = some u := by
    intro e i v u h he; rw [LeanNative.Replace.lookup_bind, ite_eq_right (by omega)]; exact he
  have l0 : VarEnv.lookup? [((3 + (LeanNative.Replace.binders k.body).1.length : Nat), Val.ptr a)] (3 + (LeanNative.Replace.binders k.body).1.length : Nat) = some (.ptr a) := by
    simp [VarEnv.lookup?]
  have l1 := look _ 0 (.word .i64 n.toBitVec) _ (by omega) l0
  have l2 := look _ 1 (.word .i64 w.toBitVec) _ (by omega) l1
  refine .letOp (argVals := [.ptr a]) (v := .word .i64 n.toBitVec) (by simp [l0]) ?_ ?_
  · simp [evalPrimOp, one, Heap.lookup?, argsObj, words, lookupScalarAtByte?]
  refine .letOp (argVals := [.ptr a]) (v := .word .i64 w.toBitVec) (by simp [l1]) ?_ ?_
  · simp [evalPrimOp, one, Heap.lookup?, argsObj, words, lookupScalarAtByte?, ScalarTy.byteSize]
  refine .letOp (argVals := [.ptr a]) (v := .word .i64 (BitVec.ofNat 64 j)) (by simp [l2]) ?_ ?_
  · simp [evalPrimOp, one, Heap.lookup?, argsObj, words, lookupScalarAtByte?, ScalarTy.byteSize]
  refine (LeanNative.Replace.body_ok (vs := [.u64 n, .u64 w, .u64 (UInt64.ofNat j)]) hw hs ⟨fun p h => ?_, nofun, nofun⟩).mono
    fun v t hv => hv.1
  rw [hp] at h ⊢
  have : p < 3 := (List.getElem?_eq_some_iff.mp h).1
  refine ⟨this, ?_⟩
  match p, this with
  | 0, _ => rfl
  | 1, _ => rfl
  | 2, _ => rfl

/-! ## Cuts -/

/-- The loop `for i < n: acc += e(n, i)`. -/
def seqK (e : Exp) : K :=
  { params := [.u64], count := .param 0, init := .lit 0, step := .bin .add .acc e, result := .acc }

/-- First index of chunk k: `k * (n / w)`. -/
def loE : Exp := .bin .mul (.param 2) (.bin .div (.param 0) (.param 1))

/-- `e` with the index moved to the chunk. -/
def shift : Exp → Exp
  | .idx => .bin .add loE .idx
  | .bin op a b => .bin op (shift a) (shift b)
  | .ite c a b t e => .ite c (shift a) (shift b) (shift t) (shift e)
  | e => e

/-- Chunk k: `n / w` turns from `k * (n / w)` on; the last chunk goes up to n. -/
def chunkK (e : Exp) : K :=
  { params := three, init := .lit 0, step := .bin .add .acc (shift e), result := .acc,
    count := .ite .eq (.bin .add (.param 2) (.lit 1)) (.param 1) (.bin .sub (.param 0) loE) (.bin .div (.param 0) (.param 1)) }

/-- What `e` may use: n and the index. -/
def ownE (e : Exp) : Bool := e.wf [.u64] true false

theorem shift_wf (e : Exp) (h : ownE e = true) : (shift e).wf three true true = true := by
  unfold ownE at h
  induction e with
  | lit => simpa [shift, Exp.wf] using h
  | idx => rfl
  | acc => simp [Exp.wf] at h
  | param p =>
    simp only [Exp.wf] at h
    match p, h with
    | 0, _ => rfl
    | p + 1, h => simp at h
  | bin op a b iha ihb => simp only [Exp.wf, shift, Bool.and_eq_true] at h ⊢; exact ⟨iha h.1, ihb h.2⟩
  | ite c a b t e iha ihb iht ihe =>
    simp only [Exp.wf, shift, Bool.and_eq_true] at h ⊢; exact ⟨⟨⟨iha h.1.1.1, ihb h.1.1.2⟩, iht h.1.2⟩, ihe h.2⟩
  | size p => match p, h with
    | 0, h => simp [Exp.wf] at h
    | p + 1, h => simp [Exp.wf] at h
  | read p j => match p, h with
    | 0, h => simp [Exp.wf] at h
    | p + 1, h => simp [Exp.wf] at h

theorem chunkK_wf (e : Exp) (h : ownE e = true) : (chunkK e).wf = true := by
  have := shift_wf e h
  simp only [K.wf, chunkK, Exp.wf, this]; rfl

theorem shift_eval (e : Exp) (h : ownE e = true) (n w k i z z' : UInt64) :
    (shift e).eval [.u64 n, .u64 w, .u64 k] i z = e.eval [.u64 n] (k * (n / w) + i) z' := by
  unfold ownE at h
  induction e with
  | lit | idx => rfl
  | acc => simp [Exp.wf] at h
  | param p => match p, h with
    | 0, _ => rfl
    | p + 1, h => simp [Exp.wf] at h
  | bin op a b iha ihb =>
    simp only [Exp.wf, Bool.and_eq_true] at h; simp only [shift, Exp.eval, iha h.1, ihb h.2]
  | ite c a b t e iha ihb iht ihe =>
    simp only [Exp.wf, Bool.and_eq_true] at h
    simp only [shift, Exp.eval, iha h.1.1.1, ihb h.1.1.2, iht h.1.2, ihe h.2]
  | size p => match p, h with
    | 0, h => simp [Exp.wf] at h
    | p + 1, h => simp [Exp.wf] at h
  | read p j => match p, h with
    | 0, h => simp [Exp.wf] at h
    | p + 1, h => simp [Exp.wf] at h

/-- `f x + ... + f (x + y - 1)`. -/
def part (f : Nat → UInt64) (x y : Nat) : UInt64 := y.fold (fun i _ a => a + f (x + i)) 0

theorem part_succ (f x y) : part f x (y + 1) = part f x y + f (x + y) := by simp [part, Nat.fold_succ]

theorem part_add (f : Nat → UInt64) (x y : Nat) : part f 0 (x + y) = part f 0 x + part f x y := by
  induction y with
  | zero => simp [part]
  | succ y ih => rw [← Nat.add_assoc, part_succ, part_succ, ih, Nat.zero_add, UInt64.add_assoc]

theorem seqK_run (e : Exp) (h : ownE e = true) (n : UInt64) :
    (seqK e).run [.u64 n] = part (fun i => e.eval [.u64 n] (UInt64.ofNat i) 0) 0 n.toNat := by
  have : ∀ (i z : UInt64), e.eval [.u64 n] i z = e.eval [.u64 n] i 0 := by
    intro i z
    unfold ownE at h
    induction e with
    | acc => simp [Exp.wf] at h
    | bin op a b iha ihb => simp only [Exp.wf, Bool.and_eq_true] at h; simp only [Exp.eval, iha h.1, ihb h.2]
    | ite c a b t e iha ihb iht ihe =>
      simp only [Exp.wf, Bool.and_eq_true] at h
      simp only [Exp.eval, iha h.1.1.1, ihb h.1.1.2, iht h.1.2, ihe h.2]
    | read p j ih => simp only [Exp.wf, Bool.and_eq_true] at h; simp only [Exp.eval, ih h.2]
    | _ => rfl
  simp only [K.run, seqK, part, Exp.eval, LeanNative.Replace.Op.eval, Nat.zero_add, this _ (_ : UInt64)]
  rfl

/-- Length of chunk k. -/
def len (n W k : Nat) : Nat := if k + 1 = W then n - k * (n / W) else n / W

theorem lo_le (n W k : Nat) (h : k < W) : k * (n / W) ≤ n :=
  Nat.le_trans (Nat.mul_le_mul_right _ (Nat.le_of_lt h)) (Nat.mul_div_le n W)

theorem chunkK_run (e : Exp) (h : ownE e = true) (n : UInt64) (W k : Nat) (hW : W < 2 ^ 64) (hk : k < W) :
    (chunkK e).run [.u64 n, .u64 (UInt64.ofNat W), .u64 (UInt64.ofNat k)] =
      part (fun i => e.eval [.u64 n] (UInt64.ofNat i) 0) (k * (n.toNat / W)) (len n.toNat W k) := by
  have hq : UInt64.ofNat k * (n / UInt64.ofNat W) = UInt64.ofNat (k * (n.toNat / W)) := by
    apply UInt64.toNat_inj.mp
    simp [UInt64.toNat_mul, UInt64.toNat_div, Nat.mod_eq_of_lt hW, Nat.mod_eq_of_lt (Nat.lt_trans hk hW)]
  have hlo := lo_le n.toNat W k hk
  have hn := n.toNat_lt
  have hc : (chunkK e).count.eval [.u64 n, .u64 (UInt64.ofNat W), .u64 (UInt64.ofNat k)] 0 0 = UInt64.ofNat (len n.toNat W k) := by
    have hk1 : (UInt64.ofNat k + UInt64.ofNat 1 == UInt64.ofNat W) = decide (k + 1 = W) := by
      rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff, ← UInt64.toNat_inj]
      simp [UInt64.toNat_add, Nat.mod_eq_of_lt hW, Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (show k + 1 ≤ W from hk) hW)]
    show (if (UInt64.ofNat k + UInt64.ofNat 1 == UInt64.ofNat W) = true then n - UInt64.ofNat k * (n / UInt64.ofNat W) else n / UInt64.ofNat W) = _
    rw [hk1, hq, len]
    simp only [decide_eq_true_iff]
    split
    · apply UInt64.toNat_inj.mp
      rw [UInt64.toNat_sub_of_le _ _ (by rw [UInt64.le_iff_toNat_le]; simp; omega)]
      simp
      rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    · apply UInt64.toNat_inj.mp
      have := Nat.div_le_self n.toNat W
      simp [UInt64.toNat_div, Nat.mod_eq_of_lt hW]
      rw [Nat.mod_eq_of_lt (by omega)]
  have hl : len n.toNat W k < 2 ^ 64 := by
    have := Nat.div_le_self n.toNat W
    unfold len; split <;> omega
  have hs : ∀ i z, (chunkK e).step.eval [.u64 n, .u64 (UInt64.ofNat W), .u64 (UInt64.ofNat k)] (UInt64.ofNat i) z =
      z + e.eval [.u64 n] (UInt64.ofNat (k * (n.toNat / W) + i)) 0 := by
    intro i z
    show z + (shift e).eval _ _ _ = _
    rw [shift_eval e h _ _ _ _ _ 0, hq, UInt64.ofNat_add]
  simp only [K.run]
  rw [hc, UInt64.toNat_ofNat_of_lt' hl]
  simp only [hs, part]
  rfl

/-- The sum of the chunks is the sequential loop, for every n and every W from 1 on. -/
theorem cuts_ok (e : Exp) (h : ownE e = true) (n : UInt64) (W : Nat) (h0 : 0 < W) (hW : W < 2 ^ 64) :
    total (fun k => ((chunkK e).run [.u64 n, .u64 (UInt64.ofNat W), .u64 (UInt64.ofNat k)]).toBitVec) W =
      ((seqK e).run [.u64 n]).toBitVec := by
  let f := fun i => e.eval [.u64 n] (UInt64.ofNat i) 0
  have key : ∀ j, j ≤ W → total (fun k => ((chunkK e).run [.u64 n, .u64 (UInt64.ofNat W), .u64 (UInt64.ofNat k)]).toBitVec) j =
      (part f 0 (if j = W then n.toNat else j * (n.toNat / W))).toBitVec := by
    intro j
    induction j with
    | zero => intro _; rw [ite_eq_right (by omega), Nat.zero_mul]; rfl
    | succ j ih =>
      intro hj
      have := ih (by omega)
      rw [ite_eq_right (by omega)] at this
      unfold total at this ⊢
      rw [List.range_succ, List.foldl_append, this]
      simp only [List.foldl_cons, List.foldl_nil]
      rw [chunkK_run e h n W j hW hj, ← UInt64.toBitVec_add, ← part_add]
      congr 2
      have := lo_le n.toNat W j hj
      unfold len; split
      · omega
      · rw [Nat.succ_mul]
  rw [key W (Nat.le_refl _), ite_eq_left rfl, seqK_run e h]

/-! ## Everything together -/

/-- The parent with W chunks computes the sequential loop, whichever starts are refused. -/
theorem parallel_ok {m : Module} {name : String} {e : Exp} (h : ownE e = true) (hm : Names m)
    (hd : loopWorker name (chunkK e) ∈ m.decls) (n : UInt64) (W : Nat) (h0 : 0 < W) (hW : W < 2 ^ 64)
    {env heap} (he : Entry env heap) (hn : env.lookup? 0 = some (.word .i64 n.toBitVec))
    (hw : env.lookup? 1 = some (.word .i64 (UInt64.ofNat W).toBitVec)) :
    OmniEval (progOf m) env [] heap (chunks (loopWorker name (chunkK e)) W)
      (fun v h' => (v = .word .i64 ((seqK e).run [.u64 n]).toBitVec ∧ h'.cells.Perm heap.cells) ∧ Inv h' ∧ NoRec h') := by
  rw [← cuts_ok e h n W h0 hW]
  exact chunks_ok hm hd (fun k a => loopWorker_yields name (chunkK_wf e h) rfl n (UInt64.ofNat W) k a) W he hn hw

/-- Sum of squares. -/
def sqE : Exp := .bin .mul .idx .idx

/-- A last chunk that forgets the remainder: the chunks no longer add up to the loop. -/
def shortK (e : Exp) : K := { chunkK e with count := .bin .div (.param 0) (.param 1) }

theorem wrong_range : (shortK sqE).wf = true ∧
    total (fun k => ((shortK sqE).run [.u64 3, .u64 2, .u64 (UInt64.ofNat k)]).toBitVec) 2 ≠ ((seqK sqE).run [.u64 3]).toBitVec := by
  decide

def sqModule : Module := { moduleName := "Squares", decls := [loopWorker "f__par_worker" (chunkK sqE)] }

theorem sq_names : Names sqModule := by
  refine ⟨by simp [sqModule], ?_, by simp [sqModule], by simp [sqModule]⟩
  intro d hd
  simp only [sqModule, List.mem_singleton] at hd; subst hd
  rintro (e | ⟨t, e⟩)
  · exact absurd e (by simp [loopWorker])
  · have := congrArg (fun s => s.toList.take 1) e
    simp [loopWorker, String.toList_append] at this

/-- Sum of squares in one module, for every n and every W from 1 on. -/
theorem squares_safe (n : UInt64) (W : Nat) (h0 : 0 < W) (hW : W < 2 ^ 64) :
    Safe sqModule (chunks (loopWorker "f__par_worker" (chunkK sqE)) W)
      (fun env _ => env.lookup? 0 = some (.word .i64 n.toBitVec) ∧ env.lookup? 1 = some (.word .i64 (UInt64.ofNat W).toBitVec))
      (fun _ h v h' => v = .word .i64 ((seqK sqE).run [.u64 n]).toBitVec ∧ h'.cells.Perm h.cells) :=
  ⟨sq_names, fun _ _ he hp => parallel_ok (by decide) sq_names (by simp [sqModule]) n W h0 hW he hp.1 hp.2⟩

/-! ## Workers that are refused -/

def withBody (c : Code) : Decl := { name := "w", params := [{ id := 0, ty := .obj, borrow := true }], retTy := i64, body := c }

/-- The counterexample to draft 5: two immediates that differ in the model and are one pointer on the machine. -/
def immBody : Code :=
  .letLit 1 .obj (.imm (2 ^ 63)) <| .letLit 2 i64 (.word .i64 7) <| .letLit 3 i64 (.word .i64 8) <|
  .cases 1 [.litAlt (.imm 0) (.ret 2)] (some (.ret 3))

/-- The model does give it a result, and its form satisfies `RO`; only the check stops it. -/
theorem imm_runs : RO immBody ∧ OmniEval {} [(0, .ptr 0)] [] (one 0 (argsObj [])) immBody (fun v _ => v = .word .i64 8) := by
  refine ⟨.letLit (.letLit (.letLit (.cases (by simp) (by simp; exact .ret) (by simp; exact .ret)))), ?_⟩
  refine .letLit (.letLit (.letLit (.cases (scrutVal := .imm (2 ^ 63))
    (env' := [(3, .word .i64 8), (2, .word .i64 7), (1, .imm (2 ^ 63)), (0, .ptr 0)]) (branch := .ret 3) rfl ?_
    (.ret (v := .word .i64 8) rfl rfl rfl))))
  have e : (Val.imm 0 == Val.imm (2 ^ 63)) = false := by decide
  simp only [matchCases, evalLit, Lit.normalized, e]
  rfl

theorem refused :
    workerOk 0 (withBody immBody) = false ∧
    -- a load behind the last word, a load between two words, a word used as an object
    workerOk 1 (withBody (.letOp 1 i64 (.projScalar 8 .i64) [0] (.ret 1))) = false ∧
    workerOk 1 (withBody (.letOp 1 i64 (.projScalar 4 .i64) [0] (.ret 1))) = false ∧
    workerOk 1 (withBody (.letOp 1 i64 (.projScalar 0 .i64) [0] (.letOp 2 i64 (.projScalar 0 .i64) [1] (.ret 2)))) = false ∧
    -- `args` returned, `args` as an operand, a wrong annotation, a free variable, a jump to nowhere
    workerOk 1 (withBody (.ret 0)) = false ∧
    workerOk 1 (withBody (.letOp 1 i64 (.add .i64) [0, 0] (.ret 1))) = false ∧
    workerOk 1 (withBody (.letOp 1 i32 (.projScalar 0 .i64) [0] (.ret 1))) = false ∧
    workerOk 1 (withBody (.ret 5)) = false ∧ workerOk 1 (withBody (.jmp 0 [])) = false ∧
    -- effects
    workerOk 1 (withBody (.rcInc 0 1 (.letLit 1 i64 (.word .i64 0) (.ret 1)))) = false ∧
    workerOk 1 (withBody (.alloc 1 0 [] [] (.letLit 2 i64 (.word .i64 0) (.ret 2)))) = false ∧
    workerOk 1 (withBody (.call 1 i64 "abort" [] (.ret 1))) = false ∧
    -- an owned argument, a wrong result type
    workerOk 1 { withBody (.letOp 1 i64 (.projScalar 0 .i64) [0] (.ret 1)) with params := [{ id := 0, ty := .obj }] } = false ∧
    workerOk 1 { withBody (.letOp 1 i64 (.projScalar 0 .i64) [0] (.ret 1)) with retTy := .obj } = false := by decide

#print axioms squares_safe
#print axioms refused
#print axioms imm_runs
#eval (seqK sqE).run [.u64 4194304]
#eval [1, 2, 3, 4, 8, 16].map fun W => total (fun k => ((chunkK sqE).run [.u64 4194304, .u64 (UInt64.ofNat W), .u64 (UInt64.ofNat k)]).toBitVec) W
#print axioms parallel_ok
#print axioms loopWorker_ok
#print axioms wrong_range
end ThreadRules
