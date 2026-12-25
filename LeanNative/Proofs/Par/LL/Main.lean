import LeanNative.Proofs.Par.LL.ParentCollect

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

/-! ## The call -/

/-- At the address `a` lies an array object with the bytes `d` (`lean_sarray_object`: the size at byte 8, the
elements from byte 24 on), in one live block; the address of the first element is a number of 64 bits. -/
structure Arr (μ : ByteMem) (a : Nat) (d : ByteArray) : Prop where
  mod : a % 8 = 0
  block : ∃ k ∈ μ.allocs, k.base ≤ a ∧ a + (24 + d.size) ≤ k.base + k.size
  top : a + 24 < 2 ^ 64
  small : d.size < 2 ^ 63
  size : word μ (a + 8) = .bits .i64 (BitVec.ofNat 64 d.size)
  byte : ∀ i, i < d.size → μ.readByte (a + 24 + i) = .init (d.data.getD i 0).toBitVec

/-- What the replaced function is called with. `v`: its argument; `n`: the number of turns; `ex`: the arguments of
the loop behind `n`, `xs` their words; the bytes `q, .., q + l - 1` are what the threads read of the caller's memory. -/
def Given (μ : ByteMem) (p : Plan) (v : LLVMVal) (n : BitVec 64) (ex : List LVal) (xs : List (BitVec 64)) (q l : Nat) : Prop :=
  match p with
  | .sum _ => v = .bits .i64 n ∧ ex = [] ∧ xs = [] ∧ q = 0 ∧ l = 0
  | .fold _ => ∃ (a : Nat) (d : ByteArray), Arr μ a d ∧ v = .ptr (BitVec.ofNat 64 a) ∧ n = BitVec.ofNat 64 d.size ∧
      ex = [.bytes d] ∧ xs = [BitVec.ofNat 64 (a + 24)] ∧ q = a + 8 ∧ l = 16 + d.size

theorem Given.sum {μ : ByteMem} (e : Exp) (n : BitVec 64) : Given μ (.sum e) (.bits .i64 n) n [] [] 0 0 :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩
theorem Given.fold {μ : ByteMem} (F : Fold) {a : Nat} {d : ByteArray} (h : Arr μ a d) :
    Given μ (.fold F) (.ptr (BitVec.ofNat 64 a)) (BitVec.ofNat 64 d.size) [.bytes d] [BitVec.ofNat 64 (a + 24)] (a + 8) (16 + d.size) :=
  ⟨a, d, h, rfl, rfl, rfl, rfl, rfl, rfl⟩

section
variable {μ : ByteMem} {p : Plan} {v : LLVMVal} {n w : BitVec 64} {ex : List LVal} {xs : List (BitVec 64)} {q l : Nat}

theorem Given.input (G : Given μ p v n ex xs q l) : ∃ A ws, Input A p (UInt64.ofBitVec n) ex ws := by
  cases p with
  | sum e => obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := G; exact ⟨.none, [], .sum e _⟩
  | fold F =>
    obtain ⟨a, d, h, rfl, rfl, rfl, rfl, rfl, rfl⟩ := G
    let A : Arrays := ⟨fun x => if x = 0 then some d else none, fun _ => 0, fun _ i => some (d.data.getD i 0), fun x d' i h _ => by
      split at h
      · cases h; rfl
      · cases h⟩
    exact ⟨A, _, 0, d, rfl, Nat.lt_trans h.small (by decide), rfl, rfl, rfl⟩

theorem Given.bytes {F : Fold} (G : Given μ (.fold F) v n ex xs q l) {m : ByteMem} (hm : Heap m) (hi : Inp.In ⟨n, w, xs, q, l⟩ μ m) :
    ∃ d x, ex = [.bytes d] ∧ xs = [x] ∧ n = BitVec.ofNat 64 d.size ∧ Bytes m (UInt64.ofBitVec x) (.bytes d) := by
  obtain ⟨a, d, h, rfl, rfl, rfl, rfl, rfl, rfl⟩ := G
  obtain ⟨k, hk, k1, k2⟩ := hi.block.resolve_left (by show ¬ 16 + d.size = 0; omega)
  have k1 : k.base ≤ a + 8 := k1
  have k2 : a + 8 + (16 + d.size) ≤ k.base + k.size := k2
  have e : (UInt64.ofBitVec (BitVec.ofNat 64 (a + 24))).toNat = a + 24 := ofNat_toNat h.top
  refine ⟨d, _, rfl, rfl, rfl, hm, ⟨k, hk, by rw [e]; omega, by rw [e]; show a + 24 + d.size ≤ _; omega⟩, h.small, fun i hi' => ?_⟩
  have hi' : i < d.size := hi'
  refine ⟨_, ?_, rfl⟩
  rw [e]
  exact (hi.byte _ (by show a + 8 ≤ _; omega) (by show _ < a + 8 + (16 + d.size); omega)).trans (h.byte i hi')

/-- The words are what the sequential loop needs. -/
theorem Given.seq (G : Given μ p v n ex xs q l) {m : ByteMem} (hm : Heap m) (hi : Inp.In ⟨n, w, xs, q, l⟩ μ m) :
    (n :: xs).length = (seqK p).params.length ∧ Fits (seqK p).params (.u64 (.ofBitVec n) :: ex) (wordsOf (n :: xs)) m := by
  cases p with
  | sum e =>
    obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := G
    exact ⟨rfl, fun q hq => by match q, hq with | 0, _ => rfl, fun q hq => by match q, hq with | 0, hq => simp [seqK] at hq⟩
  | fold F =>
    obtain ⟨d, x, rfl, rfl, -, B⟩ := G.bytes hm hi
    exact ⟨rfl, fun q hq => by match q, hq with | 0, _ => rfl | 1, hq => simp [seqK, Plan.extra] at hq,
      fun q hq => by match q, hq with | 0, hq => simp [seqK] at hq | 1, _ => exact B⟩

/-- The words are what the loop of a chunk needs. -/
theorem Given.chunk (G : Given μ p v n ex xs q l) {m : ByteMem} (hm : Heap m) (hi : Inp.In ⟨n, w, xs, q, l⟩ μ m) (j : BitVec 64) :
    (n :: w :: j :: xs).length = (chunkK p).params.length ∧
      Fits (chunkK p).params (.u64 (.ofBitVec n) :: .u64 (.ofBitVec w) :: .u64 (.ofBitVec j) :: ex) (wordsOf (n :: w :: j :: xs)) m := by
  cases p with
  | sum e =>
    obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := G
    exact ⟨rfl, fun q hq => by match q, hq with | 0, _ | 1, _ | 2, _ => rfl,
      fun q hq => by match q, hq with | 0, hq | 1, hq | 2, hq => simp [chunkK, three] at hq⟩
  | fold F =>
    obtain ⟨d, x, rfl, rfl, -, B⟩ := G.bytes hm hi
    exact ⟨rfl, fun q hq => by match q, hq with | 0, _ | 1, _ | 2, _ => rfl | 3, hq => simp [chunkK, three, Plan.extra] at hq,
      fun q hq => by match q, hq with | 0, hq | 1, hq | 2, hq => simp [chunkK, three] at hq | 3, _ => exact B⟩

theorem Given.rng (G : Given μ p v n ex xs q l) : Inp.In ⟨n, w, xs, q, l⟩ μ μ := by
  refine ⟨?_, fun _ _ _ => rfl⟩
  cases p with
  | sum e => obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := G; exact .inl rfl
  | fold F =>
    obtain ⟨a, d, h, rfl, rfl, rfl, rfl, rfl, rfl⟩ := G
    obtain ⟨k, hk, k1, k2⟩ := h.block
    exact .inr ⟨k, hk, by show k.base ≤ a + 8; omega, by show a + 8 + (16 + d.size) ≤ _; omega⟩

/-- The first instructions of the parent read the size and the address of the first byte. -/
theorem Given.head (G : Given μ p v n ex xs q l) (hm : Heap μ) {ll : LLVMModule} {O : Oracle} {s : ExecState} (hs : s.mem = μ)
    (hv : evalOperand s (.reg (argR p).name) = v) :
    ∃ s', Steps ll O s (low (headI p)) s' ∧ s'.mem = μ ∧ s'.globals = s.globals ∧ evalOperand s' (nR p) = .bits .i64 n ∧
      (xR p).map (evalOperand s') = xs.map (.bits .i64) := by
  cases p with
  | sum e => obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := G; exact ⟨s, .nil _, hs, rfl, hv, rfl⟩
  | fold F =>
    obtain ⟨a, d, h, rfl, rfl, rfl, rfl, rfl, rfl⟩ := G
    obtain ⟨k, hk, k1, k2⟩ := h.block
    have ham := h.mod
    let s1 := bindReg s (varReg 0 1 ++ "_p") (.ptr (BitVec.ofNat 64 (a + 8)))
    let s2 := bindReg s1 (varReg 0 1) (.bits .i64 (BitVec.ofNat 64 d.size))
    let s3 := bindReg s2 (varReg 6 2 ++ "_p") (.ptr (BitVec.ofNat 64 (a + 24)))
    let s4 := bindReg s3 (varReg 6 2) (.bits .i64 (BitVec.ofNat 64 (a + 24)))
    have hv : evalOperand s (.reg (varReg 5 0)) = .ptr (BitVec.ofNat 64 a) := hv
    have e1 : ∀ rc, stepInstrBy rc s (at_ (varReg 0 1 ++ "_p") (varReg 5 0) 8) = .inr s1 := fun rc => step_at rc hv (by decide)
    have e2 : ∀ rc, stepInstrBy rc s1 (.load (varReg 0 1) false w64 (.reg (varReg 0 1 ++ "_p")) 8) = .inr s2 := fun rc => by
      have := load8 rc (varReg 0 1) (st := s1) (hs.symm ▸ hm) (eval_bind ..) (by omega) (hs.symm ▸ hk) (by omega) (by omega)
      rw [show word s1.mem (a + 8) = _ from (congrArg (word · (a + 8)) hs).trans h.size] at this
      exact this
    have v2 : evalOperand s2 (.reg (varReg 5 0)) = .ptr (BitVec.ofNat 64 a) :=
      ((eval_ne (by decide)).trans (eval_ne (by decide))).trans hv
    have e3 : ∀ rc, stepInstrBy rc s2 (at_ (varReg 6 2 ++ "_p") (varReg 5 0) 24) = .inr s3 := fun rc => step_at rc v2 (by decide)
    have e4 : ∀ rc, stepInstrBy rc s3 (.ptrtoint (varReg 6 2) 0 (.reg (varReg 6 2 ++ "_p")) .i64) = .inr s4 := fun rc => by
      have : evalOperand s3 (.reg (varReg 6 2 ++ "_p")) = .ptr (BitVec.ofNat 64 (a + 24)) := eval_bind ..
      simp only [stepInstrBy, this, s4]
      exact congrArg (fun q => Sum.inr (bindReg s3 (varReg 6 2) (.bits .i64 q))) (BitVec.setWidth_eq _)
    refine ⟨s4, ?_, hs, rfl, ((eval_ne (by decide)).trans (eval_ne (by decide))).trans (eval_bind ..), congrArg (fun x => [x]) (eval_bind ..)⟩
    exact Steps.cons e1 (Steps.cons e2 (Steps.cons e3 (Steps.one e4)))

end

/-- The value of chunk `j` of `W`. -/
def chunkV (p : Plan) (n : BitVec 64) (ex : List LVal) (W j : Nat) : BitVec 64 :=
  ((chunkK p).run (.u64 (UInt64.ofBitVec n) :: .u64 (UInt64.ofNat W) :: .u64 (UInt64.ofNat j) :: ex)).toBitVec

/-! ## What the check says -/

/-- What `threadsOk` says, as far as it is needed here. -/
structure Accepted (ll : LLVMModule) (f : String) (p : Plan) (W minN : Nat) : Prop where
  plan : p.ok = true
  pos : 0 < W
  ltW : W < 2 ^ 64
  ltN : minN < 2 ^ 64
  start : ll.fns.find? (fun g => g.name == startName f) = some (startFn f)
  spawn : ll.fns.find? (fun g => g.name == spawnName f) = some (spawnFn f)
  join : ll.fns.find? (fun g => g.name == joinName f) = some (joinFn f)
  create : ll.fns.find? (fun g => g.name == "pthread_create") = none
  wait : ll.fns.find? (fun g => g.name == "pthread_join") = none
  only : onlyJoins ll = true
  loads : ∃ g, ll.fns.find? (·.name == workerName f) = some g ∧ workerFnOk (!p.extra.isEmpty) g = true
  worker : ∃ sigs exts g0 g xs, ll.fns.find? (·.name == workerName f) = some g ∧ (.bytes ∈ p.extra → SigsOk sigs exts) ∧
    lowerDeclToFn sigs (loopWorker (workerName f) (chunkK p)) (externSigs := exts) = some (g0, xs) ∧ pureWorker (onBlocks readOp g0) = some g
  seq : ∃ sigs exts g0 g xs, ll.fns.find? (·.name == seqName f) = some g ∧ (.bytes ∈ p.extra → SigsOk sigs exts) ∧
    lowerDeclToFn sigs (LeanNative.Replace.lower (seqName f) (seqK p)) (externSigs := exts) = some (g0, xs) ∧ onBlocks readOp g0 = g
  parent : ∃ b E0 Ls E, tR p + 2 ≤ b ∧ LastOk p (.reg (varReg 4 (tR p + 1))) E0 ∧ Ls.length = W ∧ Links p W (nR p) (wC W) E Ls 0 (b + 3 * W) (wC p.seed) ∧
    ll.fns.find? (·.name == f) = some { retTy := retT p, name := f, params := [argR p], blocks := parentBlocks f p W minN b E0 E (Ls.map Link.low) }

/-- No function of the module hides the read of a byte. -/
theorem sigs_ok {m : Module} {f : String} {p : Plan} (h : namesOk m = true) (hb : .bytes ∈ p.extra) :
    SigsOk (m.decls.map fun d => (d.name, d.params.map (·.ty), d.retTy)) (opSigs f p) := by
  cases p with
  | sum e => simp [Plan.extra] at hb
  | fold F =>
    refine ⟨?_, ?_⟩
    · rw [List.find?_eq_none]
      intro s hs e
      obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hs
      have e : d.name = LeanNative.Replace.readByte := beq_iff_eq.mp e
      simp only [namesOk, Bool.and_eq_true, List.all_eq_true] at h
      have := h.1.1.2 d hd
      rw [e] at this
      exact absurd this (by decide)
    · have e1 : ("thread_start:" ++ workerName f == LeanNative.Replace.readByte) = false := by
        rw [beq_eq_false_iff_ne]
        intro h
        have := congrArg (fun s : String => s.toList.length) h
        simp [LeanNative.Replace.readByte, workerName] at this
      exact ⟨LeanNative.Replace.readByte, by rw [opSigs, List.find?_cons, e1]; rfl⟩

theorem extern_free {ll : LLVMModule} {x : LLVMExtern} {r : List String}
    (h : (ll.fns.map (·.name) ++ ll.externs.map (·.name) ++ r).Nodup) (hx : x ∈ ll.externs) :
    ll.fns.find? (fun g => g.name == x.name) = none := by
  rw [List.find?_eq_none]
  intro g hg e
  rw [List.append_assoc, List.nodup_append] at h
  exact h.2.2 g.name (List.mem_map_of_mem hg) x.name (List.mem_append.mpr (.inl (List.mem_map_of_mem hx))) (beq_iff_eq.mp e)

theorem accepted {m : Module} {ll : LLVMModule} {f : String} {p : Plan} {W minN : Nat}
    (h : threadsOk m ll f p W minN = true) : Accepted ll f p W minN := by
  unfold threadsOk at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, h5⟩, h6⟩, h7⟩, -⟩, h8⟩ := h
  have h2 := of_decide_eq_true h2
  simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, beq_iff_eq] at h3
  obtain ⟨s1, s2, s3⟩ := h3
  have ext : ∀ x ∈ threadExterns, x ∈ ll.externs := fun x hx => by
    simpa using List.all_eq_true.mp h4 x hx
  simp only [parOk, Bool.and_eq_true, decide_eq_true_eq] at h1
  obtain ⟨⟨⟨⟨⟨⟨⟨q1, q2⟩, q3⟩, q4⟩, q5⟩, q6⟩, -⟩, -⟩ := h1
  have q7 : p.finish.fresh < 249 := by
    simp only [Plan.ok, roomOk, Bool.and_eq_true, decide_eq_true_eq] at q1; exact q1.2.2
  refine ⟨q1, q3, q4, q5, s1, s2, s3, extern_free h2 (ext _ (List.mem_cons_self ..)),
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
      exact ⟨_, _, g0, g, xs, e1, sigs_ok q6, e2, h5.2⟩
    · cases h5
  · split at h6
    · rename_i g g0 xs e1 e2
      rw [Bool.and_eq_true, beq_iff_eq] at h6
      exact ⟨_, _, g0, g, xs, e1, sigs_ok q6, e2, h6.1⟩
    · cases h6
  · split at h7
    · rename_i g g0 xs e1 e2
      rw [Bool.and_eq_true, beq_iff_eq] at h7
      obtain ⟨b, E0, Ls, E, c1, c2, c3, c4, c⟩ := parent_code q2 q7 e2
      exact ⟨b, E0, Ls, E, c1, c2, c3, c4, by rw [e1, ← h7.1]; exact congrArg some c⟩
    · cases h7

/-- The instructions that the worker may have. -/
theorem worker_quiet {a : String} {view : Bool} {is : List LLVMInstr} {ps : List String} (h : (is.foldlM (wordInstr a view) ps).isSome = true) :
    ∀ i ∈ is, ∃ ps ps', wordInstr a view ps i = some ps' := by
  induction is generalizing ps with
  | nil => exact fun _ h => nomatch h
  | cons i is ih =>
    intro j hj
    rw [List.foldlM_cons] at h
    cases e : wordInstr a view ps i with
    | none => rw [e] at h; cases h
    | some ps' =>
      rw [e] at h
      rcases List.mem_cons.mp hj with rfl | hj
      · exact ⟨_, _, e⟩
      · exact ih h j hj

/-- No call and no `alloca`. -/
def quiet : LLVMInstr → Bool | .alloca .. | .call .. => false | _ => true

theorem dropReads_quiet (vs : List String) (is : List LLVMInstr) (h : ∀ i ∈ dropReads vs is, quiet i = true) : ∀ i ∈ is, quiet i = true := by
  induction is using dropReads.induct (view := vs) with
  | case1 =>
    simp_all [dropReads, quiet]
  | case2 =>
    rename_i hn ih
    rw [dropReads, ite_eq_right hn] at h
    intro i hi
    rcases List.mem_cons.mp hi with rfl | hi
    · rfl
    · exact ih (fun j hj => h j (List.mem_cons_of_mem _ hj)) i hi
  | case3 i k hn ih =>
    rw [dropReads] at h
    · simp_all
    · assumption
  | case4 => exact fun _ h => nomatch h

theorem Accepted.plain {ll : LLVMModule} {f : String} {p : Plan} {W minN : Nat} (h : Accepted ll f p W minN) :
    Plain ll (startName f) := by
  refine ⟨h.only, ?_⟩
  obtain ⟨g, h1, h2⟩ := h.loads
  have : shallow ll 2 (workerName f) = true := by
    simp only [shallow, h1, List.all_eq_true]
    intro b hb i hi
    have key : quiet i = true := by
      unfold workerFnOk at h2
      split at h2
      · simp only [Bool.and_eq_true, List.all_eq_true] at h2
        have q := worker_quiet (h2.2 b hb).1.1.1
        have q' : ∀ i ∈ (if (!p.extra.isEmpty) = true then dropReads (viewRegs _ g) else id) b.body, quiet i = true := fun i hi => by
          obtain ⟨_, _, hp⟩ := q i hi
          cases i <;> first | rfl | (simp [wordInstr] at hp; done)
        split at q'
        · exact dropReads_quiet _ _ q' i hi
        · exact q' i hi
      · cases h2
    cases i <;> first | rfl | cases key
  simp only [shallow, h.start]
  simpa [startFn, shallow] using this

/-! ## The run -/

theorem seq_ok {ll : LLVMModule} {f : String} {p : Plan} {W minN : Nat} (A : Accepted ll f p W minN)
    (O : Oracle) (gl : List (GlobalSym × BitVec 64)) {μ : ByteMem} {v : LLVMVal} {n : BitVec 64} {ex : List LVal} {xs : List (BitVec 64)} {q l : Nat}
    (hm : Heap μ) (G : Given μ p v n ex xs q l) :
    Gives ll O gl w64 (seqName f) ((n :: xs).map (.bits .i64)) μ (.bits .i64 (seqVal p n ex)) μ := by
  obtain ⟨_, _, g0, g, _, h1, hs, h2, h3⟩ := A.seq
  obtain ⟨_, _, hi⟩ := G.input
  obtain ⟨hl, hf⟩ := G.seq hm (G.rng (w := 0))
  exact seq_gives A.plan h1 h2 h3 hs O gl hl hf (seqK_runs A.plan hi).2

theorem worker_ok {ll : LLVMModule} {f : String} {p : Plan} {W minN : Nat} (A : Accepted ll f p W minN)
    (O : Oracle) (gl : List (GlobalSym × BitVec 64)) {μ : ByteMem} {v : LLVMVal} {n : BitVec 64} {ex : List LVal} {xs : List (BitVec 64)} {q l : Nat}
    (G : Given μ p v n ex xs q l) {m : ByteMem} {k : AllocBlock} {j : Nat} (hm : Heap m) (hk : k ∈ m.allocs) (h8 : k.base % 8 = 0)
    (hz : 32 + 8 * xs.length ≤ k.size) (w0 : word m (k.base + 8) = .bits .i64 n) (w1 : word m (k.base + 16) = .bits .i64 (BitVec.ofNat 64 W))
    (w2 : word m (k.base + 24) = .bits .i64 (BitVec.ofNat 64 j)) (wx : ∀ i v, xs[i]? = some v → word m (k.base + (32 + 8 * i)) = .bits .i64 v)
    (hi : Inp.In ⟨n, BitVec.ofNat 64 W, xs, q, l⟩ μ m) (hj : j < W) :
    Gives ll O gl w64 (workerName f) [.ptr (BitVec.ofNat 64 k.base)] m (.bits .i64 (chunkV p n ex W j)) m := by
  obtain ⟨_, _, g0, g, _, h1, hs, h2, h3⟩ := A.worker
  obtain ⟨_, _, hin⟩ := G.input
  obtain ⟨hl, hf⟩ := G.chunk hm hi (BitVec.ofNat 64 j)
  have hl' : xs.length + 3 = (chunkK p).params.length := hl
  refine worker_gives A.plan h1 h2 h3 hs O gl hm hk h8 (by omega) (as := n :: BitVec.ofNat 64 W :: BitVec.ofNat 64 j :: xs) (fun q hq => ?_) hf
    ((chunkK_ok A.plan hin).2.2 A.ltW hj)
  match q, hq with
  | 0, _ => exact w0
  | 1, _ => exact w1
  | 2, _ => exact w2
  | q + 3, hq =>
    have hq : q < xs.length := by omega
    have := wx q xs[q] (List.getElem?_eq_getElem hq)
    rw [show 8 + 8 * (q + 3) = 32 + 8 * q by omega, this]
    simp [hq]

theorem step_less (rc : RunCall) {st : ExecState} {d : RegName} {o : Operand} {a b : BitVec 64} (h : evalOperand st o = .bits .i64 a) :
    stepInstrBy rc st (.icmp d .ult (.int .i64) o (.constInt .i64 b)) =
      .inr (bindReg st d (.bits .i1 (if a.toNat < b.toNat then 1#1 else 0#1))) := by
  have h2 : evalOperand st (.constInt .i64 b) = .bits .i64 b := rfl
  simp only [stepInstrBy, h, h2, ↓reduceDIte]
  have : icmpEval .ult .i64 a b = decide (a.toNat < b.toNat) := rfl
  show Sum.inr (bindReg st d (.bits .i1 (if icmpEval .ult .i64 a b = true then 1#1 else 0#1))) = _
  rw [this]; simp only [decide_eq_true_eq]

theorem nR_old (p : Plan) : OpOldJ (tR p) 0 (nR p) := by
  cases p
  · exact .inl ⟨_, rfl, .inl (.inl ⟨0, 0, by simp [tR], rfl⟩)⟩
  · exact .inl ⟨_, rfl, .inl (.inl ⟨0, 1, by simp [tR], rfl⟩)⟩

theorem xR_old (p : Plan) : ∀ o ∈ xR p, OpOldJ (tR p) 0 o := by
  cases p
  · exact fun _ h => nomatch h
  · intro o ho
    obtain rfl := List.mem_singleton.mp ho
    exact .inl ⟨_, rfl, .inl (.inl ⟨6, 2, by simp [tR], rfl⟩)⟩

/-- **Main theorem.** `threadsOk` accepted the module; then every call of `f` returns what the code behind the loop
makes of the value of the sequential loop, whichever starts are refused, and leaves the memory of the caller as it was.
For a fold the argument is an array object of the caller (`Given`, `Arr`). -/
theorem threads_ok {m : Module} {ll : LLVMModule} {f : String} {p : Plan} {W minN : Nat}
    (h : threadsOk m ll f p W minN = true) (hn : Names ll f)
    {O : Oracle} (R : Runtime O) {gl : List (GlobalSym × BitVec 64)} {a : BitVec 64}
    (ha : gl.lookup (startName f) = some a) (T : Threads O R.Room rtNames ll gl (startName f) a)
    {μ : ByteMem} {v : LLVMVal} {n : BitVec 64} {ex : List LVal} {xs : List (BitVec 64)} {q l : Nat} (G : Given μ p v n ex xs q l)
    (hm : Heap μ) (hr : R.Room ((2 + T.cost) * W) μ) :
    ∃ μ', μ'.allocs = μ.allocs ∧ Keeps (fun _ => True) μ μ' ∧
      Gives ll O gl (retT p) f [v] μ (outV p (UInt64.ofBitVec (seqVal p n ex))) μ' := by
  have A := accepted h
  obtain ⟨b, E0, Ls, E, hb, hE0, hLs, hL, hpar⟩ := A.parent
  let fn : LLVMFn := { retTy := retT p, name := f, params := [argR p], blocks := parentBlocks f p W minN b E0 E (Ls.map Link.low) }
  let s0 : ExecState := bindReg { mem := μ, globals := gl } (argR p).name v
  obtain ⟨sh, Sh, mh, gh, nh, xh⟩ := G.head hm (ll := ll) (O := O) (s := s0) rfl (eval_bind ..)
  let s1 := bindReg sh (tmpReg (tR p)) (.bits .i1 (if n.toNat < (BitVec.ofNat 64 minN).toNat then 1#1 else 0#1))
  have u1 : Upd sh s1 (tmpReg (tR p)) _ := upd_plain
  have a1 : Aft (tR p) 0 sh { s1 with prevBlock := some "entry" } := (u1.later far_tmp).trans frame_prev.later
  have r1 := (a1.op (nR_old p)).trans nh
  have x1 : (xR p).map (evalOperand { s1 with prevBlock := some "entry" }) = xs.map (.bits .i64) :=
    (List.map_congr_left fun o ho => a1.op (xR_old p o ho)).trans xh
  have S1 : Steps ll O s0 (firstB p (low (headI p)) minN).body s1 := Sh.append (Steps.one fun rc => step_less rc nh)
  -- it is enough to run the blocks
  suffices ∃ μ', μ'.allocs = μ.allocs ∧ Keeps (fun _ => True) μ μ' ∧
      Ends ll O fn s0 (firstB p (low (headI p)) minN) (.returned (some (outV p (UInt64.ofBitVec (seqVal p n ex)))) μ') by
    obtain ⟨μ', h1, h2, h3⟩ := this
    refine ⟨μ', h1, h2, fun st dst e1 e2 => ?_⟩
    subst e1; subst e2
    exact Calls.fn (fn := fn) (s := s0) hn.intr hpar rfl rfl rfl h3
  have e0 : ("entry" == blkLabel 0) = false := beq_eq_false_iff_ne.mpr (entry_ne 0)
  by_cases hlt : n.toNat < (BitVec.ofNat 64 minN).toNat
  · refine ⟨μ, rfl, fun _ _ _ _ _ => rfl, ?_⟩
    have fb : findBlock fn (blkLabel 0) = some (seqB p f E0) := by
      show (parentBlocks f p W minN b E0 E (Ls.map Link.low)).find? _ = _
      simp only [parentBlocks, firstB, seqB, List.find?_cons, e0, beq_self_eq_true]
    refine Ends.condBr (b := firstB p (low (headI p)) minN) (x := 1#1) S1 (u1.new.trans (congrArg (LLVMVal.bits .i1) (ite_eq_left hlt))) rfl fb ?_
    let s2 : ExecState := { s1 with prevBlock := some "entry" }
    have hc := seq_ok A O gl hm G s2 (some (varReg 4 (tR p + 1))) mh gh
    let s3 : ExecState := bindReg { s2 with mem := μ } (varReg 4 (tR p + 1)) (.bits .i64 (seqVal p n ex))
    have r3 : evalOperand s3 (.reg (varReg 4 (tR p + 1))) = .bits .i64 (seqVal p n ex) := eval_bind ..
    obtain ⟨s4, e4, v4, m4⟩ := hE0.run (RC ll O 0) s3 (UInt64.ofBitVec (seqVal p n ex)) r3
    have t4 : Steps ll O s3 E0.ins s4 := Steps.of_all fun rc => (exec_rc hE0.calls rc _ s3).trans e4
    have args : ((LLVMType.int .i64, nR p) :: (xR p).map (LLVMType.int .i64, ·)).map (fun a => evalTypedOperand s2 a.1 a.2) = (n :: xs).map (.bits .i64) := by
      rw [List.map_cons, List.map_map]
      refine congr (congrArg _ ((old_typed (nR_old p) _ _).trans r1)) ?_
      exact (List.map_congr_left fun o ho => old_typed (xR_old p o ho) _ _).trans x1
    refine Ends.term ((Steps.call args hc).append t4) ⟨0, fun _ _ _ _ => ?_⟩
    show CalleeRes.returned (some (evalTypedOperand s4 _ E0.o)) s4.mem = _
    rw [m4]; exact congrArg (fun v => CalleeRes.returned (some v) μ) v4
  · let I : Inp := ⟨n, BitVec.ofNat 64 W, xs, q, l⟩
    have wn : (BitVec.ofNat 64 W).toNat = W := ofNat_toNat A.ltW
    have P : Par ll f gl a I (chunkV p n ex W) μ :=
      ⟨hn.rt, A.start, A.spawn, A.join, A.create, A.wait, A.plain, ha, fun O _ _ _ hm hk h8 hs w0 w1 w2 wx hi hj =>
        worker_ok A O gl G hm hk h8 hs w0 w1 w2 wx hi (Nat.lt_of_lt_of_eq hj wn)⟩
    let s2 : ExecState := { s1 with prevBlock := some "entry" }
    have ms : s2.mem = μ := mh
    have H0 : Hp R T I (chunkV p n ex W) μ s2.mem (blks [] ++ μ.allocs) [] [] (0 + (2 + T.cost) * W) := by
      rw [ms]
      exact ⟨hm, rfl, fun _ hk => hk, fun _ _ _ _ => rfl, fun _ hx => (by cases hx), fun _ hx => (by cases hx), T.none μ, by rw [Nat.zero_add]; exact hr, G.rng⟩
    have onO := (nR_old p).mono (Nat.le_trans (Nat.le_add_right _ _) hb) (Nat.le_refl 0)
    have hxl : (xR p).length ≤ 1 := by cases p <;> simp [xR]
    obtain ⟨cs, s3, t3, A3, l3, r3, h3⟩ := start_run P (r := 0) (b := b) (z0 := BitVec.ofNat 64 p.seed) onO
      (fun o ho => (xR_old p o ho).mono (Nat.le_trans (Nat.le_add_right _ _) hb) (Nat.le_refl 0)) hxl W 0 (st := s2) (l := [])
      (by show 0 + W ≤ (BitVec.ofNat 64 W).toNat; omega) gh r1 x1 rfl (fun _ hx => (by cases hx)) H0
    rw [Nat.zero_add] at l3
    obtain ⟨B, rest, μ', e1, e2, e3, e4, e5⟩ := collect_run P (fn := fn) (n := UInt64.ofBitVec n) (w := UInt64.ofNat W) rfl rfl onO (.inr ⟨_, _, rfl⟩) Ls 0 (b + 3 * W)
      (lbl := blkLabel 1) (phis := []) (o := wC p.seed) (z := UInt64.ofNat p.seed)
      (st := s2) (by rw [hLs]; exact l3) (by omega) r3 (A3.globals.trans gh) ((A3.op onO).trans r1) rfl hL (.inr ⟨_, _, rfl⟩) rfl h3 t3 (fun l hl => by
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
        show (parentBlocks f p W minN b E0 E (Ls.map Link.low)).find? _ = _
        simp only [parentBlocks, firstB, seqB, List.find?_cons, n0, n1 0 (by decide)]
        cases Ls <;> simp only [List.map_cons, List.map_nil, stage, testB, List.tail_cons, List.find?_cons, n1 1 (by decide)])
    refine ⟨μ', e3, e4, ?_⟩
    have fb : findBlock fn (blkLabel 1) = some B := by
      show (parentBlocks f p W minN b E0 E (Ls.map Link.low)).find? _ = _
      have e0 : ("entry" == blkLabel 1) = false := beq_eq_false_iff_ne.mpr (entry_ne 1)
      have e7 : (blkLabel 0 == blkLabel 1) = false := beq_eq_false_iff_ne.mpr fun h => by have := blkLabel_inj h; omega
      simp only [parentBlocks, firstB, seqB, List.find?_cons, e0, e7]
      exact (congrArg (List.find? _) e1).trans (by rw [List.find?_cons, e2, beq_self_eq_true])
    refine Ends.condBr (b := firstB p (low (headI p)) minN) (x := 0#1) S1 (u1.new.trans (congrArg (LLVMVal.bits .i1) (ite_eq_right hlt))) rfl fb ?_
    have : UInt64.ofBitVec (seqVal p n ex) = joinFrom p W (UInt64.ofBitVec n) (UInt64.ofNat W) (chunkV p n ex W) 0 Ls.length (UInt64.ofNat p.seed) := by
      obtain ⟨_, _, hi⟩ := G.input
      show (seqK p).run _ = _
      rw [← cuts_ok A.plan hi A.pos A.ltW, total, List.range_eq_range', hLs]; rfl
    rw [this]
    exact e5

end ThreadRules.LL
