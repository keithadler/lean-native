import LeanNative.Roadmap.Loop.ParMain

/-!
# The parallel code computes the sequential kernel

`Par.correct_slices` and `Par.correct_reduce`: like `lower_into_correct` for `P.seq`, but the code
that runs is `P.parModule W`. `Par.ok` decides all that is asked of the program itself.
-/

set_option linter.unusedSimpArgs false

namespace LeanNative.Loop

open LeanNative.Backend.TargetIR LeanNative.Backend.LLVMAst
open ThreadRules (startFn spawnFn joinFn startName spawnName joinName workerName)

namespace Par

variable {P : Par} {M : LLVMModule} {W : Nat} {A : Allocator} {e : BitVec 64} {xs : List Arg}
  {vs : List LLVMVal} {p : BitVec 64}

/-- The size of the caller's buffer is the same for the sequential and the parallel code. -/
theorem seq_outSize : P.seq.outSize xs = BitVec.ofNat 64 (P.total (P.rounds xs)) := by
  cases hK : P.kind with
  | slices s =>
    simp only [K.outSize, seq, hK, total]
    show BitVec.mul (P.count.eval (P.vars0 xs)) (BitVec.ofNat 64 s) = _
    rw [ofNat_rounds]
    exact (BitVec.ofNat_mul _ _).symm
  | reduce u o j => simp only [K.outSize, seq, hK, total]; rfl

theorem shaped_of_rep {m : ByteMem} (h : ArgsRep m P.params xs vs) : P.shaped xs = true := by
  obtain ⟨_, _, _, _, _, _, a6, _⟩ := bind_ok h (j := 0) (st := { mem := m }) (zero_bound _) (zero_rel _)
  exact a6

/-- What a call of the parallel function does: it is as if `P.seq` had run, and the allocator can go on. -/
def RunsAsSeq (M : LLVMModule) (P : Par) (A : Allocator) (st : ExecState) (xs : List Arg)
    (vs : List LLVMVal) (p : BitVec 64) : Prop :=
  ∃ F m', Fills st.mem (P.seq.denote xs) p (P.seq.outSize xs) m' ∧ A.Room 0 m' ∧
    ∀ f, F ≤ f → ∀ dst,
    runCallWith M f st (some dst) .ccc ptrTy P.name (vs ++ [.ptr p, .bits .i64 (P.seq.outSize xs)]) A.oracle =
      .inr (bindReg { st with mem := m' } dst (.ptr p))

/-- **Writes into disjoint slices.** -/
theorem correct_slices {s : Nat} (hk : P.kind = .slices s) (hL : Linked M P W) (st : ExecState)
    (T : Threads A M st.globals (startName P.name) e)
    (he : st.globals.lookup (startName P.name) = some e) (hal : ∀ k, A.Heap k → k.base % 8 = 0)
    (hm : WF st.mem) (ha : ArgsRep st.mem P.params xs vs) (hok : P.seq.inBounds xs = true)
    (ht : P.rounds xs * s < 2 ^ 63) (hl : Lent st.mem xs vs p (P.seq.outSize xs))
    (hr : A.Room (W * T.cost + allocCost (P.ctlSize W)) st.mem) : RunsAsSeq M P A st xs vs p := by
  have hx := shaped_of_rep ha
  have h := lower_correct hL st T he hal hm ha ((slices_ok hk hL.indep hx ht hL.pos).mp hok)
    (by simp only [total, hk]; exact ht) (seq_outSize ▸ hl) hr
  rw [slices_par hk hL.indep hx ht hL.pos, ← seq_outSize] at h
  exact h

theorem width_small (hW : P.ctlSize W < 2 ^ 63) : W * (8 * P.width) < 2 ^ 63 := by
  unfold ctlSize sumAt at hW
  rw [Nat.mul_comm]; omega

/-- **A reduction**, if the summaries split: for an associative join with its unit, by
`Splits.of_assoc`, always. -/
theorem correct_reduce {u : List (BitVec 64)} {one join : List (Exp .i64)}
    (hk : P.kind = .reduce u one join) (hL : Linked M P W) (st : ExecState)
    (T : Threads A M st.globals (startName P.name) e)
    (he : st.globals.lookup (startName P.name) = some e) (hal : ∀ k, A.Heap k → k.base % 8 = 0)
    (hm : WF st.mem) (ha : ArgsRep st.mem P.params xs vs) (hok : P.seq.inBounds xs = true)
    {S : Nat → Nat → List (BitVec 64)}
    (hS : Splits (P.joinW join) u (P.value one xs) (P.rounds xs) S)
    (hl : Lent st.mem xs vs p (P.seq.outSize xs))
    (hr : A.Room (W * T.cost + allocCost (P.ctlSize W)) st.mem) : RunsAsSeq M P A st xs vs p := by
  have hx := shaped_of_rep ha
  have hs := hL.small
  have hw := width_small hs
  have hu : 8 * P.width < 2 ^ 63 := Nat.lt_of_le_of_lt (Nat.le_mul_of_pos_left _ hL.pos) hw
  have h := lower_correct hL st T he hal hm ha (reduce_ok hk hL.indep hx hL.pos hw hok).1
    (by simp only [total, hk]; exact hu) (seq_outSize ▸ hl) hr
  rw [reduce_par hk hL.indep hx hS hL.pos hw, ← seq_outSize] at h
  exact h

/-! ## The check of a program -/

def quietB (k : K) : Bool := k.check && k.out.isInto && !k.allocs && quietFn (lower k)

theorem quietB_ok {k : K} (h : quietB k = true) : Quiet k := by
  simp only [quietB, Bool.and_eq_true, Bool.not_eq_true'] at h
  exact ⟨h.1.1.1, h.1.1.2, h.1.2, h.2⟩

/-- Names that no function of the module may have. -/
def taken : List String := reserved ++ ["pthread_create", "pthread_join", "abort"]

/-- All that is asked of a program and a number of chunks. -/
def ok (P : Par) (W : Nat) : Bool :=
  P.indep && quietB P.chunk && (!P.isReduce || quietB (P.combine W)) &&
  decide (0 < W) && decide (P.ctlSize W < 2 ^ 63) &&
  decide ((P.parFns W).map (·.name)).Nodup && (P.parFns W).all fun fn => !taken.contains fn.name

theorem find_name {l : List LLVMFn} (h : (l.map (·.name)).Nodup) {fn : LLVMFn} (hf : fn ∈ l) :
    l.find? (fun f => f.name == fn.name) = some fn := by
  induction l with
  | nil => cases hf
  | cons g l ih =>
    rw [List.map_cons, List.nodup_cons] at h
    rcases List.mem_cons.mp hf with rfl | hf
    · simp
    · have : (g.name == fn.name) = false := by
        rw [beq_eq_false_iff_ne]; exact fun e => h.1 (e ▸ List.mem_map_of_mem hf)
      rw [List.find?_cons, this]; exact ih h.2 hf

theorem getArgs_quiet {p : Operand} (ts : List LLVMType) (a n : Nat) : (getArgs p a n ts).all quiet = true := by
  induction ts generalizing a n with
  | nil => rfl
  | cons t r ih => simp [getArgs, quiet, gep, ih]

theorem shallow_quiet {M : LLVMModule} {fn : LLVMFn} (h : M.fns.find? (fun f => f.name == fn.name) = some fn)
    (hq : quietFn fn = true) (n : Nat) : ThreadRules.LL.shallow M (n + 1) fn.name = true := by
  simp only [ThreadRules.LL.shallow, h, List.all_eq_true]
  intro b hb i hi
  have := List.all_eq_true.mp (List.all_eq_true.mp hq b hb) i hi
  cases i <;> first | rfl | cases this

/-- The start function calls the worker, which calls the code of the chunk, which calls nothing. -/
theorem shallow_start {M : LLVMModule} (h1 : M.fns.find? (fun f => f.name == startName P.name) = some (startFn P.name))
    (h2 : M.fns.find? (fun f => f.name == workerName P.name) = some P.workerFn)
    (h3 : M.fns.find? (fun f => f.name == (lower P.chunk).name) = some (lower P.chunk))
    (hq : quietFn (lower P.chunk) = true) : ThreadRules.LL.shallow M 3 (startName P.name) = true := by
  have a1 : ThreadRules.LL.shallow M 1 P.chunk.name = true := shallow_quiet h3 hq 0
  have a2 : ThreadRules.LL.shallow M 2 (workerName P.name) = true := by
    rw [ThreadRules.LL.shallow, h2]
    simp only [workerFn, List.all_cons, List.all_nil, List.all_append, a1, Bool.and_true, List.all_eq_true]
    intro i hi
    have := List.all_eq_true.mp (getArgs_quiet P.slotTys 0 1) i hi
    cases i <;> first | rfl | cases this
  rw [ThreadRules.LL.shallow, h1]
  simp [startFn, a2]

/-- **The check is right**: the module has all that the theorems need. -/
theorem ok_linked (h : P.ok W = true) : Linked (P.parModule W) P W := by
  simp only [ok, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩ := h
  have hf : ∀ fn ∈ P.parFns W, (P.parModule W).fns.find? (fun f => f.name == fn.name) = some fn :=
    fun fn h => find_name h6 h
  have hn : ∀ fn ∈ P.parFns W, taken.contains fn.name = false := fun fn h => by
    simpa using List.all_eq_true.mp h7 fn h
  have hr : ∀ fn ∈ P.parFns W, reserved.contains fn.name = false := fun fn h => by
    have := hn fn h
    rw [taken, List.contains_append, Bool.or_eq_false_iff] at this; exact this.1
  have hx : ∀ g, taken.contains g = true → (P.parModule W).fns.find? (fun f => f.name == g) = none :=
    fun g hg => List.find?_eq_none.mpr fun fn hfn e => by
      have e' : fn.name = g := by simpa using e
      have := hn fn hfn
      rw [e', hg] at this; cases this
  have m1 : startFn P.name ∈ P.parFns W := by simp [parFns]
  have m2 : spawnFn P.name ∈ P.parFns W := by simp [parFns]
  have m3 : joinFn P.name ∈ P.parFns W := by simp [parFns]
  have m4 : finishFn P.name ∈ P.parFns W := by simp [parFns]
  have m5 : P.workerFn ∈ P.parFns W := by simp [parFns]
  refine ⟨⟨hf, fun g hg => hx g (by rcases hg with rfl | rfl | rfl | rfl <;> decide)⟩,
    ⟨fun g hg => ?_, hf _ m1, hf _ m2, hf _ m3, hf _ m4, hx _ (by decide), hx _ (by decide), ⟨rfl, ?_⟩⟩,
    hr (P.parentFn W) (by simp [parFns]), h1, quietB_ok h2, fun hi => ?_, h4, h5⟩
  · rcases hg with rfl | rfl | rfl | rfl | rfl
    · exact hr _ m1
    · exact hr _ m2
    · exact hr _ m3
    · exact hr _ m4
    · exact hr _ m5
  · exact shallow_start (hf _ m1) (hf _ m5) (hf (lower P.chunk) (by simp [parFns])) (quietB_ok h2).quiet
  · rcases h3 with h3 | h3
    · rw [hi] at h3; cases h3
    · exact quietB_ok h3

end Par

end LeanNative.Loop
