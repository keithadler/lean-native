import LeanNative.Roadmap.Loop.Main

/-!
# Calls

`Steps` runs straight-line code that contains calls, for all large fuels. Code without calls and
`alloca` (`quiet`) gives the same result for every handler of calls, and allocates nothing.
-/

set_option linter.unusedSimpArgs false

namespace LeanNative.Loop

open LeanNative.Backend.TargetIR LeanNative.Backend.LLVMAst

/-! ## Code without calls -/

/-- Neither a call nor an `alloca`. -/
def quiet : LLVMInstr → Bool
  | .call .. | .alloca .. => false
  | _ => true

def quietFn (fn : LLVMFn) : Bool := fn.blocks.all fun b => b.body.all quiet

theorem step_quiet_rc {i : LLVMInstr} (h : quiet i = true) (rc rc' : RunCall) (st : ExecState) :
    stepInstrBy rc st i = stepInstrBy rc' st i := by
  cases i <;> first | rfl | cases h

theorem step_quiet_next {i : LLVMInstr} (h : quiet i = true) {rc : RunCall} {st st' : ExecState}
    (e : stepInstrBy rc st i = .inr st') : st'.mem.nextAlloc = st.mem.nextAlloc := by
  cases i <;> first
    | (cases h; done)
    | (simp only [stepInstrBy, binResult, divOrRem, shiftResult, floatResult, gepResult] at e
       repeat' split at e
       all_goals first
         | (cases e; done)
         | (cases e; rfl)
         | (cases e; exact (writeBytes_allocs _ _ _).2))

theorem exec_quiet_rc {is : List LLVMInstr} (h : is.all quiet = true) (rc rc' : RunCall)
    (st : ExecState) : execInstrsBy rc st is = execInstrsBy rc' st is := by
  induction is generalizing st with
  | nil => rfl
  | cons i r ih =>
    simp only [List.all_cons, Bool.and_eq_true] at h
    simp only [execInstrsBy, step_quiet_rc h.1 rc rc']
    split
    · rfl
    · exact ih h.2 _

theorem exec_quiet_next {is : List LLVMInstr} (h : is.all quiet = true) {rc : RunCall}
    {st st' : ExecState} (e : execInstrsBy rc st is = .inr st') :
    st'.mem.nextAlloc = st.mem.nextAlloc := by
  induction is generalizing st with
  | nil => cases e; rfl
  | cons i r ih =>
    simp only [List.all_cons, Bool.and_eq_true] at h
    simp only [execInstrsBy] at e
    split at e
    · cases e
    · rename_i s1 e1
      exact (ih h.2 e).trans (step_quiet_next h.1 e1)

theorem commitPhis_mem (bs : List (RegName × LLVMVal)) (st : ExecState) :
    (commitPhis st bs).mem = st.mem := by
  unfold commitPhis
  induction bs generalizing st with
  | nil => rfl
  | cons b bs ih => exact (ih _).trans rfl

theorem block_quiet {fn : LLVMFn} (h : quietFn fn = true) (rc rc' : RunCall) :
    ∀ (k : Nat) (st : ExecState) (b : LLVMBlock), b ∈ fn.blocks →
    execBlockBy rc fn k st b = execBlockBy rc' fn k st b ∧
    ∀ rv m, execBlockBy rc fn k st b = .returned rv m → m.nextAlloc = st.mem.nextAlloc := by
  intro k
  induction k with
  | zero => intro st b _; exact ⟨rfl, fun _ _ e => by cases e⟩
  | succ k ih =>
    intro st b hb
    have hq : b.body.all quiet = true := List.all_eq_true.mp h b hb
    simp only [execBlockBy, exec_quiet_rc hq rc rc']
    generalize hs : commitPhis st (evalPhis st st.prevBlock b.phis) = s0
    have hs0 : s0.mem = st.mem := by rw [← hs]; exact commitPhis_mem _ _
    cases e : execInstrsBy rc' s0 b.body with
    | inl o =>
      cases o with
      | returned rv => exact ⟨rfl, fun _ _ e => by cases e; rw [hs0]⟩
      | ub => exact ⟨rfl, fun _ _ e => by cases e⟩
      | outOfFuel => exact ⟨rfl, fun _ _ e => by cases e⟩
    | inr s1 =>
      have h1 : s1.mem.nextAlloc = st.mem.nextAlloc := by rw [← hs0]; exact exec_quiet_next hq e
      have go : ∀ l b', findBlock fn l = some b' →
          execBlockBy rc fn k { s1 with prevBlock := some b.label } b' =
            execBlockBy rc' fn k { s1 with prevBlock := some b.label } b' ∧
          ∀ rv m, execBlockBy rc fn k { s1 with prevBlock := some b.label } b' = .returned rv m →
            m.nextAlloc = st.mem.nextAlloc := fun l b' e' => by
        obtain ⟨g1, g2⟩ := ih { s1 with prevBlock := some b.label } b' (List.mem_of_find?_eq_some e')
        exact ⟨g1, fun rv m e => (g2 rv m e).trans h1⟩
      simp only []
      split
      all_goals (repeat' split)
      all_goals first
        | exact go _ _ ‹_›
        | exact ⟨rfl, fun _ _ e => by cases e <;> exact h1⟩

/-! ## Running code with calls -/

/-- The handler of calls in a function of `M` called with fuel `f + 1`. -/
abbrev RC (M : LLVMModule) (O : Oracle) (f : Nat) : RunCall :=
  fun s d c r g a => runCallWith M f s d c r g a O

/-- The code `is` leads from `st` to `st'`, for all large fuels. -/
def Steps (M : LLVMModule) (O : Oracle) (st : ExecState) (is : List LLVMInstr) (st' : ExecState) :
    Prop := ∃ F, ∀ f, F ≤ f → execInstrsBy (RC M O f) st is = .inr st'

/-- A call of `g` from `st` leads to `st'`, for all large fuels. -/
def Calls (M : LLVMModule) (O : Oracle) (st : ExecState) (dst : Option RegName) (ty : LLVMType)
    (g : GlobalSym) (args : List LLVMVal) (st' : ExecState) : Prop :=
  ∃ F, ∀ f, F ≤ f → runCallWith M f st dst .ccc ty g args O = .inr st'

/-- Block `b` of `fn`, entered in `st`, ends with `res`, for all large fuels. -/
def Ends (M : LLVMModule) (O : Oracle) (fn : LLVMFn) (st : ExecState) (b : LLVMBlock)
    (res : CalleeRes) : Prop :=
  ∃ F, ∀ f k, F ≤ f → F ≤ k → execBlockBy (RC M O f) fn k st b = res

variable {M : LLVMModule} {O : Oracle}

theorem Steps.nil (st : ExecState) : Steps M O st [] st := ⟨0, fun _ _ => rfl⟩

theorem Steps.append {a b : List LLVMInstr} {s t u : ExecState} (h : Steps M O s a t)
    (h' : Steps M O t b u) : Steps M O s (a ++ b) u := by
  obtain ⟨F, h⟩ := h
  obtain ⟨F', h'⟩ := h'
  exact ⟨max F F', fun f hf => by
    rw [execInstrs_append _ _ _ _ _ (h f (by omega))]; exact h' f (by omega)⟩

theorem Steps.of_all {is : List LLVMInstr} {s t : ExecState}
    (h : ∀ rc, execInstrsBy rc s is = .inr t) : Steps M O s is t := ⟨0, fun _ _ => h _⟩

theorem Steps.one {i : LLVMInstr} {s t : ExecState} (h : ∀ rc, stepInstrBy rc s i = .inr t) :
    Steps M O s [i] t := .of_all fun rc => by simp only [execInstrsBy, h]

theorem Steps.cons {i : LLVMInstr} {r : List LLVMInstr} {s t u : ExecState}
    (h : ∀ rc, stepInstrBy rc s i = .inr t) (h' : Steps M O t r u) : Steps M O s (i :: r) u :=
  (Steps.one h).append h'

theorem Steps.call {st st' : ExecState} {dst : Option RegName} {ty : LLVMType} {g : GlobalSym}
    {args : List (LLVMType × Operand)} {vs : List LLVMVal}
    (ha : args.map (fun a => evalTypedOperand st a.1 a.2) = vs) (h : Calls M O st dst ty g vs st')
    (ht : (ty == pclTy) = false := by first | rfl | simp [pclTy] | decide)
    (hu : (ty == cmpTy) = false := by first | rfl | simp [cmpTy] | decide) :
    Steps M O st [.call dst ty g args] st' := by
  obtain ⟨F, h⟩ := h
  refine ⟨F, fun f hf => ?_⟩
  simp only [execInstrsBy, stepInstrBy, ha, ht, hu, Bool.and_false, Bool.false_and, Bool.false_eq_true, ite_false, RC, h f hf]

/-- The state after a call: `rv` goes to the destination. -/
def back (st : ExecState) (dst : Option RegName) (ty : LLVMType) (rv : Option LLVMVal) (m : ByteMem) :
    ExecState :=
  match dst with
  | none => { st with mem := m }
  | some d => match rv with
    | some v => bindReg { st with mem := m } d v
    | none => if ty == .void then { st with mem := m } else bindReg { st with mem := m } d .poison

theorem Calls.fn {fn : LLVMFn} {st s : ExecState} {dst : Option RegName} {ty : LLVMType}
    {args : List LLVMVal} {entry : LLVMBlock} {rest : List LLVMBlock} {rv : Option LLVMVal}
    {m : ByteMem} (hn : reserved.contains fn.name = false)
    (hf : M.fns.find? (fun f => f.name == fn.name) = some fn) (hc : fn.cc = .ccc)
    (hb : fn.blocks = entry :: rest)
    (ha : bindArgs { mem := st.mem, globals := st.globals } fn.params args = some s)
    (h : Ends M O fn s entry (.returned rv m)) :
    Calls M O st dst ty fn.name args (back st dst ty rv m) := by
  obtain ⟨F, h⟩ := h
  refine ⟨F + 1, fun f hf' => ?_⟩
  obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by omega⟩
  obtain ⟨n1, n2⟩ := intrinsic_none hn args
  have h6 := h g (g + 1) (by omega) (by omega)
  have hcc : (fn.cc != CallingConv.ccc) = false := by rw [hc]; rfl
  simp only [runCallWith, n1, n2, hf, Bool.false_eq_true, ite_false, hcc, hb, ha]
  rw [h6]
  unfold back
  cases dst with
  | none => rfl
  | some d =>
    cases rv with
    | some v => rfl
    | none => simp only []; split <;> rfl

theorem Calls.ext {g : GlobalSym} {st : ExecState} {dst : Option RegName} {ty : LLVMType}
    {args : List LLVMVal} {v : LLVMVal} {m : ByteMem} (h1 : (g == "llvm.trap") = false)
    (h2 : intrinsicResult g args = none) (hf : M.fns.find? (fun f => f.name == g) = none)
    (h : O g args st.mem = some ⟨some v, m⟩) :
    Calls M O st dst ty g args (back st dst ty (some v) m) := by
  refine ⟨1, fun f hf' => ?_⟩
  obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by omega⟩
  simp only [runCallWith, h1, h2, hf, h, Bool.false_eq_true, ite_false]
  cases dst <;> rfl

theorem Calls.void {g : GlobalSym} {st : ExecState} {ty : LLVMType}
    {args : List LLVMVal} {v : Option LLVMVal} {m : ByteMem} (h1 : (g == "llvm.trap") = false)
    (h2 : intrinsicResult g args = none) (hf : M.fns.find? (fun f => f.name == g) = none)
    (h : O g args st.mem = some ⟨v, m⟩) :
    Calls M O st none ty g args { st with mem := m } := by
  refine ⟨1, fun f hf' => ?_⟩
  obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by omega⟩
  simp only [runCallWith, h1, h2, hf, h, Bool.false_eq_true, ite_false]

theorem Ends.ret {fn : LLVMFn} {st st' : ExecState} {b : LLVMBlock} {rv : Option LLVMVal}
    (hp : b.phis = []) (h : Steps M O st b.body st')
    (ht : ∀ rc f, stepTerm rc fn f b.label b.term st' = .returned rv st'.mem) :
    Ends M O fn st b (.returned rv st'.mem) := by
  obtain ⟨F, h⟩ := h
  obtain ⟨l, ph, body, t⟩ := b
  obtain rfl : ph = [] := hp
  refine ⟨F + 1, fun f k h1 h2 => ?_⟩
  obtain ⟨k, rfl⟩ : ∃ g, k = g + 1 := ⟨k - 1, by omega⟩
  rw [execBlock_eq (st' := st') (h f (by omega))]
  exact ht _ _

theorem Ends.cond {fn : LLVMFn} {st st' : ExecState} {b b' : LLVMBlock} {res : CalleeRes}
    {c : Operand} {x : BitVec 1} {t e : BlockLabel}
    (hp : b.phis = []) (h : Steps M O st b.body st') (hc : evalOperand st' c = .bits .i1 x)
    (ht : b.term = .condBr c t e) (hf : findBlock fn (if x == 1#1 then t else e) = some b')
    (h' : Ends M O fn { st' with prevBlock := some b.label } b' res) : Ends M O fn st b res := by
  obtain ⟨F, h⟩ := h
  obtain ⟨F', h'⟩ := h'
  obtain ⟨l, ph, body, tt⟩ := b
  obtain rfl : ph = [] := hp
  obtain rfl : tt = _ := ht
  refine ⟨max F F' + 1, fun f k h1 h2 => ?_⟩
  obtain ⟨k, rfl⟩ : ∃ g, k = g + 1 := ⟨k - 1, by omega⟩
  rw [execBlock_eq (st' := st') (h f (by omega))]
  simp only [stepTerm, hc]
  have go : ∀ o : Option LLVMBlock, o = some b' → (match o with
      | none => CalleeRes.ub "branch to missing block"
      | some next => execBlockBy (RC M O f) fn k { st' with prevBlock := some l } next) = res :=
    fun _ e => e ▸ h' f k (by omega) (by omega)
  exact go _ hf

end LeanNative.Loop
