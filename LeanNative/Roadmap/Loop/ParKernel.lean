import LeanNative.Roadmap.Loop.ParCalls

/-! # A call of a kernel without allocation, whatever the external functions do -/

set_option linter.unusedSimpArgs false

namespace LeanNative.Loop

open LeanNative.Backend.TargetIR LeanNative.Backend.LLVMAst

theorem loop_used {f : Nat → St → St} (hf : ∀ i s, (f i s).used = s.used) (d : Nat) :
    ∀ n i s, (loop f d n i s).used = s.used := by
  intro n
  induction n with
  | zero => intro i s; rfl
  | succ n ih => intro i s; exact (ih _ _).trans (hf _ _)

theorem while_used {c : St → Bool} {f : St → St} (hf : ∀ s, (f s).used = s.used) :
    ∀ n s, (whileLoop c f n s).used = s.used := by
  intro n
  induction n with
  | zero => intro s; rfl
  | succ n ih =>
    intro s; simp only [whileLoop]; split
    · exact (ih _).trans (hf _)
    · rfl

theorem par_exec_used (inp : Nat → ByteArray) (c : Stmt) (h : c.allocs = false) (s : St) :
    (c.exec inp s).used = s.used := by
  induction c generalizing s with
  | seq a b iha ihb =>
    simp only [Stmt.allocs, Bool.or_eq_false_iff] at h
    exact (ihb h.2 _).trans (iha h.1 _)
  | ite c a b iha ihb =>
    simp only [Stmt.allocs, Bool.or_eq_false_iff] at h
    simp only [Stmt.exec]; split
    · exact iha h.1 _
    · exact ihb h.2 _
  | for_ x lo hi step body ih =>
    simp only [Stmt.allocs] at h
    exact loop_used (f := fun i t => body.exec inp (t.setVar (.i64, x) (BitVec.ofNat 64 i)))
      (fun i t => ih h _) _ _ _ _
  | while_ fuel c body ih =>
    simp only [Stmt.allocs] at h
    exact while_used (ih h) _ _
  | alloc b size body ih => simp [Stmt.allocs] at h
  | store w b off e => simp only [Stmt.exec]; split <;> rfl
  | vstore n w b off e => simp only [Stmt.exec]; split <;> rfl
  | _ => rfl

theorem used_zero {k : K} (h : k.allocs = false) (xs : List Arg) : k.used xs = 0 := by
  obtain ⟨name, params, body, out⟩ := k
  simp only [K.allocs, Bool.or_eq_false_iff] at h
  cases out with
  | buf => simp at h
  | word w e => exact par_exec_used _ _ h.1 _
  | into e => exact par_exec_used _ _ h.1 _

/-- The allocator that serves no request. -/
def idle : Allocator where
  oracle := fun _ _ _ => none
  Room r _ := r = 0
  Heap _ := False
  room_mono := fun h h' => by omega
  room_cells := fun h _ _ => h
  calloc := fun _ _ _ _ _ h => by simp only [allocCost] at h; omega
  free := fun _ _ _ _ _ h => h.elim

/-- `lower k` calls nothing, and may be called from other code. -/
structure Quiet (k : K) : Prop where
  check : k.check = true
  into : k.out.isInto = true
  allocs : k.allocs = false
  quiet : quietFn (lower k) = true

theorem Quiet.name {k : K} (h : Quiet k) : reserved.contains k.name = false := by
  have hc := h.check
  simp only [K.check, Bool.and_eq_true, Bool.not_eq_true'] at hc; exact hc.1.2

/-- **A call of a kernel that calls nothing**: as `lower_into_correct`, but for all external
functions, and the allocator has nothing to do with it. -/
theorem quiet_call {k : K} (hq : Quiet k) {M : LLVMModule}
    (hM : M.fns.find? (fun f => f.name == k.name) = some (lower k)) {xs : List Arg}
    {vals : List LLVMVal} {m : ByteMem} (gl : List (GlobalSym × BitVec 64)) (hm : WF m)
    (ha : ArgsRep m k.params xs vals) (hb : k.inBounds xs = true) {p : BitVec 64}
    (hl : Lent m xs vals p (k.outSize xs)) :
    ∃ m', Fills m (k.denote xs) p (k.outSize xs) m' ∧ m'.nextAlloc = m.nextAlloc ∧
      ∀ (O : Oracle) (st : ExecState) (dst : Option RegName), st.mem = m → st.globals = gl →
        Calls M O st dst ptrTy k.name (vals ++ [.ptr p, .bits .i64 (k.outSize xs)])
          (back st dst ptrTy (some (.ptr p)) m') := by
  obtain ⟨s, m', h1, h2, h3⟩ := lower_into_runs idle k hm ha hb (used_zero hq.allocs xs)
    (st := { mem := m, globals := gl }) rfl hq.into hl (K.check_body hq.check)
  obtain ⟨entry, rest, h4, F, h5⟩ := h3.start
  have hs : s.mem = m := by
    have key : ∀ {ps vs} {a b : ExecState}, bindArgs a ps vs = some b → b.mem = a.mem := by
      intro ps
      induction ps with
      | nil =>
        intro vs a b h
        cases vs with
        | nil => simp only [bindArgs, Option.some.injEq] at h; rw [h]
        | cons v vs => simp [bindArgs] at h
      | cons p ps ih =>
        intro vs a b h
        cases vs with
        | nil => simp [bindArgs] at h
        | cons v vs => simp only [bindArgs] at h; exact (ih h).trans rfl
    exact key h1
  have hmem : entry ∈ (lower k).blocks := h4 ▸ List.mem_cons_self ..
  let rc0 : RunCall := fun s d _ t g a => extCall idle.oracle s d t g a
  have h6 : ∀ rc f, F ≤ f → execBlockBy rc (lower k) f s entry = .returned (some (.ptr p)) m' :=
    fun rc f hf => ((block_quiet hq.quiet rc rc0 f s entry hmem).1).trans
      (h5 f hf rc0 fun _ _ _ _ _ _ _ => rfl)
  refine ⟨m', h2, ?_, fun O st dst e1 e2 => ?_⟩
  · exact ((block_quiet hq.quiet rc0 rc0 F s entry hmem).2 _ _ (h6 rc0 F (Nat.le_refl _))).trans (by rw [hs])
  · subst e1; subst e2
    exact Calls.fn (fn := lower k) hq.name hM rfl h4 h1 ⟨F, fun f g _ hg => h6 _ g hg⟩

end LeanNative.Loop
