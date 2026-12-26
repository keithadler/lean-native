import LeanNative.Roadmap.Loop.Mach.Assign

/-!
# Register assignment is correct

A run of `c` gives a run of the assigned code. The two states agree on all live registers.
-/

namespace LeanNative.Loop.Mach

variable {R : Type}

structure Agree (ρ : R → Nat) (L : Live R) (s : MSt R) (t : MSt Nat) : Prop where
  x : ∀ r, (false, r) ∈ L → t.x (ρ r) = s.x r
  v : ∀ r, (true, r) ∈ L → t.v (ρ r) = s.v r
  m : t.m = s.m

variable {ρ : R → Nat} {L L' : Live R} {s : MSt R} {t : MSt Nat}

theorem Agree.mono (h : Agree ρ L s t) (hs : ∀ r ∈ L', r ∈ L) : Agree ρ L' s t :=
  ⟨fun r hr => h.x r (hs _ hr), fun r hr => h.v r (hs _ hr), h.m⟩

theorem Agree.opd {a : Opd R} (h : Agree ρ L s t) (hs : ∀ r ∈ a.uses, r ∈ L) :
    (a.map ρ).eval t = a.eval s := by
  cases a with
  | reg r => exact h.x r (hs _ (by simp [Opd.uses]))
  | imm v => rfl

theorem Agree.cond {c : Cond R} (h : Agree ρ L s t) (hs : ∀ r ∈ c.uses, r ∈ L) :
    (c.map ρ).eval t = c.eval s := by
  simp only [Cond.eval, Cond.map]
  rw [h.opd fun r hr => hs r (List.mem_append_left _ hr),
    h.opd fun r hr => hs r (List.mem_append_right _ hr)]

theorem Agree.rhs {r : Rhs R} (h : Agree ρ L s t) (hs : ∀ q ∈ r.uses, q ∈ L) :
    (r.map ρ).eval t = r.eval s := by
  cases r with
  | opd a => exact h.opd hs
  | bin op a b =>
    simp only [Rhs.uses, List.mem_append] at hs
    simp only [Rhs.eval, Rhs.map, h.opd fun r hr => hs r (.inl hr), h.opd fun r hr => hs r (.inr hr)]
  | ext sg w a => simp only [Rhs.eval, Rhs.map, h.opd hs]
  | cset c => simp only [Rhs.eval, Rhs.map, h.cond hs]
  | csel c a b =>
    simp only [Rhs.uses, List.mem_append] at hs
    simp only [Rhs.eval, Rhs.map, h.cond fun r hr => hs r (.inl hr),
      h.opd fun r hr => hs r (.inr (.inl hr)), h.opd fun r hr => hs r (.inr (.inr hr))]
  | pop a => simp only [Rhs.eval, Rhs.map, h.opd hs]
  | load w b o =>
    simp only [Rhs.uses, List.mem_cons] at hs
    simp only [Rhs.eval, Rhs.map, h.opd fun r hr => hs r (.inr hr), h.x b (hs _ (.inl rfl)), h.m]
  | lane k i a => simp only [Rhs.eval, Rhs.map, h.v a (hs _ (by simp [Rhs.uses]))]

theorem Agree.vrhs {r : VRhs R} (h : Agree ρ L s t) (hs : ∀ q ∈ r.uses, q ∈ L) :
    (r.map ρ).eval t = r.eval s := by
  cases r with
  | splat k a => simp only [VRhs.eval, VRhs.map, h.opd hs]
  | load b o =>
    simp only [VRhs.uses, List.mem_cons] at hs
    simp only [VRhs.eval, VRhs.map, h.opd fun r hr => hs r (.inr hr), h.x b (hs _ (.inl rfl)), h.m]
  | mov a => exact h.v a (hs _ (by simp [VRhs.uses]))
  | bin k op a b | cmp k op a b | ext n a b | compress k a b =>
    simp only [VRhs.eval, VRhs.map, h.v a (hs _ (by simp [VRhs.uses])), h.v b (hs _ (by simp [VRhs.uses]))]
  | blend c a b =>
    simp only [VRhs.eval, VRhs.map, h.v a (hs _ (by simp [VRhs.uses])), h.v b (hs _ (by simp [VRhs.uses])),
      h.v c (hs _ (by simp [VRhs.uses]))]

theorem Agree.vok {rd wr : BitVec 64 → Prop} {r : VRhs R} (h : Agree ρ L s t)
    (hs : ∀ q ∈ r.uses, q ∈ L) (hr : r.Ok rd wr s) : (r.map ρ).Ok rd wr t := by
  cases r with
  | load b o =>
    simp only [VRhs.uses, List.mem_cons] at hs
    simp only [VRhs.Ok, VRhs.map] at hr ⊢
    rwa [h.opd fun r hr => hs r (.inr hr), h.x b (hs _ (.inl rfl))]
  | _ => trivial

theorem Agree.ok {rd wr : BitVec 64 → Prop} {r : Rhs R} (h : Agree ρ L s t)
    (hs : ∀ q ∈ r.uses, q ∈ L) (hr : r.Ok rd wr s) : (r.map ρ).Ok rd wr t := by
  cases r with
  | load w b o =>
    simp only [Rhs.uses, List.mem_cons] at hs
    simp only [Rhs.Ok, Rhs.map] at hr ⊢
    rwa [h.opd fun r hr => hs r (.inr hr), h.x b (hs _ (.inl rfl))]
  | _ => trivial

theorem Rhs.src_eval {r : Rhs R} {a : R} (h : r.src = some a) : r = .opd (.reg a) := by
  unfold Rhs.src at h
  split at h
  · cases h; rfl
  · cases h

theorem VRhs.src_eval {r : VRhs R} {a : R} (h : r.src = some a) : r = .mov a := by
  unfold VRhs.src at h
  split at h <;> cases h
  rfl

variable [DecidableEq R]

theorem Live.mem_join (a b : Live R) (r : Bool × R) : r ∈ a.join b ↔ r ∈ a ∨ r ∈ b := by
  induction a with
  | nil => simp [Live.join]
  | cons q a ih =>
    have e : Live.join (q :: a) b = if q ∈ Live.join a b then Live.join a b else q :: Live.join a b :=
      rfl
    rw [e]
    split
    · next h =>
      rw [List.mem_cons, ih]
      constructor
      · rintro (h | h)
        · exact .inl (.inr h)
        · exact .inr h
      · rintro ((rfl | h) | h)
        · exact ih.1 h
        · exact .inl h
        · exact .inr h
    · rw [List.mem_cons, ih, List.mem_cons, or_assoc]

theorem free_ne {f : Bool} {d r : R} {q : Option R} (h : free ρ L f d q = true) (hr : (f, r) ∈ L)
    (hd : r ≠ d) (hq : some r ≠ q) : ρ r ≠ ρ d := by
  have := List.all_eq_true.1 h _ hr
  simp only [bne_self_eq_false, Bool.false_or, Bool.or_eq_true, beq_iff_eq, bne_iff_ne] at this
  rcases this with (h | h) | h
  · exact absurd h hd
  · exact h
  · exact absurd h hq

theorem assignIns_runs {rd wr : BitVec 64 → Prop} {i : Instr R} {c' : Code Nat}
    (h : assignIns ρ L i = some (c', L')) (hi : i.Ok rd wr s) (ha : Agree ρ L' s t) :
    ∃ t', Runs rd wr c' t t' ∧ Agree ρ L (i.exec s) t' := by
  cases i with
  | store w b o a =>
    simp only [assignIns, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    have hu : ∀ q, (q = (false, b) ∨ q ∈ o.uses ∨ q ∈ a.uses) → q ∈ Live.join ((false, b) :: (o.uses ++ a.uses)) L := by
      intro q hq
      simpa [Live.mem_join, or_assoc] using Or.inl hq
    have ho := ha.opd fun q hq => hu q (.inr (.inl hq))
    have hv := ha.opd fun q hq => hu q (.inr (.inr hq))
    have hb := ha.x b (hu _ (.inl rfl))
    refine ⟨_, .ins ?_, ?_, ?_, ?_⟩
    · simpa only [Instr.Ok, ho, hb] using hi
    · exact fun r hr => ha.x r ((Live.mem_join ..).2 (.inr hr))
    · exact fun r hr => ha.v r ((Live.mem_join ..).2 (.inr hr))
    · simp only [Instr.exec, ho, hb, hv, ha.m]
  | vstore b o a =>
    simp only [assignIns, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    have hu : ∀ q, (q = (false, b) ∨ q = (true, a) ∨ q ∈ o.uses) → q ∈ Live.join ((false, b) :: (true, a) :: o.uses) L := by
      intro q hq
      simpa [Live.mem_join, or_assoc] using Or.inl hq
    have ho := ha.opd fun q hq => hu q (.inr (.inr hq))
    have hv := ha.v a (hu _ (.inr (.inl rfl)))
    have hb := ha.x b (hu _ (.inl rfl))
    refine ⟨_, .ins ?_, ?_, ?_, ?_⟩
    · simpa only [Instr.Ok, ho, hb] using hi
    · exact fun r hr => ha.x r ((Live.mem_join ..).2 (.inr hr))
    · exact fun r hr => ha.v r ((Live.mem_join ..).2 (.inr hr))
    · simp only [Instr.exec, ho, hb, hv, ha.m]
  | set d r =>
    simp only [assignIns] at h
    split at h
    · split at h
      · next hd hf =>
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        have hu : ∀ q ∈ r.uses, q ∈ Live.join r.uses (L.filter (· ≠ (false, d))) :=
          fun q hq => (Live.mem_join ..).2 (.inl hq)
        have hk : ∀ q ∈ L, q ≠ (false, d) → q ∈ Live.join r.uses (L.filter (· ≠ (false, d))) :=
          fun q hq hn => (Live.mem_join ..).2 (.inr (by simp [hq, hn]))
        have he := ha.rhs hu
        split
        · next hm =>
          cases hs : r.src with
          | none => rw [hs] at hm; cases hm
          | some a =>
            rw [hs] at hm
            have hm : ρ a = ρ d := by simpa using hm
            have hr := Rhs.src_eval hs
            subst hr
            have hx := ha.x a (hu _ (by simp [Rhs.uses, Opd.uses]))
            refine ⟨t, .skip, ?_, fun q hq => ha.v q (hk _ hq (by simp)), ha.m⟩
            intro q hq
            by_cases hqd : q = d
            · subst hqd
              simp only [Instr.exec, upd_same, Rhs.eval, Opd.eval]
              rw [← hm, hx]
            · simp only [Instr.exec, upd_ne _ _ hqd]
              exact ha.x q (hk _ hq (by simpa using hqd))
        · next hm =>
          refine ⟨_, .ins (ha.ok hu hi), ?_, fun q hq => ha.v q (hk _ hq (by simp)), ha.m⟩
          intro q hq
          simp only [Instr.exec]
          by_cases hqd : q = d
          · subst hqd
            rw [upd_same, upd_same, he]
          · have hx := ha.x q (hk _ hq (by simpa using hqd))
            rw [upd_ne _ _ hqd]
            by_cases hqs : some q = r.src
            · have hr := Rhs.src_eval hqs.symm
              have hne : ρ q ≠ ρ d := fun e => hm (by rw [← hqs]; simp [e])
              rw [upd_ne _ _ hne, hx]
            · rw [upd_ne _ _ (free_ne hf hq hqd hqs), hx]
      · cases h
    · next hd =>
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      refine ⟨t, .skip, ?_, ha.v, ha.m⟩
      intro q hq
      have : q ≠ d := fun e => hd (e ▸ hq)
      simp only [Instr.exec, upd_ne _ _ this]
      exact ha.x q hq
  | vset d r =>
    simp only [assignIns] at h
    split at h
    · split at h
      · next hd hf =>
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        have hu : ∀ q ∈ r.uses, q ∈ Live.join r.uses (L.filter (· ≠ (true, d))) :=
          fun q hq => (Live.mem_join ..).2 (.inl hq)
        have hk : ∀ q ∈ L, q ≠ (true, d) → q ∈ Live.join r.uses (L.filter (· ≠ (true, d))) :=
          fun q hq hn => (Live.mem_join ..).2 (.inr (by simp [hq, hn]))
        have he := ha.vrhs hu
        split
        · next hm =>
          cases hs : r.src with
          | none => rw [hs] at hm; cases hm
          | some a =>
            rw [hs] at hm
            have hm : ρ a = ρ d := by simpa using hm
            have hr := VRhs.src_eval hs
            subst hr
            have hx := ha.v a (hu _ (by simp [VRhs.uses]))
            refine ⟨t, .skip, fun q hq => ha.x q (hk _ hq (by simp)), ?_, ha.m⟩
            intro q hq
            by_cases hqd : q = d
            · subst hqd
              simp only [Instr.exec, upd_same, VRhs.eval]
              rw [← hm, hx]
            · simp only [Instr.exec, upd_ne _ _ hqd]
              exact ha.v q (hk _ hq (by simpa using hqd))
        · next hm =>
          refine ⟨_, .ins (ha.vok hu hi), fun q hq => ha.x q (hk _ hq (by simp)), ?_, ha.m⟩
          intro q hq
          simp only [Instr.exec]
          by_cases hqd : q = d
          · subst hqd
            rw [upd_same, upd_same, he]
          · have hx := ha.v q (hk _ hq (by simpa using hqd))
            rw [upd_ne _ _ hqd]
            by_cases hqs : some q = r.src
            · have hr := VRhs.src_eval hqs.symm
              have hne : ρ q ≠ ρ d := fun e => hm (by rw [← hqs]; simp [e])
              rw [upd_ne _ _ hne, hx]
            · rw [upd_ne _ _ (free_ne hf hq hqd hqs), hx]
      · cases h
    · next hd =>
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      refine ⟨t, .skip, ha.x, ?_, ha.m⟩
      intro q hq
      have : q ≠ d := fun e => hd (e ▸ hq)
      simp only [Instr.exec, upd_ne _ _ this]
      exact ha.v q hq

theorem assign_runs {rd wr : BitVec 64 → Prop} {c : Code R} {s' : MSt R} (hr : Runs rd wr c s s') :
    ∀ {h : Hint R} {L L' : Live R} {c' : Code Nat} {t : MSt Nat}, assign ρ c h L = some (c', L') →
      Agree ρ L' s t → ∃ t', Runs rd wr c' t t' ∧ Agree ρ L s' t' := by
  induction hr with
  | skip =>
    intro h L L' c' t e ha
    simp only [assign, Option.some.injEq, Prod.mk.injEq] at e
    obtain ⟨rfl, rfl⟩ := e
    exact ⟨t, .skip, ha⟩
  | ins hi =>
    intro h L L' c' t e ha
    exact assignIns_runs e hi ha
  | seq _ _ i j =>
    intro h L L' c' t e ha
    cases h with
    | two h k =>
      simp only [assign, Option.bind_eq_bind, Option.bind_eq_some_iff, Prod.exists, Option.pure_def,
        Option.some.injEq, Prod.mk.injEq] at e
      obtain ⟨b', Lb, eb, a', La, ea, rfl, rfl⟩ := e
      obtain ⟨u, ru, hu⟩ := i ea ha
      obtain ⟨w, rw', hw⟩ := j eb hu
      exact ⟨w, .seq ru rw', hw⟩
    | _ => simp [assign] at e
  | iteT hc _ i =>
    intro h L L' c' t e ha
    cases h with
    | two h k =>
      simp only [assign, Option.bind_eq_bind, Option.bind_eq_some_iff, Prod.exists, Option.pure_def,
        Option.some.injEq, Prod.mk.injEq] at e
      obtain ⟨a', La, ea, b', Lb, eb, rfl, rfl⟩ := e
      obtain ⟨u, ru, hu⟩ := i ea (ha.mono fun r hr => by simp [Live.mem_join, hr])
      exact ⟨u, .iteT (by rw [ha.cond fun r hr => by simp [Live.mem_join, hr]]; exact hc) ru, hu⟩
    | _ => simp [assign] at e
  | iteF hc _ i =>
    intro h L L' c' t e ha
    cases h with
    | two h k =>
      simp only [assign, Option.bind_eq_bind, Option.bind_eq_some_iff, Prod.exists, Option.pure_def,
        Option.some.injEq, Prod.mk.injEq] at e
      obtain ⟨a', La, ea, b', Lb, eb, rfl, rfl⟩ := e
      obtain ⟨u, ru, hu⟩ := i eb (ha.mono fun r hr => by simp [Live.mem_join, hr])
      exact ⟨u, .iteF (by rw [ha.cond fun r hr => by simp [Live.mem_join, hr]]; exact hc) ru, hu⟩
    | _ => simp [assign] at e
  | stop _ hc i =>
    intro h L L' c' t e ha
    cases h with
    | loop H h k =>
      simp only [assign, Option.bind_eq_bind, Option.bind_eq_some_iff, Prod.exists, Option.pure_def,
        Option.ite_none_right_eq_some, Option.some.injEq, Prod.mk.injEq, List.all_eq_true,
        decide_eq_true_eq] at e
      obtain ⟨b', Lb, eb, p', Lp, ep, hs, rfl, rfl⟩ := e
      obtain ⟨u, ru, hu⟩ := i ep (ha.mono hs)
      exact ⟨u, .stop ru (by rw [hu.cond fun r hr => by simp [Live.mem_join, hr]]; exact hc),
        hu.mono fun r hr => by simp [Live.mem_join, hr]⟩
    | _ => simp [assign] at e
  | next _ hc _ _ i j l =>
    intro h L L' c' t e ha
    cases h with
    | loop H h k =>
      have e' := e
      simp only [assign, Option.bind_eq_bind, Option.bind_eq_some_iff, Prod.exists, Option.pure_def,
        Option.ite_none_right_eq_some, Option.some.injEq, Prod.mk.injEq, List.all_eq_true,
        decide_eq_true_eq] at e
      obtain ⟨b', Lb, eb, p', Lp, ep, hs, rfl, rfl⟩ := e
      obtain ⟨u, ru, hu⟩ := i ep (ha.mono hs)
      obtain ⟨w, rw', hw⟩ := j eb (hu.mono fun r hr => by simp [Live.mem_join, hr])
      obtain ⟨z, rz, hz⟩ := l e' hw
      exact ⟨z, .next ru (by rw [hu.cond fun r hr => by simp [Live.mem_join, hr]]; exact hc) rw' rz, hz⟩
    | _ => simp [assign] at e

end LeanNative.Loop.Mach
