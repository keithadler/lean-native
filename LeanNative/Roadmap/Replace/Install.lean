import LeanNative.Roadmap.Replace.LowerProof

/-! # Step 2a: `install`, which replaces one declaration of a module by the lowered kernel -/

namespace LeanNative.Replace

open LeanNative.IR LeanNative.IR.LNIR0 LeanNative.Semantics

/-- The list around the first declaration of that name. -/
def splitAtName (name : String) : List Decl → Option (List Decl × Decl × List Decl)
  | [] => none
  | d :: ds =>
      if d.name = name then some ([], d, ds)
      else (splitAtName name ds).map fun (pre, e, post) => (d :: pre, e, post)

/-- Replaces the declaration `name` by `lower name k`. `none` if there is no such declaration or more
than one, if its interface is not that of `k`, if it has no parameters, or if the name is also
declared external or the wrapper of a constant read. -/
def install (m : LNIR0.Module) (name : String) (k : K) : Option LNIR0.Module :=
  match splitAtName name m.decls with
  | none => none
  | some (pre, d, post) =>
      if k.params ≠ [] ∧ sig d = k.sig ∧ d.retTy = .scalar .i64 ∧
          (∀ e ∈ post, e.name ≠ name) ∧ (∀ s ∈ m.externSigs, s.1 ≠ name) ∧
          (∀ r ∈ m.constReads, r.1 ≠ name) then
        some { m with decls := pre ++ lower name k :: post }
      else none

theorem splitAtName_some {name : String} : ∀ {ds pre d post},
    splitAtName name ds = some (pre, d, post) →
    ds = pre ++ d :: post ∧ d.name = name ∧ ∀ e ∈ pre, e.name ≠ name := by
  intro ds
  induction ds with
  | nil => intro _ _ _ h; simp [splitAtName] at h
  | cons a ds ih =>
    intro pre d post h
    unfold splitAtName at h
    split at h
    · next ha => cases h; exact ⟨rfl, ha, nofun⟩
    · next ha =>
      simp only [Option.map_eq_some_iff, Prod.exists] at h
      obtain ⟨p, e, q, hs, he⟩ := h
      cases he
      obtain ⟨h1, h2, h3⟩ := ih hs
      exact ⟨by rw [h1]; rfl, h2, List.forall_mem_cons.mpr ⟨ha, h3⟩⟩

theorem splitAtName_append {name : String} {d : Decl} {post : List Decl} (hd : d.name = name) :
    ∀ pre : List Decl, (∀ e ∈ pre, e.name ≠ name) →
      splitAtName name (pre ++ d :: post) = some (pre, d, post) := by
  intro pre
  induction pre with
  | nil => intro _; simp [splitAtName, hd]
  | cons a pre ih =>
    intro h
    obtain ⟨ha, hp⟩ := List.forall_mem_cons.mp h
    simp [splitAtName, ha, ih hp]

theorem install_ok : InstallSpec lower install := by
  intro m name k hw hs
  constructor
  · rintro ⟨h0, pre, d, post, hm, hd, hsig, hret, hne, hext, hcr⟩
    refine ⟨{ m with decls := pre ++ lower name k :: post }, ?_⟩
    unfold install
    rw [hm, splitAtName_append hd pre fun e he => hne e (List.mem_append_left _ he)]
    exact ite_eq_left ⟨h0, hsig, hret, fun e he => hne e (List.mem_append_right _ he), hext, hcr⟩
  · intro m' h
    unfold install at h
    split at h
    · exact nomatch h
    · next pre d post hsp =>
      obtain ⟨hm, hd, hpre⟩ := splitAtName_some hsp
      split at h
      · next hc =>
        obtain ⟨h0, hsig, hret, hpost, hext, hcr⟩ := hc
        cases h
        refine ⟨⟨h0, pre, d, post, hm, hd, hsig, hret, fun e he => ?_, hext, hcr⟩,
          ⟨pre, d, post, hm, hd, rfl⟩, fun P hP => (lower_ok name k hw hs).2 P ?_⟩
        · exact (List.mem_append.mp he).elim (hpre e) (hpost e)
        · have hn : pre.find? (·.name == name) = none := by
            simpa [List.find?_eq_none] using hpre
          rw [hP]
          simp [List.find?_append, hn, lower]
      · exact nomatch h

#print axioms install_ok

end LeanNative.Replace
