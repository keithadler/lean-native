import LeanNative.Dataflow.Extract

namespace LeanNative.Dataflow.Extract
open Lean

/- Interpret binders by extending a de Bruijn environment. The algebra is arbitrary:
   applications, binders (including their domains), projections and metadata can
   all be observed. Lets have the pure, non-strict value semantics of substitution. -/
private def push {α : Type} (ρ : Nat → α) (x : α) : Nat → α
  | 0 => x
  | i+1 => ρ i

section
variable {α : Type} (atom : Expr → α) (app : α → α → α)
  (binder : Bool → Name → BinderInfo → α → (α → α) → α)
  (metaData : MData → α → α) (proj : Name → Nat → α → α)

def interpret (ρ : Nat → α) : Expr → α
  | .bvar i => ρ i
  | .app f x => app (interpret ρ f) (interpret ρ x)
  | .lam n t b bi => binder false n bi (interpret ρ t) fun x => interpret (push ρ x) b
  | .forallE n t b bi => binder true n bi (interpret ρ t) fun x => interpret (push ρ x) b
  | .letE _ _ v b _ => interpret (push ρ (interpret ρ v)) b
  | .mdata m e => metaData m (interpret ρ e)
  | .proj n i e => proj n i (interpret ρ e)
  | e => atom e

local notation "E" => interpret atom app binder metaData proj

private theorem substSound (v e r : Expr) (k : Nat) (ρ σ : Nat → α)
    (vars : ∀ i t, substBVar v k (.bvar i) = some t → E ρ (.bvar i) = E σ t)
    (ok : substBVar v k e = some r) : E ρ e = E σ r := by
  induction e generalizing k ρ σ r
  case bvar i => exact vars i r ok
  all_goals
    simp only [substBVar, bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at ok
    try (subst r; rfl)
  all_goals
    have under (x : α) : ∀ i t, substBVar v (k+1) (.bvar i) = some t →
        E (push ρ x) (.bvar i) = E (push σ x) t := by
      intro i t h
      cases i with
      | zero => simp [substBVar] at h; subst t; rfl
      | succ i =>
        rw [substBVar] at h
        cases he : substBVar v k (.bvar i) with
        | none => rw [he] at h; contradiction
        | some u =>
          rw [he] at h
          cases u <;> try contradiction
          cases h
          exact vars i _ he
  case app f a ihf iha =>
    obtain ⟨_, hf, _, ha, rfl⟩ := ok
    rw [interpret, interpret, ihf _ _ _ _ vars hf, iha _ _ _ _ vars ha]
  case lam iht ihb | forallE iht ihb =>
    obtain ⟨_, ht, _, hb, rfl⟩ := ok
    rw [interpret, interpret, iht _ _ _ _ vars ht]
    exact congrArg _ (funext fun x => ihb _ _ _ _ (under x) hb)
  case letE iht ihv ihb =>
    obtain ⟨_, _, _, hv, _, hb, rfl⟩ := ok
    rw [interpret, interpret, ihv _ _ _ _ vars hv]
    exact ihb _ _ _ _ (under _) hb
  case mdata ih | proj ih =>
    obtain ⟨_, h, rfl⟩ := ok
    rw [interpret, interpret, ih _ _ _ _ vars h]

private theorem onceSound (e r : Expr) (ρ : Nat → α) (ok : zetaOnce e = some r) :
    E ρ e = E ρ r := by
  induction e generalizing ρ r
  all_goals
    simp only [zetaOnce, bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at ok
    try (subst r; rfl)
  case letE =>
    rw [interpret]
    refine substSound _ _ _ _ _ _ _ _ _ _ _ ?_ ok
    intro i t h
    cases i <;> simp [substBVar] at h
    all_goals subst t; rfl
  case app ihf iha =>
    obtain ⟨_, hf, _, ha, rfl⟩ := ok
    rw [interpret, interpret, ihf _ _ hf, iha _ _ ha]
  case lam iht ihb | forallE iht ihb =>
    obtain ⟨_, ht, _, hb, rfl⟩ := ok
    rw [interpret, interpret, iht _ _ ht]
    exact congrArg _ (funext fun x => ihb _ (push ρ x) hb)
  case mdata ih | proj ih =>
    obtain ⟨_, h, rfl⟩ := ok
    rw [interpret, interpret, ih _ _ h]

theorem zetaNorm_sound {fuel : Nat} {e r : Expr} (ρ : Nat → α)
    (ok : zetaNorm fuel e = some r) : E ρ e = E ρ r := by
  induction fuel generalizing e with
  | zero =>
    rw [zetaNorm] at ok
    split at ok <;> cases ok
    rfl
  | succ f ih =>
    rw [zetaNorm] at ok
    split at ok
    · simp only [bind, Option.bind_eq_some_iff] at ok
      obtain ⟨t, h, ht⟩ := ok
      exact (onceSound _ _ _ _ _ e t ρ h).trans (ih ht)
    · cases ok; rfl

end

/-- Success is let-free and stable under every increase in the budget. -/
theorem zetaNorm_complete {fuel : Nat} {e r : Expr} (ok : zetaNorm fuel e = some r) :
    hasLet r = false ∧ ∀ extra, zetaNorm (fuel + extra) e = some r := by
  induction fuel generalizing e with
  | zero =>
    rw [zetaNorm] at ok
    split at ok <;> try contradiction
    rename_i h
    cases ok
    simp only [Bool.not_eq_true] at h
    exact ⟨h, fun extra => by cases extra <;> simp [zetaNorm, h]⟩
  | succ f ih =>
    rw [zetaNorm] at ok
    split at ok <;> rename_i h
    · simp only [bind, Option.bind_eq_some_iff] at ok
      obtain ⟨t, step, ht⟩ := ok
      exact ⟨(ih ht).1, fun extra => by
        rw [Nat.succ_add, zetaNorm, ite_eq_left h, step]; exact (ih ht).2 extra⟩
    · cases ok
      exact ⟨Bool.not_eq_true _ |>.mp h, fun extra => by rw [Nat.succ_add, zetaNorm, ite_eq_right h]⟩

theorem zetaNorm_deterministic {f g : Nat} {e a b : Expr}
    (ha : zetaNorm f e = some a) (hb : zetaNorm g e = some b) : a = b := by
  have h := (zetaNorm_complete ha).2 g
  rw [Nat.add_comm, (zetaNorm_complete hb).2 f] at h
  exact (Option.some.inj h).symm

/-- A refusal ends after at most `fuel` successful passes, at a remaining let
    with either no budget or a failed capture-avoiding substitution. -/
theorem zetaNorm_refusal {fuel : Nat} {e : Expr} (h : zetaNorm fuel e = none) :
    ∃ steps ≤ fuel, ∃ t, Nat.repeat (fun a => a.bind zetaOnce) steps (some e : Option Expr) = some t ∧
      hasLet t = true ∧ (steps = fuel ∨ zetaOnce t = none) := by
  induction fuel generalizing e with
  | zero =>
    rw [zetaNorm] at h
    split at h <;> try contradiction
    exact ⟨0, Nat.le_refl _, e, rfl, by assumption, .inl rfl⟩
  | succ f ih =>
    rw [zetaNorm] at h
    split at h <;> try contradiction
    rename_i remains
    cases step : zetaOnce e with
    | none => exact ⟨0, Nat.zero_le _, e, rfl, remains, .inr step⟩
    | some next =>
      rw [step] at h
      obtain ⟨k, hk, t, path, ht, stop⟩ := ih (e := next) h
      refine ⟨k+1, Nat.succ_le_succ hk, t, ?_, ht, stop.imp (congrArg Nat.succ) id⟩
      have shift (j : Nat) : Nat.repeat (fun a : Option Expr => a.bind zetaOnce) (j+1) (some e) =
          Nat.repeat (fun a : Option Expr => a.bind zetaOnce) j (zetaOnce e) := by
        induction j with
        | zero => rfl
        | succ _ ih => exact congrArg (fun a : Option Expr => a.bind zetaOnce) ih
      rw [shift]
      rw [step]; exact path

end LeanNative.Dataflow.Extract
