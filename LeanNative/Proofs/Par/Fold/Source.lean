import LeanNative.Proofs.Par.Fold.Join
import LeanNative.Driver.ParRecognise

/-! # What the written-back definition means

`foldTerm?` accepts a definition only if Lean's kernel finds it equal to `F.source`, a term of prelude constants.
Here is what that term means. `Den Γ e α a`: the Lean term `e` stands for the Lean value `a : α`. A constant of the
prelude stands for itself, application and abstraction for application and abstraction. `source_den`: `F.source` stands
for a function on `ByteArray` whose number is the model's fold, `F.finish.val (foldl F.stepV F.seeds) 0`, the value that
`fold_value` gives for the generated code. -/

namespace ThreadRules
open Lean (Expr Name mkApp mkConst mkNatLit)

/-! ## Lean terms and Lean values -/

/-- The type terms that occur: four constants and pairs. -/
def Ty : Expr → Type → Prop
  | .const c us, γ => us = [] ∧ (c, γ) ∈ [(``UInt8, UInt8), (``UInt32, UInt32), (``UInt64, UInt64), (``ByteArray, ByteArray)]
  | .app (.app (.const c us) s) t, γ => c = ``Prod ∧ us = [0, 0] ∧ ∃ α β, Ty s α ∧ Ty t β ∧ γ = (α × β)
  | _, _ => False

theorem Ty.u8 : Ty (mkConst ``UInt8) UInt8 := ⟨rfl, by simp⟩
theorem Ty.u32 : Ty (mkConst ``UInt32) UInt32 := ⟨rfl, by simp⟩
theorem Ty.u64 : Ty (mkConst ``UInt64) UInt64 := ⟨rfl, by simp⟩
theorem Ty.bytes : Ty (mkConst ``ByteArray) ByteArray := ⟨rfl, by simp⟩
theorem Ty.prod {s t α β} (hs : Ty s α) (ht : Ty t β) : Ty (mkApp (mkApp (mkConst ``Prod [0, 0]) s) t) (α × β) :=
  ⟨rfl, rfl, α, β, hs, ht, rfl⟩

/-- A Lean value with its type. -/
abbrev Value := (α : Type) × α

/-- `self% c`: the constant `c` with its name. -/
local macro "self% " c:ident : term => `((``$c, ⟨_, $c⟩))

/-- Constants without type arguments; each stands for itself. -/
def prims : List (Name × Value) :=
  [ self% UInt8.add, self% UInt8.sub, self% UInt8.mul, self% UInt8.div, self% UInt8.mod, self% UInt8.land, self% UInt8.lor,
    self% UInt8.xor, self% UInt8.shiftLeft, self% UInt8.shiftRight, self% UInt8.ofNat, self% UInt8.toUInt32, self% UInt8.toUInt64,
    self% UInt32.add, self% UInt32.sub, self% UInt32.mul, self% UInt32.div, self% UInt32.mod, self% UInt32.land, self% UInt32.lor,
    self% UInt32.xor, self% UInt32.shiftLeft, self% UInt32.shiftRight, self% UInt32.ofNat, self% UInt32.toUInt8, self% UInt32.toUInt64,
    self% UInt64.add, self% UInt64.sub, self% UInt64.mul, self% UInt64.div, self% UInt64.mod, self% UInt64.land, self% UInt64.lor,
    self% UInt64.xor, self% UInt64.shiftLeft, self% UInt64.shiftRight, self% UInt64.ofNat, self% UInt64.toUInt8, self% UInt64.toUInt32,
    self% ByteArray.size ]

/-- The constants that occur, with their type arguments; each stands for itself. -/
def Constant (e : Expr) (v : Value) : Prop :=
  (∃ c, (c, v) ∈ prims ∧ e = mkConst c) ∨
  (∃ n : Nat, e = mkNatLit n ∧ v = ⟨Nat, n⟩) ∨
  (∃ s t α β, Ty s α ∧ Ty t β ∧
    (e = mkApp (mkApp (mkConst ``Prod.mk [0, 0]) s) t ∧ v = ⟨α → β → α × β, Prod.mk⟩ ∨
     e = mkApp (mkApp (mkConst ``Prod.fst [0, 0]) s) t ∧ v = ⟨α × β → α, Prod.fst⟩ ∨
     e = mkApp (mkApp (mkConst ``Prod.snd [0, 0]) s) t ∧ v = ⟨α × β → β, Prod.snd⟩)) ∨
  (∃ t β, Ty t β ∧ e = mkApp (mkConst ``ByteArray.foldl [0]) t ∧
    v = ⟨(β → UInt8 → β) → β → ByteArray → Nat → Nat → β, fun f b d i j => ByteArray.foldl f b d i j⟩)

/-- `Den Γ e γ c`: under `Γ`, which holds the values of the bound variables, the innermost first, `e` stands for `c : γ`.
By recursion on `e`: a bound variable has its value in `Γ`; an abstraction stands for a function `f` if its body stands
for `f a` whenever the variable has the value `a`; an application `g e` stands for the application of the values. -/
def Den (Γ : List Value) (e : Expr) (γ : Type) (c : γ) : Prop :=
  match e with
  | .bvar i => Γ[i]? = some ⟨γ, c⟩
  | .lam _ t b _ => ∃ (α β : Type) (f : α → β), Ty t α ∧ (∀ a, Den (⟨α, a⟩ :: Γ) b β (f a)) ∧
      (⟨γ, c⟩ : Value) = ⟨α → β, f⟩
  | .app g e => Constant (.app g e) ⟨γ, c⟩ ∨
      ∃ (α β : Type) (f : α → β) (a : α), Den Γ g (α → β) f ∧ Den Γ e α a ∧ (⟨γ, c⟩ : Value) = ⟨β, f a⟩
  | e => Constant e ⟨γ, c⟩

section
variable {Γ : List Value} {s t b g e : Expr} {α β : Type}

theorem Den.bvar {i : Nat} {a : α} (h : Γ[i]? = some ⟨α, a⟩) : Den Γ (.bvar i) α a := by rw [Den]; exact h
theorem Den.lam {n : Name} {bi : Lean.BinderInfo} {f : α → β} (h : Ty t α) (hb : ∀ a, Den (⟨α, a⟩ :: Γ) b β (f a)) :
    Den Γ (.lam n t b bi) (α → β) f := by rw [Den]; exact ⟨α, β, f, h, hb, rfl⟩
theorem Den.app {f : α → β} {a : α} (hg : Den Γ g (α → β) f) (he : Den Γ e α a) : Den Γ (.app g e) β (f a) := by
  rw [Den]; exact .inr ⟨α, β, f, a, hg, he, rfl⟩
theorem Den.nat (n : Nat) : Den Γ (mkNatLit n) Nat n := .inl (.inr (.inl ⟨n, rfl, rfl⟩))
theorem Den.prim {c : Name} {a : α} (h : (c, (⟨α, a⟩ : Value)) ∈ prims) : Den Γ (mkConst c) α a := .inl ⟨c, h, rfl⟩
theorem Den.mk (hs : Ty s α) (ht : Ty t β) : Den Γ (mkApp (mkApp (mkConst ``Prod.mk [0, 0]) s) t) (α → β → α × β) Prod.mk :=
  .inl (.inr (.inr (.inl ⟨s, t, α, β, hs, ht, .inl ⟨rfl, rfl⟩⟩)))
theorem Den.fst (hs : Ty s α) (ht : Ty t β) : Den Γ (mkApp (mkApp (mkConst ``Prod.fst [0, 0]) s) t) (α × β → α) Prod.fst :=
  .inl (.inr (.inr (.inl ⟨s, t, α, β, hs, ht, .inr (.inl ⟨rfl, rfl⟩)⟩)))
theorem Den.snd (hs : Ty s α) (ht : Ty t β) : Den Γ (mkApp (mkApp (mkConst ``Prod.snd [0, 0]) s) t) (α × β → β) Prod.snd :=
  .inl (.inr (.inr (.inl ⟨s, t, α, β, hs, ht, .inr (.inr ⟨rfl, rfl⟩)⟩)))
theorem Den.foldl (ht : Ty t β) : Den Γ (mkApp (mkConst ``ByteArray.foldl [0]) t)
    ((β → UInt8 → β) → β → ByteArray → Nat → Nat → β) (fun f b d i j => ByteArray.foldl f b d i j) :=
  .inl (.inr (.inr (.inr ⟨t, β, ht, rfl, rfl⟩)))

end

/-! ## Words -/

abbrev W.T : W → Type | .w8 => UInt8 | .w32 => UInt32 | .w64 => UInt64
def W.num : (w : W) → w.T → Nat | .w8, a => UInt8.toNat a | .w32, a => UInt32.toNat a | .w64, a => UInt64.toNat a

theorem W.ty : (w : W) → Ty w.type w.T | .w8 => .u8 | .w32 => .u32 | .w64 => .u64

/-- The operation of the syntax is the operation of the prelude. -/
theorem op_den (w : W) (op : WOp) : ∃ f : w.T → w.T → w.T, (∀ Γ, Den Γ (mkConst (op.const w)) _ f) ∧
    ∀ a b, w.num (f a b) = op.val w (w.num a) (w.num b) := by
  cases w <;> cases op
  · exact ⟨UInt8.add, fun _ => .prim (by simp [prims, WOp.const, W.name, WOp.fn]), fun a b => UInt8.toNat_add a b⟩
  · exact ⟨UInt8.sub, fun _ => .prim (by simp [prims, WOp.const, W.name, WOp.fn]), fun a b => UInt8.toNat_sub a b⟩
  · exact ⟨UInt8.mul, fun _ => .prim (by simp [prims, WOp.const, W.name, WOp.fn]), fun a b => UInt8.toNat_mul a b⟩
  · exact ⟨UInt8.div, fun _ => .prim (by simp [prims, WOp.const, W.name, WOp.fn]), fun a b => UInt8.toNat_div a b⟩
  · exact ⟨UInt8.mod, fun _ => .prim (by simp [prims, WOp.const, W.name, WOp.fn]), fun a b => UInt8.toNat_mod a b⟩
  · exact ⟨UInt8.land, fun _ => .prim (by simp [prims, WOp.const, W.name, WOp.fn]), fun a b => UInt8.toNat_and a b⟩
  · exact ⟨UInt8.lor, fun _ => .prim (by simp [prims, WOp.const, W.name, WOp.fn]), fun a b => UInt8.toNat_or a b⟩
  · exact ⟨UInt8.xor, fun _ => .prim (by simp [prims, WOp.const, W.name, WOp.fn]), fun a b => UInt8.toNat_xor a b⟩
  · exact ⟨UInt8.shiftLeft, fun _ => .prim (by simp [prims, WOp.const, W.name, WOp.fn]), fun a b => UInt8.toNat_shiftLeft a b⟩
  · exact ⟨UInt8.shiftRight, fun _ => .prim (by simp [prims, WOp.const, W.name, WOp.fn]), fun a b => UInt8.toNat_shiftRight a b⟩
  · exact ⟨UInt32.add, fun _ => .prim (by simp [prims, WOp.const, W.name, WOp.fn]), fun a b => UInt32.toNat_add a b⟩
  · exact ⟨UInt32.sub, fun _ => .prim (by simp [prims, WOp.const, W.name, WOp.fn]), fun a b => UInt32.toNat_sub a b⟩
  · exact ⟨UInt32.mul, fun _ => .prim (by simp [prims, WOp.const, W.name, WOp.fn]), fun a b => UInt32.toNat_mul a b⟩
  · exact ⟨UInt32.div, fun _ => .prim (by simp [prims, WOp.const, W.name, WOp.fn]), fun a b => UInt32.toNat_div a b⟩
  · exact ⟨UInt32.mod, fun _ => .prim (by simp [prims, WOp.const, W.name, WOp.fn]), fun a b => UInt32.toNat_mod a b⟩
  · exact ⟨UInt32.land, fun _ => .prim (by simp [prims, WOp.const, W.name, WOp.fn]), fun a b => UInt32.toNat_and a b⟩
  · exact ⟨UInt32.lor, fun _ => .prim (by simp [prims, WOp.const, W.name, WOp.fn]), fun a b => UInt32.toNat_or a b⟩
  · exact ⟨UInt32.xor, fun _ => .prim (by simp [prims, WOp.const, W.name, WOp.fn]), fun a b => UInt32.toNat_xor a b⟩
  · exact ⟨UInt32.shiftLeft, fun _ => .prim (by simp [prims, WOp.const, W.name, WOp.fn]), fun a b => UInt32.toNat_shiftLeft a b⟩
  · exact ⟨UInt32.shiftRight, fun _ => .prim (by simp [prims, WOp.const, W.name, WOp.fn]), fun a b => UInt32.toNat_shiftRight a b⟩
  · exact ⟨UInt64.add, fun _ => .prim (by simp [prims, WOp.const, W.name, WOp.fn]), fun a b => UInt64.toNat_add a b⟩
  · exact ⟨UInt64.sub, fun _ => .prim (by simp [prims, WOp.const, W.name, WOp.fn]), fun a b => UInt64.toNat_sub a b⟩
  · exact ⟨UInt64.mul, fun _ => .prim (by simp [prims, WOp.const, W.name, WOp.fn]), fun a b => UInt64.toNat_mul a b⟩
  · exact ⟨UInt64.div, fun _ => .prim (by simp [prims, WOp.const, W.name, WOp.fn]), fun a b => UInt64.toNat_div a b⟩
  · exact ⟨UInt64.mod, fun _ => .prim (by simp [prims, WOp.const, W.name, WOp.fn]), fun a b => UInt64.toNat_mod a b⟩
  · exact ⟨UInt64.land, fun _ => .prim (by simp [prims, WOp.const, W.name, WOp.fn]), fun a b => UInt64.toNat_and a b⟩
  · exact ⟨UInt64.lor, fun _ => .prim (by simp [prims, WOp.const, W.name, WOp.fn]), fun a b => UInt64.toNat_or a b⟩
  · exact ⟨UInt64.xor, fun _ => .prim (by simp [prims, WOp.const, W.name, WOp.fn]), fun a b => UInt64.toNat_xor a b⟩
  · exact ⟨UInt64.shiftLeft, fun _ => .prim (by simp [prims, WOp.const, W.name, WOp.fn]), fun a b => UInt64.toNat_shiftLeft a b⟩
  · exact ⟨UInt64.shiftRight, fun _ => .prim (by simp [prims, WOp.const, W.name, WOp.fn]), fun a b => UInt64.toNat_shiftRight a b⟩

theorem cast_den {v w : W} (h : v ≠ w) : ∃ f : v.T → w.T, (∀ Γ, Den Γ (mkConst (castName v w)) _ f) ∧
    ∀ a, w.num (f a) = v.num a % w.card := by
  cases v <;> cases w <;> first | exact absurd rfl h | skip
  · exact ⟨UInt8.toUInt32, fun _ => .prim (by simp [prims, castName, W.name]),
      fun a => (UInt8.toNat_toUInt32 a).trans (Nat.mod_eq_of_lt (Nat.lt_trans a.toNat_lt (by decide))).symm⟩
  · exact ⟨UInt8.toUInt64, fun _ => .prim (by simp [prims, castName, W.name]),
      fun a => (UInt8.toNat_toUInt64 a).trans (Nat.mod_eq_of_lt (Nat.lt_trans a.toNat_lt (by decide))).symm⟩
  · exact ⟨UInt32.toUInt8, fun _ => .prim (by simp [prims, castName, W.name]), fun a => UInt32.toNat_toUInt8 a⟩
  · exact ⟨UInt32.toUInt64, fun _ => .prim (by simp [prims, castName, W.name]),
      fun a => (UInt32.toNat_toUInt64 a).trans (Nat.mod_eq_of_lt (Nat.lt_trans a.toNat_lt (by decide))).symm⟩
  · exact ⟨UInt64.toUInt8, fun _ => .prim (by simp [prims, castName, W.name]), fun a => UInt64.toNat_toUInt8 a⟩
  · exact ⟨UInt64.toUInt32, fun _ => .prim (by simp [prims, castName, W.name]), fun a => UInt64.toNat_toUInt32 a⟩

theorem lit_den (w : W) (n : Nat) : ∃ a : w.T, (∀ Γ, Den Γ (mkApp (mkConst (.str w.name "ofNat")) (mkNatLit n)) _ a) ∧
    w.num a = n % w.card := by
  cases w
  · exact ⟨UInt8.ofNat n, fun _ => .app (.prim (by simp [prims, W.name])) (.nat n), UInt8.toNat_ofNat'⟩
  · exact ⟨UInt32.ofNat n, fun _ => .app (.prim (by simp [prims, W.name])) (.nat n), UInt32.toNat_ofNat'⟩
  · exact ⟨UInt64.ofNat n, fun _ => .app (.prim (by simp [prims, W.name])) (.nat n), UInt64.toNat_ofNat'⟩

/-! ## Step and result -/

abbrev Env := List Value

/-- The term stands for a word of width `w` with the number `n`. -/
def Stands (Γ : Env) (e : Expr) (w : W) (n : Nat) : Prop := ∃ a : w.T, Den Γ e w.T a ∧ w.num a = n

/-- The term of a typed expression stands for a word whose number is `S.val`. -/
theorem term_den {ws : List W} {bo : Bool} {Γ : Env} {comp : Nat → Expr} {xe : Expr} {s : List Nat} {x : Nat}
    (hc : ∀ i < ws.length, Stands Γ (comp i) (ws.getD i .w8) (s.getD i 0)) (hx : bo = true → Stands Γ xe .w8 x) :
    ∀ e : S, e.typed ws bo = true → Stands Γ (e.term ws comp xe) (e.width ws) (e.val s x) := by
  intro e
  induction e with
  | comp i => intro h; exact hc i (by simpa [S.typed] using h)
  | byte => intro h; exact hx h
  | lit w n => intro _; obtain ⟨a, h1, h2⟩ := lit_den w n; exact ⟨a, h1 Γ, h2⟩
  | cast w a ih =>
    intro h
    simp only [S.typed, Bool.and_eq_true, bne_iff_ne] at h
    obtain ⟨u, h1, h2⟩ := ih h.2
    obtain ⟨f, f1, f2⟩ := cast_den h.1
    exact ⟨f u, .app (f1 Γ) h1, by rw [S.val, ← h2]; exact f2 u⟩
  | bin w op a b iha ihb =>
    intro h
    simp only [S.typed, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨⟨⟨ha, hb⟩, ta⟩, tb⟩, -⟩ := h
    have iha := iha ta
    have ihb := ihb tb
    rw [ha] at iha
    rw [hb] at ihb
    obtain ⟨u, u1, u2⟩ := iha
    obtain ⟨v, v1, v2⟩ := ihb
    obtain ⟨f, f1, f2⟩ := op_den w op
    exact ⟨f u v, .app (.app (f1 Γ) u1) v1, by rw [S.val, ← u2, ← v2]; exact f2 u v⟩

/-- The type of a state. -/
def Comps : List W → Type
  | [] => Unit
  | [w] => w.T
  | w :: w' :: ws => w.T × Comps (w' :: ws)

/-- Its components as numbers. -/
def nums : (ws : List W) → Comps ws → List Nat
  | [], _ => []
  | [w], a => [w.num a]
  | w :: w' :: ws, (a, b) => w.num a :: nums (w' :: ws) b

theorem state_ty : ∀ ws : List W, ws ≠ [] → Ty (stateType ws) (Comps ws)
  | [], h => absurd rfl h
  | [w], _ => w.ty
  | w :: w' :: ws, _ => .prod w.ty (state_ty (w' :: ws) (by simp))

theorem tuple_den {Γ : Env} : ∀ {ws : List W} {es : List Expr} {ns : List Nat}, ws ≠ [] → es.length = ws.length →
    ns.length = ws.length → (∀ i < ws.length, Stands Γ (es.getD i default) (ws.getD i .w8) (ns.getD i 0)) →
    ∃ v : Comps ws, Den Γ (tupleOf (ws.zip es)) (Comps ws) v ∧ nums ws v = ns
  | [], _, _, h, _, _, _ => absurd rfl h
  | [w], [e], [n], _, _, _, h => by
    obtain ⟨a, h1, h2⟩ := h 0 (by simp)
    exact ⟨a, h1, by show [w.num a] = [n]; rw [show w.num a = n from h2]⟩
  | w :: w' :: ws, e :: e' :: es, n :: ns, _, h1, h2, h => by
    obtain ⟨a, a1, a2⟩ := h 0 (by simp)
    obtain ⟨v, v1, v2⟩ := tuple_den (ws := w' :: ws) (es := e' :: es) (ns := ns) (by simp) (by simpa using h1)
      (by simpa using h2) fun i hi => h (i + 1) (by simpa using hi)
    have t : ((w' :: ws).zip (e' :: es)).map (·.1) = w' :: ws := List.map_fst_zip (by simp at h1 ⊢; omega)
    refine ⟨(a, v), ?_, ?_⟩
    · show Den Γ (Lean.mkApp4 (mkConst ``Prod.mk [0, 0]) w.type (stateType (((w' :: ws).zip (e' :: es)).map (·.1))) e
        (tupleOf ((w' :: ws).zip (e' :: es)))) (w.T × Comps (w' :: ws)) (Prod.mk a v)
      rw [t]
      exact .app (.app (.mk w.ty (state_ty _ (by simp))) a1) v1
    · show w.num a :: nums (w' :: ws) v = n :: ns
      rw [v2, show w.num a = n from a2]

theorem proj_den {Γ : Env} : ∀ {ws : List W} {s : Expr} {v : Comps ws}, Den Γ s (Comps ws) v → ∀ i < ws.length,
    Stands Γ (projOf ws s i) (ws.getD i .w8) ((nums ws v).getD i 0)
  | [w], s, v, h, 0, _ => ⟨v, h, rfl⟩
  | w :: w' :: ws, s, (a, b), h, 0, _ => ⟨a, .app (.fst w.ty (state_ty _ (by simp))) h, rfl⟩
  | w :: w' :: ws, s, (a, b), h, i + 1, hi =>
    proj_den (ws := w' :: ws) (v := b) (.app (.snd w.ty (state_ty _ (by simp))) h) i (by simpa using hi)

/-! ## The loop of the library -/

theorem foldl_loop {β : Type} (f : β → UInt8 → β) (d : ByteArray) : ∀ (i j : Nat) (b : β), i + j = d.size →
    Id.run (ByteArray.foldlM.loop (m := Id) (fun b x => pure (f b x)) d d.size (Nat.le_refl _) i j b) =
      (d.data.toList.drop j).foldl f b
  | 0, j, b, h => by
    rw [List.drop_eq_nil_of_le (by show d.size ≤ j; omega)]
    unfold ByteArray.foldlM.loop; split <;> first | rfl | (split <;> first | rfl | (exfalso; omega))
  | i + 1, j, b, h => by
    have hj : j < d.size := by omega
    have hj' : j < d.data.toList.length := hj
    rw [List.drop_eq_getElem_cons hj', List.foldl_cons, ← foldl_loop f d i (j + 1) _ (by omega)]
    conv => lhs; unfold ByteArray.foldlM.loop
    rw [dite_eq_left hj]; rfl

theorem foldl_list {β : Type} (f : β → UInt8 → β) (b : β) (d : ByteArray) :
    d.foldl f b = d.data.toList.foldl f b := by
  have := foldl_loop f d d.size 0 b (by omega)
  simpa [ByteArray.foldl, ByteArray.foldlM] using this

/-- **The written-back definition is the model's fold.** -/
theorem Fold.source_den {F : Fold} (h : F.Ok) :
    ∃ g : ByteArray → (F.finish.width F.widths).T, Den [] F.source _ g ∧ ∀ d : ByteArray,
      (F.finish.width F.widths).num (g d) = F.finish.val ((d.data.toList.map (·.toNat)).foldl F.stepV F.seeds) 0 := by
  have ne : F.widths ≠ [] := by have := h.widths; have := h.dim1; intro e; simp [e] at *; omega
  have ty := state_ty _ ne
  -- the step
  have step : ∀ (Γ : Env) (p : Comps F.widths × UInt8), ∃ v : Comps F.widths,
      Den (⟨_, p.2⟩ :: ⟨_, p.1⟩ :: Γ) (tupleOf (F.widths.zip (F.steps.map (S.term F.widths (projOf F.widths (.bvar 1)) (.bvar 0))))) _ v ∧
        nums _ v = F.stepV (nums _ p.1) p.2.toNat := by
    rintro Γ ⟨a, x⟩
    refine tuple_den ne (by simp [h.widths, Fold.dim]) (by simp [Fold.stepV, h.widths, Fold.dim]) fun i hi => ?_
    have hi : i < F.steps.length := by simpa [h.widths, Fold.dim] using hi
    have t := term_den (Γ := ⟨_, x⟩ :: ⟨_, a⟩ :: Γ) (bo := true) (xe := .bvar 0) (x := x.toNat) (proj_den (ws := F.widths) (s := .bvar 1) (v := a) (.bvar rfl))
      (fun _ => ⟨x, .bvar rfl, rfl⟩) _ (h.typed _ (List.getElem_mem hi))
    have w := h.stepW i hi
    simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some] at w
    rw [w] at t
    simpa [Fold.stepV, List.getD_eq_getElem?_getD, hi] using t
  -- the seeds
  have seed : ∀ Γ : Env, ∃ v : Comps F.widths, Den Γ (tupleOf (F.widths.zip ((F.widths.zip F.seeds).map fun (w, n) =>
      (S.lit w n).term F.widths (fun _ => .bvar 0) (.bvar 0)))) _ v ∧ nums _ v = F.seeds := by
    intro Γ
    refine tuple_den ne (by simp [h.widths, h.seeds]) (by simp [h.widths, h.seeds]) fun i hi => ?_
    have hs : i < F.seeds.length := by simpa [h.widths, h.seeds] using hi
    obtain ⟨a, a1, a2⟩ := lit_den (F.widths[i]) (F.seeds[i])
    have l : F.seeds[i] % (F.widths[i]).card = F.seeds[i] :=
      Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (h.seedLt _ (List.getElem_mem hs)) (h.mW _ (List.getElem_mem hi)))
    have : Stands Γ (mkApp (mkConst (.str (F.widths[i]).name "ofNat")) (mkNatLit F.seeds[i])) F.widths[i] F.seeds[i] := ⟨a, a1 Γ, a2.trans l⟩
    have z : (F.widths.zip F.seeds)[i]? = some (F.widths[i], F.seeds[i]) := by
      simp [List.getElem?_zip_eq_some, hi, hs]
    simpa [List.getD_eq_getElem?_getD, hi, hs, S.term, z] using this
  -- the result
  have fin : ∀ (Γ : Env) (a : Comps F.widths), Stands (⟨_, a⟩ :: Γ) (F.finish.term F.widths (projOf F.widths (.bvar 0)) (.bvar 0))
      (F.finish.width F.widths) (F.finish.val (nums _ a) 0) := fun Γ a =>
    term_den (bo := false) (proj_den (ws := F.widths) (s := .bvar 0) (v := a) (.bvar rfl)) (fun h => by cases h) _ h.finish
  have step' := fun d : ByteArray => Classical.axiomOfChoice (step [⟨_, d⟩])
  have seed' := Classical.axiomOfChoice fun d : ByteArray => seed [⟨_, d⟩]
  have fin' := fun d : ByteArray => Classical.axiomOfChoice (fin [⟨_, d⟩])
  obtain ⟨f, hf⟩ := Classical.axiomOfChoice step'
  obtain ⟨z, hz⟩ := seed'
  obtain ⟨r, hr⟩ := Classical.axiomOfChoice fin'
  refine ⟨fun d => r d (d.foldl (fun s x => f d (s, x)) (z d)), ?_, fun d => ?_⟩
  · refine .lam .bytes fun d => .app (.lam ty fun a => (hr d a).1) ?_
    exact .app (.app (.app (.app (.app (.foldl ty) (.lam ty fun a => .lam .u8 fun x => (hf d (a, x)).1)) (hz d).1) (.bvar rfl)) (.nat 0))
      (.app (.prim (by simp [prims])) (.bvar rfl))
  · rw [(hr d _).2, foldl_list, List.foldl_map]
    congr 1
    have : ∀ (l : List UInt8) (s : Comps F.widths),
        nums _ (l.foldl (fun s x => f d (s, x)) s) = l.foldl (fun s x => F.stepV s x.toNat) (nums _ s) := by
      intro l; induction l with
      | nil => intro s; rfl
      | cons x l ih => intro s; rw [List.foldl_cons, ih, (hf d (s, x)).2]; rfl
    rw [this, (hz d).2]

end ThreadRules
