import LeanNative.Roadmap.Loop.MatmulAll
import LeanNative.Roadmap.Loop.WalshParMath
import LeanNative.Roadmap.Loop.WalshLaneK

/-!
# The Walsh transform on vectors: what the sequential and the threaded kernels share

The transform of the 16 lanes of a vector, the two stores that write a vector as slots, and what a statement
does to the 64-bit variables.
-/

namespace LeanNative.Loop.WalshP
open LeanNative.Backend.TargetIR LeanNative.Loop LeanNative.Loop.E3
open _root_.Walsh (row)

/-- The value of an index expression, for all states with these 64-bit variables. -/
def Ix (s : St) (e : Q) (p : Nat) : Prop := ∀ u : St, (∀ i, rg u i = rg s i) → EvN u.vars e p

theorem vget (s : St) {v v' : Nat} (a : Vector W32 16) (h : v' ≠ v) :
    (s.setVar (.vec 16 .i32, v) a).vars.get (.vec 16 .i32, v') = s.vars.get (.vec 16 .i32, v') := vg_ne s a h

theorem add_ev {env : Env} {a b : Nat} {f g : Nat → W32} (x : (w a).eval env = L16 f) (y : (w b).eval env = L16 g) :
    (addv a b).eval env = L16 fun l => f l + g l := eval_vbin x y
theorem sub_ev {env : Env} {a b : Nat} {f g : Nat → W32} (x : (w a).eval env = L16 f) (y : (w b).eval env = L16 g) :
    (subv a b).eval env = L16 fun l => f l - g l := eval_vbin x y
theorem vset_ev {inp : Nat → ByteArray} {s : St} {v : Nat} {e : W16} {a : Vector W32 16} (h : e.eval s.vars = a) :
    (Stmt.vset 16 .i32 v e).exec inp s = s.setVar (.vec 16 .i32, v) a := by
  subst h; rfl

theorem rg_exec {inp : Nat → ByteArray} {c : Stmt} {s : St} {n : Nat} (h : (Ty.i64, n) ∉ c.assigned) :
    rg (c.exec inp s) n = rg s n := congrArg BitVec.toNat (exec_vars inp c h s)

theorem rg_around {c : Stmt} {s u : St} {y n : Nat} (A : Around c y s u) (h : n ≠ y) (h' : (Ty.i64, n) ∉ c.assigned) :
    rg u n = rg s n := congrArg BitVec.toNat (A.vars _ (fun e => h (Prod.mk.inj e).2) h')

theorem Ix.regs {u : St} {h a j : Nat} (h11 : rg u 11 = h) (h12 : rg u 12 = a) (h13 : rg u 13 = j) (v : St)
    (hv : ∀ i, rg v i = rg u i) : EvN v.vars (q 11) h ∧ EvN v.vars (q 12) a ∧ EvN v.vars (q 13) j :=
  ⟨(hv 11).trans h11, (hv 12).trans h12, (hv 13).trans h13⟩

/-- Lanes as the machine has them. -/
def bv (X : Nat → UInt32) (l : Nat) : W32 := (X l).toBitVec

theorem laneStep_ok {inp : Nat → ByteArray} {s : St} {X : Nat → UInt32} (d : Nat)
    (h1 : ∀ i, i < 16 → maskAt ((List.range 16).map (· ^^^ d)) 16 i = i ^^^ d ∧ i ^^^ d < 16)
    (h2 : ∀ i, i < 16 → maskAt ((List.range 16).map fun i => if i &&& d = 0 then i else 16 + i) 16 i = if i &&& d = 0 then i else 16 + i)
    (h : (w 0).eval s.vars = L16 (bv X)) :
    Same s ((block (laneStep d)).exec inp s) ∧
      (w 0).eval ((block (laneStep d)).exec inp s).vars = L16 (bv (laneF d X)) := by
  let Y : Nat → W32 := fun l => bv X (l ^^^ d)
  have a : (VExp.shuffle (n := 16) ((List.range 16).map (· ^^^ d)) (w 0) (w 0)).eval s.vars = L16 Y :=
    (eval_shuffle h h).trans (L16_congr fun l hl => by rw [(h1 l hl).1]; exact ite_eq_left (h1 l hl).2)
  let s1 := s.setVar (.vec 16 .i32, 1) (L16 Y)
  have x0 : (w 0).eval s1.vars = L16 (bv X) := (vget s _ (by decide)).trans h
  have x1 : (w 1).eval s1.vars = L16 Y := setVar_same _ _ _
  have b : (VExp.shuffle (n := 16) ((List.range 16).map fun i => if i &&& d = 0 then i else 16 + i) (addv 0 1) (subv 1 0)).eval s1.vars =
      L16 (bv (laneF d X)) :=
    (eval_shuffle (add_ev x0 x1) (sub_ev x1 x0)).trans (L16_congr fun l hl => by
      rw [h2 l hl]
      by_cases e : l &&& d = 0
      · rw [ite_eq_left e, ite_eq_left hl]; exact (congrArg UInt32.toBitVec (show laneF d X l = _ from ite_eq_left e)).symm
      · rw [ite_eq_right e, ite_eq_right (by omega), Nat.add_sub_cancel_left]; exact (congrArg UInt32.toBitVec (show laneF d X l = _ from ite_eq_right e)).symm)
  rw [laneStep, exec_block_cons, vset_ev a, exec_block_cons, show (Stmt.vset 16 .i32 0 _).exec inp s1 = _ from vset_ev b]
  exact ⟨(Same.vec _ _ _).trans (Same.vec _ _ _), setVar_same _ _ _⟩

theorem laneSteps_ok {inp : Nat → ByteArray} {s : St} {X : Nat → UInt32}
    (h : (w 0).eval s.vars = L16 (bv X)) :
    Same s ((block ([1, 2, 4, 8].flatMap laneStep)).exec inp s) ∧
      (w 0).eval ((block ([1, 2, 4, 8].flatMap laneStep)).exec inp s).vars = L16 (bv fun l => row 16 l X) := by
  obtain ⟨a1, a2⟩ := laneStep_ok (inp := inp) 1 (by decide) (by decide) h
  obtain ⟨b1, b2⟩ := laneStep_ok (inp := inp) 2 (by decide) (by decide) a2
  obtain ⟨c1, c2⟩ := laneStep_ok (inp := inp) 4 (by decide) (by decide) b2
  obtain ⟨d1, d2⟩ := laneStep_ok (inp := inp) 8 (by decide) (by decide) c2
  have e : (block ([1, 2, 4, 8].flatMap laneStep)).exec inp s = (block (laneStep 8)).exec inp ((block (laneStep 4)).exec inp
    ((block (laneStep 2)).exec inp ((block (laneStep 1)).exec inp s))) := rfl
  rw [e]
  exact ⟨((a1.trans b1).trans c1).trans d1, d2.trans (L16_congr fun l hl => congrArg _ (lanes_ok X hl))⟩

theorem ite_iff {α : Type} {p q : Prop} [Decidable p] [Decidable q] {x y : α} (h : p ↔ q) :
    (if p then x else y) = if q then x else y := by
  by_cases e : p
  · rw [ite_eq_left e, ite_eq_left (h.1 e)]
  · rw [ite_eq_right e, ite_eq_right fun e' => e (h.2 e')]

theorem ite_three {α : Type} {p p' q r : Prop} [Decidable p] [Decidable p'] [Decidable q] [Decidable r] {x x' z y : α}
    (h1 : p → x = z) (h2 : p' → x' = z) (h : p ∨ p' ∨ q ↔ r) :
    (if p then x else if p' then x' else if q then z else y) = if r then z else y := by
  by_cases e : p
  · rw [ite_eq_left e, ite_eq_left (h.1 (.inl e)), h1 e]
  · rw [ite_eq_right e]
    by_cases e' : p'
    · rw [ite_eq_left e', ite_eq_left (h.1 (.inr (.inl e'))), h2 e']
    · rw [ite_eq_right e']
      exact ite_iff ⟨fun a => h.1 (.inr (.inr a)), fun a => (h.2 a).resolve_left e |>.resolve_left e'⟩

theorem two_stores {inp : Nat → ByteArray} {u : St} {o : Nat} {e1 e2 : Q} {v : Nat → W32} (h1 : EvN u.vars e1 (o * 4))
    (h2 : EvN u.vars e2 ((o + 16) * 4)) (hw : (w 0).eval u.vars = L16 v) (z : (o + 32) * 4 ≤ (u.bufs.get 0).size) :
    ((block [.vstore 16 .i32 0 e1 (box8 0 0), .vstore 16 .i32 0 e2 (box8 0 8)]).exec inp u).ok = u.ok ∧
      ∀ y, rd .i32 (((block [.vstore 16 .i32 0 e1 (box8 0 0), .vstore 16 .i32 0 e2 (box8 0 8)]).exec inp u).bufs.get 0) y =
        if o + 16 ≤ y ∧ y < o + 16 + 16 then half v (2 * 8 + (y - (o + 16))) else
        if o ≤ y ∧ y < o + 16 then half v (2 * 0 + (y - o)) else rd .i32 (u.bufs.get 0) y := by
  have z1 : (o + 16) * 4 ≤ (u.bufs.get 0).size := by omega
  rw [exec_block_cons, exec_vstore (inp := inp) h1 (box8_ok (Or.inl rfl) hw) z1]
  generalize hu : putV u 0 o (fun l => half v (2 * 0 + l)) = u'
  have k1 : u'.vars = u.vars := by rw [← hu]; rfl
  have k2 : u'.ok = u.ok := by rw [← hu]; rfl
  have z2 : (o + 16 + 16) * 4 ≤ (u'.bufs.get 0).size := by rw [← hu, size_putV z1]; omega
  rw [exec_block_cons, exec_vstore (inp := inp) (k1 ▸ h2) (box8_ok (Or.inr rfl) (k1 ▸ hw)) z2]
  refine ⟨k2, fun y => ?_⟩
  refine (rd_putV z2 y).trans ?_
  rw [← hu, rd_putV z1]

end LeanNative.Loop.WalshP
