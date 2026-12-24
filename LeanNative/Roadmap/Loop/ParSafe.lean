import LeanNative.Roadmap.Loop.ParSource
import LeanNative.Roadmap.Loop.ParDemos

/-!
# What the static check `Par.indep` promises

`Par.indep` is a `Bool`. If it says yes for slices of `s` bytes, round `i` started in any state

* leaves every byte of the caller's buffer outside `[i*s, i*s+s)` as it was, and
* gives the same bytes in its slice, and the same `ok`, whatever the other slices and all variables
  except the parameters and the index hold.

The inputs are shared and never written: no statement of `K` can write to an input.
-/

namespace LeanNative.Loop

open LeanNative.Backend.TargetIR

/-- Slices of two rounds have no byte in common. -/
theorem rounds_disjoint {s i j p : Nat} (h : i ≠ j) :
    ¬ ((i * s ≤ p ∧ p < i * s + s) ∧ (j * s ≤ p ∧ p < j * s + s)) := by
  intro ⟨h1, h2⟩
  rcases Nat.lt_or_gt_of_ne h with h | h
  · have := Nat.mul_le_mul_right s h; rw [Nat.succ_mul] at this; omega
  · have := Nat.mul_le_mul_right s h; rw [Nat.succ_mul] at this; omega

theorem cut_le_cut {n W j k : Nat} (h : j ≤ k) : cut n W j ≤ cut n W k := by
  induction h with
  | refl => exact Nat.le_refl _
  | step _ ih => exact Nat.le_trans ih (cut_succ _ _ _)

/-- Slices of two chunks have no byte in common. -/
theorem chunks_disjoint {n W s j k p : Nat} (h : j ≠ k) :
    ¬ ((cut n W j * s ≤ p ∧ p < cut n W (j + 1) * s) ∧
      (cut n W k * s ≤ p ∧ p < cut n W (k + 1) * s)) := by
  intro ⟨h1, h2⟩
  rcases Nat.lt_or_gt_of_ne h with h | h
  · have := Nat.mul_le_mul_right s (cut_le_cut (n := n) (W := W) (j := j + 1) h); omega
  · have := Nat.mul_le_mul_right s (cut_le_cut (n := n) (W := W) (j := k + 1) h); omega

namespace Par

/-- Two starts of round `i` that agree on what the round may read: the parameters and the slice. -/
structure SameView (P : Par) (s i : Nat) (a b : St) : Prop where
  params : ∀ v ∈ shared 0 P.params, a.vars.get v = b.vars.get v
  size : i * s + s ≤ (a.bufs.get 0).size ∧ i * s + s ≤ (b.bufs.get 0).size
  slice : ∀ p, i * s ≤ p → p < i * s + s → getB (a.bufs.get 0) p = getB (b.bufs.get 0) p
  ok : a.ok = b.ok

/-- Round `i` from the state `t`. -/
def round (P : Par) (inp : Nat → ByteArray) (i : Nat) (t : St) : St :=
  P.elem.exec inp (t.setVar (.i64, P.idx) (BitVec.ofNat 64 i))

/-- **The check is sound**: see the top of the file. -/
theorem indep_sound {P : Par} {s : Nat} (hk : P.kind = .slices s) (hI : P.indep = true)
    (inp : Nat → ByteArray) {i : Nat} (hi : i < 2 ^ 64) (hs : i * s + s < 2 ^ 63) {a b : St}
    (h : P.SameView s i a b) :
    (∀ p, i * s ≤ p → p < i * s + s →
      getB ((P.round inp i a).bufs.get 0) p = getB ((P.round inp i b).bufs.get 0) p) ∧
    (P.round inp i a).ok = (P.round inp i b).ok ∧
    ∀ p, p < i * s ∨ i * s + s ≤ p →
      getB ((P.round inp i a).bufs.get 0) p = getB (a.bufs.get 0) p := by
  simp only [indep, hk, Bool.and_eq_true] at hI
  obtain ⟨D, hD⟩ := Option.isSome_iff_exists.mp hI.2
  have hc : Ctx.OK ⟨P.idx, s, i, 0, P.idx, BitVec.ofNat 64 i, id⟩ :=
    ⟨hi, hs, Nat.zero_le _, fun env off _ => by
      have := (off.eval env).isLt
      show _ = (_ + (2 ^ 64 - 0)) % 2 ^ 64
      rw [Nat.sub_zero, Nat.add_mod_right]; exact (Nat.mod_eq_of_lt this).symm⟩
  have A := flow_sim (o := true) hc inp P.elem (g := P.known) (D := D)
    (a := a.setVar (.i64, P.idx) (BitVec.ofNat 64 i)) (b := b.setVar (.i64, P.idx) (BitVec.ofNat 64 i))
    hD (known_ok rfl (.inr (.inr rfl)))
    ⟨Env.get_set_same _ _ _, Env.get_set_same _ _ _, fun v hv => by
        rcases List.mem_cons.mp hv with rfl | hv
        · exact (Env.get_set_same _ (Ty.i64, P.idx) _).trans (Env.get_set_same _ (Ty.i64, P.idx) _).symm
        · have := shared_lt hv
          have hne : v ≠ (.i64, P.idx) := fun e => by subst e; simp only [idx, lo] at this; omega
          exact (setVar_ne _ _ hne).trans ((h.params v hv).trans (setVar_ne _ _ hne).symm),
      fun y k h => (by cases h), fun n h => (by cases h), h.size.1, h.size.2,
      fun e he => h.slice _ (by simp only []; omega) (by simp only [] at *; omega),
      by rw [Bool.true_and]; exact h.ok.symm⟩
  rw [show P.elem.shift id = P.elem from shift_id _] at A
  refine ⟨fun p h1 h2 => ?_, ?_, fun p hp => A.sa.out p hp⟩
  · have := A.sim.win (p - i * s) (by simp only []; omega)
    simp only [Nat.sub_zero] at this
    rwa [show i * s + (p - i * s) = p by omega] at this
  · have := A.sim.ok; rw [Bool.true_and] at this; exact this.symm

end Par

namespace Demo

/-- The premises hold for a round of `primesP` with other slices full of junk. -/
theorem primes_view : primesP.SameView 1 7 { vars := [⟨(.i64, 0), 9#64⟩], bufs := #[zeros 9] }
    { vars := [⟨(.i64, 20), 5#64⟩, ⟨(.i64, 0), 9#64⟩], bufs := #[⟨#[1, 2, 3, 4, 5, 6, 7, 0, 9]⟩] } :=
  ⟨fun v hv => by
    have : v = (.i64, 0) := List.mem_singleton.mp hv
    subst this; rfl, by decide +kernel, fun p h1 h2 => by
    have : p = 7 := by omega
    subst this; decide +kernel, rfl⟩

/-- Accepted. -/
theorem accepted_all : parDemos.all Par.indep = true := by decide +kernel

/-- Refused: overlapping slices, a read of another chunk's output, a variable carried from round to
round, one place written by all, a read of the bounds of the chunk. -/
theorem refused_each : refused.map Par.indep = [false, false, false, false, false] := by
  decide +kernel

/-- The refusals are not caution only: with three threads each of these gives another result. -/
theorem refused_differ :
    overlapP.parDenote 3 [.word .i64 5] ≠ overlapP.seq.denote [.word .i64 5] ∧
    neighbourP.parDenote 3 [.word .i64 5] ≠ neighbourP.seq.denote [.word .i64 5] ∧
    samePlaceP.parDenote 3 [.word .i64 5] ≠ samePlaceP.seq.denote [.word .i64 5] ∧
    boundsP.parDenote 3 [.word .i64 5] ≠ boundsP.seq.denote [.word .i64 5] ∧
    carriedP.parDenote 3 [.bytes (enc [1, 1, 1, 1, 1])] ≠
      carriedP.seq.denote [.bytes (enc [1, 1, 1, 1, 1])] := by decide +kernel

end Demo

end LeanNative.Loop
