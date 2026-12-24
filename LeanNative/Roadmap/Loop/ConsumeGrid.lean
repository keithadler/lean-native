import LeanNative.Roadmap.Loop.ConsumeExec
import LeanNative.Driver.LifeUser

/-!
# The grid kernel in the memory of the grid

`gridOwn` reads the whole grid into its private buffer before it writes buffer 0, so `early_exec` applies, and
`Life.grid_body` holds for every content of buffer 0.
-/

namespace LeanNative.Loop

open LeanNative.Life (Accepts scratch life Good Val cells capacity)
open LeanNative.KRules (grid)

/-- The arguments of the consuming kernel: the grid is given by its size only. -/
def gridOwnArgs (n : Nat) (g : ByteArray) : List Arg :=
  [.word .i64 (BitVec.ofNat 64 n), .word .i64 (BitVec.ofNat 64 g.size)]

theorem grid_early : (grid 8 3 2).body.early 1 0 = true := by decide +kernel

theorem gridOwn_ok : gridOwn.check = true ∧ gridOwn.out.isInto = true ∧ gridOwn.params = [.word .i64, .word .i64] := by
  refine ⟨by decide +kernel, rfl, rfl⟩

theorem gridOwn_run {n : Nat} {g : ByteArray} (h : Accepts n g) :
    let t := gridOwn.runOn (gridOwnArgs n g) g
    t.ok = true ∧ t.bufs.get 0 = life n g ∧ t.used = scratch n := by
  obtain ⟨p, l, ⟨w, rfl⟩, b⟩ := (Life.accepts_iff n g).mp h
  have a : Good w := ⟨by omega, l⟩
  have sz : g.size = 64*cells w := b.1.trans (Nat.mul_left_comm ..)
  have lim := a.lim; have room := a.room.2
  let s := gridOwn.startOn (gridOwnArgs (64*w) g) g
  let inp : Nat → ByteArray := fun i => if i = 1 then g else inputBuf (gridOwnArgs (64*w) g) i
  have init : s.ok = true ∧ Val s 0 (64*w) ∧ Val s 2 0 ∧ (s.bufs.get 0).size = 64*cells w ∧ s.used = 0 := by
    refine ⟨?_, ?_, rfl, ?_, rfl⟩
    · show (true && decide (g.size < 2^63)) = true
      rw [Bool.true_and, decide_eq_true_eq]; omega
    · show (BitVec.ofNat 64 (64*w)).toNat = _
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    · show ((Bufs.put _ 0 g).get 0).size = _
      rw [Bufs.get_put_same]; exact sz
  have e : gridOwn.runOn (gridOwnArgs (64*w) g) g = (grid 8 3 2).body.exec inp s :=
    early_exec (j := 1) (b := 0) (inp := inp) (fun i hi => (ite_eq_right hi).symm) _ grid_early s
      (Bufs.get_put_same _ _ _)
  have r := Life.grid_body (inp := inp) (s := s) a b init
  unfold scratch; rw [Nat.mul_div_cancel_left _ (by decide), e]
  exact r

end LeanNative.Loop
