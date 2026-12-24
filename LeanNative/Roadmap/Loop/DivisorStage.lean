import LeanNative.Roadmap.Loop.DivisorPar
import LeanNative.Roadmap.Loop.SieveProof
import LeanNative.Roadmap.Loop.WrapStage

/-!
# The divisor sum on several threads: the obligation

`divisorS` computes the root of the odd part, folds the candidates on `W` threads if the root is at least
`payFrom W`, and otherwise calls `sieveK`. Both ways give the answer of the user's program, for every word.
-/

namespace LeanNative.Loop.Divisor

open LeanNative.Backend.TargetIR LeanNative.Loop.Demo
open _root_.DivisorSum
local notation "c64" => LeanNative.Loop.Demo.c64

/-- The root from which `W` threads pay. Measured on a Zen 5 with glibc 2.39: each call creates its threads,
which costs about 30 µs for 2 and 120 µs for 8, and a candidate costs about 0.25 ns. No theorem depends on it. -/
def payFrom (W : Nat) : Nat := max 1500000 (W * 375000)

def divisorS : Stage where
  name := "k1s_divisor_sum"
  whole := sieveK
  pre := rootK
  par := pairsP
  go W := .cmp .ule (c64 (payFrom W)) (v64 1)
  post := scaleK

/-! ## One round -/

theorem elem_exec (inp : Nat → ByteArray) (t : St) {n : BitVec 64} {k M : Nat}
    (h0 : t.vars.get (.i64, 0) = n) (hk : (t.vars.get (.i64, 4)).toNat = k)
    (hm : (n / (n &&& (0#64 - n))).toNat = M) (hd : 2 * k + 1 < 2 ^ 32) :
    (pairsP.elem.exec inp t).ok = t.ok ∧
      (Exp.sel exactP pairP (c64 0)).eval (pairsP.elem.exec inp t).vars =
        BitVec.ofNat 64 (both M (2 * k + 1)) := by
  obtain ⟨h1, h2, _⟩ := exec_straight inp pairsP.elem (by decide) t
  refine ⟨h2, ?_⟩
  let i : BitVec 64 := t.vars.get (.i64, 4)
  let m : BitVec 64 := n / (n &&& (0#64 - n))
  have hk : i.toNat = k := hk
  have hm : m.toNat = M := hm
  let d := i + i + 1#64
  let q := m * inv d
  have hd' : d.toNat = 2 * k + 1 := by
    show ((i + i) + 1#64).toNat = _
    rw [BitVec.toNat_add, BitVec.toNat_add, hk]
    show ((k + k) % 2 ^ 64 + 1) % 2 ^ 64 = _
    omega
  have hinv := mul_inv (d := d) (by omega)
  obtain ⟨q1, q2⟩ := quotient (m := m) (q := q) hinv rfl (by omega)
  let c := (((q >>> 32) * (d &&& 4294967295#64) +
    ((q &&& 4294967295#64) * (d &&& 4294967295#64)) >>> 32) >>> 32 == 0#64)
  have g21 : (pairsP.elem.exec inp t).vars.get (.i64, 21) = d := by rw [h1]; rfl
  have g24 : (pairsP.elem.exec inp t).vars.get (.i64, 24) = q := by
    rw [h1]; subst h0; rfl
  have e : (Exp.sel exactP pairP (c64 0)).eval (pairsP.elem.exec inp t).vars =
      if truth (BitVec.ofBool c) then
        d + (if truth (BitVec.ofBool (q == d)) then 0#64 else q) else 0#64 := by
    generalize (pairsP.elem.exec inp t).vars = v at g21 g24
    show (if truth (BitVec.ofBool ((((show BitVec 64 from v.get (.i64, 24)) >>> 32) *
        ((show BitVec 64 from v.get (.i64, 21)) &&& 4294967295#64) +
      (((show BitVec 64 from v.get (.i64, 24)) &&& 4294967295#64) *
        ((show BitVec 64 from v.get (.i64, 21)) &&& 4294967295#64)) >>> 32) >>> 32 == 0#64)) then
      (show BitVec 64 from v.get (.i64, 21)) + (if truth (BitVec.ofBool
        ((show BitVec 64 from v.get (.i64, 24)) == (show BitVec 64 from v.get (.i64, 21)))) then 0#64
          else (show BitVec 64 from v.get (.i64, 24))) else 0#64) = _
    rw [g21, g24]
  have hc : c = decide (2 * k + 1 ∣ M) :=
    (test_eq (by omega)).trans (decide_eq_decide.2 (by rw [← hd', ← hm]; exact q1))
  rw [e, truth_ofBool, truth_ofBool, hc]
  unfold both
  by_cases h : 2 * k + 1 ∣ M
  · have hq : M / (2 * k + 1) = q.toNat := by rw [← hd', ← hm]; exact (q2 (by rwa [hd', hm])).symm
    rw [ite_eq_left (decide_eq_true h), ite_eq_left h, hq, ← hd']
    exact pair_eq d q
  · rw [ite_eq_right (by simpa using h), ite_eq_right h]

/-- The arguments of the rounds. -/
abbrev args (n w : BitVec 64) : List Arg := [.word .i64 n, .word .i64 w]

theorem round_ok {n w : BitVec 64} {M i : Nat} (hm : (n / (n &&& (0#64 - n))).toNat = M)
    (hd : 2 * i + 1 < 2 ^ 32) : (pairsP.after 0 (args n w) i).ok = true ∧
      pairsP.value [.sel exactP pairP (c64 0)] (args n w) i = [BitVec.ofNat 64 (both M (2 * i + 1))] := by
  obtain ⟨h1, h2⟩ := elem_exec (inputBuf (args n w)) (pairsP.before 0 (args n w) i) (n := n) (k := i)
    rfl (by
      show (BitVec.ofNat 64 i).toNat = i
      rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)) hm hd
  exact ⟨h1.trans rfl, congrArg (· :: []) h2⟩

/-! ## The fold -/

theorem fold_part {n w : BitVec 64} {M r : Nat} (hm : (n / (n &&& (0#64 - n))).toNat = M)
    (hodd : M = 0 ∨ M % 2 = 1) (hr : r < 2 ^ 32) (hlo : r * r ≤ M) : ∀ k, k ≤ (r + 1) / 2 →
    pairsP.foldW [0] [.sel exactP pairP (c64 0)] [v64 5 + v64 6] (args n w) 0 k =
      [BitVec.ofNat 64 (part M (2 * k))]
  | 0, _ => by
    rcases Nat.eq_zero_or_pos M with rfl | h
    · rfl
    · rw [Nat.mul_zero, part_zero h]; rfl
  | k + 1, hk => by
    have ih := fold_part (w := w) hm hodd hr hlo k (by omega)
    have hle : 2 * k + 1 ≤ r := by omega
    have hsq := Nat.le_trans (Nat.mul_le_mul hle hle) hlo
    have h0 : 0 < (2 * k + 1) * (2 * k + 1) := Nat.mul_pos (by omega) (by omega)
    unfold Par.foldW at ih ⊢
    rw [Nat.sub_zero] at ih ⊢
    rw [List.range'_1_concat, List.map_append, List.foldl_append, ih, Nat.zero_add]
    show pairsP.joinW _ _ (pairsP.value _ _ k) = _
    rw [(round_ok (w := w) hm (by omega)).2, part_two (by omega) hsq, BitVec.ofNat_add]
    rfl

theorem rounds_eq {n w : BitVec 64} {r : Nat} (h : w.toNat = r) (hr : r < 2 ^ 32) :
    pairsP.rounds (args n w) = (r + 1) / 2 := by
  show ((w + 1#64) >>> 1).toNat = _
  rw [BitVec.toNat_ushiftRight, BitVec.toNat_add, h, Nat.shiftRight_eq_div_pow]
  show (r + 1) % 2 ^ 64 / 2 ^ 1 = _
  omega

/-- **The rounds as one loop** give the divisor sum of the odd part. -/
theorem pairs_seq {n w : BitVec 64} {M r : Nat} (hm : (n / (n &&& (0#64 - n))).toNat = M)
    (hodd : M = 0 ∨ M % 2 = 1) (h : w.toNat = r) (hr : r < 2 ^ 32) (hlo : r * r ≤ M)
    (hhi : M < (r + 1) * (r + 1)) : pairsP.seq.inBounds (args n w) = true ∧
      pairsP.seq.denote (args n w) = .buf (enc [BitVec.ofNat 64 (sigma M)]) := by
  have f := Par.seq_fold (P := pairsP) (xs := args n w) rfl (by decide +kernel) rfl
  refine ⟨f.ok.mpr fun j _ hj => (round_ok hm ?_).1, f.res.trans ?_⟩
  · rw [rounds_eq h hr] at hj; omega
  · rw [rounds_eq h hr, fold_part hm hodd hr hlo _ (Nat.le_refl _),
      part_all (Nat.lt_of_lt_of_le hhi (Nat.mul_le_mul (by omega) (by omega)))]

/-! ## Before and after -/

theorem rootK_ok (n : BitVec 64) : rootK.inBounds [.word .i64 n] = true ∧
    ∃ w : BitVec 64, rootK.denote [.word .i64 n] = .word .i64 w ∧ w.toNat < 2 ^ 32 ∧
      w.toNat * w.toNat ≤ (n / (n &&& (0#64 - n))).toNat ∧
      (n / (n &&& (0#64 - n))).toNat < (w.toNat + 1) * (w.toNat + 1) := by
  let s := rootK.start [.word .i64 n]
  let inp := inputBuf [.word .i64 n]
  obtain ⟨ok1, f1, f2, f3, f4, f5⟩ := head_ok inp s (n := n) rfl rfl
  obtain ⟨ok2, r, r1, r2, r3, r4⟩ := root_ok (inp := inp) (s := head.exec inp s) (ok1.trans rfl) rfl f3 f4
  subst r1
  rw [f1] at r3 r4
  exact ⟨ok2, _, rfl, r2, r3, r4⟩

theorem scaleK_ok (n w x : BitVec 64) : scaleK.inBounds [.word .i64 n, .word .i64 w, .bytes (enc [x])] = true ∧
    scaleK.denote [.word .i64 n, .word .i64 w, .bytes (enc [x])] =
      .word .i64 (x * ((n &&& (0#64 - n)) + (n &&& (0#64 - n)) - 1#64)) := by
  have hs : (enc [x]).size = 8 := size_enc [x]
  have hx : BitVec.ofNat 64 (readLE (enc [x]) 0 8) = x := (List.cons.inj (readWords_enc [x])).1
  constructor
  · show (true && decide (0 + 8 ≤ (enc [x]).size)) = true
    rw [hs]; rfl
  · show Res.word .i64 (BitVec.ofNat 64 (readLE (enc [x]) 0 8) *
      ((n &&& (0#64 - n)) + (n &&& (0#64 - n)) - 1#64)) = _
    rw [hx]

/-- **The obligation**, for every word and every number of chunks. -/
theorem divisor_fits (W : Nat) (n : UInt64) : divisorS.Fits W [.word .i64 n.toBitVec] := by
  obtain ⟨d1, d2⟩ := sieve_denote n
  obtain ⟨p1, w, p2, p3, p4, p5⟩ := rootK_ok n.toBitVec
  obtain ⟨M, m1, m2, m3⟩ := split_ok n.toBitVec
  refine ⟨d1, p1, fun w' hw _ => ?_⟩
  obtain rfl : w = w' := by
    have := p2.symm.trans hw
    injection this
  rw [m1] at p4 p5
  obtain ⟨q1, q2⟩ := pairs_seq (n := n.toBitVec) (w := w) m1 m2 rfl p3 p4 p5
  refine ⟨q1, ⟨_, Splits.of_assoc (add_assoc1 fun _ _ => rfl) rfl (fun _ _ => rfl) _ (fun _ => rfl) _⟩,
    fun B hB => ?_⟩
  obtain rfl : enc [BitVec.ofNat 64 (sigma M)] = B := by
    have := q2.symm.trans hB
    injection this
  obtain ⟨s1, s2⟩ := scaleK_ok n.toBitVec w (BitVec.ofNat 64 (sigma M))
  refine ⟨s1, s2.trans ?_⟩
  rw [m3, answer_eq]
  exact d2.symm

end LeanNative.Loop.Divisor
