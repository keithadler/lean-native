import LeanNative.Driver.QueensVisit

namespace LeanNative.Queens
open Loop KRules

theorem empty_pop {n : Nat} (hn : n ≤ 32) : ones (empty n).left = n := by
  have eq : bits 64 (empty n).left = List.range n := by
    have all (i : Nat) : (empty n).left.getLsbD i = decide (i < n) := by
      rw [(empty_rep hn).left]; simp [col]
    have h (k : Nat) : bits (n+k) (empty n).left = List.range n := by
      induction k with
      | zero => exact List.filter_eq_self.mpr fun i hi => by rw [all]; exact decide_eq_true (List.mem_range.mp hi)
      | succ k ih =>
        rw [← Nat.add_assoc]; unfold bits at *; rw [List.range_succ,List.filter_append,ih]; simp [all]
    simpa [Nat.add_sub_of_le (show n ≤ 64 by omega)] using h (64-n)
  rw [pop,eq,List.length_range]

def weighted (n : UInt32) (i : Nat) : UInt64 :=
  let a := branch n (n.toNat-1) [] i
  if i < n.toNat/2 then a+a else a

theorem weighted_sum (n : UInt32) (hn : n.toNat ≤ 32) (hp : 2 ≤ n.toNat) :
    sum (n.toNat/2+n.toNat%2) (weighted n) = place n n.toNat [] := by
  let f := branch n (n.toNat-1) []
  have h (k : Nat) (hk : k ≤ n.toNat/2) : sum k (weighted n) = sum k f + sum k f := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [sum_succ,sum_succ,ih (by omega)]
      have he : weighted n k = f k + f k := by unfold weighted f; simp [show k < n.toNat/2 by omega]
      rw [he,UInt64.add_assoc,← UInt64.add_assoc (sum k f) (f k),UInt64.add_comm (sum k f) (f k),
        UInt64.add_assoc (f k),← UInt64.add_assoc,UInt64.add_comm (f k) (sum k f)]
  have ref := reflect_sum n hn (n.toNat-1) (by omega)
  rw [Nat.sub_add_cancel (by omega)] at ref
  rw [ref]; dsimp only
  split
  · rename_i he; rw [he,sum_succ,h _ (by omega)]
    simp [weighted,f]
  · rename_i he; rw [show n.toNat%2 = 0 by omega,Nat.add_zero,h _ (by omega),UInt64.add_zero]

def beginRow (s : St) (b : Board) :=
  set (set (set (set (set s 10 (reg s 7)) 7 0) 1 b.left) 2 b.up) 3 b.down

def finishRow (s : St) := set s 7 (reg s 10 + reg s 7 *
  (if (reg s 9).toNat < (reg s 0).toNat/2 then 2#64 else 1#64))

theorem first_eq (s : St) (inp : Nat → ByteArray) (i n : Nat) (hi : i < n) (hn : n ≤ 32)
    (h0 : (reg s 0).toNat = n) (h9 : (reg s 9).toNat = i) :
    (firstRow 1 1).exec inp s = finishRow ((visit 1 1 31).exec inp (beginRow s ((empty n).push i))) := by
  let a := set s 10 (reg s 7)
  let b := set a 7 0
  let bit := fun t => (1#64 <<< ((reg t 9).toNat % 64))
  let c := set b 1 (((1#64 <<< ((reg b 0).toNat % 64))-1#64) ^^^ bit b)
  let d := set c 2 (bit c <<< 1)
  let e := set d 3 (bit d >>> 1)
  have eq : e = beginRow s ((empty n).push i) := by
    simp [e,d,c,b,a,bit,beginRow,Board.push,empty,h0,h9,Nat.mod_eq_of_lt (by omega : i < 64),
      Nat.mod_eq_of_lt (by omega : n < 64)]
  rw [← eq]
  let finish : Stmt := .set .i64 7 (q 10 + q 7 * .sel (.cmp .ult (q 9) (q 0 >>> 1)) 2 1)
  have he (t : St) : finish.exec inp t = finishRow t := by
    have cmp : truth ((Exp.cmp .ult (q 9) (q 0 >>> 1)).eval t.vars) = decide ((reg t 9).toNat < (reg t 0).toNat/2) := by
      change truth (BitVec.ofBool (decide ((reg t 9).toNat < (reg t 0 >>> 1).toNat))) = _
      rw [BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow]; unfold truth; cases decide ((reg t 9).toNat < (reg t 0).toNat / 2) <;> simp
    change set t 7 (reg t 10 + reg t 7 * (if truth ((Exp.cmp .ult (q 9) (q 0 >>> 1)).eval t.vars) then 2#64 else 1#64)) = _
    simp only [cmp,decide_eq_true_eq,finishRow]
  rw [← he]; rfl

theorem first_ok (s : St) (inp : Nat → ByteArray) (i : Nat) (n : UInt32) (hi : i < n.toNat)
    (hn : n.toNat ≤ 32) (hp : 2 ≤ n.toNat) (ho : s.ok = true) (hs : room s)
    (h0 : (reg s 0).toNat = n.toNat) (h9 : (reg s 9).toNat = i) :
    let z := (firstRow 1 1).exec inp s
    z.ok = true ∧ room z ∧ reg z 0 = reg s 0 ∧ reg z 7 = reg s 7 + (weighted n i).toBitVec := by
  let b := (empty n.toNat).push i
  let t := beginRow s b
  have fi : (empty n.toNat).free.getLsbD i = true := by
    rw [legal (empty_rep hn) hn (by simp [Valid]) (by simp) hi]; rfl
  have bound : ∀ j, (empty n.toNat).left.getLsbD j → j < n.toNat := by
    intro j h; rw [(empty_rep hn).left] at h; exact of_decide_eq_true (Bool.and_eq_true_iff.mp h).1
  have count : ones b.left = n.toNat-1 := by
    have a := pop_push _ (by omega) fi; rw [empty_pop hn] at a; unfold b; omega
  have result := visit_ok (inp := inp) hn (by decide : 31 ≤ 31) t b (n.toNat-1) ho hs
    (by simp [t,beginRow,board]) (push_bound hn bound hi) count (by omega) (by omega)
  have spec : masks n.toNat (n.toNat-1) b = branch n (n.toNat-1) [] i := by
    apply masks_place n hn _ [i.toUInt32] _ _ _ (push_rep (empty_rep hn) hn hi fi)
    · simp [Valid,Nat.toUInt32]; omega
    · simp; omega
  dsimp only; rw [first_eq s inp i n.toNat hi hn h0 h9]
  change _ ∧ _ ∧ _ ∧ reg (finishRow ((visit 1 1 31).exec inp t)) 7 = _
  generalize (visit 1 1 31).exec inp t = v at result ⊢
  obtain ⟨fr,acc⟩ := result
  have r0 := fr.outer 0 (by decide); have r9 := fr.outer 9 (by decide); have r10 := fr.outer 10 (by decide)
  rw [spec] at acc
  simp [t,beginRow] at acc r0 r9 r10
  refine ⟨fr.ok,fr.space,?_,?_⟩
  · simp [finishRow,r0]
  · simp only [finishRow,reg_set,ite_true,r0,r9,r10,acc,h0,h9,weighted]
    split <;> simp [BitVec.mul_two]

def outer : Stmt := .for_ 9 0 ((q 0 >>> 1) + (q 0 &&& 1)) 1 (firstRow 1 1)

theorem outer_ok (s : St) (inp : Nat → ByteArray) (n : UInt32) (hn : n.toNat ≤ 32) (hp : 2 ≤ n.toNat)
    (ho : s.ok = true) (hs : room s) (h0 : (reg s 0).toNat = n.toNat) (h7 : reg s 7 = 0) :
    (outer.exec inp s).ok = true ∧ reg (outer.exec inp s) 7 = (place n n.toNat []).toBitVec := by
  have top : EvN s.vars ((q 0 >>> 1) + (q 0 &&& 1)) (n.toNat/2+n.toNat%2) := by
    apply EvN.add (x := n.toNat/2) (y := n.toNat%2) _ _ (by omega)
    · change (reg s 0 >>> 1).toNat = _; rw [BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow,h0]
    · change (reg s 0 &&& 1#64).toNat = _
      rw [BitVec.toNat_and,h0]; exact Nat.and_two_pow_sub_one_eq_mod _ 1
  let P := fun (i : Nat) (t : St) => room t ∧ (reg t 0).toNat = n.toNat ∧ reg t 7 = (sum i (weighted n)).toBitVec
  have h := for_rule (inp := inp) (x := 9) (lo := 0) (step := 1) (body := firstRow 1 1)
    P (l := 0) (d := 1) rfl top rfl (by decide) (by omega) ho
    (fun i t a iv => by change Mask at a; change P i (set t 9 a); simpa [P] using iv)
    ⟨hs,h0,h7⟩ (fun i t hi iv ok _ val => by
      have h9 : (reg t 9).toNat = i := val.trans (by omega)
      obtain ⟨a,b,c,e⟩ := first_ok t inp i n (by omega) hn hp ok iv.1 iv.2.1 h9
      refine ⟨a,b,?_,?_⟩
      · rw [c]; exact iv.2.1
      · rw [e,iv.2.2,sum_succ]; rfl)
  rw [trip_one] at h
  exact ⟨h.1,h.2.2.2.trans (congrArg UInt64.toBitVec (weighted_sum n hn hp))⟩

theorem queens_denote (n : UInt32) (hn : n.toNat ≤ 32) :
    let xs := [Arg.word .i64 (BitVec.ofNat 64 n.toNat)]
    (placements 1 1).inBounds xs = true ∧
    (placements 1 1).denote xs = .word .i64 (place n n.toNat []).toBitVec := by
  intro xs
  let k := placements 1 1
  let s := k.start xs
  let inp := inputBuf xs
  have h0 : (reg s 0).toNat = n.toNat := by
    change (BitVec.ofNat 64 n.toNat).toNat = _
    rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  have test : truth ((Exp.cmp .ult (q 0) 2).eval s.vars) = decide (n.toNat < 2) := by
    change truth (BitVec.ofBool (decide ((reg s 0).toNat < 2))) = _
    rw [h0]; cases decide (n.toNat < 2) <;> rfl
  have run : k.run xs = if n.toNat < 2 then set s 7 1 else (Stmt.alloc 1 1024 outer).exec inp s :=
    exec_ite (inp := inp) (a := .set .i64 7 1) (b := .alloc 1 1024 outer) test
  change (k.run xs).ok = true ∧ Res.word .i64 (reg (k.run xs) 7) = _
  rw [run]; split
  · rename_i h
    have small : place n n.toNat [] = 1 := by
      have casesN : n = 0 ∨ n = 1 := by rw [← UInt32.toNat_inj,← UInt32.toNat_inj]; simp; omega
      rcases casesN with rfl|rfl <;> decide +kernel
    rw [small,reg_set,ite_eq_left rfl]; exact ⟨rfl,rfl⟩
  · rename_i h
    let t := s.push 1 1024
    have hs : room t := by
      change (Bufs.get (s.bufs.put 1 (zeros 1024)) 1).size = 1024
      rw [Bufs.get_put_same,size_zeros]
    have a := outer_ok t inp n hn (by omega) rfl hs h0 rfl
    exact ⟨a.1,congrArg (Res.word .i64) a.2⟩

#print axioms queens_denote

end LeanNative.Queens
