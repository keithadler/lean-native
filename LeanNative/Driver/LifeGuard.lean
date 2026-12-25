import LeanNative.Driver.LifeBands

namespace LeanNative.Life
open Loop KRules

def accumulator (s : St) : BitVec 8 := s.vars.get (.int .i8,3)
def scanByte := block [.load .i8 2 (.inp 0) (q 1),.set .i8 3 ((Exp.var 3 : Exp .i8) ||| .var 2)]
theorem scan_step (s : St) (inp : Nat → ByteArray) (i : Nat) (x : Val s 1 i) (h : i < (inp 0).size) :
    let t := scanByte.exec inp s
    t.ok = s.ok ∧ accumulator t = accumulator s ||| (getB (inp 0) i).toBitVec := by
  have l : (Stmt.load .i8 2 (.inp 0) (q 1)).exec inp s = s.setVar (.int .i8,2) (rd .i8 (inp 0) i) :=
    exec_load (i := i) (by change EvN s.vars (q 1) (i*1);rw [Nat.mul_one];exact x) (by change i*1+1 ≤ (inp 0).size;omega)
  have e : rd .i8 (inp 0) i = (getB (inp 0) i).toBitVec := by
    change BitVec.ofNat 8 (readLE (inp 0) (i*1) 1) = _
    simp [readLE]
  let post := fun t : St => t.ok = s.ok ∧ accumulator t = accumulator s ||| (getB (inp 0) i).toBitVec
  change post ((Stmt.set .i8 3 ((Exp.var 3 : Exp .i8) ||| .var 2)).exec inp ((Stmt.load .i8 2 (.inp 0) (q 1)).exec inp s))
  rw [l,e]; refine ⟨rfl,?_⟩
  let t := s.setVar (.int .i8,2) (getB (inp 0) i).toBitVec
  have f : accumulator t = accumulator s := setVar_ne _ _ (by decide)
  have v : (t.vars.get (.int .i8,2) : BitVec 8) = (getB (inp 0) i).toBitVec := setVar_same ..
  refine Eq.trans (setVar_same ..) ?_
  exact congr (congrArg (fun x y : BitVec 8 => x ||| y) f) v

theorem or_small (x y : BitVec 8) : (x ||| y).toNat ≤ 1 ↔ x.toNat ≤ 1 ∧ y.toNat ≤ 1 := by
  rw [BitVec.toNat_or]
  constructor
  · intro h; exact ⟨Nat.le_trans Nat.left_le_or h,Nat.le_trans Nat.right_le_or h⟩
  · rintro ⟨a,b⟩
    rcases (show x.toNat=0 ∨ x.toNat=1 by omega) with hx|hx <;>
      rcases (show y.toNat=0 ∨ y.toNat=1 by omega) with hy|hy <;> rw [hx,hy] <;> decide

def validBytes (g : ByteArray) (k : Nat) := ∀ i, i < k → getB g i = 0 ∨ getB g i = 1
theorem scan_correct (g : ByteArray) (lim : g.size < 2^63) :
    binary.inBounds [.bytes g] = true ∧ ∃ x : W, binary.denote [.bytes g] = .word .i64 x ∧
      (x.toNat ≤ 1 ↔ validBytes g g.size) := by
  let s := binary.start [.bytes g]
  let inp := inputBuf [.bytes g]
  have size : EvN s.vars (q 0) g.size := by
    change (BitVec.ofNat 64 g.size).toNat = _;rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  let P := fun k t => (accumulator t).toNat ≤ 1 ↔ validBytes g k
  have r := iterate (s := s) (inp := inp) (j := 1) (body := scanByte) P (lo := 0) (a := 0) rfl size
    (st := 1) (d := 1) rfl (by decide) (by omega) rfl (by
      intro k t v h; have e : accumulator (setR t 1 v) = accumulator t := setVar_ne _ _ (by decide)
      unfold P; rw [e];exact h)
    (by exact ⟨fun _ _ h => False.elim (by omega),fun _ => by change 0 ≤ 1;decide⟩) (by
      intro k t hk h ok _ x
      simp only [Nat.zero_add,Nat.mul_one] at hk x
      obtain ⟨o,e⟩ := scan_step t inp k x hk
      refine ⟨o.trans ok,?_⟩; unfold P at h ⊢; rw [e,or_small,h]
      have byte : (getB g k).toBitVec.toNat ≤ 1 ↔ getB g k = 0 ∨ getB g k = 1 := by
        change (getB g k).toNat ≤ 1 ↔ _; rw [← UInt8.toNat_inj,← UInt8.toNat_inj]; simp;omega
      change validBytes g k ∧ (getB g k).toBitVec.toNat ≤ 1 ↔ _
      rw [byte]; constructor
      · rintro ⟨a,b⟩ i hi; by_cases eq : i=k
        · subst i;exact b
        · exact a i (by omega)
      · intro a;exact ⟨fun i hi => a i (by omega),a k (by omega)⟩)
  rw [trip_one] at r
  let v := accumulator (binary.run [.bytes g])
  refine ⟨r.1,v.setWidth 64,rfl,?_⟩
  rw [BitVec.toNat_setWidth,Nat.mod_eq_of_lt (by have := v.isLt;omega)];exact r.2

#print axioms scan_correct
end LeanNative.Life
