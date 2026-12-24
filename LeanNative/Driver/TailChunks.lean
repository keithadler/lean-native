import LeanNative.Driver.InPlaceProof

namespace LeanNative.InPlace
open Loop KRules

def access := Stmt.ite (.cmp .ule (off 16) (q 2)) (.seq (chunks readChunk 0 16) (chunks storeChunk 0 16)) partialBatch
def Count (s : St) (n : Nat) := EvN s.vars (q 2) n
def Keeps (f : Nat → Stmt) := ∀ j, (Ty.i64,2) ∉ (f j).assigned ∧ (Ty.i64,3) ∉ (f j).assigned
theorem keep_read : Keeps readChunk := by intro j; simp [readChunk,Stmt.assigned]
theorem keep_store : Keeps storeChunk := by intro j; simp [storeChunk,Stmt.assigned]
variable {s : St} {i n : Nat}

theorem keep_chunks (inp : Nat → ByteArray) (f : Nat → Stmt) (kf : Keeps f) (j r : Nat)
    (x : Index s i) (y : Count s n) :
    Index ((chunks f j r).exec inp s) i ∧ Count ((chunks f j r).exec inp s) n := by
  induction r generalizing j s with
  | zero => exact ⟨x,y⟩
  | succ r ih =>
    exact ih (j+1) ((exec_vars inp _ (kf j).2 s).trans x)
      ((congrArg BitVec.toNat (exec_vars inp _ (kf j).1 s)).trans y)

theorem guarded_eq (inp : Nat → ByteArray) (f : Nat → Stmt) (kf : Keeps f) (j r k : Nat)
    (x : Index s i) (y : Count s n) (lim : i+64*(j+r) < 2^64) (hk : k ≤ r)
    (lo : k=0 ∨ i+64*(j+k) ≤ n) (hi : n < i+64*(j+k+1)) :
    (chunks (guarded f) j r).exec inp s = (chunks f j k).exec inp s := by
  induction r generalizing j k s with
  | zero => rw [show k=0 by omega]; rfl
  | succ r ih =>
    have cmp := EvN.ule (show EvN s.vars (off (j+1)) (i+64*(j+1)) from address _ x (by omega)) y
    rw [chunks,Stmt.exec,guarded,exec_ite cmp]
    cases k with
    | zero =>
      rw [ite_eq_right (by omega)]
      exact ih (j+1) 0 x y (by omega) (by omega) (.inl rfl) (by omega)
    | succ k =>
      rw [ite_eq_left (by omega),show chunks f j (k+1) = .seq (f j) (chunks f (j+1) k) by rfl,Stmt.exec]
      exact ih (j+1) k ((exec_vars inp _ (kf j).2 s).trans x)
        ((congrArg BitVec.toNat (exec_vars inp _ (kf j).1 s)).trans y) (by omega) (by omega) (by omega) (by omega)

theorem access_eq (inp : Nat → ByteArray) (k : Nat) (x : Index s i) (y : Count s n)
    (lim : n < 2^63) (hk : k ≤ 16) (lo : i+64*k ≤ n) (hi : k=16 ∨ n < i+64*(k+1)) :
    access.exec inp s = (chunks storeChunk 0 k).exec inp ((chunks readChunk 0 k).exec inp s) := by
  have cmp := EvN.ule (show EvN s.vars (off 16) (i+64*16) from address _ x (by omega)) y
  rw [access,exec_ite cmp]; split
  · rw [show k=16 by omega]; rfl
  · obtain ⟨a,b⟩ := keep_chunks inp readChunk keep_read 0 k x y
    rw [partialBatch,Stmt.exec,guarded_eq inp readChunk keep_read 0 15 k x y (by omega) (by omega) (by omega) (by omega)]
    exact guarded_eq inp storeChunk keep_store 0 15 k a b (by omega) (by omega) (by omega) (by omega)

#print axioms access_eq
end LeanNative.InPlace
