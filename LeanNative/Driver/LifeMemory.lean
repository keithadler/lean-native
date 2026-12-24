import LeanNative.Driver.LifeWords
import LeanNative.Driver.InPlaceProof

namespace LeanNative.Life
open Loop KRules

def word (b : ByteArray) (i : Nat) : W := rd .i64 b i

def wr (b : ByteArray) (i : Nat) (vs : List W) := writeWords b (i*8) 8 (vs.map BitVec.toNat)

theorem rd_wr (b : ByteArray) (i : Nat) (vs : List W) (h : i+vs.length ≤ b.size/8) (j : Nat) :
    word (wr b i vs) j = if i ≤ j ∧ j < i+vs.length then vs.getD (j-i) 0 else word b j := by
  induction vs generalizing b i with
  | nil => simp [wr,writeWords]; omega
  | cons v vs ih =>
    rw [List.length_cons] at h
    have eq : wr b i (v::vs) = wr (writeLE b (i*8) 8 v.toNat) (i+1) vs := by
      simp [wr,writeWords,Nat.succ_mul]
    rw [eq,ih _ _ (by rw [size_writeLE];omega)]
    have e : word (writeLE b (i*8) 8 v.toNat) j = if j=i then v else word b j :=
      rd_write (w := .i64) (by decide) b i j v (by change i*8+8 ≤ b.size; omega)
    rw [e]; by_cases lo : j < i
    · rw [ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_right (by simp;omega)]
    by_cases same : j=i
    · subst j; simp; omega
    · rw [ite_eq_right same,show j-i=j-(i+1)+1 by omega,List.length_cons]
      simp [List.getD,show i+1 ≤ j by omega,show i ≤ j by omega,show i+(vs.length+1)=i+1+vs.length by omega]

theorem rd_wr_in (b : ByteArray) (i : Nat) (vs : Vector W 8) (h : i+8 ≤ b.size/8)
    (j : Nat) (hj : j < 8) : word (wr b i vs.toList) (i+j) = vs[j] := by
  rw [rd_wr _ _ _ (by simpa using h),ite_eq_left (by simp [hj])]; simp [List.getD,hj]

def storeV (s : St) (b i : Nat) (vs : Vector W 8) : St :=
  {s with bufs := s.bufs.modify b (fun a => wr a i vs.toList)}

theorem storeV_get (s : St) (b i : Nat) (vs : Vector W 8) (h : i+8 ≤ (s.bufs.get b).size/8) :
    (storeV s b i vs).bufs.get b = wr (s.bufs.get b) i vs.toList := by
  exact (get_modify _ _ _ _ (lt_of_get_size (by omega))).trans (ite_eq_left rfl)

theorem vstore_exec {s : St} {b i : Nat} {addr : Q} {e : V} {inp : Nat → ByteArray}
    (ha : EvN s.vars addr (i*8)) (h : i+8 ≤ (s.bufs.get b).size/8) :
    (Stmt.vstore 8 .i64 b addr e).exec inp s = storeV s b i (e.eval s.vars) := by
  unfold EvN at ha; rw [Stmt.exec,ha,ite_eq_left]; rfl
  change (decide (i*8+8*8 ≤ (s.bufs.get b).size) && true) = true; simp; omega

def loadV (b : ByteArray) (i : Nat) : Vector W 8 := Vector.ofFn fun j => rd .i64 b (i+j.val)

theorem vload_exec {s : St} {src : Src} {j i : Nat} {addr : Q} {inp : Nat → ByteArray}
    (ha : EvN s.vars addr (i*8)) (h : i+8 ≤ (src.get inp s).size/8) :
    (Stmt.vload 8 .i64 j src addr).exec inp s = s.setVar (.vec 8 .i64,j) (loadV (src.get inp s) i) := by
  unfold EvN at ha; rw [Stmt.exec,ha,need_true]
  · have eq : (Vector.ofFn fun k : Fin 8 => BitVec.ofNat 64 (readLE (src.get inp s) (i*8+k.val*8) 8)) =
        loadV (src.get inp s) i := by
      unfold loadV; apply congrArg; funext k; unfold rd; rw [Nat.add_mul]; rfl
    exact congrArg (fun vs : Vector W 8 => s.setVar (.vec 8 .i64,j) vs) eq
  · change (decide (i*8+8*8 ≤ (src.get inp s).size) && true) = true; simp; omega

#print axioms rd_wr_in
#print axioms vload_exec
#print axioms vstore_exec
end LeanNative.Life
