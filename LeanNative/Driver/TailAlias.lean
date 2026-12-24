import LeanNative.Driver.TailChunks

namespace LeanNative.InPlace
open Loop KRules

variable {s t : St} {i n : Nat} {m : ByteArray}
def Prefix (m b : ByteArray) := m.size ≤ b.size ∧ ∀ j, j < m.size → getB b j = getB m j

theorem prefix_reads (inp ali : Nat → ByteArray) (orig : Prefix m (inp 2)) (live : (ali 2).size = m.size)
    (same : ∀ j, i ≤ j → getB (ali 2) j = getB m j) (j r : Nat) (bound : i+64*(j+r) ≤ m.size)
    (small : m.size < 2^63) (idx : Index s i) (h : Rel m i s t) :
    Rel m i ((chunks readChunk j r).exec inp s) ((chunks readChunk j r).exec ali t) ∧
    Index ((chunks readChunk j r).exec inp s) i := by
  induction r generalizing s t j with
  | zero => exact ⟨h,idx⟩
  | succ r ih =>
    rw [chunks,Stmt.exec,Stmt.exec]; apply ih _ (by omega)
    · exact (exec_vars inp _ (keep_read j).2 s).trans idx
    · have eq (k : Fin 16) : readLE (ali 2) (i+64*j+k.val*4) 4 = readLE (inp 2) (i+64*j+k.val*4) 4 :=
        readLE_congr fun _ _ => (same _ (by omega)).trans (orig.2 _ (by omega)).symm
      have eq' (k : Fin 16) : readLE (ali 2) (i+64*j+k.val*Backend.TargetIR.IntWidth.i32.byteSize) Backend.TargetIR.IntWidth.i32.byteSize =
          readLE (inp 2) (i+64*j+k.val*Backend.TargetIR.IntWidth.i32.byteSize) Backend.TargetIR.IntWidth.i32.byteSize := eq k
      have safe : i+64*j+16*Backend.TargetIR.IntWidth.i32.byteSize ≤ m.size := by change _+16*4 ≤ _;omega
      simp only [readChunk,Stmt.exec,Src.get,← h.1,address j idx (by omega),live,eq',decide_eq_true safe,
        decide_eq_true (Nat.le_trans safe orig.1)]
      exact (h.need _).set ..

theorem stores_count (inp : Nat → ByteArray) (j k : Nat) (h : Count s n) :
    Count ((chunks storeChunk j k).exec inp s) n := by
  have e : (Ty.i64,2) ∉ (chunks storeChunk j k).assigned := by
    induction k generalizing j with
    | zero => simp [chunks,Stmt.assigned]
    | succ k ih => simp [chunks,Stmt.assigned,storeChunk,ih]
  exact (congrArg BitVec.toNat (exec_vars inp _ e s)).trans h

def nextAll (inp : Nat → ByteArray) (work : Stmt) (alias : Bool) (i : Nat) (s : St) :=
  let t := work.exec inp (s.setVar (.i64,3) (BitVec.ofNat 64 i))
  let view := fun j => if j = 2 then t.bufs.get 0 else inp j
  access.exec (if alias then view else inp) t

set_option maxHeartbeats 1000000 in
theorem next_rel (inp : Nat → ByteArray) (orig : Prefix m (inp 2)) (work : Stmt) (hw : quiet work)
    (small : n < 2^63) (size : m.size = n/64*64) (k : Nat) (hk : k ≤ 16) (lo : i+64*k ≤ m.size)
    (hi : k=16 ∨ i+64*k=m.size) (h : Rel m i s t) (len : Count s n) :
    Rel m (i+64*k) (nextAll inp work false i s) (nextAll inp work true i t) ∧ Count (nextAll inp work false i s) n := by
  let a := work.exec inp (s.setVar (.i64,3) (BitVec.ofNat 64 i))
  let b := work.exec inp (t.setVar (.i64,3) (BitVec.ofNat 64 i))
  let ali := fun j => if j = 2 then b.bufs.get 0 else inp j
  obtain ⟨r,e⟩ := quiet_exec inp work hw (h.set (.i64,3) (BitVec.ofNat 64 i))
  have idx : Index a i := (e 3 (.inr rfl)).trans (Env.get_set_same ..)
  have count : Count a n := (congrArg BitVec.toNat ((e 2 (.inl rfl)).trans (setVar_ne _ _ (by decide)))).trans len
  have vars : a.vars = b.vars := r.1
  have idx' : Index b i := by unfold Index; rw [← vars];exact idx
  have count' : Count b n := by unfold Count; rw [← vars];exact count
  have high : k=16 ∨ n < i+64*(k+1) := by omega
  change Rel m _ (access.exec inp a) (access.exec ali b) ∧ Count (access.exec inp a) n
  rw [access_eq inp k idx count small hk (by omega) high,access_eq ali k idx' count' small hk (by omega) high]
  obtain ⟨rr,ii⟩ := prefix_reads inp ali orig r.2.2.2.1 r.2.2.2.2.2 0 k (by omega) (by omega) idx r
  have out := stores inp ali 0 k (i := i) (m := m) (by omega) (by omega) ii rr
  rw [Nat.zero_add] at out
  exact ⟨out,stores_count _ _ _ (keep_chunks inp readChunk keep_read 0 k idx count).2⟩

#print axioms next_rel
end LeanNative.InPlace
