import LeanNative.Driver.LifeLoads

namespace LeanNative.Life
open Loop KRules

def rows (v o : Bool) (j : Nat) (src a b c : Q) := getRow v o j src a ++ getRow v o (j+3) src b ++ getRow v o (j+6) src c
def read3 (v o : Bool) (j u m d : Nat) (s : St) :=
  readRow v o (j+6) d (readRow v o (j+3) m (readRow v o j u s))
theorem rows_exec {s : St} (inp : Nat → ByteArray) {v o : Bool} (j : Nat) {src a b c : Q} {u m d : Nat}
    (hj : v = true ∨ 8 ≤ j) (hu : RowOK s v o src a u) (hm : RowOK s v o src b m) (hd : RowOK s v o src c d) :
    (block (rows v o j src a b c)).exec inp s = read3 v o j u m d s ∧ Frame s (read3 v o j u m d s) := by
  obtain ⟨eq1,h1⟩ := row_exec inp j hj (.refl s) hu
  obtain ⟨eq2,h2⟩ := row_exec inp (j+3) (hj.imp_right (by omega)) h1 hm
  obtain ⟨eq3,h3⟩ := row_exec inp (j+6) (hj.imp_right (by omega)) h2 hd
  rw [rows,exec_append,exec_append,eq1,eq2,eq3]; exact ⟨rfl,h3⟩

def window (b : ByteArray) (o : Bool) (p i : Nat) : Triple :=
  ⟨word b ((if o then p else p-1)+i),word b (p+i),word b ((if o then p else p+1)+i)⟩
def update (b : ByteArray) (o : Bool) (u m d i : Nat) :=
  evolve (window b o u i) (window b o m i) (window b o d i)
theorem reg_take (s : St) (j p k : Nat) : reg (takeW false s j p) k =
    if k=j then word (s.bufs.get 1) p else reg s k := reg_write ..
theorem mem_take (v : Bool) (s : St) (j p : Nat) : (takeW v s j p).bufs = s.bufs := by cases v <;> rfl
theorem lane_take (s : St) (i : Fin 8) (j p k : Nat) : lane (takeW true s j p) i (vv k) =
    if k=j then word (s.bufs.get 1) (p+i.val) else lane s i (vv k) := by
  by_cases h : k=j
  · subst k; rw [ite_eq_left rfl]
    refine Eq.trans (congrArg (fun v : Vector W 8 => v[i.val]) (reg_set s j (loadV (s.bufs.get 1) p))) ?_
    unfold loadV; apply Vector.getElem_ofFn
  · rw [ite_eq_right h]; exact congrArg (fun v : Vector W 8 => v[i.val])
      (show regV (takeW true s j p).vars k = regV s.vars k from setVar_ne _ _ (by simp [h]))

theorem scalar_rows (s : St) (inp : Nat → ByteArray) (u m d : Nat) :
    let t := read3 false false 12 u m d s
    scalar.2.eval (scalar.1.exec inp t).vars = update (s.bufs.get 1) false u m d 0 := by
  intro t; rw [scalar_correct]; simp [t,read3,readRow,rowR,reg_take,mem_take,update,window]; rfl

theorem vector_rows (s : St) (o : Bool) (u m d : Nat) (i : Fin 8) :
    lane (calcV (read3 true o 0 u m d s) o) i resultV = update (s.bufs.get 1) o u m d i.val := by
  rw [vector_correct]; cases o <;> simp [read3,readRow,rowV,lane_take,mem_take,update,window]

#print axioms scalar_rows
#print axioms vector_rows
end LeanNative.Life
