import LeanNative.Driver.LifeRows

namespace LeanNative.Life
open Loop KRules

def scalarBlock (src dst a b c x : Q) := block (rows false false 12 src (a+x) (b+x) (c+x) ++
  [scalar.1,.store .i64 1 (dst+8*(b+x)) scalar.2])
def vectorBlock (src dst a b c x : Q) (o : Bool) := block (rows true o 0 src (a+x) (b+x) (c+x) ++
  (((ops o).map instV) ++ [.vstore 8 .i64 1 (dst+8*(b+x)) resultV]))
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000
theorem cell_eq (src dst a b c x : Q) : cell src dst a b c x 3 2 false = scalarBlock src dst a b c x := by rfl
def Matches (src dst a b c x : Q) (o : Bool) := vectorCell src dst a b c x 3 2 o =
    vectorBlock src dst a b c x o
def wQ := q 0 >>> 6
def pitchQ := wQ+2
def rowQ := q 5*pitchQ+1
def upQ := Exp.sel (.cmp .eq (q 5) 0) (q 0-1) (q 5-1) * pitchQ + 1
def downQ := Exp.sel (.cmp .eq (q 5+1) (q 0)) 0 (q 5+1) * pitchQ + 1
theorem small_match : Matches (q 2) (q 3) 0 1 2 (q 4) true := by unfold Matches; decide +kernel
theorem large_match : Matches (q 2) (q 3) upQ rowQ downQ (q 4) false := by unfold Matches; decide +kernel

theorem scalar_frame (s : St) (inp : Nat → ByteArray) : Frame s (scalar.1.exec inp s) := by
  rw [scalar_exec]
  refine ⟨?_,rfl,rfl⟩
  intro i hi; change reg (computeR s) i = reg s i
  simp [computeR,addR,reg_write,show i ≠ 30 by omega,show i ≠ 31 by omega,show i ≠ 32 by omega,
    show i ≠ 33 by omega,show i ≠ 34 by omega,show i ≠ 35 by omega,show i ≠ 36 by omega,
    show i ≠ 37 by omega,show i ≠ 38 by omega,show i ≠ 39 by omega,show i ≠ 40 by omega,
    show i ≠ 41 by omega,show i ≠ 42 by omega,show i ≠ 43 by omega]

theorem vector_frame (s : St) (o : Bool) : Frame s (calcV s o) := by
  unfold calcV; generalize ops o = l
  induction l generalizing s with
  | nil => exact .refl _
  | cons p l ih => exact Frame.trans (t := assign s p) ⟨stable_set _ _ _,rfl,rfl⟩ (ih _)

theorem cell_exec (s : St) (inp : Nat → ByteArray) (src dst a b c x : Q) (u m d k : Nat)
    (hu : RowOK s false false src (a+x) u) (hm : RowOK s false false src (b+x) m)
    (hd : RowOK s false false src (c+x) d) (hk : Fetch s (dst+8*(b+x)) k 1) :
    let t := (cell src dst a b c x 3 2 false).exec inp s
    t.ok = s.ok ∧ Stable s t ∧ t.bufs = (s.put .i64 1 k (update (s.bufs.get 1) false u m d 0)).bufs := by
  obtain ⟨e,h⟩ := rows_exec inp 12 (by decide) hu hm hd
  let t := scalar.1.exec inp (read3 false false 12 u m d s)
  have f : Frame s t := h.trans (scalar_frame _ _)
  have hb := hk.2; rw [← f.mem] at hb
  let post := fun r : St => r.ok = s.ok ∧ Stable s r ∧ r.bufs = (s.put .i64 1 k (update (s.bufs.get 1) false u m d 0)).bufs
  rw [cell_eq,scalarBlock,exec_append,e]
  change post ((Stmt.store .i64 1 (dst+8*(b+x)) scalar.2).exec inp t)
  rw [exec_store (i := k) (hk.1 t f.stable) (by change k*8+8 ≤ (t.bufs.get 1).size;omega)]
  have eq : scalar.2.eval t.vars = update (s.bufs.get 1) false u m d 0 := scalar_rows s inp u m d
  rw [eq]; refine ⟨f.ok,f.stable,?_⟩; simp only [St.put,f.mem]

def updates (b : ByteArray) (o : Bool) (u m d : Nat) : Vector W 8 := Vector.ofFn fun i => update b o u m d i.val
theorem vectorCell_exec (s : St) (inp : Nat → ByteArray) (src dst a b c x : Q) (o : Bool) (u m d k : Nat)
    (eqv : Matches src dst a b c x o)
    (hu : RowOK s true o src (a+x) u) (hm : RowOK s true o src (b+x) m)
    (hd : RowOK s true o src (c+x) d) (hk : Fetch s (dst+8*(b+x)) k 8) :
    let t := (vectorCell src dst a b c x 3 2 o).exec inp s
    t.ok = s.ok ∧ Stable s t ∧ t.bufs = (storeV s 1 k (updates (s.bufs.get 1) o u m d)).bufs := by
  obtain ⟨e,h⟩ := rows_exec inp 0 (by decide) hu hm hd
  let t := calcV (read3 true o 0 u m d s) o
  have f : Frame s t := h.trans (vector_frame _ _)
  have hb := hk.2; rw [← f.mem] at hb
  rw [eqv,vectorBlock,exec_append,e,exec_append,calc_exec]
  let post := fun r : St => r.ok = s.ok ∧ Stable s r ∧ r.bufs = (storeV s 1 k (updates (s.bufs.get 1) o u m d)).bufs
  change post ((Stmt.vstore 8 .i64 1 (dst+8*(b+x)) resultV).exec inp t)
  have eq : resultV.eval t.vars = updates (s.bufs.get 1) o u m d := by
    apply Vector.ext; intro i hi
    exact (vector_rows s o u m d ⟨i,hi⟩).trans (by symm; unfold updates; apply Vector.getElem_ofFn)
  rw [vstore_exec (hk.1 t f.stable) hb,eq]; refine ⟨f.ok,f.stable,?_⟩; simp only [storeV,f.mem]

#print axioms cell_exec
#print axioms vectorCell_exec
#print axioms small_match
#print axioms large_match
end LeanNative.Life
