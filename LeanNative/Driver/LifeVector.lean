import LeanNative.Driver.LifeScalar

namespace LeanNative.Life
open Loop KRules

def vv (i : Nat) : V := .var i
def vc (i : Nat) : V := .splat (lit i)
def vl (one : Bool) (i : Nat) : V :=
  .bin .or_ (.bin .shl (vv i) (vc 1)) (.bin .lshr (vv (if one then i else i+1)) (vc 63))
def vr (one : Bool) (i : Nat) : V :=
  .bin .or_ (.bin .lshr (vv i) (vc 1)) (.bin .shl (vv (if one then i else i+2)) (vc 63))
def vp (j : Nat) (x y z : V) : List (Nat × V) :=
  let t := VExp.bin .xor x y
  [(j,.bin .xor t z),(j+1,.bin .or_ (.bin .and_ x y) (.bin .and_ t z))]
def ops (o : Bool) := vp 10 (vl o 0) (vv 0) (vr o 0) ++ vp 12 (vl o 3) (vr o 3) (vl o 6) ++
  vp 14 (vv 6) (vr o 6) (vv 10) ++ vp 16 (vv 12) (vv 14) (vc 0) ++
  vp 18 (vv 11) (vv 13) (vv 15) ++ vp 20 (vv 17) (vv 18) (vc 0) ++ vp 22 (vv 19) (vv 21) (vc 0)
def resultV : V :=
  let m := vc (2^64-1)
  let inv := fun i => VExp.bin .xor (vv i) m
  let finish := fun x => VExp.bin .and_ (.bin .and_ (.bin .and_ x (vv 20)) (inv 22)) (inv 23)
  .bin .or_ (finish (.bin .and_ m (vv 16))) (finish (.bin .and_ (vv 3) (inv 16)))

def lane (s : St) (i : Fin 8) (v : V) : W := (v.eval s.vars)[i.val]
def rowV (s : St) (i : Fin 8) (o : Bool) (j : Nat) : Triple :=
  ⟨lane s i (vv (if o then j else j+1)),lane s i (vv j),lane s i (vv (if o then j else j+2))⟩
theorem lane_bin (s : St) (i : Fin 8) (op : VBin) (a b : V) :
    lane s i (.bin op a b) = op.eval (lane s i a) (lane s i b) := by
  unfold lane; rw [VExp.eval,Vector.getElem_zipWith]; rfl
theorem lane_const (s : St) (i : Fin 8) (n : Nat) : lane s i (vc n) = BitVec.ofNat 64 n := by
  unfold lane vc; rw [VExp.eval,Vector.getElem_replicate]; rfl
def assign (s : St) (p : Nat × V) := setV s p.1 (p.2.eval s.vars)
theorem lane_assign (s : St) (i : Fin 8) (j : Nat) (e : V) (k : Nat) :
    lane (assign s (j,e)) i (vv k) = if k=j then lane s i e else lane s i (vv k) := by
  by_cases h : k=j
  · subst k; rw [ite_eq_left rfl]; exact congrArg (fun v : Vector W 8 => v[i.val]) (reg_set s j (e.eval s.vars))
  · rw [ite_eq_right h]; exact congrArg (fun v : Vector W 8 => v[i.val])
      (show regV (assign s (j,e)).vars k = regV s.vars k from setVar_ne _ _ (by simp [h]))

def calcV (s : St) (o : Bool) := (ops o).foldl assign s
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
theorem vector_correct (s : St) (i : Fin 8) (o : Bool) :
    lane (calcV s o) i resultV = evolve (rowV s i o 0) (rowV s i o 3) (rowV s i o 6) := by
  have out (t : St) : lane t i resultV = rule (lane t i (vv 3))
      ⟨lane t i (vv 16),lane t i (vv 20),lane t i (vv 22),lane t i (vv 23)⟩ := by
    simp only [resultV,lane_bin,lane_const,VBin.eval]; exact masks _ _ _ _ _
  rw [out]
  cases o <;> simp [calcV,ops,vp,vl,vr,lane_bin,lane_assign,lane_const,VBin.eval,
    evolve,rowV,count,sum3,carry,west,east]

def instV (p : Nat × V) := Stmt.vset 8 .i64 p.1 p.2
theorem calc_exec (s : St) (inp : Nat → ByteArray) (o : Bool) :
    (block ((ops o).map instV)).exec inp s = calcV s o := by
  unfold calcV; generalize ops o = l
  induction l generalizing s with
  | nil => rfl
  | cons p l ih => exact ih (assign s p)

#print axioms vector_correct
#print axioms calc_exec
end LeanNative.Life
