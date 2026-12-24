import LeanNative.Driver.LifePass

namespace LeanNative.Life
open Loop KRules

theorem mulN {env : Env} {a b : Q} {x y : Nat} (ha : EvN env a x) (hb : EvN env b y)
    (h : x*y < 2^64) : EvN env (a*b) (x*y) := by
  change (a.eval env * b.eval env).toNat = _
  unfold EvN at ha hb; rw [BitVec.toNat_mul,ha,hb]; exact Nat.mod_eq_of_lt h

theorem offset_eval (env : Env) (i : Fin 8) :
    (offsets.eval env)[i.val] = BitVec.ofNat 64 (8*i.val) := by
  have : offsets.eval env = offsets.eval [] := rfl
  have eq : (offsets.eval [] : Vector W 8) = Vector.ofFn (fun j : Fin 8 => BitVec.ofNat 64 (8*j.val)) := rfl
  rw [this,eq]; exact Vector.getElem_ofFn ..

def shiftE : V := .bin .lshr (.splat (q 21)) offsets
def expandE : V :=
  let x : V := .var 82
  let c := fun j => (VExp.splat (lit j) : V)
  let mid := VExp.bin .and_ (.bin .mul (.bin .and_ x (c 126)) (.splat transpose)) (c 0x1010101010100)
  let ends := VExp.bin .or_ (.bin .and_ x (c 1)) (.bin .shl (.bin .and_ x (c 128)) (c 49))
  .bin .or_ mid ends

theorem shift_eval (env : Env) (i : Fin 8) :
    (shiftE.eval env)[i.val] = ((q 21).eval env >>> (8*i.val)) := by
  unfold shiftE; rw [VExp.eval,Vector.getElem_zipWith,offset_eval env i,VExp.eval,Vector.getElem_replicate]
  change ((q 21).eval env >>> ((BitVec.ofNat 64 (8*i.val)).toNat % 64)) = _
  rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega),Nat.mod_eq_of_lt (by omega)]

theorem expand_eval (env : Env) (i : Fin 8) :
    (expandE.eval env)[i.val] = expand ((VExp.var 82 : V).eval env)[i.val] := by
  simp only [expandE,VExp.eval,Vector.getElem_zipWith,Vector.getElem_replicate]; rfl

def ReadReg (s : St) (j : Nat) (x : Nat) := EvN s.vars (q j) x
def Stable (s t : St) := ∀ j, j < 8 → t.vars.get (.i64,j) = s.vars.get (.i64,j)

set_option maxRecDepth 4096 in
theorem unpack_exec (s : St) (inp : Nat → ByteArray) (src pos index : Q) (p k : Nat)
    (ha : EvN s.vars (src+8*pos) (k*8))
    (hb : ∀ t, Stable s t → EvN t.vars (64*index) ((8*p)*8))
    (hs : k < (s.bufs.get 1).size/8) (ho : 8*p+8 ≤ (s.bufs.get 0).size/8) :
    let t := (unpack src pos index).exec inp s
    t.ok = s.ok ∧ Stable s t ∧ t.bufs = (storeV s 0 (8*p) (expanded (word (s.bufs.get 1) k))).bufs := by
  let a := s.setVar (.i64,21) (word (s.bufs.get 1) k)
  let t := a.setVar (.vec 8 .i64,82) (shiftE.eval a.vars)
  have st : Stable s t := by
    intro j hj; unfold t a; rw [setVar_ne _ _ (by simp)]
    exact setVar_ne s _ (by simp; omega)
  have v : expandE.eval t.vars = expanded (word (s.bufs.get 1) k) := by
    apply Vector.ext; intro j hj
    rw [expand_eval t.vars ⟨j,hj⟩]
    have et : (VExp.var 82 : V).eval t.vars = shiftE.eval a.vars := setVar_same ..
    have ea : (q 21).eval a.vars = word (s.bufs.get 1) k := setVar_same ..
    rw [et,shift_eval a.vars ⟨j,hj⟩,ea]; symm; unfold expanded; apply Vector.getElem_ofFn
  let post := fun u : St => u.ok = s.ok ∧ Stable s u ∧ u.bufs = (storeV s 0 (8*p) (expanded (word (s.bufs.get 1) k))).bufs
  change post ((Stmt.vstore 8 .i64 0 (64*index) expandE).exec inp
      ((Stmt.vset 8 .i64 82 shiftE).exec inp ((Stmt.load .i64 21 (.priv 1) (src+8*pos)).exec inp s)))
  rw [exec_load (i := k) ha (by change k*8+8 ≤ (s.bufs.get 1).size; omega)]
  change post ((Stmt.vstore 8 .i64 0 (64*index) expandE).exec inp t)
  rw [vstore_exec (hb t st) ho,v]; exact ⟨rfl,st,rfl⟩

#print axioms unpack_exec
end LeanNative.Life
