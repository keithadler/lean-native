import LeanNative.Driver.LifeUnpack

namespace LeanNative.Life
open Loop KRules

def gatherE : V :=
  let c := fun j => (VExp.splat (lit j) : V)
  let bytes := VExp.bin .lshr (.bin .mul (.var 80) (.splat transpose)) (c 49)
  .bin .shl (.bin .and_ bytes (c 255)) offsets

def mixE (d : Nat) : V :=
  let x : V := .var 81
  .bin .or_ x (.shuffle ((List.range 8).map (· ^^^ d)) x x)

def regV (env : Env) (j : Nat) := (VExp.var j : V).eval env

theorem gather_eval (env : Env) (i : Fin 8) :
    (gatherE.eval env)[i.val] = gather (regV env 80)[i.val] <<< (8*i.val) := by
  unfold gatherE; rw [VExp.eval,Vector.getElem_zipWith,offset_eval env i]
  simp only [VExp.eval,Vector.getElem_zipWith,Vector.getElem_replicate]
  change (gather (regV env 80)[i.val] <<< ((BitVec.ofNat 64 (8*i.val)).toNat % 64)) = _
  rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega),Nat.mod_eq_of_lt (by omega)]

theorem mix_eval (env : Env) (d i j : Nat) (hi : i < 8) (hj : j < 8)
    (h : maskAt ((List.range 8).map (· ^^^ d)) 8 i = j) :
    ((mixE d).eval env)[i] = (regV env 81)[i] ||| (regV env 81)[j] := by
  simp only [mixE,VExp.eval,Vector.getElem_zipWith,Vector.getElem_ofFn]
  rw [h]
  change (regV env 81)[i] ||| (((regV env 81).toArray ++ (regV env 81).toArray).getD j 0) = _
  simp [Array.getD,Array.getElem_append_left,show j < 16 by omega,hj]

def setV (s : St) (j : Nat) (v : Vector W 8) := s.setVar (.vec 8 .i64,j) v
theorem reg_set (s : St) (j : Nat) (v : Vector W 8) : regV (setV s j v).vars j = v := setVar_same ..
theorem stable_set (s : St) (j : Nat) (v : Vector W 8) : Stable s (setV s j v) := by
  intro i _; exact setVar_ne _ _ (by simp)
theorem Stable.trans {s t u : St} (a : Stable s t) (b : Stable t u) : Stable s u :=
  fun i hi => (b i hi).trans (a i hi)

def mix (s : St) (d : Nat) := setV s 81 ((mixE d).eval s.vars)
def prep (s : St) (g : ByteArray) (p : Nat) :=
  let a := setV s 80 (loadV g (8*p))
  let b := setV a 81 (gatherE.eval a.vars)
  mix (mix b 4) 2

theorem prep_eval (s : St) (g : ByteArray) (p : Nat) :
    ((mixE 1).eval (prep s g p).vars)[0] = encoded g p := by
  let a := setV s 80 (loadV g (8*p))
  let b := setV a 81 (gatherE.eval a.vars)
  let c := mix b 4
  let d := mix c 2
  have hd : regV d.vars 81 = (mixE 2).eval c.vars := reg_set ..
  have hc : regV c.vars 81 = (mixE 4).eval b.vars := reg_set ..
  have hb : regV b.vars 81 = gatherE.eval a.vars := reg_set ..
  have ha : regV a.vars 80 = loadV g (8*p) := reg_set ..
  change ((mixE 1).eval d.vars)[0] = _
  rw [mix_eval _ 1 0 1 (by decide) (by decide) rfl,hd,
      mix_eval _ 2 0 2 (by decide) (by decide) rfl,mix_eval _ 2 1 3 (by decide) (by decide) rfl,hc,
      mix_eval _ 4 0 4 (by decide) (by decide) rfl,mix_eval _ 4 1 5 (by decide) (by decide) rfl,
      mix_eval _ 4 2 6 (by decide) (by decide) rfl,mix_eval _ 4 3 7 (by decide) (by decide) rfl,hb]
  have lane (i : Nat) (hi : i < 8) : (gatherE.eval a.vars)[i] = gather (rd .i64 g (8*p+i)) <<< (8*i) := by
    rw [gather_eval a.vars ⟨i,hi⟩,ha]
    exact congrArg (fun z : W => gather z <<< (8*i)) (show (loadV g (8*p))[i] = rd .i64 g (8*p+i) by unfold loadV; apply Vector.getElem_ofFn)
  simp only [lane,encoded,reduce8]; rfl

#print axioms prep_eval
end LeanNative.Life
