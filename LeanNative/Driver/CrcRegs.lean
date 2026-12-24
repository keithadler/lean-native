import LeanNative.Driver.CrcLanes
namespace LeanNative.CrcFold
open Loop
def Holds (x : Vec) (a : Stream) (k : Nat) := ∀ i (h : i < 4), pair x i h = a (k+i)
def Four (x y z w : Vec) (a : Stream) := Holds x a 0 ∧ Holds y a 4 ∧ Holds z a 8 ∧ Holds w a 12
def initE : V := .shuffle [0,8,8,8,8,8,8,8] (spl 0xffffffff) (spl 0)
def initV := shuf [0,8,8,8,8,8,8,8] (Vector.replicate 8 0xffffffff) (Vector.replicate 8 0)
def firstV (x : Vec) := Vector.zipWith VBin.xor.eval x initV
theorem first_four (b : ByteArray) : Four (firstV (loadVec b 0)) (loadVec b 64) (loadVec b 128)
    (loadVec b 192) (seed (chunk b 0) 0xffffffff) := by
  refine ⟨?_,?_,?_,?_⟩
  · intro i h; unfold firstV; rw [px,pl,Nat.zero_add]; unfold seed
    have t : pair initV i h = if i=0 then emb 0xffffffff else 0 := by
      have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
      rcases this with rfl|rfl|rfl|rfl <;> decide +kernel +revert
    rw [t]; split <;> simp [BitVec.xor_comm]
  all_goals
    intro i h; rw [pl]; simp only [seed,chunk,show 4+i≠0 by omega,show 8+i≠0 by omega,show 12+i≠0 by omega,ite_false]
    congr 2; funext j; congr 1; omega
theorem next_four (b : ByteArray) (n : Nat) (a : Stream) (x y z w : Vec) (h : Four x y z w a) :
    Four (foldVec 256 x (loadVec b (n+0))) (foldVec 256 y (loadVec b (n+64)))
      (foldVec 256 z (loadVec b (n+128))) (foldVec 256 w (loadVec b (n+192))) (mix 256 a (chunk b n)) := by
  obtain ⟨hx,hy,hz,hw⟩ := h
  refine ⟨?_,?_,?_,?_⟩
  all_goals
    intro i hi; rw [pf,pl]; simp only [mix,hx i hi,hy i hi,hz i hi,hw i hi,chunk]
    congr 3 <;> try (funext j; congr 1; omega)
def collapse (x y z w : Vec) :=
  let t := foldVec 64 (foldVec 128 x z) (foldVec 128 y w)
  let u := foldVec 32 t (rot 4 t)
  foldVec 16 u (rot 2 u)
def halfS (d : Nat) (a : Stream) := mix d a (dropS a (d/16))
theorem collapsed (x y z w : Vec) (a : Stream) (h : Four x y z w a) :
    reduce (pair (collapse x y z w) 0 (by decide)) = digest a 16 := by
  obtain ⟨hx,hy,hz,hw⟩ := h
  let t := foldVec 64 (foldVec 128 x z) (foldVec 128 y w)
  let u := foldVec 32 t (rot 4 t)
  have ht (i : Nat) (g : i < 4) : pair t i g = halfS 64 (halfS 128 a) i := by
    unfold t; rw [pf,pf,pf,hx i g,hy i g,hz i g,hw i g,Nat.zero_add]
    simp [halfS,mix,dropS,← Nat.add_assoc]
  have hu (i : Nat) (g : i < 2) : pair u i (by omega) = halfS 32 (halfS 64 (halfS 128 a)) i := by
    unfold u; rw [pf,pr _ 2 i _ (by omega),ht,ht, Nat.add_comm i 2]; rfl
  change reduce (pair (foldVec 16 u (rot 2 u)) 0 _) = _
  rw [pf,pr _ 1 0 _ (by decide),hu _ (by decide),hu _ (by decide),reduction]
  let s := halfS 16 (halfS 32 (halfS 64 (halfS 128 a)))
  have hs : digest s 1 = advance 128 (s 0) := by simp [digest]
  change advance 128 (s 0) = _
  rw [← hs]; unfold s halfS
  rw [halve _ 1 cert16 rfl,halve _ 2 cert32 rfl,halve _ 4 cert64 rfl,halve _ 8 cert128 rfl]
end LeanNative.CrcFold
