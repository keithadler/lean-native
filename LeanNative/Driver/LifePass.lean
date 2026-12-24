import LeanNative.Driver.LifeDecode

namespace LeanNative.Life
open Loop

def Row (w : Nat) (g : ByteArray) (y : Nat) (read : Nat → W) :=
  ∀ x, x < w → rowWord (64*w) g y x (read x)

def around (w : Nat) (read : Nat → W) (x : Nat) : Triple :=
  ⟨read (prev w x),read x,read (succ w x)⟩

theorem rowTriple {w g y read} (h : Row w g y read) (x : Nat) (hx : x < w) :
    (around w read x).Valid w g y x := by
  exact ⟨h _ (by unfold prev; split <;> omega),h _ hx,h _ (by unfold succ; split <;> omega)⟩

def Board (w : Nat) (g : ByteArray) (read : Nat → Nat → W) :=
  ∀ y, y < 64*w → Row w g y (read y)

def generation (w : Nat) (read : Nat → Nat → W) (y x : Nat) : W :=
  evolve (around w (read (prev (64*w) y)) x) (around w (read y) x) (around w (read (succ (64*w) y)) x)

theorem generation_correct {w g read} (b : Binary (64*w) g) (r : Board w g read) :
    Board w (step (64*w) g) (generation w read) := by
  intro y hy x hx
  exact evolve_correct b hx hy (rowTriple (r _ (by unfold prev; split <;> omega)) _ hx)
    (rowTriple (r y hy) _ hx) (rowTriple (r _ (by unfold succ; split <;> omega)) _ hx)

def packed (w : Nat) (g : ByteArray) (y x : Nat) := encoded g (y*w+x)
def passes (w : Nat) (g : ByteArray) (k : Nat) := Nat.fold k (fun _ _ read => generation w read) (packed w g)

theorem passes_correct {w g} (b : Binary (64*w) g) (k : Nat) :
    let dest := Nat.fold k (fun _ _ a => step (64*w) a) g
    Binary (64*w) dest ∧ Board w dest (passes w g k) := by
  induction k with
  | zero => exact ⟨b,fun y hy x hx => encoded_row b y x hy hx⟩
  | succ k ih =>
    simp only [passes,Nat.fold_succ]
    exact ⟨step_binary ..,generation_correct ih.1 ih.2⟩

theorem packed_life {w g} (b : Binary (64*w) g) (y x : Nat) (hy : y < 64*w) (hx : x < w) :
    expanded (passes w g 8 y x) = loadV (life (64*w) g) (8*(y*w+x)) := by
  have r : Binary (64*w) (life (64*w) g) ∧ Board w (life (64*w) g) (passes w g 8) := passes_correct b 8
  rw [row_unique (r.2 y hy x hx) (encoded_row r.1 y x hy hx)]
  apply unpack_word r.1
  have h := Nat.mul_le_mul_right w (show y+1 ≤ 64*w by omega)
  rw [Nat.succ_mul] at h
  rw [r.1.1,Nat.mul_left_comm (64*w) 64 w]; omega

theorem decoded_ext {w g} (b : Binary (64*w) g) (out : ByteArray) (sz : out.size = 64*w*(64*w))
    (h : ∀ y x, y < 64*w → x < w → loadV out (8*(y*w+x)) = expanded (passes w g 8 y x)) :
    out = life (64*w) g := by
  have r : Binary (64*w) (life (64*w) g) := (passes_correct b 8).1
  have e : 64*w*(64*w) = 64*(64*w*w) := Nat.mul_left_comm ..
  apply ext_rd (w := .i64) (n := 8*(64*w*w)) (by decide)
  · rw [sz,e]; change _ = _ * 8; omega
  · rw [r.1,e]; change _ = _ * 8; omega
  intro i hi
  have pos : 0 < w := by by_cases z : w=0; simp [z] at hi; omega
  have hy : i/8/w < 64*w := (Nat.div_lt_iff_lt_mul pos).mpr (by omega)
  have hx := Nat.mod_lt (i/8) pos
  have he := (h _ _ hy hx).trans (packed_life b _ _ hy hx)
  rw [Nat.mul_comm (i/8/w),Nat.div_add_mod] at he
  have hi8 : i%8 < 8 := by omega
  have eq := congrArg (fun v : Vector W 8 => v[i%8]) he
  change (Vector.ofFn fun j : Fin 8 => word out (8*(i/8)+j.val))[i%8] =
    (Vector.ofFn fun j : Fin 8 => word (life (64*w) g) (8*(i/8)+j.val))[i%8] at eq
  simp only [Vector.getElem_ofFn] at eq
  rw [Nat.div_add_mod] at eq; exact eq

#print axioms decoded_ext
end LeanNative.Life
