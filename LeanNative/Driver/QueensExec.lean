import LeanNative.Driver.QueensProof
import LeanNative.Roadmap.Loop.Reason

namespace LeanNative.Queens
open Loop KRules

def reg (s : St) (j : Nat) : Mask := s.vars.get (.i64,j)
def set (s : St) (j : Nat) (x : Mask) := s.setVar (.i64,j) x
def cell (s : St) (j : Nat) : Mask := rd .i64 (s.bufs.get 1) j
def room (s : St) := (s.bufs.get 1).size = 1024
def board (s : St) : Board := ⟨reg s 1,reg s 2,reg s 3⟩
def save (s : St) (j r : Nat) := s.put .i64 1 j (reg s r)

@[simp] theorem reg_set (s : St) (j r : Nat) (x : Mask) :
    reg (set s j x) r = if r = j then x else reg s r := by
  by_cases h : r = j
  · subst r; exact (setVar_same ..).trans (ite_eq_left rfl).symm
  · rw [ite_eq_right h]; exact setVar_ne _ _ (by simp [h])
@[simp] theorem ok_set (s : St) (j : Nat) (x : Mask) : (set s j x).ok = s.ok := rfl
@[simp] theorem room_set (s : St) (j : Nat) (x : Mask) : room (set s j x) = room s := rfl
@[simp] theorem cell_set (s : St) (j r : Nat) (x : Mask) : cell (set s j x) r = cell s r := rfl
@[simp] theorem reg_save (s : St) (i j r : Nat) : reg (save s i j) r = reg s r := rfl
@[simp] theorem ok_save (s : St) (i j : Nat) : (save s i j).ok = s.ok := rfl
theorem room_save {s : St} {i : Nat} (j : Nat) (hi : i < 128) (hs : room s) : room (save s i j) := by
  unfold room at *; exact (put_size (w := .i64) (s := s) (b := 1) (i := i) (reg s j) 1
    (by change i*8+8 ≤ _; omega)).trans hs
theorem cell_save {s : St} {i : Nat} (j r : Nat) (hi : i < 128) (hs : room s) :
    cell (save s i j) r = if r = i then reg s j else cell s r := by
  apply put_rd (w := .i64) (by decide); unfold room at hs; change i*8+8 ≤ _; omega

variable {inp : Nat → ByteArray}

theorem exec_save {s : St} {i : Nat} (r : Nat) (hi : i < 128) (hs : room s) :
    (Stmt.store .i64 1 (lit (i*8)) (q r)).exec inp s = save s i r := by
  apply exec_store (i := i)
  · exact EvN.lit _ (by change i*8 < 2^64; omega)
  · unfold room at hs; change i*8+8 ≤ _; omega

theorem exec_restore {s : St} {i : Nat} (r : Nat) (hi : i < 128) (hs : room s) :
    (Stmt.load .i64 r (.priv 1) (lit (i*8))).exec inp s = set s r (cell s i) := by
  apply exec_load (i := i)
  · exact EvN.lit _ (by change i*8 < 2^64; omega)
  · unfold room at hs; change i*8+8 ≤ (s.bufs.get 1).size; omega

structure Frame (d : Nat) (s t : St) : Prop where
  ok : t.ok = true
  space : room t
  cells : ∀ i, 4*d ≤ i → cell t i = cell s i
  outer : ∀ i, i = 0 ∨ i ≥ 9 → reg t i = reg s i

theorem Frame.trans {d : Nat} {s t u : St} (a : Frame d s t) (b : Frame d t u) : Frame d s u :=
  ⟨b.ok,b.space,fun i h => (b.cells i h).trans (a.cells i h),fun i h => (b.outer i h).trans (a.outer i h)⟩

theorem Frame.change {d : Nat} {s t : St} (a : Frame d s t) (i : Nat) (v : Mask)
    (hl : 1 ≤ i) (hh : i < 9) : Frame d s (set t i v) := by
  refine ⟨a.ok,a.space,a.cells,fun j hj => ?_⟩
  rw [reg_set,ite_eq_right (by omega),a.outer j hj]

theorem save_frame {s : St} {d : Nat} (hd : d < 31) (hs : room s) (ho : s.ok = true) :
    let t := (saveFrame d).exec inp s
    Frame (d+1) s t ∧ (∀ j, reg t j = reg s j) ∧ ∀ j < 4, cell t (4*d+j) = reg s (j+1) := by
  let a := save s (4*d+0) 1
  let b := save a (4*d+1) 2
  let c := save b (4*d+2) 3
  let t := save c (4*d+3) 4
  have ha : room a := room_save _ (by omega) hs
  have hb : room b := room_save _ (by omega) ha
  have hc : room c := room_save _ (by omega) hb
  have ht : room t := room_save _ (by omega) hc
  have he : (saveFrame d).exec inp s = t := by
    change (Stmt.seq (.store .i64 1 (lit ((4*d+0)*8)) (q 1)) (.seq (.store .i64 1 (lit ((4*d+1)*8)) (q 2))
      (.seq (.store .i64 1 (lit ((4*d+2)*8)) (q 3)) (.seq (.store .i64 1 (lit ((4*d+3)*8)) (q 4)) .skip)))).exec inp s = t
    simp only [show ∀ x y z, (Stmt.seq x y).exec inp z = y.exec inp (x.exec inp z) from fun _ _ _ => rfl]
    rw [exec_save _ (by omega) hs,exec_save _ (by omega) ha,exec_save _ (by omega) hb,exec_save _ (by omega) hc]; rfl
  dsimp only; rw [he]
  have cells (i : Nat) : cell t i = if i = 4*d+3 then reg s 4 else if i = 4*d+2 then reg s 3 else
      if i = 4*d+1 then reg s 2 else if i = 4*d then reg s 1 else cell s i := by
    unfold t; rw [cell_save _ _ (by omega) hc]; unfold c; rw [cell_save _ _ (by omega) hb]
    unfold b; rw [cell_save _ _ (by omega) ha]; unfold a; rw [cell_save _ _ (by omega) hs]; rfl
  refine ⟨⟨ho,ht,fun i hi => ?_,fun _ _ => rfl⟩,fun _ => rfl,fun j hj => ?_⟩
  · rw [cells,ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_right (by omega)]
  · rw [cells]; have : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by omega
    rcases this with rfl|rfl|rfl|rfl <;> simp

theorem restore_frame {s : St} {d : Nat} (hd : d < 31) (hs : room s) (ho : s.ok = true) :
    let t := (restoreFrame d).exec inp s
    Frame d s t ∧ reg t 7 = reg s 7 ∧ ∀ j < 4, reg t (j+1) = cell s (4*d+j) := by
  let a := set s 1 (cell s (4*d+0))
  let b := set a 2 (cell a (4*d+1))
  let c := set b 3 (cell b (4*d+2))
  let t := set c 4 (cell c (4*d+3))
  have he : (restoreFrame d).exec inp s = t := by
    change (Stmt.seq (.load .i64 1 (.priv 1) (lit ((4*d+0)*8))) (.seq (.load .i64 2 (.priv 1) (lit ((4*d+1)*8)))
      (.seq (.load .i64 3 (.priv 1) (lit ((4*d+2)*8))) (.seq (.load .i64 4 (.priv 1) (lit ((4*d+3)*8))) .skip)))).exec inp s = t
    simp only [show ∀ x y z, (Stmt.seq x y).exec inp z = y.exec inp (x.exec inp z) from fun _ _ _ => rfl]
    rw [exec_restore _ (by omega) hs,exec_restore (s := a) _ (by omega) hs,
      exec_restore (s := b) _ (by omega) hs,exec_restore (s := c) _ (by omega) hs]; rfl
  dsimp only; rw [he]
  have f : Frame d s s := ⟨ho,hs,fun _ _ => rfl,fun _ _ => rfl⟩
  refine ⟨((((f.change 1 _ (by decide) (by decide)).change 2 _ (by decide) (by decide)).change 3 _
    (by decide) (by decide)).change 4 _ (by decide) (by decide)),?_,fun j hj => ?_⟩
  · simp [t,c,b,a]
  · have : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by omega
    rcases this with rfl|rfl|rfl|rfl <;> simp [t,c,b,a]

def takeBit (x : Mask) := x &&& -x
def dropBit (x : Mask) := x &&& (x-1)
def childBoard (b : Board) (x : Mask) : Board :=
  ⟨b.left ^^^ x,(b.up ||| x) <<< 1,(b.down ||| x) >>> 1⟩
def prepare (s : St) := set (set s 5 (takeBit (reg s 4))) 4 (dropBit (reg s 4))
def enter (s : St) :=
  let b := childBoard (board s) (reg s 5)
  set (set (set s 1 b.left) 2 b.up) 3 b.down

theorem descend_eq (d : Nat) (child : Stmt) (s : St) :
    (descend 1 d child).exec inp s = (restoreFrame d).exec inp
      (child.exec inp (enter ((saveFrame d).exec inp (prepare s)))) := by
  let t := set s 5 (takeBit (reg s 4))
  have eq : set t 4 (dropBit (reg t 4)) = prepare s := by simp [prepare,t]
  have part (x : St) :
      (block [.set .i64 1 (q 1 ^^^ q 5),.set .i64 2 ((q 2 ||| q 5) <<< (lit 1 : Q)),
        .set .i64 3 ((q 3 ||| q 5) >>> (lit 1 : Q)),child,restoreFrame d]).exec inp x =
      (restoreFrame d).exec inp (child.exec inp (enter x)) := by
    let a := set x 1 (reg x 1 ^^^ reg x 5)
    let b := set a 2 ((reg a 2 ||| reg a 5) <<< 1)
    let c := set b 3 ((reg b 3 ||| reg b 5) >>> 1)
    change (restoreFrame d).exec inp (child.exec inp c) = _
    have hc : c = enter x := by simp [c,b,a,enter,board,childBoard]
    rw [hc]
  rw [← eq,← part]; rfl

theorem step_frame {d : Nat} {s : St} (hd : d < 31) (hs : room s) (ho : s.ok = true)
    (child : Stmt) (f : Board → Mask)
    (ih : ∀ t, t.ok = true → room t → board t = childBoard (board s) (takeBit (reg s 4)) →
      Frame d t (child.exec inp t) ∧ reg (child.exec inp t) 7 = reg t 7 + f (board t)) :
    let z := (descend 1 d child).exec inp s
    Frame (d+1) s z ∧ board z = board s ∧ reg z 4 = dropBit (reg s 4) ∧
      reg z 7 = reg s 7 + f (childBoard (board s) (takeBit (reg s 4))) := by
  dsimp only; rw [descend_eq]
  have sav := save_frame (inp := inp) (s := prepare s) hd hs ho
  dsimp only at sav
  generalize (saveFrame d).exec inp (prepare s) = u at sav ⊢
  obtain ⟨fa,ru,ca⟩ := sav
  have be : board (enter u) = childBoard (board s) (takeBit (reg s 4)) := by
    simp [board,enter,childBoard,ru,prepare]
  have resultChild := ih (enter u) fa.ok fa.space be
  generalize child.exec inp (enter u) = v at resultChild ⊢
  obtain ⟨fv,av⟩ := resultChild
  have rest := restore_frame (inp := inp) (s := v) hd fv.space fv.ok
  dsimp only at rest
  generalize (restoreFrame d).exec inp v = z at rest ⊢
  obtain ⟨fz,az,rz⟩ := rest
  have result (j : Nat) (hj : j < 4) : reg z (j+1) = reg (prepare s) (j+1) :=
    (rz j hj).trans ((fv.cells (4*d+j) (by omega)).trans (ca j hj))
  refine ⟨⟨fz.ok,fz.space,fun i hi => ?_,fun i hi => ?_⟩,?_,?_,?_⟩
  · exact (fz.cells i (by omega)).trans ((fv.cells i (by omega)).trans (fa.cells i hi))
  · have eq : reg (enter u) i = reg s i := by
      simp only [enter,reg_set,ru,prepare]
      simp [show i ≠ 1 by omega,show i ≠ 2 by omega,show i ≠ 3 by omega,show i ≠ 4 by omega,show i ≠ 5 by omega]
    exact (fz.outer i hi).trans ((fv.outer i hi).trans eq)
  · have a := result 0 (by decide); have b := result 1 (by decide); have c := result 2 (by decide)
    simp [prepare] at a b c; simp [board,a,b,c]
  · simpa [prepare] using result 3 (by decide)
  · have eq : reg v 7 = reg (enter u) 7 + f (board (enter u)) := av
    rw [show reg z 7 = reg v 7 from az, eq, be]; simp [enter,ru,prepare]

end LeanNative.Queens
