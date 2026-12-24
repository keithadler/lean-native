import LeanNative.Driver.QueensExec

namespace LeanNative.Queens
open Loop KRules

theorem pop (m : Mask) : ones m = (bits 64 m).length := List.countP_eq_length_filter ..
theorem pop_le (m : Mask) : ones m ≤ 64 := by
  unfold ones; exact Nat.le_trans List.countP_le_length (by simp)

theorem pop_zero (m : Mask) : ones m = 0 ↔ m = 0 := by
  rw [ones,List.countP_eq_zero]
  constructor
  · intro h; apply BitVec.eq_of_getLsbD_eq; intro i hi; simpa using h i (List.mem_range.mpr hi)
  · intro h; simp [h]

theorem pop_drop (m : Mask) (hm : m ≠ 0) : ones m = ones (dropBit m)+1 := by
  have h : ones m ≠ 0 := fun e => hm ((pop_zero m).mp e)
  rw [pop] at h ⊢; rw [pop]
  cases he : bits 64 m with
  | nil => simp [he] at h
  | cons i tail => rw [dropBit,(extract (by decide) he).2]; rfl

theorem pop_push (b : Board) {i : Nat} (hi : i < 32) (hf : b.free.getLsbD i = true) :
    ones b.left = ones (b.push i).left + 1 := by
  have hl := (Bool.and_eq_true_iff.mp (BitVec.getLsbD_and ▸ hf : b.left.getLsbD i &&
    (~~~(b.up ||| b.down)).getLsbD i = true)).1
  have eq : ∀ l : List Nat, l.countP b.left.getLsbD = l.countP (b.push i).left.getLsbD + l.count i := by
    intro l; induction l with
    | nil => rfl
    | cons j l ih =>
      rw [List.countP_cons,List.countP_cons,List.count_cons,ih]
      simp only [Board.push,BitVec.getLsbD_xor,single_bit hi]
      by_cases e : i = j
      · subst j; simp [hl,Nat.add_assoc]
      · simp [e,Ne.symm e]; omega
  rw [ones,ones,eq,List.nodup_range.count_of_mem (List.mem_range.mpr (by omega))]

theorem bits_bounded {n : Nat} (hn : n ≤ 32) {b : Board} (bound : ∀ i, b.left.getLsbD i → i < n) :
    bits 64 b.free = bits n b.free := by
  have hf (i : Nat) (h : b.free.getLsbD i) := bound i (Bool.and_eq_true_iff.mp (BitVec.getLsbD_and ▸ h :
    b.left.getLsbD i && (~~~(b.up ||| b.down)).getLsbD i = true)).1
  suffices ∀ k, bits (n+k) b.free = bits n b.free by simpa [Nat.add_sub_of_le (show n ≤ 64 by omega)] using this (64-n)
  intro k; induction k with
  | zero => rfl
  | succ k ih =>
    rw [← Nat.add_assoc]; unfold bits at *; rw [List.range_succ,List.filter_append,ih]
    have h : b.free.getLsbD (n+k) = false := by cases e : b.free.getLsbD (n+k); rfl; have := hf _ e; omega
    simp [h]

theorem push_bound {n : Nat} (hn : n ≤ 32) {b : Board} (bound : ∀ i, b.left.getLsbD i → i < n)
    {i : Nat} (hi : i < n) : ∀ j, (b.push i).left.getLsbD j → j < n := by
  intro j hj; by_cases h : i = j
  · omega
  · apply bound; simp only [Board.push,BitVec.getLsbD_xor,single_bit (show i < 32 by omega)] at hj
    simpa [h] using hj

theorem one_case {n : Nat} (hn : n ≤ 32) {b : Board} (bound : ∀ i, b.left.getLsbD i → i < n)
    (h : ones b.left = 1) : masks n 1 b = if b.free = 0 then 0 else 1 := by
  have le : ones b.free ≤ ones b.left := by
    apply List.countP_mono_left; intro i _ hi
    rw [Board.free,BitVec.getLsbD_and] at hi; exact (Bool.and_eq_true_iff.mp hi).1
  rw [masks,← weigh_bits,← bits_bounded hn bound]
  have z := pop_zero b.free; rw [pop] at z le
  generalize bits 64 b.free = xs at z le ⊢
  cases xs with
  | nil => rw [ite_eq_left (z.mp rfl)]; rfl
  | cons i xs =>
    have hz : b.free ≠ 0 := fun e => by simpa using z.mpr e
    have ht : xs = [] := List.length_eq_zero_iff.mp (by simp only [List.length_cons] at le; omega)
    rw [ht,ite_eq_right hz]; rfl

def Correct (d n : Nat) (inp : Nat → ByteArray) (c : Stmt) : Prop :=
  ∀ (s : St) (b : Board) (r : Nat), s.ok = true → room s → board s = b →
    (∀ i, b.left.getLsbD i → i < n) → ones b.left = r → 0 < r → r ≤ d →
    Frame d s (c.exec inp s) ∧ reg (c.exec inp s) 7 = reg s 7 + (masks n r b).toBitVec

variable {d n r : Nat} {s : St} {b : Board} {inp : Nat → ByteArray} {child : Stmt}

def remaining (n r : Nat) (b : Board) (m : Mask) : Mask :=
  (weigh (fun i => masks n r (b.push i)) (bits 64 m)).toBitVec

theorem remaining_step {m : Mask} {i : Nat} {tail : List Nat} (h : bits 64 m = i::tail) :
    remaining n r b m = (masks n r (b.push i)).toBitVec + remaining n r b (dropBit m) := by
  have append (l : List Nat) (f : Nat → UInt64) (a : UInt64) :
      l.foldl (fun x j => x + f j) a = a + weigh f l := by
    unfold weigh
    induction l generalizing a with
    | nil => simp
    | cons j l ih => simp only [List.foldl_cons]; rw [ih,ih (0+f j),UInt64.zero_add,UInt64.add_assoc]
  unfold remaining weigh; rw [h,dropBit,(extract (by decide) h).2,List.foldl_cons,UInt64.zero_add,append]
  rfl

structure Inv (d n r : Nat) (s : St) (b : Board) (k : Nat) (t : St) : Prop where
  frame : Frame (d+1) s t
  same : board t = b
  subset : ∀ i, (reg t 4).getLsbD i → b.free.getLsbD i
  count : ones (reg t 4) + k = ones b.free
  total : reg t 7 + remaining n r b (reg t 4) = reg s 7 + remaining n r b b.free

theorem step_inv (hd : d < 31) (hn : n ≤ 32) (hr : 0 < r) (hrd : r ≤ d)
    (bound : ∀ i, b.left.getLsbD i → i < n) (size : ones b.left = r+1)
    (ih : Correct d n inp child) {k : Nat} {t : St} (hk : k < ones b.free) (iv : Inv d n r s b k t) :
    let z := (descend 1 d child).exec inp t
    z.ok = true ∧ Inv d n r s b (k+1) z := by
  have hm := iv.count
  have nz : reg t 4 ≠ 0 := fun h => by have := (pop_zero _).mpr h; omega
  obtain ⟨i,tail,eq⟩ : ∃ i tail, bits 64 (reg t 4) = i::tail := by
    rw [pop] at hm; cases e : bits 64 (reg t 4) with
    | nil => simp [e] at hm; omega
    | cons i l => exact ⟨_,_,rfl⟩
  have mem : i ∈ bits 64 (reg t 4) := by rw [eq]; simp
  have hf := iv.subset i (List.mem_filter.mp mem).2
  have hi := bound i (Bool.and_eq_true_iff.mp (BitVec.getLsbD_and ▸ hf :
    b.left.getLsbD i && (~~~(b.up ||| b.down)).getLsbD i = true)).1
  have cb : childBoard (board t) (takeBit (reg t 4)) = b.push i := by
    rw [iv.same,takeBit,(extract (by decide) eq).1]; rfl
  have next := step_frame (inp := inp) hd iv.frame.space iv.frame.ok child (fun b => (masks n r b).toBitVec)
    (fun u ho hs hu => ih u (board u) r ho hs rfl (by rw [hu,cb]; exact push_bound hn bound hi)
      (by rw [hu,cb]; have := pop_push b (by omega) hf; omega) hr hrd)
  dsimp only at next ⊢
  generalize (descend 1 d child).exec inp t = z at next ⊢
  obtain ⟨fz,bz,mz,az⟩ := next
  refine ⟨fz.ok,iv.frame.trans fz,bz.trans iv.same,?_,?_,?_⟩
  · intro j hj; apply iv.subset; rw [mz,dropBit,BitVec.getLsbD_and] at hj; exact (Bool.and_eq_true_iff.mp hj).1
  · rw [mz]; have := pop_drop _ nz; omega
  · rw [az,cb,mz,BitVec.add_assoc,← remaining_step eq,iv.total]

theorem loop_ok (hd : d < 31) (hn : n ≤ 32) (hr : 0 < r) (hrd : r ≤ d)
    (bound : ∀ i, b.left.getLsbD i → i < n) (size : ones b.left = r+1)
    (ih : Correct d n inp child) (hs : room s) (ho : s.ok = true) (hb : board s = b) (hm : reg s 4 = b.free) :
    let z := (Stmt.for_ 8 0 (.popcount (q 4)) 1 (descend 1 d child)).exec inp s
    Frame (d+1) s z ∧ reg z 7 = reg s 7 + (masks n (r+1) b).toBitVec := by
  have le := pop_le b.free
  have top : EvN s.vars (.popcount (q 4)) (ones b.free) := by
    change (BitVec.ofNat 64 (ones (reg s 4))).toNat = _
    rw [hm,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  have init : Inv d n r s b 0 s := ⟨⟨ho,hs,fun _ _ => rfl,fun _ _ => rfl⟩,hb,
    by rw [hm]; exact fun _ h => h, by rw [hm]; rfl,by rw [hm]⟩
  have h := for_rule (inp := inp) (x := 8) (lo := 0) (step := 1) (body := descend 1 d child)
    (Inv d n r s b) (l := 0) (d := 1) rfl top rfl (by decide) (by omega) ho
    (fun k t a iv => by
      change Mask at a
      change Inv _ _ _ _ _ _ (set t 8 a)
      refine ⟨iv.frame.change 8 a (by decide) (by decide),?_,?_,?_,?_⟩
      · simpa [board] using iv.same
      · simpa using iv.subset
      · simpa using iv.count
      · simpa using iv.total) init
    (fun k t hk iv _ _ _ => step_inv hd hn hr hrd bound size ih (by omega) iv)
  rw [trip_one] at h
  dsimp only; generalize (Stmt.for_ 8 0 (.popcount (q 4)) 1 (descend 1 d child)).exec inp s = z at h ⊢
  have zero : bits 64 (reg z 4) = [] := by
    have cnt := h.2.count; rw [pop] at cnt; exact List.length_eq_zero_iff.mp (by omega)
  have endVal := h.2.total
  rw [remaining,zero,show (weigh _ []).toBitVec = 0#64 from rfl,BitVec.add_zero] at endVal
  rw [masks,← weigh_bits,← bits_bounded hn bound]
  exact ⟨h.2.frame,endVal⟩

def leafCode : Stmt := .set .i64 7 (q 7 + .sel (.cmp .ne (q 4) 0) 1 0)
def branches (d : Nat) (child : Stmt) : Stmt :=
  .ite (.cmp .eq (q 1 &&& (q 1 - 1)) 0) leafCode (.for_ 8 0 (.popcount (q 4)) 1 (descend 1 d child))

theorem visit_eq (d : Nat) (s : St) :
    (visit 1 1 (d+1)).exec inp s = (branches d (visit 1 1 d)).exec inp (set s 4 (board s).free) := by
  have e : reg s 1 &&& ((reg s 2 ||| reg s 3) ^^^ BitVec.allOnes 64) = (board s).free := by
    rw [BitVec.xor_allOnes]; rfl
  rw [← e]; rfl

theorem branches_ok (hd : d < 31) (hn : n ≤ 32) (hr : 0 < r) (hrd : r ≤ d+1)
    (bound : ∀ i, b.left.getLsbD i → i < n) (size : ones b.left = r)
    (ih : Correct d n inp child) (hs : room s) (ho : s.ok = true) (hb : board s = b) (hm : reg s 4 = b.free) :
    let z := (branches d child).exec inp s
    Frame (d+1) s z ∧ reg z 7 = reg s 7 + (masks n r b).toBitVec := by
  have hz : b.left ≠ 0 := fun h => by have := (pop_zero _).mpr h; omega
  have popEq := pop_drop _ hz
  have cond : truth ((Exp.cmp .eq (q 1 &&& (q 1-1)) 0).eval s.vars) = decide (r = 1) := by
    change truth (BitVec.ofBool (dropBit (board s).left == (0 : Mask))) = _
    rw [hb]
    have eq : dropBit b.left = 0 ↔ r = 1 := by rw [← pop_zero]; omega
    unfold truth; by_cases h : r = 1
    · rw [eq.mpr h,h]; rfl
    · rw [beq_eq_false_iff_ne.mpr (fun e => h (eq.mp e)),decide_eq_false h]; rfl
  dsimp only [branches]; rw [exec_ite cond]; split
  · rename_i h; rw [h] at size ⊢
    have leaf : leafCode.exec inp s = set s 7 (reg s 7 + (masks n 1 b).toBitVec) := by
      rw [one_case hn bound size]
      change set s 7 (reg s 7 + (if truth (BitVec.ofBool (reg s 4 != 0)) then 1#64 else 0#64)) = _
      rw [hm]; by_cases e : b.free = 0
      · rw [ite_eq_left e,e]; rfl
      · rw [ite_eq_right e, bne_iff_ne.mpr e]; rfl
    rw [leaf,reg_set,ite_eq_left rfl]
    exact ⟨Frame.change ⟨ho,hs,fun _ _ => rfl,fun _ _ => rfl⟩ 7 _ (by decide) (by decide),rfl⟩
  · cases r with
    | zero => omega
    | succ r => exact loop_ok hd hn (by omega) (by omega) bound size ih hs ho hb hm

theorem visit_ok (hn : n ≤ 32) (hd : d ≤ 31) : Correct d n inp (visit 1 1 d) := by
  induction d with
  | zero => intro s b r _ _ _ _ _ _ _; omega
  | succ d ih =>
    intro s b r ho hs hb bound size hr hrd
    rw [visit_eq,hb]
    have h := branches_ok (inp := inp) (by omega : d < 31) hn hr hrd bound size (ih (by omega))
      (s := set s 4 b.free) hs ho (by simpa [board] using hb) (by simp)
    have idF : Frame (d+1) s s := ⟨ho,hs,fun _ _ => rfl,fun _ _ => rfl⟩
    exact ⟨(idF.change 4 _ (by decide) (by decide)).trans h.1,h.2.trans (by simp)⟩

end LeanNative.Queens
