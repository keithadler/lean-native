import LeanNative.Driver.KRules
import Init.Data.BitVec.Bitblast

namespace LeanNative.Queens
open Loop KRules

def safe (c d : UInt32) : List UInt32 → Bool
  | [] => true
  | q :: qs => q != c && q + d != c && q != c + d && safe c (d + 1) qs

def place (n : UInt32) : Nat → List UInt32 → UInt64
  | 0, _ => 1
  | rows + 1, qs => n.toNat.fold (fun c _ acc =>
      if safe c.toUInt32 1 qs then acc + place n rows (c.toUInt32 :: qs) else acc) 0

def Goal : Prop := ∀ n : UInt32, n.toNat ≤ 32 →
  let xs := [Arg.word .i64 (BitVec.ofNat 64 n.toNat)]
  (placements 1 1).inBounds xs = true ∧
  (placements 1 1).denote xs = .word .i64 (place n n.toNat []).toBitVec

abbrev Mask := BitVec 64

theorem lowest (x : Mask) {i : Nat} (hi : i < 64) :
    (x &&& -x).getLsbD i = true ↔ x.getLsbD i = true ∧ ∀ j < i, x.getLsbD j = false := by
  rw [BitVec.getLsbD_and, BitVec.getLsbD_neg]
  cases h : x.getLsbD i <;> simp [hi]

theorem clear (x : Mask) {i : Nat} (hi : i < 64) :
    (x &&& (x-1)).getLsbD i = true ↔ x.getLsbD i = true ∧ ∃ j < i, x.getLsbD j = true := by
  have e : x-1 = ~~~(-x) := by rw [BitVec.not_eq_neg_add, BitVec.neg_neg]; rfl
  rw [e, BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_neg]
  cases h : x.getLsbD i <;> simp [hi]

def Valid (n : Nat) (qs : List UInt32) := ∀ x ∈ qs, x.toNat < n
def mirror (n : Nat) (x : UInt32) := (n-1-x.toNat).toUInt32

theorem mirror_val {n : Nat} (hn : n ≤ 32) (c : UInt32) :
    (mirror n c).toNat = n-1-c.toNat := by simp [mirror, Nat.toUInt32, UInt32.toNat_ofNat'] <;> omega

theorem mirror_twice {n : Nat} (hn : n ≤ 32) (c : UInt32) (hc : c.toNat < n) :
    mirror n (mirror n c) = c := by
  apply UInt32.toNat_inj.mp
  rw [mirror_val hn, mirror_val hn]; omega

theorem safe_mirror {n : Nat} (hn : n ≤ 32) (c d : UInt32) (qs : List UInt32)
    (hc : c.toNat < n) (hv : Valid n qs) (hd : d.toNat + qs.length ≤ 33) :
    safe (mirror n c) d (qs.map (mirror n)) = safe c d qs := by
  induction qs generalizing d with
  | nil => rfl
  | cons x xs ih =>
    have hx := hv x (by simp)
    simp only [List.length_cons] at hd
    have ht : Valid n xs := fun q h => hv q (by simp [h])
    have hd' : (d+1).toNat + xs.length ≤ 33 := by rw [UInt32.toNat_add]; simp; omega
    rw [List.map_cons, safe, safe, ih _ ht hd']
    have a : (mirror n x != mirror n c) = (x != c) := by
      rw [Bool.eq_iff_iff, bne_iff_ne, bne_iff_ne]; simp only [ne_eq, ← UInt32.toNat_inj, mirror_val hn]; omega
    have b : (mirror n x + d != mirror n c) = (x != c+d) := by
      rw [Bool.eq_iff_iff, bne_iff_ne, bne_iff_ne]; simp only [ne_eq, ← UInt32.toNat_inj, UInt32.toNat_add, mirror_val hn]; omega
    have e : (mirror n x != mirror n c+d) = (x+d != c) := by
      rw [Bool.eq_iff_iff, bne_iff_ne, bne_iff_ne]; simp only [ne_eq, ← UInt32.toNat_inj, UInt32.toNat_add, mirror_val hn]; omega
    rw [a,b,e]; ac_rfl

def sum (n : Nat) (f : Nat → UInt64) := n.fold (fun i _ acc => acc + f i) 0

theorem sum_succ (n : Nat) (f : Nat → UInt64) : sum (n+1) f = sum n f + f n := Nat.fold_succ ..

theorem sum_split (n m : Nat) (f : Nat → UInt64) :
    sum (n+m) f = sum n f + sum m (fun i => f (n+i)) := by
  induction m with
  | zero => simp [sum, Nat.fold_zero]
  | succ m ih => rw [← Nat.add_assoc, sum_succ, ih, sum_succ, UInt64.add_assoc]

theorem sum_congr {n : Nat} {f g : Nat → UInt64} (h : ∀ i < n, f i = g i) : sum n f = sum n g := by
  induction n with
  | zero => rfl
  | succ n ih => rw [sum_succ, sum_succ, ih (fun i hi => h i (by omega)), h n (by omega)]

theorem sum_reverse (n : Nat) (f : Nat → UInt64) : sum n f = sum n (fun i => f (n-1-i)) := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
    rw [sum_succ, UInt64.add_comm, Nat.add_comm n 1, sum_split]
    have one : ∀ g, sum 1 g = g 0 := by intro g; rw [sum_succ 0]; simp [sum, Nat.fold_zero]
    rw [one, Nat.sub_zero]
    congr 1
    · congr 1; omega
    · rw [ih f]; apply sum_congr; intro i _; congr 1; omega

def branch (n : UInt32) (rows : Nat) (qs : List UInt32) (i : Nat) : UInt64 :=
  if safe i.toUInt32 1 qs then place n rows (i.toUInt32::qs) else 0

theorem place_sum (n : UInt32) (rows : Nat) (qs : List UInt32) :
    place n (rows+1) qs = sum n.toNat (branch n rows qs) := by
  rw [place, sum]; congr 1; funext i _ a; unfold branch; split <;> simp

theorem place_mirror (n : UInt32) (hn : n.toNat ≤ 32) (rows : Nat) (qs : List UInt32)
    (hv : Valid n.toNat qs) (hd : rows + qs.length ≤ 32) :
    place n rows (qs.map (mirror n.toNat)) = place n rows qs := by
  induction rows generalizing qs with
  | zero => rfl
  | succ rows ih =>
    rw [place_sum,place_sum,sum_reverse]
    apply sum_congr; intro i hi
    have val : i.toUInt32.toNat = i := by simp [Nat.toUInt32, UInt32.toNat_ofNat']; omega
    have hc : i.toUInt32.toNat < n.toNat := by omega
    have hm : (n.toNat-1-i).toUInt32 = mirror n.toNat i.toUInt32 := by
      unfold mirror; rw [val]
    have hv' : Valid n.toNat (i.toUInt32::qs) := by
      intro x hx; rcases List.mem_cons.mp hx with rfl | h; exact hc; exact hv x h
    unfold branch
    rw [hm, safe_mirror hn _ _ _ hc hv (by simp; omega), ← List.map_cons, ih _ hv' (by simp; omega)]

theorem first_pair (n : UInt32) (hn : n.toNat ≤ 32) (rows i : Nat) (hr : rows < n.toNat)
    (hi : i < n.toNat) : branch n rows [] (n.toNat-1-i) = branch n rows [] i := by
  have val : i.toUInt32.toNat = i := by simp [Nat.toUInt32, UInt32.toNat_ofNat']; omega
  have h := place_mirror n hn rows [i.toUInt32] (by simp [Valid,val,hi]) (by simp; omega)
  simpa [branch,safe,mirror,val] using h

theorem reflect_sum (n : UInt32) (hn : n.toNat ≤ 32) (r : Nat) (hr : r < n.toNat) :
    place n (r+1) [] =
      let f := branch n r []
      let h := n.toNat / 2
      sum h f + sum h f + (if n.toNat % 2 = 1 then f h else 0) := by
  let h := n.toNat / 2
  let f := branch n r []
  rw [place_sum]
  have last : sum h (fun i => f (n.toNat-h+i)) = sum h f := by
    rw [sum_reverse]; apply sum_congr; intro i hi
    have : n.toNat-h+(h-1-i) = n.toNat-1-i := by unfold h at *; omega
    rw [this]; exact first_pair n hn r i hr (by unfold h at *; omega)
  have split : sum n.toNat f = sum (n.toNat-h) f + sum h f := by
    rw [← last, ← sum_split, Nat.sub_add_cancel (by unfold h; omega)]
  change sum n.toNat f = sum h f + sum h f + _
  rw [split]; split
  · have eq : n.toNat-h = h+1 := by unfold h; omega
    rw [eq,sum_succ,UInt64.add_assoc,UInt64.add_comm (f h),← UInt64.add_assoc]
  · have eq : n.toNat-h = h := by unfold h; omega
    rw [eq,UInt64.add_zero]

structure Board where
  left : Mask
  up : Mask
  down : Mask

def Board.push (b : Board) (i : Nat) : Board :=
  let bit := (1 : Mask) <<< i
  ⟨b.left ^^^ bit, (b.up ||| bit) <<< 1, (b.down ||| bit) >>> 1⟩

def Board.free (b : Board) := b.left &&& ~~~(b.up ||| b.down)

def allowed (c d : Nat) : List UInt32 → Bool
  | [] => true
  | x::xs => decide (x.toNat ≠ c ∧ x.toNat+d ≠ c ∧ x.toNat ≠ c+d) && allowed c (d+1) xs

theorem safe_nat (c d : Nat) (xs : List UInt32) (hc : c < 32) (hd : d+xs.length ≤ 33)
    (hv : Valid 32 xs) : safe c.toUInt32 d.toUInt32 xs = allowed c d xs := by
  induction xs generalizing d with
  | nil => rfl
  | cons x xs ih =>
    have hx := hv x (by simp)
    simp only [List.length_cons] at hd
    have ht : Valid 32 xs := fun q h => hv q (by simp [h])
    have hd' : d.toUInt32+1 = (d+1).toUInt32 := by
      apply UInt32.toNat_inj.mp; simp [Nat.toUInt32,UInt32.toNat_add]
    rw [safe,allowed,hd',ih _ (by omega) ht]
    congr 1; rw [Bool.eq_iff_iff]
    simp only [Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq, ne_eq, ← UInt32.toNat_inj,
      UInt32.toNat_add, Nat.toUInt32, UInt32.toNat_ofNat']; omega

-- The three attack predicates are kept separate so shifting never loses a
-- relevant diagonal. Increasing diagonals need only low bits; decreasing
-- diagonals have no bits above the board.
def col (c : Nat) (xs : List UInt32) := decide (∀ x ∈ xs, x.toNat ≠ c)
def plus (c d : Nat) : List UInt32 → Bool
  | [] => false
  | x::xs => decide (x.toNat+d = c) || plus c (d+1) xs
def minus (c d : Nat) : List UInt32 → Bool
  | [] => false
  | x::xs => decide (x.toNat = c+d) || minus c (d+1) xs

theorem attacks (c d : Nat) (xs : List UInt32) :
    allowed c d xs = (col c xs && !(plus c d xs || minus c d xs)) := by
  induction xs generalizing d with
  | nil => simp [allowed,col,plus,minus]
  | cons x xs ih =>
    rw [allowed,plus,minus,ih,Bool.eq_iff_iff]
    simp [col]; grind

theorem plus_shift (c d : Nat) (xs : List UInt32) :
    plus (c+1) (d+1) xs = plus c d xs := by
  induction xs generalizing d with
  | nil => rfl
  | cons x xs ih => rw [plus,plus,ih]; simp [← Nat.add_assoc]

theorem minus_shift (c d : Nat) (xs : List UInt32) :
    minus c (d+1) xs = minus (c+1) d xs := by
  induction xs generalizing d with
  | nil => rfl
  | cons x xs ih => rw [minus,minus,ih]; simp [Nat.add_comm,Nat.add_left_comm]

theorem plus_zero (d : Nat) (xs : List UInt32) : plus 0 (d+1) xs = false := by
  induction xs generalizing d with
  | nil => rfl
  | cons x xs ih => rw [plus,ih]; simp

theorem minus_high (c d : Nat) (xs : List UInt32) (hc : 32 ≤ c) (hv : Valid 32 xs) :
    minus c d xs = false := by
  induction xs generalizing d with
  | nil => rfl
  | cons x xs ih =>
    have hx := hv x (by simp)
    rw [minus,ih _ (fun y h => hv y (by simp [h]))]; simp; omega

structure Represents (n : Nat) (xs : List UInt32) (b : Board) : Prop where
  left : ∀ i, b.left.getLsbD i = (decide (i < n) && col i xs)
  up : ∀ i, i < 32 → b.up.getLsbD i = plus i 1 xs
  down : ∀ i, b.down.getLsbD i = minus i 1 xs

theorem legal {n : Nat} {xs : List UInt32} {b : Board} (rep : Represents n xs b)
    (hn : n ≤ 32) (hv : Valid 32 xs) (hd : xs.length ≤ 32) {i : Nat} (hi : i < n) :
    b.free.getLsbD i = safe i.toUInt32 1 xs := by
  change _ = safe i.toUInt32 (Nat.toUInt32 1) xs
  rw [safe_nat _ _ _ (by omega) (by omega) hv,attacks,Board.free,BitVec.getLsbD_and,
    BitVec.getLsbD_not,BitVec.getLsbD_or,rep.left,rep.up _ (by omega),rep.down]
  simp [hi,show i < 64 by omega]

def empty (n : Nat) : Board := ⟨((1 : Mask) <<< n)-1,0,0⟩

theorem empty_rep {n : Nat} (hn : n ≤ 32) : Represents n [] (empty n) := by
  constructor
  · intro i
    have h : ((1 : Mask) <<< n)-1 = BitVec.ofNat 64 (2^n-1) := by
      have p : ((1 : Mask) <<< n) = BitVec.ofNat 64 (2^n) := by
        apply BitVec.eq_of_toNat_eq; simp [Nat.shiftLeft_eq]
      rw [p]; exact BitVec.ofNat_sub_ofNat_of_le _ 1 (by decide) (Nat.one_le_two_pow)
    change (((1 : Mask) <<< n)-1).getLsbD i = _
    rw [h,BitVec.getLsbD_ofNat,Nat.testBit_two_pow_sub_one]
    simp [col]; omega
  · intro i hi; simp [empty,plus]
  · intro i; simp [empty,minus]

theorem single_bit {i : Nat} (hi : i < 32) (j : Nat) :
    ((1 : Mask) <<< i).getLsbD j = decide (i = j) := by
  change (1#64 <<< i).getLsbD j = _
  rw [BitVec.getLsbD_shiftLeft,BitVec.getLsbD_one,Bool.eq_iff_iff]; simp; omega

theorem push_rep {n : Nat} {xs : List UInt32} {b : Board} (rep : Represents n xs b)
    (hn : n ≤ 32) {i : Nat} (hi : i < n) (hf : b.free.getLsbD i = true) :
    Represents n (i.toUInt32::xs) (b.push i) := by
  have hi' : i < 32 := by omega
  have val : i.toUInt32.toNat = i := by simp [Nat.toUInt32,UInt32.toNat_ofNat']; omega
  have hcol : col i xs = true := by
    rw [Board.free,BitVec.getLsbD_and,rep.left] at hf
    exact (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp hf).1).2
  constructor
  · intro j
    simp only [Board.push,BitVec.getLsbD_xor,rep.left,single_bit hi']
    by_cases h : i = j
    · subst j; rw [hcol]; simp [hi,col,val]
    · simp [h,col,val]
  · intro j hj
    simp only [Board.push,BitVec.getLsbD_shiftLeft,BitVec.getLsbD_or,single_bit hi',plus,val]
    cases j with
    | zero => simp [plus_zero]
    | succ j => simp [plus_shift,rep.up j (by omega),Bool.or_comm]; omega
  · intro j
    simp only [Board.push,BitVec.getLsbD_ushiftRight,BitVec.getLsbD_or,single_bit hi',rep.down,minus,val]
    simp [minus_shift,Bool.or_comm,Nat.add_comm 1 j]

def masks (n : Nat) : Nat → Board → UInt64
  | 0, _ => 1
  | r+1,b => sum n fun i => if b.free.getLsbD i then masks n r (b.push i) else 0

theorem masks_place (n : UInt32) (hn : n.toNat ≤ 32) (r : Nat) (xs : List UInt32)
    (b : Board) (hv : Valid 32 xs) (hd : r+xs.length ≤ 32) (rep : Represents n.toNat xs b) :
    masks n.toNat r b = place n r xs := by
  induction r generalizing xs b with
  | zero => rfl
  | succ r ih =>
    rw [masks,place_sum]; apply sum_congr; intro i hi
    unfold branch
    rw [← legal rep hn hv (by omega) hi]
    split
    · rename_i hf
      apply ih _ _ _ (by simp; omega) (push_rep rep hn hi hf)
      intro x hx; rcases List.mem_cons.mp hx with rfl | h
      · simp [Nat.toUInt32]; omega
      · exact hv x h
    · rfl

theorem source_masks (n : UInt32) (hn : n.toNat ≤ 32) :
    masks n.toNat n.toNat (empty n.toNat) = place n n.toNat [] :=
  masks_place n hn _ _ _ (by simp [Valid]) (by simpa) (empty_rep hn)

def bits (n : Nat) (m : Mask) := (List.range n).filter m.getLsbD

theorem extract {n i : Nat} (hn : n ≤ 64) {m : Mask} {tail : List Nat}
    (h : bits n m = i::tail) :
    (m &&& -m) = ((1 : Mask) <<< i) ∧ bits n (m &&& (m-1)) = tail := by
  have mem : ∀ j, j ∈ i::tail ↔ j < n ∧ m.getLsbD j = true := by
    intro j; rw [← h]; simp [bits]
  have ⟨hi,hb⟩ := (mem i).mp (by simp)
  have sorted : (i::tail).Pairwise (· < ·) := by
    rw [← h]; exact List.pairwise_lt_range.filter _
  have first := (List.pairwise_cons.mp sorted).1
  have least : ∀ j < i, m.getLsbD j = false := by
    intro j hj
    apply Classical.byContradiction; intro e
    have a := (mem j).mpr ⟨by omega,by simpa using e⟩
    have := first j (by simpa [show j ≠ i by omega] using a); omega
  constructor
  · apply BitVec.eq_of_getLsbD_eq; intro j hj
    have sb : ((1 : Mask) <<< i).getLsbD j = decide (i = j) := by
      change (1#64 <<< i).getLsbD j = _
      rw [BitVec.getLsbD_shiftLeft,BitVec.getLsbD_one,Bool.eq_iff_iff]; simp; omega
    rw [sb,Bool.eq_iff_iff,lowest m hj,decide_eq_true_eq]
    constructor
    · rintro ⟨hj',prior⟩
      rcases Nat.lt_trichotomy j i with lt | eq | gt
      · simp [least _ lt] at hj'
      · exact eq.symm
      · simp [prior _ gt] at hb
    · rintro rfl; exact ⟨hb,least⟩
  · have eq : bits n (m &&& (m-1)) = (bits n m).filter (i < ·) := by
      unfold bits; rw [List.filter_filter]; apply List.filter_congr
      intro j hj
      have hj' := List.mem_range.mp hj
      rw [Bool.eq_iff_iff,clear _ (by omega)]
      simp only [Bool.and_eq_true,decide_eq_true_eq]
      constructor
      · rintro ⟨a,k,hk,b⟩
        have : i ≤ k := by by_cases e : k < i; simp [least _ e] at b; omega
        exact ⟨by omega,a⟩
      · rintro ⟨a,b⟩; exact ⟨b,i,a,hb⟩
    rw [eq,h,List.filter_cons_of_neg (by simp)]
    exact List.filter_eq_self.mpr fun j hj => decide_eq_true (first j hj)

def weigh (f : Nat → UInt64) (xs : List Nat) := xs.foldl (fun a i => a + f i) 0

theorem weigh_bits (n : Nat) (m : Mask) (f : Nat → UInt64) :
    weigh f (bits n m) = sum n (fun i => if m.getLsbD i then f i else 0) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [sum_succ,← ih]; simp only [weigh,bits,List.range_succ,List.filter_append,List.foldl_append]
    cases h : m.getLsbD n <;> simp [h]

def walk (f : Nat → UInt64) : Nat → Mask → UInt64 → UInt64
  | 0,_,a => a
  | k+1,m,a => walk f k (m &&& (m-1)) (a + f (m &&& -m).toNat.log2)

theorem walk_eq (n : Nat) (hn : n ≤ 32) (m : Mask) (f : Nat → UInt64) :
    walk f (bits n m).length m 0 = sum n (fun i => if m.getLsbD i then f i else 0) := by
  rw [← weigh_bits]; unfold weigh
  generalize he : bits n m = xs
  suffices ∀ a, walk f xs.length m a = xs.foldl (fun a i => a + f i) a from this 0
  induction xs generalizing m with
  | nil => intro a; rfl
  | cons i xs ih =>
    intro a
    have hi : i < n := by
      have : i ∈ bits n m := by rw [he]; simp
      exact List.mem_range.mp (List.mem_filter.mp this).1
    obtain ⟨bit,rest⟩ := extract (by omega) he
    have v : ((1 : Mask) <<< i).toNat = 2^i := by
      simp [Nat.shiftLeft_eq,Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by decide : 1 < 2) (show i < 64 by omega))]
    rw [List.length_cons, walk,bit,v,Nat.log2_two_pow,ih _ rest]; rfl

def enumerate (n : Nat) : Nat → Board → UInt64
  | 0, _ => 1
  | r+1,b => walk (fun i => enumerate n r (b.push i)) (bits n b.free).length b.free 0

theorem enumerate_eq (n : Nat) (hn : n ≤ 32) (r : Nat) (b : Board) :
    enumerate n r b = masks n r b := by
  induction r generalizing b with
  | zero => rfl
  | succ r ih => rw [enumerate,walk_eq _ hn,masks]; simp only [ih]

theorem source_enumerate (n : UInt32) (hn : n.toNat ≤ 32) :
    enumerate n.toNat n.toNat (empty n.toNat) = place n n.toNat [] :=
  (enumerate_eq _ hn _ _).trans (source_masks n hn)

end LeanNative.Queens
