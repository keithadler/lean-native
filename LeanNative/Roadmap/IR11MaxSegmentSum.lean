import Init

namespace IR11MaxSegmentSum

structure OrderedMonoidSummary (α S : Type) where
  empty : S
  ofElem : α → S
  join : S → S → S
  join_assoc : ∀ a b c, join (join a b) c = join a (join b c)
  join_empty_left : ∀ a, join empty a = a
  join_empty_right : ∀ a, join a empty = a

namespace OrderedMonoidSummary
variable {α S : Type} (m : OrderedMonoidSummary α S)

def summarize : List α → S
  | [] => m.empty
  | x :: xs => m.join (m.ofElem x) (summarize xs)

theorem summarize_append (xs ys : List α) :
    m.summarize (xs ++ ys) = m.join (m.summarize xs) (m.summarize ys) := by
  induction xs with
  | nil => exact (m.join_empty_left _).symm
  | cons x xs ih => simp only [List.cons_append, summarize, ih, m.join_assoc]

def verify [DecidableEq S] (left right : List α) (witness : S) : Bool :=
  decide (m.join (m.summarize left) (m.summarize right) = witness)

theorem verify_iff [DecidableEq S] (left right : List α) (witness : S) :
    m.verify left right witness = true ↔ m.summarize (left ++ right) = witness := by
  simp only [verify, decide_eq_true_eq, summarize_append]
end OrderedMonoidSummary

-- Empty segments are permitted at either end. All sums use exact integers.
def emptyMSS : Int := 0

structure MssSummary where
  total : Int
  maxPref : Int
  maxSuff : Int
  best : Int
  bounds : 0 ≤ maxPref ∧ 0 ≤ maxSuff ∧ 0 ≤ best ∧ total ≤ maxPref ∧
    total ≤ maxSuff ∧ maxPref ≤ best ∧ maxSuff ≤ best
  deriving DecidableEq

theorem MssSummary.ext {a b : MssSummary} (ht : a.total = b.total)
    (hp : a.maxPref = b.maxPref) (hs : a.maxSuff = b.maxSuff) (hb : a.best = b.best) :
    a = b := by cases a; cases b; congr

def mssEmpty : MssSummary := ⟨0, 0, 0, emptyMSS, by unfold emptyMSS; omega⟩

def mssElem (x : Int) : MssSummary := ⟨x, max 0 x, max 0 x, max 0 x, by omega⟩

def mssJoin (a b : MssSummary) : MssSummary where
  total := a.total + b.total
  maxPref := max a.maxPref (a.total + b.maxPref)
  maxSuff := max b.maxSuff (a.maxSuff + b.total)
  best := max (max a.best b.best) (a.maxSuff + b.maxPref)
  bounds := by
    have := a.bounds
    have hb := b.bounds
    omega

theorem mss_join_assoc (a b c : MssSummary) :
    mssJoin (mssJoin a b) c = mssJoin a (mssJoin b c) := by
  apply MssSummary.ext <;> simp only [mssJoin] <;> omega

theorem mss_join_empty_left (a : MssSummary) : mssJoin mssEmpty a = a := by
  have := a.bounds
  apply MssSummary.ext <;> simp only [mssJoin, mssEmpty, emptyMSS] <;> omega

theorem mss_join_empty_right (a : MssSummary) : mssJoin a mssEmpty = a := by
  have := a.bounds
  apply MssSummary.ext <;> simp only [mssJoin, mssEmpty, emptyMSS] <;> omega

def mssMonoid : OrderedMonoidSummary Int MssSummary :=
  ⟨mssEmpty, mssElem, mssJoin, mss_join_assoc, mss_join_empty_left, mss_join_empty_right⟩

def mssSummarize := mssMonoid.summarize

-- For one starting position, visit every possible endpoint, including the start.
def scanEnds (acc : Int) : List Int → Int
  | [] => acc
  | x :: xs => max acc (scanEnds (acc + x) xs)

-- Restart the linear scan at every suffix: quadratic in the number of elements.
def mssExhaustiveRef : List Int → Int
  | [] => emptyMSS
  | x :: xs => max (scanEnds 0 (x :: xs)) (mssExhaustiveRef xs)

theorem mss_cons (x : Int) (xs : List Int) :
    mssSummarize (x :: xs) = mssJoin (mssElem x) (mssSummarize xs) := rfl

theorem scanEnds_eq (xs : List Int) (acc : Int) :
    scanEnds acc xs = acc + (mssSummarize xs).maxPref := by
  induction xs generalizing acc with
  | nil => exact (Int.add_zero acc).symm
  | cons x xs ih =>
    have := (mssSummarize xs).bounds
    rw [scanEnds, ih, mss_cons]
    simp only [mssJoin, mssElem]
    omega

theorem mss_best_eq_ref (xs : List Int) :
    (mssSummarize xs).best = mssExhaustiveRef xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have := (mssSummarize xs).bounds
    rw [mssExhaustiveRef, scanEnds, scanEnds_eq, ← ih, mss_cons]
    simp only [mssJoin, mssElem]
    omega

-- Equal best values, but different prefix and suffix maxima.
theorem mss_not_comm : mssSummarize [2, -3] ≠ mssSummarize [-3, 2] := by decide

theorem mss_reject_swapped :
    mssMonoid.verify [2] [-3] (mssSummarize [-3, 2]) = false := by
  apply Bool.eq_false_iff.mpr
  rw [Ne, OrderedMonoidSummary.verify_iff]
  exact mss_not_comm

/-- info: 'IR11MaxSegmentSum.OrderedMonoidSummary.summarize_append' depends on axioms: [propext] -/
#guard_msgs in
#print axioms OrderedMonoidSummary.summarize_append
/-- info: 'IR11MaxSegmentSum.OrderedMonoidSummary.verify_iff' depends on axioms: [propext] -/
#guard_msgs in
#print axioms OrderedMonoidSummary.verify_iff
/-- info: 'IR11MaxSegmentSum.mss_join_assoc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms mss_join_assoc
/-- info: 'IR11MaxSegmentSum.mss_join_empty_left' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms mss_join_empty_left
/-- info: 'IR11MaxSegmentSum.mss_join_empty_right' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms mss_join_empty_right
/-- info: 'IR11MaxSegmentSum.mss_best_eq_ref' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms mss_best_eq_ref
/-- info: 'IR11MaxSegmentSum.mss_not_comm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms mss_not_comm
/-- info: 'IR11MaxSegmentSum.mss_reject_swapped' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms mss_reject_swapped
end IR11MaxSegmentSum
