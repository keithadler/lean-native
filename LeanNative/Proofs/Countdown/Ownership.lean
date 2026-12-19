/-!
Ownership of one canonical Nat in a frame of other live references.
The finite address space holds unbounded mathematical payloads. Counts
in a live cell are stored minus one, so a live cell always has an owner.
The client memory representation and allocation capacity are separate.
-/
namespace LeanNative.Countdown.Ownership

abbrev Ptr := BitVec 64

structure Cell where
  value : Nat
  extra : Nat
  deriving DecidableEq

abbrev Store := Ptr → Option Cell

def liveAddress (p : Ptr) : Prop := p ≠ 0 ∧ p.getLsbD 0 = false

def Valid (h : Store) : Prop :=
  ∀ p c, h p = some c → liveAddress p ∧ 2^63 ≤ c.value

def put (h : Store) (p : Ptr) (c : Option Cell) : Store :=
  fun q => if q = p then c else h q

def drop (h : Store) (p : Ptr) : Store :=
  match h p with
  | none => h
  | some ⟨_, 0⟩ => put h p none
  | some ⟨n, k+1⟩ => put h p (some ⟨n, k⟩)

/-- One owner above the frame. An immediate carries no heap resource. -/
inductive Own (frame : Store) : Ptr → Nat → Store → Prop where
  | immediate {n : Nat} (small : n < 2^63) :
      Own frame (BitVec.ofNat 64 (2*n+1)) n frame
  | heap {p : Ptr} {n k : Nat} (addr : liveAddress p) (large : 2^63 ≤ n)
      (cell : frame p = if k = 0 then none else some ⟨n, k-1⟩) :
      Own frame p n (put frame p (some ⟨n, k⟩))

/-- The runtime returns an immediate or a new cell outside the entire input store. -/
inductive Fresh (h : Store) : Ptr → Nat → Store → Prop where
  | immediate {n : Nat} (small : n < 2^63) :
      Fresh h (BitVec.ofNat 64 (2*n+1)) n h
  | heap {p : Ptr} {n : Nat} (addr : liveAddress p) (large : 2^63 ≤ n)
      (free : h p = none) : Fresh h p n (put h p (some ⟨n, 0⟩))

theorem own_valid {frame h : Store} {p : Ptr} {n : Nat}
    (valid : Valid frame) (own : Own frame p n h) : Valid h := by
  cases own with
  | immediate => exact valid
  | @heap p n k addr large cell =>
    intro q c found
    by_cases eq : q = p
    · subst q
      simp only [put, ↓reduceIte, Option.some.injEq] at found
      subst c
      exact ⟨addr, large⟩
    · exact valid q c (by simpa [put, eq] using found)

/-- Dropping the old heap owner after allocating the predecessor restores
the exact frame plus that predecessor, including any aliases of the old cell. -/
theorem release_after_sub {frame h next : Store} {p q : Ptr} {m : Nat}
    (own : Own frame p (m+1) h) (big : 2^63 ≤ m+1) (pred : Fresh h q m next) :
    Own frame q m (drop next p) := by
  cases own with
  | immediate small => exact False.elim (Nat.not_lt_of_ge big small)
  | @heap p _ k addr large cell =>
    have restore : drop (put frame p (some ⟨m+1, k⟩)) p = frame := by
      funext a
      by_cases eq : a = p
      · subst a
        cases k <;> simp [drop, put, cell]
      · cases k <;> simp [drop, put, eq]
    cases pred with
    | immediate small => rw [restore]; exact .immediate small
    | @heap q _ qa qbig free =>
      have ne : q ≠ p := by intro e; subst q; simp [put] at free
      have empty : frame q = none := by simpa [put, ne] using free
      have released : drop (put (put frame p (some ⟨m+1, k⟩)) q (some ⟨m, 0⟩)) p =
          put frame q (some ⟨m, 0⟩) := by
        funext a
        by_cases eq : a = p
        · subst a
          cases k <;> simp [drop, put, Ne.symm ne, cell]
        · cases k <;> simp [drop, put, Ne.symm ne, eq]
      rw [released]
      exact .heap qa qbig (by simpa using empty)

end LeanNative.Countdown.Ownership
#print axioms LeanNative.Countdown.Ownership.release_after_sub
