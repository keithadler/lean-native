/-!
A model of the in-place walk of `LeanNative/Driver/TreeReuse.lean`, for one type (a leaf with data, a node with two subterms)
and one map (new leaf data, subterms swapped). Core Lean only: `lean experiments/e8/Heap.lean`.

Modelled: memory, the order of the writes, subterms that are shared and handed to the stock code, the frame (no other cell
is written). Assumed, as `Own`: below a cell with count 1 the cells reached through counts of 1 are pairwise distinct and
belong to nobody else. NOT modelled: the counts themselves (a cell that is shared at the start stays shared here; in reality
its count can fall to 1 during the walk), the emitted C, and other types and maps. The compiled code stores a pointer to an
owned subterm before it walks it, the model after it. The walk is a relation: termination and stack depth are not covered.
-/

namespace E8.Heap

inductive T where
  | leaf (v : UInt32)
  | node (tag : Bool) (l r : T)

def f (g : UInt32 → UInt32) : T → T
  | .leaf v => .leaf (g v)
  | .node b l r => .node b (f g r) (f g l)

abbrev Ptr := Nat

inductive Cell where
  | leaf (v : UInt32)
  | node (tag : Bool) (l r : Ptr)

abbrev Heap := Ptr → Option Cell

def Heap.set (h : Heap) (p : Ptr) (c : Cell) : Heap := fun q => if q = p then some c else h q

/-- `p` represents `t` in `h`, sharing allowed. -/
inductive Rep (h : Heap) : Ptr → T → Prop
  | leaf : h p = some (.leaf v) → Rep h p (.leaf v)
  | node : h p = some (.node b l r) → Rep h l tl → Rep h r tr → Rep h p (.node b tl tr)

/-- `p` represents `t`; `S` are the cells with a single owner. A shared subterm lies in the region `R`, which the walk never writes.
`R` is closed: what a cell of `R` represents depends on `R` alone. -/
inductive Own (R : Ptr → Prop) (h : Heap) : Ptr → T → (Ptr → Prop) → Prop
  | shared : R p → Rep h p t → Own R h p t (fun _ => False)
  | leaf : ¬ R p → h p = some (.leaf v) → Own R h p (.leaf v) (· = p)
  | node : ¬ R p → h p = some (.node b l r) → Own R h l tl A → Own R h r tr B →
      (∀ q, A q → ¬ B q) → ¬ A p → ¬ B p → Own R h p (.node b tl tr) (fun q => q = p ∨ A q ∨ B q)

structure Closed (R : Ptr → Prop) (h : Heap) : Prop where
  alloc : ∀ p, R p → h p ≠ none
  sub : ∀ p, R p → ∀ b l r, h p = some (.node b l r) → R l ∧ R r

/-- Every cell of `t` satisfies `P`. -/
inductive In (h : Heap) (P : Ptr → Prop) : Ptr → T → Prop
  | leaf : P p → h p = some (.leaf v) → In h P p (.leaf v)
  | node : P p → h p = some (.node b l r) → In h P l tl → In h P r tr → In h P p (.node b tl tr)

/-- The stock code on a shared subterm: the result consists of new cells and cells of `R`; cells that existed are not written. -/
structure Stock (g : UInt32 → UInt32) (R : Ptr → Prop) (h : Heap) (p : Ptr) (h' : Heap) (q : Ptr) : Prop where
  result : ∀ t, Rep h p t → In h' (fun x => R x ∨ h x = none) q (f g t)
  frame : ∀ x, h x ≠ none → h' x = h x

mutual
/-- `f._walk p` -/
inductive Walk (g : UInt32 → UInt32) (R : Ptr → Prop) : Heap → Ptr → Heap → Prop
  | leaf : h p = some (.leaf v) → Walk g R h p (h.set p (.leaf (g v)))
  /-- both subterms are read; field 1 is done, then field 2 -/
  | node : h p = some (.node b l r) → Kid g R h r h₁ r' → Kid g R (h₁.set p (.node b r' r)) l h₂ l' →
      Walk g R h p (h₂.set p (.node b r' l'))
/-- a subterm: the test for sharing, then the stock code or the walk -/
inductive Kid (g : UInt32 → UInt32) (R : Ptr → Prop) : Heap → Ptr → Heap → Ptr → Prop
  | shared : R p → Stock g R h p h' q → Kid g R h p h' q
  | own : ¬ R p → Walk g R h p h' → Kid g R h p h' p
end

theorem In.rep (i : In h P p t) : Rep h p t := by
  induction i with
  | leaf _ e => exact .leaf e
  | node _ e _ _ a b => exact .node e a b

theorem In.move (i : In h P p t) (e : ∀ q, P q → h' q = h q) (w : ∀ q, P q → Q q) : In h' Q p t := by
  induction i with
  | leaf a c => exact .leaf (w _ a) ((e _ a).trans c)
  | node a c _ _ x y => exact .node (w _ a) ((e _ a).trans c) x y

theorem In.alloc (i : In h P p t) : In h (fun q => P q ∧ h q ≠ none) p t := by
  induction i with
  | leaf a e => exact .leaf ⟨a, by simp [e]⟩ e
  | node a e _ _ x y => exact .node ⟨a, by simp [e]⟩ e x y

theorem Rep.region (c : Closed R h) (r : Rep h p t) (m : R p) : In h (fun q => R q ∧ h q ≠ none) p t := by
  induction r with
  | leaf e => exact .leaf ⟨m, by simp [e]⟩ e
  | node e _ _ a b => exact .node ⟨m, by simp [e]⟩ e (a (c.sub _ m _ _ _ e).1) (b (c.sub _ m _ _ _ e).2)

theorem Own.alloc (o : Own R h p t S) : ∀ q, S q → h q ≠ none ∧ ¬ R q := by
  induction o with
  | shared => exact fun _ h => h.elim
  | leaf n e => rintro q rfl; exact ⟨by simp [e], n⟩
  | node n e _ _ _ _ _ a b =>
    rintro q (rfl | h | h)
    · exact ⟨by simp [e], n⟩
    · exact a q h
    · exact b q h

/-- What is owned or in `R` is all that `p` depends on. -/
theorem Own.move (c : Closed R h) (o : Own R h p t S) (er : ∀ q, R q → h q ≠ none → h' q = h q) (es : ∀ q, S q → h' q = h q) :
    Own R h' p t S := by
  induction o with
  | shared m r => exact .shared m ((Rep.region c r m).move (Q := fun _ => True) (fun q x => er q x.1 x.2) (fun _ _ => trivial)).rep
  | leaf n e => exact .leaf n ((es _ rfl).trans e)
  | node n e _ _ d x y a b =>
    exact .node n ((es _ (.inl rfl)).trans e) (a fun q h => es q (.inr (.inl h))) (b fun q h => es q (.inr (.inr h))) d x y

theorem kid (t : T) : ∀ {h p S h' q}, Own R h p t S → Closed R h → Kid g R h p h' q →
    In h' (fun x => S x ∨ R x ∨ h x = none) q (f g t) ∧ ∀ x, h x ≠ none → ¬ S x → h' x = h x := by
  induction t with
  | leaf v =>
    intro h p S h' q o c k
    cases k with
    | shared m s =>
      cases o with
      | shared _ r => exact ⟨(s.result _ r).move (fun _ _ => rfl) (fun _ x => .inr x), fun x a _ => s.frame x a⟩
      | leaf n _ => exact absurd m n
    | own n w =>
      cases o with
      | shared m _ => exact absurd m n
      | leaf _ e =>
        cases w with
        | leaf e' =>
          cases e.symm.trans e'
          exact ⟨.leaf (.inl rfl) (by simp [Heap.set]), fun x _ ne => by simp only [Heap.set]; exact ite_eq_right ne⟩
        | node e' => cases e.symm.trans e'
  | node b tl tr ihl ihr =>
    intro h p S h' q o c k
    cases k with
    | shared m s =>
      cases o with
      | shared _ r => exact ⟨(s.result _ r).move (fun _ _ => rfl) (fun _ x => .inr x), fun x a _ => s.frame x a⟩
      | node n _ => exact absurd m n
    | own n w =>
      cases o with
      | shared m _ => exact absurd m n
      | @node _ _ l r _ A _ B _ e ol or d nA nB =>
        cases w with
        | leaf e' => cases e.symm.trans e'
        | node e' kr kl =>
          rename_i _ h₁ r' _ _ h₂ l'
          cases e.symm.trans e'
          have hp : h p ≠ none := by simp [e]
          have aA := ol.alloc
          have aB := or.alloc
          obtain ⟨i₁, f₁⟩ := ihr or c kr
          have s₁ : ∀ x, x ≠ p → (h₁.set p (.node b r' r)) x = h₁ x := fun x ne => by simp only [Heap.set]; exact ite_eq_right ne
          have keep : ∀ x, x ≠ p → h x ≠ none → ¬ B x → (h₁.set p (.node b r' r)) x = h x := fun x ne a nb => (s₁ x ne).trans (f₁ x a nb)
          have onR : ∀ x, R x → (h₁.set p (.node b r' r)) x = h x := fun x m =>
            keep x (fun q => n (q ▸ m)) (c.alloc x m) (fun q => (aB x q).2 m)
          have ol' := ol.move c (fun x m _ => onR x m) (fun x a => keep x (fun q => nA (q ▸ a)) (aA x a).1 (d x a))
          have c' : Closed R (h₁.set p (.node b r' r)) :=
            ⟨fun x m => (onR x m) ▸ c.alloc x m, fun x m b l r q => c.sub x m b l r ((onR x m) ▸ q)⟩
          obtain ⟨i₂, f₂⟩ := ihl ol' c' kl
          have s₂ : ∀ x, x ≠ p → (h₂.set p (.node b r' l')) x = h₂ x := fun x ne => by simp only [Heap.set]; exact ite_eq_right ne
          refine ⟨.node (l := r') (r := l') (.inl (.inl rfl)) (by simp [Heap.set]) ?_ ?_, ?_⟩
          · refine i₁.alloc.move (fun x ⟨m, a⟩ => ?_) (fun x ⟨m, _⟩ => ?_)
            · have ne : x ≠ p := by
                rintro rfl; rcases m with m | m | m
                · exact nB m
                · exact n m
                · exact hp m
              have na : ¬ A x := fun q => by
                rcases m with m | m | m
                · exact d x q m
                · exact (aA x q).2 m
                · exact (aA x q).1 m
              rw [s₂ x ne, f₂ x (by rw [s₁ x ne]; exact a) na, s₁ x ne]
            · exact m.elim (fun m => .inl (.inr (.inr m))) .inr
          · refine i₂.move (fun x m => ?_) (fun x m => ?_)
            · refine s₂ x ?_
              rintro rfl; rcases m with m | m | m
              · exact nA m
              · exact n m
              · simp [Heap.set] at m
            · rcases m with m | m | m
              · exact .inl (.inr (.inl m))
              · exact .inr (.inl m)
              · by_cases ne : x = p
                · exact .inl (.inl ne)
                by_cases mb : B x
                · exact .inl (.inr (.inr mb))
                refine .inr (.inr (Classical.byContradiction fun a => ?_))
                exact a ((keep x ne a mb).symm.trans m)
          · intro x a ns
            have ne : x ≠ p := fun q => ns (.inl q)
            have k := keep x ne a (fun q => ns (.inr (.inr q)))
            rw [s₂ x ne, f₂ x (by rw [k]; exact a) (fun q => ns (.inr (.inl q))), k]

/-- The walk makes `p` represent `f t`, and writes to no old cell outside those that `p` owns. -/
theorem walk (o : Own R h p t S) (c : Closed R h) (n : ¬ R p) (w : Walk g R h p h') :
    Rep h' p (f g t) ∧ ∀ x, h x ≠ none → ¬ S x → h' x = h x :=
  let ⟨i, e⟩ := kid t o c (.own n w)
  ⟨i.rep, e⟩

/-- So every other value, if it owns none of these cells, keeps its meaning. -/
theorem others (o : Own R h p t S) (c : Closed R h) (n : ¬ R p) (w : Walk g R h p h')
    (u : In h (fun x => ¬ S x) q t') : Rep h' q t' :=
  (u.alloc.move (Q := fun _ => True) (fun x m => (walk o c n w).2 x m.2 m.1) (fun _ _ => trivial)).rep

end E8.Heap

#print axioms E8.Heap.walk
#print axioms E8.Heap.others
