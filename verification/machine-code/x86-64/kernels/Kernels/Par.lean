module

public import X86Demo.Proofs.Instructions

/-! A weakest precondition for part of an instruction whose requests may be mixed with those of
another part: the two halves of a vector access. It holds at each request whatever the other part
has done meanwhile, so `interleave` needs no case of its own in any later proof. -/

@[expose] public section
namespace Kernels
open X86 X86.User X86.User.WpEnv
variable {α β γ : Type}

/-- What the instruction may do to memory: write to an address in `dom` the byte that `to` has
there. For a load `dom` is empty. -/
structure Target where
  dom : PAddr → Prop
  to : Contents

def Target.none : Target := ⟨fun _ => False, Table.const 0#8⟩

/-- `m'` is `m` with some bytes of the target written. -/
def Target.Part (G : Target) (m m' : Contents) : Prop :=
  ∀ a, m'.get a = m.get a ∨ G.dom a ∧ m'.get a = G.to.get a

/-- The other part of the instruction may lead from `x` to `y`. -/
structure Target.Leads (G : Target) (x y : InstrState) : Prop where
  saved : y.saved = x.saved
  delayed : x.delayed = true → y.delayed = true
  mem : G.Part x.mem y.mem

theorem Target.Part.refl {G : Target} (m : Contents) : G.Part m m := fun _ => .inl rfl

theorem Target.Part.trans {G : Target} {m₁ m₂ m₃ : Contents} (p : G.Part m₁ m₂)
    (q : G.Part m₂ m₃) : G.Part m₁ m₃ := fun a => by
  rcases q a with e | e
  · rw [e]; exact p a
  · exact .inr e

theorem Target.Part.eq {m m' : Contents} (p : Target.none.Part m m') : m' = m :=
  Table.ext _ _ fun a => (p a).elim id fun e => e.1.elim

theorem Target.Leads.refl {G : Target} (x : InstrState) : G.Leads x x := ⟨rfl, id, .refl _⟩

theorem Target.Leads.trans {G : Target} {x y z : InstrState} (p : G.Leads x y) (q : G.Leads y z) :
    G.Leads x z := ⟨q.saved.trans p.saved, fun d => q.delayed (p.delayed d), p.mem.trans q.mem⟩

/-- A page fault at a mapped address, which the kernel resolves before it restarts. -/
def Faulted (s : WpEnv) (e : Exception) (y : InstrState) : Prop :=
  y.delayed = true ∧ ∃ la acc cause, e = .pageFault la acc cause ∧
    (s.space.lookup acc.kind la.toNat).isSome

def Par (s : WpEnv) (G : Target) (Q : α → InstrState → Prop) : Prog α → InstrState → Prop
  | .ret a, x => ∀ y, G.Leads x y → Q a y
  | .exit (.raise e), x => ∀ y, G.Leads x y → Faulted s e y
  | .exit _, _ => False
  | .ask q k, x => ∀ y, G.Leads x y → Req.Modelled s.space y.saved q ∧
      ReqWp s.config s.space s.footprint y q fun a z => G.Leads y z ∧ Par s G Q (k a) z

variable {s : WpEnv} {G : Target} {x y : InstrState}

theorem Par.after {Q : α → InstrState → Prop} {t : Prog α} (p : Par s G Q t x)
    (l : G.Leads x y) : Par s G Q t y := by
  cases t with
  | ret => exact fun z m => p z (l.trans m)
  | exit e => cases e <;> first | exact p | exact fun z m => p z (l.trans m)
  | ask => exact fun z m => p z (l.trans m)

theorem Par.mono {P Q : α → InstrState → Prop} {t : Prog α} (p : Par s G P t x)
    (k : ∀ a y, P a y → Q a y) : Par s G Q t x := by
  induction t generalizing x with
  | ret => exact fun y l => k _ _ (p y l)
  | exit e => cases e <;> exact p
  | ask _ _ ih => exact fun y l => ⟨(p y l).1, (p y l).2.mono fun a _ w => ⟨w.1, ih a w.2⟩⟩

theorem Par.bind {Q : β → InstrState → Prop} {t : Prog α} {g : α → Prog β}
    (p : Par s G (fun a y => Par s G Q (g a) y) t x) : Par s G Q (t.bind g) x := by
  induction t generalizing x with
  | ret => exact p _ (.refl _)
  | exit e => cases e <;> exact p
  | ask _ _ ih => exact fun y l => ⟨(p y l).1, (p y l).2.mono fun a _ w => ⟨w.1, ih a w.2⟩⟩

theorem Par.bind' {Q : β → InstrState → Prop} {t : Prog α} {g : α → Prog β}
    (p : Par s G (fun a y => Par s G Q (g a) y) t x) : Par s G Q (t >>= g) x := Par.bind p

/-- For a result that says nothing of the state. -/
theorem Par.pure {Q : α → InstrState → Prop} {a : α} (q : ∀ y, G.Leads x y → Q a y) :
    Par s G Q (.ret a) x := q

theorem Par.ask {Q : α → InstrState → Prop} {q : Req} {k : q.Ans → Prog α}
    (p : ∀ y, G.Leads x y → Req.Modelled s.space y.saved q ∧
      ReqWp s.config s.space s.footprint y q fun a z => G.Leads y z ∧ Par s G Q (k a) z) :
    Par s G Q (.ask q k) x := p

theorem Par.attempt {Q : α → InstrState → Prop} {t : Prog α} (p : Par s G Q t x) :
    Par s G (fun r y => match r with | .inr a => Q a y | .inl e => Faulted s e y)
      (Prog.attempt t) x := by
  induction t generalizing x with
  | ret => exact p
  | exit e => cases e <;> exact p
  | ask _ _ ih => exact fun y l => ⟨(p y l).1, (p y l).2.mono fun a _ w => ⟨w.1, ih a w.2⟩⟩

/-! ## Choices -/

theorem Par.shows {Q : Bool → InstrState → Prop} {d : Choice}
    (k : ∀ b y, G.Leads x y → Q b y) : Par s G Q (Prog.shows d) x :=
  fun _ l => ⟨trivial, fun b _ => ⟨.refl _, fun _ l' => k b _ (l.trans l')⟩⟩

theorem Par.showsIf {Q : Bool → InstrState → Prop} {d : Choice} {c : Bool}
    (k : ∀ b y, (b = true → c = true) → G.Leads x y → Q b y) :
    Par s G Q (Prog.showsIf d c) x := by
  cases c
  · exact fun y l => k false y nofun l
  · exact .shows fun b y l => k b y (fun _ => rfl) l

theorem Par.anyUpTo {Q : Nat → InstrState → Prop} {n : Nat}
    (k : ∀ i y, i ≤ n → G.Leads x y → Q i y) : Par s G Q (Prog.anyUpTo n) x := by
  unfold Prog.anyUpTo
  split
  · exact fun y l => k 0 y (Nat.zero_le _) l
  · exact fun _ l => ⟨trivial, fun i le => ⟨.refl _, fun _ l' => k i _ le (l.trans l')⟩⟩

theorem Par.anyBool {Q : Bool → InstrState → Prop} (k : ∀ b y, G.Leads x y → Q b y) :
    Par s G Q Prog.anyBool x :=
  .bind' (.anyUpTo fun _ _ _ l => fun _ l' => k _ _ (l.trans l'))

/-- What the other part cannot undo may be added to a result, and results outlast it. -/
theorem Par.frame {Q : α → InstrState → Prop} {R : InstrState → Prop} {t : Prog α}
    (p : Par s G Q t x) (r : ∀ y, G.Leads x y → R y) :
    Par s G (fun a y => (∀ z, G.Leads y z → Q a z) ∧ R y) t x := by
  induction t generalizing x with
  | ret => exact fun y l => ⟨fun z l' => p z (l.trans l'), r y l⟩
  | exit e => cases e <;> exact p
  | ask _ _ ih => exact fun y l => ⟨(p y l).1, (p y l).2.mono fun a z w =>
      ⟨w.1, ih a w.2 fun v l' => r v ((l.trans w.1).trans l')⟩⟩

theorem Par.then {P : α → InstrState → Prop} {Q : β → InstrState → Prop} {t : Prog α}
    {g : α → Prog β} (p : Par s G P t x)
    (k : ∀ a y, G.Leads x y → P a y → Par s G Q (g a) y) : Par s G Q (t >>= g) x :=
  .bind' ((p.frame (R := G.Leads x) fun _ l => l).mono fun a y ok => k a y ok.2 (ok.1 _ (.refl _)))

theorem ReqWp.all {ι : Type} [i₀ : Nonempty ι] {h : UserConfig} {space : AddressSpace}
    {f : Footprint} {q : Req} {Q : ι → q.Ans → InstrState → Prop}
    (p : ∀ i, ReqWp h space f x q (Q i)) : ReqWp h space f x q fun a y => ∀ i, Q i a y := by
  have ⟨j⟩ := i₀
  cases q
  case load loc =>
    by_cases c : ∃ i, space.Permits .read loc ∧ ∀ seen, f.Same x.mem seen →
        Q i (seen.read _ loc) x
    · have ⟨i, ok, _⟩ := c
      exact .inl ⟨ok, fun seen same k => (p k).elim (fun h => h.2 seen same) fun h => h _⟩
    · exact .inr fun v k => (p k).elim (fun h => (c ⟨k, h⟩).elim) fun h => h v
  case translate la acc =>
    exact ⟨fun i => (p i).1, fun c i => (p i).2.1 c, fun a m i => (p i).2.2 a m⟩
  case fetch loc => exact ⟨(p j).1, fun i => (p i).2⟩
  case store => exact ⟨(p j).1, fun i => (p i).2⟩
  case rmw => exact ⟨(p j).1, fun seen same i => (p i).2 seen same⟩
  case any => exact fun v le i => p i v le
  case choice => exact fun b a i => p i b a
  case platform q =>
    cases q
    case readMsr => exact fun v a i => p i v a
    case clock => exact (p j).elim
    case random => exact (p j).elim
    all_goals exact fun a i => p i a
  case fence => exact fun i => p i
  case persist => exact fun i => p i
  all_goals exact fun a i => p i a

theorem Par.all {ι : Type} [i₀ : Nonempty ι] {Q : ι → α → InstrState → Prop} {t : Prog α}
    (p : ∀ i, Par s G (Q i) t x) : Par s G (fun a y => ∀ i, Q i a y) t x := by
  have ⟨j⟩ := i₀
  induction t generalizing x with
  | ret => exact fun y l i => p i y l
  | exit e => cases e <;> exact p j
  | ask q k ih =>
    refine fun y l => ⟨(p j y l).1, (ReqWp.all fun i => (p i y l).2).mono fun a z w => ?_⟩
    exact ⟨(w j).1, ih a fun i => (w i).2⟩

/-! ## Interleaving -/

theorem Par.overtake {P : β → InstrState → Prop} {Q : γ → InstrState → Prop} {u : Prog β}
    {resume : Prog β → Prog γ} (p : Par s G P u x)
    (k : ∀ rest y, G.Leads x y → Par s G P rest y → Par s G Q (resume rest) y) :
    Par s G Q (Prog.overtake resume u) x := by
  induction u generalizing x with
  | ret => exact k _ _ (.refl _) p
  | exit e =>
    cases e
    case raise =>
      refine .bind' (.anyBool fun b y l => ?_)
      cases b
      · exact k _ _ l (p.after l)
      · exact p.after l
    all_goals exact p.elim
  | ask q g ih =>
    rw [Prog.overtake]
    refine .bind' (.anyBool fun b y l => ?_)
    cases b
    · exact k _ _ l (p.after l)
    · refine fun z l' => ⟨(p z (l.trans l')).1, (p z (l.trans l')).2.mono fun a w ok => ⟨ok.1, ?_⟩⟩
      exact ih a ok.2 fun rest v l'' r => k rest v (((l.trans l').trans ok.1).trans l'') r

theorem Par.interleave {P : α → InstrState → Prop} {Q : β → InstrState → Prop} {t : Prog α}
    {u : Prog β} (p : Par s G P t x) (q : Par s G Q u x) :
    Par s G (fun r y => P r.1 y ∧ Q r.2 y) (Prog.interleave t u) x := by
  induction t generalizing x u with
  | ret a =>
    exact .bind' ((q.frame (R := fun y => ∀ z, G.Leads y z → P a z) fun y l z l' => p z (l.trans l')).mono
      fun b y w z l => ⟨w.2 z l, w.1 z l⟩)
  | exit e =>
    cases e
    case raise => exact .overtake q fun _ _ l _ => p.after l
    all_goals exact p.elim
  | ask r k ih =>
    refine .overtake q fun rest y l q' z l' => ⟨(p z (l.trans l')).1, ?_⟩
    exact (p z (l.trans l')).2.mono fun a w ok => ⟨ok.1, ih a ok.2 (q'.after (l'.trans ok.1))⟩

theorem Par.par {P : α → InstrState → Prop} {Q : β → InstrState → Prop} {t : Prog α}
    {u : Prog β} {d : Choice} (p : Par s G P t x) (q : Par s G Q u x) :
    Par s G (fun r y => P r.1 y ∧ Q r.2 y) (Prog.par d t u) x := by
  refine .bind' (.shows fun b y l => ?_)
  cases b
  · refine .bind' (((p.after l).frame (R := fun y => Par s G Q u y) fun z l' =>
      q.after (l.trans l')).mono fun a z ok => .bind' ?_)
    exact (ok.2.frame (R := fun z => ∀ z', G.Leads z z' → P a z') fun v l' z' l'' =>
      ok.1 _ (l'.trans l'')).mono fun b v ok z' l' => ⟨ok.2 _ l', ok.1 _ l'⟩
  · exact .interleave (p.after l) (q.after l)

/-! ## Lists -/

/-- Each result is as `P` says for its element, in the same order. -/
inductive Each (P : α → β → InstrState → Prop) (y : InstrState) : List α → List β → Prop
  | nil : Each P y [] []
  | cons {a b as bs} (first : P a b y) (rest : Each P y as bs) : Each P y (a :: as) (b :: bs)

theorem Each.mem_right {P : α → β → InstrState → Prop} {as bs} (e : Each P y as bs) :
    ∀ b ∈ bs, ∃ a ∈ as, P a b y := by
  induction e with
  | nil => nofun
  | cons first _ ih =>
    rintro b (_ | ⟨_, m⟩)
    · exact ⟨_, .head _, first⟩
    · have ⟨a, m, p⟩ := ih b m
      exact ⟨a, .tail _ m, p⟩

theorem Each.mem_left {P : α → β → InstrState → Prop} {as bs} (e : Each P y as bs) :
    ∀ a ∈ as, ∃ b ∈ bs, P a b y := by
  induction e with
  | nil => nofun
  | cons first _ ih =>
    rintro b (_ | ⟨_, m⟩)
    · exact ⟨_, .head _, first⟩
    · have ⟨a, m, p⟩ := ih b m
      exact ⟨a, .tail _ m, p⟩

theorem Each.eq_map {v : α → β} {as : List α} {bs : List β}
    (e : Each (fun a b _ => b = v a) y as bs) : bs = as.map v := by
  induction e with
  | nil => rfl
  | cons first _ ih => rw [first, ih]; rfl

theorem Each.mono {P Q : α → β → InstrState → Prop} {z : InstrState} {as bs} (e : Each P y as bs)
    (k : ∀ a b, P a b y → Q a b z) : Each Q z as bs := by
  induction e with
  | nil => exact .nil
  | cons first _ ih => exact .cons (k _ _ first) ih

theorem Par.mapM {P : α → β → InstrState → Prop} {t : α → Prog β} {as : List α}
    (p : ∀ a ∈ as, ∀ y, G.Leads x y → Par s G (P a) (t a) y) :
    Par s G (fun bs y => Each P y as bs) (Prog.mapM t as) x := by
  induction as generalizing x with
  | nil => exact fun _ _ => .nil
  | cons a as ih =>
    refine .bind' (((p a (.head _) _ (.refl _)).frame (R := fun y => G.Leads x y)
      fun _ l => l).mono fun b y ok => .bind' ?_)
    refine ((ih fun c m z l => p c (.tail _ m) z (ok.2.trans l)).frame
      (R := fun z => ∀ z', G.Leads z z' → P a b z') fun z l z' l' => ok.1 _ (l.trans l')).mono ?_
    exact fun bs z ok z' l => .cons (ok.2 _ l) (ok.1 _ l)

theorem Par.interleaveAll {P : α → β → InstrState → Prop} {t : α → Prog β} {as : List α}
    (p : ∀ a ∈ as, Par s G (P a) (t a) x) :
    Par s G (fun bs y => Each P y as bs) (Prog.interleaveAll (as.map t)) x := by
  induction as with
  | nil => exact fun _ _ => .nil
  | cons a as ih =>
    refine .bind' ?_
    refine ((Par.interleave (p a (.head _)) (ih fun c m => p c (.tail _ m))).frame
      (R := fun _ => True) fun _ _ => trivial).mono ?_
    exact fun b y ok z l => .cons (ok.1 z l).1 (ok.1 z l).2

theorem mapM_id {t : α → Prog β} {as : List α} :
    Prog.mapM (fun t => t) (as.map t) = Prog.mapM t as := by
  induction as with
  | nil => rfl
  | cons a as ih => simp only [List.map_cons, Prog.mapM, ih]

theorem Par.reorders {Q : Bool → InstrState → Prop} {d : Choice} {xs : List α}
    (k : ∀ b y, G.Leads x y → Q b y) : Par s G Q (Prog.reorders d xs) x := by
  unfold Prog.reorders
  split
  · exact k false
  · exact .shows k

theorem Par.parAll {P : α → β → InstrState → Prop} {t : α → Prog β} {as : List α} {d : Choice}
    (p : ∀ a ∈ as, ∀ y, G.Leads x y → Par s G (P a) (t a) y) :
    Par s G (fun bs y => Each P y as bs) (Prog.parAll d (as.map t)) x := by
  refine .bind' (.reorders fun b y l => ?_)
  cases b
  · show Par s G _ (Prog.mapM (fun t => t) _) y
    rw [mapM_id]
    exact .mapM fun a m z l' => p a m z (l.trans l')
  · exact .interleaveAll fun a m => p a m y l

theorem Par.forM {t : α → Prog Unit} {as : List α} {P : α → InstrState → Prop}
    (p : ∀ a ∈ as, ∀ y, G.Leads x y → Par s G (fun _ => P a) (t a) y) :
    Par s G (fun _ y => ∀ a ∈ as, P a y) (Prog.forM t as) x := by
  induction as generalizing x with
  | nil => exact fun _ _ => nofun
  | cons a as ih =>
    refine .bind' (((p a (.head _) _ (.refl _)).frame (R := fun y => G.Leads x y)
      fun _ l => l).mono fun b y ok => ?_)
    refine ((ih fun c m z l => p c (.tail _ m) z (ok.2.trans l)).frame
      (R := fun z => P a z) fun z l => ok.1 _ l).mono ?_
    exact fun bs z ok => List.forall_mem_cons.2 ⟨ok.2, ok.1 _ (.refl _)⟩

/-- An order keeps the elements. -/
theorem Par.reorder {passes : α → α → Bool} {as : List α} :
    Par s G (fun bs _ => ∀ a, a ∈ bs ↔ a ∈ as) (Prog.reorder passes as) x := by
  induction as with
  | nil => exact fun _ _ _ => .rfl
  | cons a as ih =>
    refine .bind' (ih.mono fun later y same => .bind' (.anyUpTo fun i z _ _ v _ b => ?_))
    rw [List.mem_cons, ← same b]
    conv => rhs; rw [← List.take_append_drop i later]
    simp only [List.mem_append, List.mem_cons]
    grind

theorem Par.shuffle {d : Choice} {as : List α} :
    Par s G (fun bs _ => ∀ a, a ∈ bs ↔ a ∈ as) (Prog.shuffle d as) x := by
  refine .bind' (.reorders fun b y l => ?_)
  cases b
  · exact fun _ _ _ => .rfl
  · exact .reorder

end Kernels
