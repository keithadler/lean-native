module

public import Kernels.Locate

/-! Loads and stores of any size up to a page at any address, torn into any pieces the model
permits, in any order, each translated together or just before its access. -/

@[expose] public section
namespace Kernels
open X86 X86.User X86.User.WpEnv
variable {α β : Type} {s : WpEnv} {G : Target} {x : InstrState} {space : AddressSpace}
  {kind : AccessKind} {l n size : Nat} {la : U64}

/-! ## Cutting -/

/-- Each element is about a block of bytes, and the blocks cover all `size` bytes. -/
structure Blocks (size : Nat) (P : (offset length : Nat) → α → Prop) (as : List α) : Prop where
  each : ∀ a ∈ as, ∃ o m, o + m ≤ size ∧ 0 < m ∧ P o m a
  all : ∀ k, k < size → ∃ a ∈ as, ∃ o m, o ≤ k ∧ k < o + m ∧ o + m ≤ size ∧ 0 < m ∧ P o m a

theorem Blocks.same {P} {as bs : List α} (b : Blocks size P as) (e : ∀ a, a ∈ bs ↔ a ∈ as) :
    Blocks size P bs :=
  ⟨fun a m => b.each a ((e a).1 m), fun k lt => have ⟨a, m, r⟩ := b.all k lt; ⟨a, (e a).2 m, r⟩⟩

theorem Blocks.map {P} {Q : Nat → Nat → β → Prop} {as : List α} {t : α → β}
    (b : Blocks size P as) (k : ∀ o m a, o + m ≤ size → 0 < m → P o m a → Q o m (t a)) :
    Blocks size Q (as.map t) where
  each c m := by
    have ⟨a, m, e⟩ := List.mem_map.1 m
    have ⟨o, w, le, pos, p⟩ := b.each a m
    exact ⟨o, w, le, pos, e ▸ k _ _ _ le pos p⟩
  all j lt := by
    have ⟨a, m, o, w, lo, hi, le, pos, p⟩ := b.all j lt
    exact ⟨_, List.mem_map_of_mem m, o, w, lo, hi, le, pos, k _ _ _ le pos p⟩

theorem Blocks.results {P : Nat → Nat → α → Prop} {Q : Nat → Nat → β → Prop}
    {R : α → β → InstrState → Prop} {as : List α} {bs : List β}
    (b : Blocks size P as) (e : Each R x as bs)
    (k : ∀ o m a c, o + m ≤ size → P o m a → R a c x → Q o m c) : Blocks size Q bs where
  each c m := by
    have ⟨a, m, r⟩ := e.mem_right c m
    have ⟨o, w, le, pos, p⟩ := b.each a m
    exact ⟨o, w, le, pos, k _ _ _ _ le p r⟩
  all j lt := by
    have ⟨a, m, o, w, lo, hi, le, pos, p⟩ := b.all j lt
    have ⟨c, m, r⟩ := e.mem_left a m
    exact ⟨c, m, o, w, lo, hi, le, pos, k _ _ _ _ le p r⟩

/-- Groups that follow each other from number `k` on and make up `xs`. -/
inductive Chain : Nat → List α → List (Nat × List α) → Prop
  | nil {k} : Chain k [] []
  | cons {k a g xs gs} (rest : Chain (k + (g.length + 1)) xs gs) :
      Chain k (a :: g ++ xs) ((k, a :: g) :: gs)

theorem groups_chain {starts : Nat → Bool} {xs : List α} {k : Nat} :
    Chain k xs (Physical.groups starts k xs) := by
  induction xs generalizing k with
  | nil => exact .nil
  | cons a xs ih =>
    have ih := ih (k := k + 1)
    rw [Physical.groups]
    generalize Physical.groups starts (k + 1) xs = gs at ih
    cases ih with
    | nil => exact Chain.cons (g := []) (xs := []) (gs := []) .nil
    | @cons _ b g ys gs rest =>
      rw [Physical.join]
      split
      · exact .cons (g := []) (.cons rest)
      · refine .cons (g := b :: g) ?_
        rw [List.length_cons, Nat.add_comm _ 1, ← Nat.add_assoc]; exact rest

theorem Chain.blocks {xs ys : List α} {k : Nat} {gs} (c : Chain k ys gs) (e : ys = xs.drop k)
    (le : k ≤ xs.length) :
    (∀ g ∈ gs, ∃ o m, o + m ≤ xs.length ∧ 0 < m ∧ g = (o, (xs.drop o).take m) ∧ g.2.length = m) ∧
    ∀ j, k ≤ j → j < xs.length → ∃ g ∈ gs, ∃ o m, o ≤ j ∧ j < o + m ∧ o + m ≤ xs.length ∧
      0 < m ∧ g = (o, (xs.drop o).take m) ∧ g.2.length = m := by
  induction c with
  | nil =>
    have := congrArg List.length e
    simp only [List.length_nil, List.length_drop] at this
    exact ⟨nofun, fun j _ _ => by omega⟩
  | @cons k a g ys gs rest ih =>
    have len := congrArg List.length e
    simp only [List.length_append, List.length_cons, List.length_drop] at len
    have ih := ih (by rw [← List.drop_drop, ← e]; simp) (by omega)
    have here : (k, a :: g) = (k, (xs.drop k).take (g.length + 1)) := by rw [← e]; simp
    refine ⟨List.forall_mem_cons.2 ⟨⟨k, g.length + 1, by omega, by omega, here, rfl⟩, ih.1⟩, ?_⟩
    intro j lo hi
    by_cases lt : j < k + (g.length + 1)
    · exact ⟨_, .head _, k, g.length + 1, lo, lt, by omega, by omega, here, rfl⟩
    · have ⟨h, m, r⟩ := ih.2 j (by omega) hi
      exact ⟨h, .tail _ m, r⟩

theorem groups_blocks {starts : Nat → Bool} {xs : List α} :
    Blocks xs.length (fun o m g => g = (o, (xs.drop o).take m) ∧ g.2.length = m)
      (Physical.groups starts 0 xs) :=
  have b := (groups_chain (starts := starts) (xs := xs) (k := 0)).blocks (xs := xs) rfl (Nat.zero_le _)
  ⟨b.1, fun j => b.2 j (Nat.zero_le _)⟩

/-- The piece of an access at `l` that has the bytes from `o` on. -/
def IsPiece (space : AddressSpace) (kind : AccessKind) (l o m : Nat) (p : Piece) : Prop :=
  p = ⟨o, space.loc kind (l + o) m⟩

theorem cut_blocks (mapped : Mapped space kind l size) (starts : Nat → Bool) :
    Blocks size (IsPiece space kind l) (Physical.cut starts ⟨0, space.loc kind l size⟩) := by
  have b := groups_blocks (starts := fun k => starts (k - 0)) (xs := space.loc kind l size)
  rw [mapped.length] at b
  refine b.map fun o m g le _ e => ?_
  obtain ⟨rfl, _⟩ := e
  show Piece.mk _ _ = _
  congr 1
  obtain ⟨r, rfl⟩ : ∃ r, size = o + (m + r) := ⟨size - o - m, by omega⟩
  have h₁ := (mapped.take (m := o) (by omega)).length
  have h₂ := (mapped.part (o := o) (m := m) (by omega)).length
  rw [loc_append, loc_append, List.drop_left' h₁, List.take_left' h₂]

/-! ## The pieces of an access -/

theorem Par.tears {cpu : CpuModel} {atomicity : Atomicity} {start : Nat}
    {Q : Bool → InstrState → Prop} (k : ∀ b y, G.Leads x y → Q b y) :
    Par s G Q (Physical.tears cpu atomicity start size) x := by
  unfold Physical.tears
  split
  · exact k false
  · exact .shows k

theorem Par.words {d : Choice} {skew : Nat} : Par s G (fun _ _ => True) (Physical.words d skew) x :=
  .bind' (.shows fun _ _ _ _ _ => trivial)

theorem Par.grain {atomicity : Atomicity} {isStore : Bool} {skew : Nat} :
    Par s G (fun _ _ => True) (Physical.grain atomicity isStore skew size) x := by
  have fine : ∀ y, Par s G (fun _ _ => True) (Physical.fineGrain atomicity skew size) y := by
    intro y
    unfold Physical.fineGrain
    split
    · exact fun _ _ => trivial
    · exact .bind' (.anyUpTo fun _ _ _ _ _ _ => trivial)
    · exact .words
    · exact .bind' (Par.words.mono fun _ _ _ _ _ => trivial)
  have rest : ∀ (b : Bool) (y : InstrState), Par s G (fun (_ : Nat → Bool) _ => True) (if b then
      Physical.fineGrain atomicity skew size else do
        let middle ← Prog.showsIf .storeTearsMidLine isStore
        Pure.pure fun k => (skew + k) % (if middle then lineBytes / 2 else lineBytes) == 0 : Prog (Nat → Bool)) y := by
    intro b y
    cases b
    · exact .bind' (.showsIf fun _ _ _ _ _ _ => trivial)
    · exact fine y
  unfold Physical.grain
  dsimp only
  split
  · exact .bind' (.shows fun b y _ => rest b y)
  · exact .bind' fun y _ => rest true y

theorem Par.arrange {atomicity : Atomicity} {isStore : Bool} {as : List α} :
    Par s G (fun bs _ => ∀ a, a ∈ bs ↔ a ∈ as) (Physical.arrange atomicity isStore as) x := by
  unfold Physical.arrange
  split
  · exact .shuffle
  · exact .reorder

/-- A computation that finds one piece, whenever it is run. -/
def Finds (s : WpEnv) (G : Target) (saved : Regs) (kind : AccessKind) (l o m : Nat)
    (t : Prog Piece) : Prop :=
  ∀ y : InstrState, y.saved = saved → Par s G (fun p _ => IsPiece s.space kind l o m p) t y

theorem Par.linearPieces {cpu : CpuModel} {atomicity : Atomicity} {isStore : Bool}
    {d : Choice} (plain : Plain x.saved.user) (low : la.toNat + size ≤ 2 ^ 47)
    (mapped : Mapped s.space kind la.toNat size) (some : 0 < size) (short : size ≤ pageBytes) :
    Par s G (fun ts _ => Blocks size (Finds s G x.saved kind la.toNat) ts)
      (Physical.linearPieces cpu atomicity isStore d (user kind) la size) x := by
  have whole : Finds s G x.saved kind la.toNat 0 size (do
      return ⟨0, ← Physical.locate la size (user kind)⟩) := fun y e =>
    .bind' ((Par.locate (e ▸ plain) low mapped some short).mono fun loc _ e _ _ => by rw [e]; rfl)
  refine .then (P := fun _ _ => True) (.tears fun _ _ _ => trivial) fun b y l _ => ?_
  cases b
  · refine fun z _ => ⟨fun t m => ?_, fun k lt => ?_⟩
    · cases List.mem_singleton.1 m
      exact ⟨0, size, by omega, some, whole⟩
    · exact ⟨_, .head _, 0, size, by omega, by omega, by omega, some, whole⟩
  refine .then (P := fun _ _ => True) (.showsIf fun _ _ _ _ => trivial) fun late y' l' _ => ?_
  refine .then (P := fun _ _ => True) .grain fun each z l'' _ => ?_
  have same := l''.saved.trans (l'.saved.trans l.saved)
  cases late
  · refine .then (P := fun p _ => IsPiece s.space kind la.toNat 0 size p) (whole z same)
      fun p v _ e => ?_
    obtain rfl : p = _ := e
    refine Par.arrange.mono fun ts _ e => Blocks.same ?_ e
    exact (cut_blocks mapped each).map fun o m p _ _ e y _ _ _ => e
  · have rest : ∀ v, G.Leads x v → Par s G (fun ts _ =>
        Blocks size (Finds s G x.saved kind la.toNat) ts) (Physical.arrange atomicity isStore
          ((Physical.groups each 0 (List.range size)).map (Physical.locateGroup (user kind) la)))
          v := by
      intro v _
      refine Par.arrange.mono fun ts _ e => Blocks.same ?_ e
      have b := groups_blocks (starts := each) (xs := List.range size)
      rw [List.length_range] at b
      refine b.map fun o m g le pos e y e' => ?_
      obtain ⟨g₁, g₂⟩ := g
      obtain ⟨e₁, len⟩ := e
      cases e₁
      have at_ : (la + Bits.ofNat 64 o).toNat = la.toNat + o := toNat_add (by omega)
      simp only at len
      rw [Physical.locateGroup]
      simp only [len]
      refine .bind' ((Par.locate (e' ▸ plain) (by omega) (by rw [at_]; exact mapped.part le) pos
        (by omega)).mono fun loc _ e _ _ => ?_)
      rw [e, at_]; rfl
    refine .then (P := fun _ _ => True) (.shows fun _ _ _ => trivial) fun b v l₃ _ => ?_
    have l₄ := (((l.trans l').trans l'').trans l₃)
    cases b
    · refine .then (P := fun _ _ => True) ((Par.locate (l₄.saved ▸ plain) low mapped some
        short).mono fun _ _ _ => trivial) fun _ w l₅ _ => rest w (l₄.trans l₅)
    · exact .bind' fun w l₅ => rest w (l₄.trans l₅)

/-! ## Loads -/

theorem size_toBytes (v : Bits n) : v.toBytes.length = n / 8 := by simp [Bits.toBytes]

theorem testBit_digits (bs : List Byte) (i : Nat) :
    (bs.foldr (fun (b : Byte) v => b.toNat + 2 ^ 8 * v) 0).testBit i =
      (bs.getD (i / 8) 0#8).getLsbD (i % 8) := by
  induction bs generalizing i with
  | nil => simp
  | cons b bs ih =>
    rw [List.foldr_cons, Nat.add_comm, Nat.testBit_two_pow_mul_add _ b.isLt]
    split
    · next lt => rw [Nat.div_eq_of_lt lt, Nat.mod_eq_of_lt lt]; rfl
    · next ge =>
      rw [ih, show i / 8 = (i - 8) / 8 + 1 by omega, show (i - 8) % 8 = i % 8 by omega]; rfl

theorem getLsbD_ofBytes (bs : List Byte) (i : Nat) : (Bits.ofBytes n bs).getLsbD i =
    (decide (i < n) && (bs.getD (i / 8) 0#8).getLsbD (i % 8)) := by
  rw [← testBit_digits]; exact BitVec.getLsbD_ofNat ..

theorem getLsbD_lane (v : Bits n) (w k i : Nat) :
    (v.lane w k).getLsbD i = (decide (i < w) && v.getLsbD (w * k + i)) := by
  simp [Bits.lane, Bits.slice, Bits.zext]

theorem getD_toBytes (v : Bits n) {k : Nat} (lt : k < n / 8) :
    v.toBytes.getD k 0#8 = v.lane 8 k := by
  simp [Bits.toBytes, List.getD_eq_getElem?_getD, lt]

/-- `c` has the bits of `v` in these bytes, and no others. -/
def IsPart (v : Bits n) (o m : Nat) (c : Bits n) : Prop :=
  ∀ i, i < n → c.getLsbD i = (decide (8 * o ≤ i ∧ i < 8 * (o + m)) && v.getLsbD i)

theorem fold_getLsbD (cs : List (Bits n)) (a : Bits n) (i : Nat) :
    (cs.foldl (· ||| ·) a).getLsbD i = (a.getLsbD i || cs.any (·.getLsbD i)) := by
  induction cs generalizing a with
  | nil => simp
  | cons c cs ih => simp [ih, Bool.or_assoc]

theorem Blocks.fold {v : Bits n} {cs : List (Bits n)} (whole : n % 8 = 0)
    (b : Blocks (n / 8) (IsPart v) cs) : cs.foldl (· ||| ·) 0#n = v := by
  refine BitVec.eq_of_getLsbD_eq fun i lt => ?_
  rw [fold_getLsbD, BitVec.getLsbD_zero, Bool.false_or, Bool.eq_iff_iff, List.any_eq_true]
  constructor
  · rintro ⟨c, m, on⟩
    have ⟨o, w, _, _, p⟩ := b.each c m
    rw [p i lt] at on
    exact (Bool.and_eq_true_iff.1 on).2
  · intro on
    have ⟨c, m, o, w, _, _, _, _, p⟩ := b.all (i / 8) (by omega)
    exact ⟨c, m, by rw [p i lt, on, Bool.and_true]; exact decide_eq_true (by omega)⟩

theorem part_of_bytes {v : Bits n} {o m : Nat} (le : o + m ≤ n / 8) {w : Nat} (hw : w = 8 * m) :
    IsPart v o m (Bits.zext n (Bits.ofBytes w ((v.toBytes.drop o).take m)) <<< (8 * o)) := by
  intro i lt
  subst hw
  rw [BitVec.getLsbD_shiftLeft, Bits.zext, BitVec.getLsbD_setWidth, getLsbD_ofBytes]
  by_cases lo : 8 * o ≤ i
  · by_cases hi : i < 8 * (o + m)
    · have e : ((v.toBytes.drop o).take m).getD ((i - 8 * o) / 8) 0#8 = v.lane 8 (i / 8) := by
        rw [← getD_toBytes v (by omega)]
        simp only [List.getD_eq_getElem?_getD]
        rw [List.getElem?_take_of_lt (by omega), List.getElem?_drop]
        congr 2; omega
      rw [e, getLsbD_lane]
      have : 8 * (i / 8) + (i - 8 * o) % 8 = i := by omega
      rw [this]
      simp [lo, hi, lt, show i - 8 * o < n by omega, show i - 8 * o < 8 * m by omega,
        show (i - 8 * o) % 8 < 8 by omega, show ¬ i < 8 * o by omega]
    · simp [hi, show ¬ i - 8 * o < 8 * m by omega]
  · simp [lo, show i < 8 * o by omega]

/-- A load of bytes that nobody else writes gives them, however it is torn. -/
theorem Par.loadLinear {cpu : CpuModel} {atomicity : Atomicity} {v : Bits n}
    (plain : Plain x.saved.user) (low : la.toNat + n / 8 ≤ 2 ^ 47)
    (bytes : PointsTo s.space s.footprint x.mem .read la.toNat v.toBytes)
    (whole : n % 8 = 0) (some : 0 < n) (short : n / 8 ≤ pageBytes) :
    Par s .none (fun a _ => a = v) (Physical.loadLinear cpu atomicity (user .read) la n) x := by
  have mapped := Kernels.PointsTo.mapped bytes
  rw [size_toBytes] at mapped
  refine .then (Par.linearPieces plain low mapped (by omega) short) fun ts y l b => ?_
  have load : ∀ o m t, o + m ≤ n / 8 → Finds s .none x.saved .read la.toNat o m t →
      ∀ z, Target.none.Leads y z →
      Par s .none (fun c _ => IsPart v o m c) (do Physical.loadPiece n (← t)) z := by
    intro o m t le finds z l'
    refine .then (finds z (l'.saved.trans l.saved)) fun p u l'' e => ?_
    obtain rfl : p = _ := e
    have mem : u.mem = x.mem := ((l.trans l').trans l'').mem.eq
    have part : PointsTo s.space s.footprint x.mem .read (la.toNat + o)
        ((v.toBytes.drop o).take m) := (bytes.drop o).take m
    have len : ((v.toBytes.drop o).take m).length = m := by simp [size_toBytes]; omega
    refine .bind' fun r k => ⟨trivial, .inl ⟨?_, fun seen same => ⟨.refl _, fun _ _ _ _ => ?_⟩⟩⟩
    · exact permits_loc
    · have same : s.footprint.Same x.mem seen := by rw [← mem, ← k.mem.eq]; exact same
      have values := part.seen same
      rw [len] at values
      show IsPart v o m (Bits.zext n (Bits.ofBytes (8 * (s.space.loc .read (la.toNat + o) m).length)
        (List.map seen.get _)) <<< (8 * o))
      rw [values]
      exact part_of_bytes le (by rw [(mapped.part le).length])
  refine .bind' ((Par.mapM (P := fun t c _ => ∀ o m, o + m ≤ n / 8 →
    Finds s .none x.saved .read la.toNat o m t → IsPart v o m c) fun t mem z l' => ?_).mono
    fun cs z e _ _ => (b.results e fun o m t c le f k => k o m le f).fold whole)
  have ⟨o, m, le, _, k⟩ := b.each t mem
  have : Nonempty {w : Nat × Nat // w.1 + w.2 ≤ n / 8 ∧ Finds s .none x.saved .read la.toNat
    w.1 w.2 t} := ⟨⟨(o, m), le, k⟩⟩
  exact (Par.all fun w : {w : Nat × Nat // w.1 + w.2 ≤ n / 8 ∧ Finds s .none x.saved .read
    la.toNat w.1 w.2 t} => load w.1.1 w.1.2 t w.2.1 w.2.2 z l').mono
      fun c _ all o m le k => all ⟨(o, m), le, k⟩

/-! ## Stores -/

theorem written_values {T : Contents} {bytes : Bytes} {a : PAddr} {b : Byte}
    (e : ∀ w ∈ bytes, w.2 = T.get w.1) :
    byteAfter a b bytes = if a ∈ bytes.loc then T.get a else b := by
  induction bytes generalizing b with
  | nil => rfl
  | cons w bytes ih =>
    have ⟨here, rest⟩ := List.forall_mem_cons.1 e
    rw [written_cons, ih rest]
    simp only [Bytes.loc, List.map_cons, List.mem_cons] at *
    grind

/-- The target gives these bytes to these addresses. -/
def Target.Takes (G : Target) (space : AddressSpace) (l : Nat) (bytes : List Byte) : Prop :=
  ∀ k, k < bytes.length → ∀ a, space.lookup .write (l + k) = some a →
    G.dom a ∧ G.to.get a = bytes.getD k 0#8

/-- These bytes are as the target has them. -/
def Target.Done (G : Target) (space : AddressSpace) (l n : Nat) (m : Contents) : Prop :=
  ∀ k, k < n → ∀ a, space.lookup .write (l + k) = some a → m.get a = G.to.get a

theorem Target.Done.later {m m' : Contents} (d : G.Done space l n m) (p : G.Part m m') :
    G.Done space l n m' := fun k lt a found =>
  (p a).elim (fun e => e.trans (d k lt a found)) fun e => e.2

theorem place_getD {loc : Loc} {w : Nat} {v : Bits w} {e : PAddr × Byte} (mem : e ∈ loc.place v) :
    ∃ k, loc[k]? = some e.1 ∧ e.2 = v.lane 8 k := by
  have ⟨p, m, e⟩ := List.mem_map.1 mem
  have := List.mem_zipIdx_iff_getElem?.1 m
  exact ⟨p.2, e ▸ this, e ▸ rfl⟩

theorem lane_shift {w : Nat} (v : Bits w) (o k : Nat) :
    Bits.lane (v >>> (8 * o) : Bits w) 8 k = v.lane 8 (o + k) := by
  refine BitVec.eq_of_getLsbD_eq fun i lt => ?_
  rw [getLsbD_lane, getLsbD_lane, BitVec.getLsbD_ushiftRight]
  congr 2; omega

/-- One piece of a store. -/
theorem Par.storePiece {kind : StoreKind} {v : Bits n} {o m : Nat} (le : o + m ≤ n / 8)
    (mapped : Mapped s.space .write l (n / 8))
    (room : s.footprint.Writes (s.space.loc .write l (n / 8)))
    (takes : G.Takes s.space l v.toBytes) :
    Par s G (fun _ y => G.Done s.space (l + o) m y.mem)
      (Physical.storePiece kind v ⟨o, s.space.loc .write (l + o) m⟩) x := by
  have part := mapped.part le
  have place : ∀ e ∈ (s.space.loc .write (l + o) m).place (v >>> (8 * o)),
      G.dom e.1 ∧ e.2 = G.to.get e.1 := by
    intro e mem
    have ⟨k, at_, val⟩ := place_getD mem
    have lt : k < m := by
      have ⟨lt, _⟩ := List.getElem?_eq_some_iff.1 at_
      rw [part.length] at lt; exact lt
    rw [part.getElem? lt, Nat.add_assoc] at at_
    have ⟨inside, value⟩ := takes (o + k) (by rw [size_toBytes]; omega) _ at_
    exact ⟨inside, by rw [val, value, lane_shift, getD_toBytes v (by omega)]⟩
  have after (b a) := written_values (a := a) (b := b) fun e mem => (place e mem).2
  rw [Loc.place_loc] at after
  refine fun y _ => ⟨by rw [Req.Modelled, Loc.place_loc]; exact permits_loc, ⟨?_, ⟨⟨rfl, id, fun a => ?_⟩, fun z l' => ?_⟩⟩⟩
  · rw [Loc.place_loc]
    intro a inside
    have ⟨k, lt, found⟩ := AddressSpace.mem_loc inside
    refine room a ?_
    rw [Nat.add_assoc, ← mapped.getElem? (by omega)] at found
    exact List.mem_of_getElem? found
  · show Table.get (Contents.write _ _) a = _ ∨ _ ∧ Table.get (Contents.write _ _) a = _
    rw [Contents.get_write, after]
    split
    · next inside =>
      refine .inr ⟨?_, rfl⟩
      rw [← Loc.place_loc (s.space.loc .write (l + o) m) (v >>> (8 * o))] at inside
      have ⟨e, mem, eq⟩ := List.mem_map.1 inside
      exact eq ▸ (place e mem).1
    · exact .inl rfl
  · refine Target.Done.later (fun k lt a found => ?_) l'.mem
    show Table.get (Contents.write _ _) a = _
    rw [Contents.get_write, after, ite_eq_left]
    rw [← part.getElem? lt] at found
    exact List.mem_of_getElem? found

/-- A store writes all its bytes, and nothing but its bytes at any time. -/
theorem Par.storeLinear {cpu : CpuModel} {atomicity : Atomicity} {kind : StoreKind} {v : Bits n}
    (plain : Plain x.saved.user) (low : la.toNat + n / 8 ≤ 2 ^ 47)
    (mapped : Mapped s.space .write la.toNat (n / 8))
    (room : s.footprint.Writes (s.space.loc .write la.toNat (n / 8)))
    (takes : G.Takes s.space la.toNat v.toBytes) (some : 0 < n / 8) (short : n / 8 ≤ pageBytes) :
    Par s G (fun _ y => G.Done s.space la.toNat (n / 8) y.mem)
      (Physical.storeLinear cpu atomicity kind (user .write) la v) x := by
  refine .then (Par.linearPieces plain low mapped some short) fun ts y l b => ?_
  refine .then (P := fun us _ => ∀ t, t ∈ us ↔ t ∈ ts) ?_ fun us y' l' same => ?_
  · refine .bind' (.showsIf fun twice _ _ _ => ?_)
    cases twice
    · exact fun _ _ _ => .rfl
    · exact fun _ _ _ => by simp
  have b := b.same same
  refine (Par.forM (P := fun t y => ∀ o m, o + m ≤ n / 8 →
    Finds s G x.saved .write la.toNat o m t → G.Done s.space (la.toNat + o) m y.mem)
    fun t mem z l'' => ?_).mono fun _ z all k lt a found => ?_
  · have ⟨o, m, le, _, k⟩ := b.each t mem
    have : Nonempty {w : Nat × Nat // w.1 + w.2 ≤ n / 8 ∧ Finds s G x.saved .write la.toNat
      w.1 w.2 t} := ⟨⟨(o, m), le, k⟩⟩
    refine (Par.all fun w : {w : Nat × Nat // w.1 + w.2 ≤ n / 8 ∧ Finds s G x.saved .write
      la.toNat w.1 w.2 t} => (?_ : Par s G (fun _ y => G.Done s.space (la.toNat + w.1.1) w.1.2 y.mem) _ z)).mono
        fun c _ all o m le k => all ⟨(o, m), le, k⟩
    refine .then (w.2.2 z ((l.trans l').trans l'').saved) fun p u _ e => ?_
    obtain rfl : p = _ := e
    exact .storePiece w.2.1 mapped room takes
  · have ⟨t, mem, o, m, lo, hi, le, _, k'⟩ := b.all k lt
    refine all t mem o m le k' (k - o) (by omega) a ?_
    rw [← found]; congr 1; omega

end Kernels
