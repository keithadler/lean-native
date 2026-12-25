module

public import Kernels.Access
public import X86Demo.ProofInfra.Proofs.Holds

/-! Vector operands in memory: 16, 32 and 64 bytes at any alignment. The model may split one into
two halves whose accesses interleave, tear each half, and fault between them. -/

@[expose] public section
namespace Kernels
open X86 X86.User X86.User.WpEnv X86.Sem X86.Insn
variable {α β : Type} {s : WpEnv} {G : Target} {x y : InstrState} {r : Regs}

/-! ## `Par` in the monad of instructions, for what leaves the working registers alone -/

def SPar (s : WpEnv) (G : Target) (r : Regs) (Q : α → InstrState → Prop) (m : Sem α)
    (x : InstrState) : Prop :=
  Par s G (fun p y => p.2 = r ∧ Q p.1 y) (m s.env r) x

theorem SPar.then {P : α → InstrState → Prop} {Q : β → InstrState → Prop} {m : Sem α}
    {g : α → Sem β} (p : SPar s G r P m x)
    (k : ∀ a y, G.Leads x y → P a y → SPar s G r Q (g a) y) : SPar s G r Q (m >>= g) x :=
  Par.then (g := fun p => g p.1 s.env p.2) p fun ⟨_, _⟩ _ l ⟨e, h⟩ => e ▸ k _ _ l h

/-- As `then`, for a result that the other part cannot spoil. -/
theorem SPar.then' {P : α → InstrState → Prop} {Q : β → InstrState → Prop} {m : Sem α}
    {g : α → Sem β} (p : SPar s G r P m x)
    (k : ∀ a y, G.Leads x y → (∀ z, G.Leads y z → P a z) → SPar s G r Q (g a) y) :
    SPar s G r Q (m >>= g) x :=
  Par.bind' ((p.frame (R := G.Leads x) fun _ l => l).mono fun ⟨a, _⟩ y ok =>
    (ok.1 _ (.refl _)).1 ▸ k a y ok.2 fun z l => (ok.1 z l).2)

theorem SPar.done {Q : α → InstrState → Prop} {m : Sem α} {a} (e : m s.env r = .ret (a, r))
    (k : ∀ y, G.Leads x y → Q a y) : SPar s G r Q m x := by
  rw [SPar, e]
  exact fun y l => ⟨rfl, k y l⟩

theorem SPar.mono {P Q : α → InstrState → Prop} {m : Sem α} (p : SPar s G r P m x)
    (k : ∀ a y, P a y → Q a y) : SPar s G r Q m x := Par.mono p fun _ _ => .imp_right (k _ _)

theorem SPar.after {Q : α → InstrState → Prop} {m : Sem α} (p : SPar s G r Q m x)
    (l : G.Leads x y) : SPar s G r Q m y := Par.after p l

theorem SPar.pure {Q : α → InstrState → Prop} {a : α} (k : ∀ y, G.Leads x y → Q a y) :
    SPar s G r Q (Pure.pure a) x := .done rfl k

theorem SPar.lift {Q : α → InstrState → Prop} {t : Prog α} (p : Par s G Q t x) :
    SPar s G r Q (Sem.lift t) x :=
  .bind ((p.frame (R := fun _ => True) fun _ _ => trivial).mono fun _ _ ok z l => ⟨rfl, ok.1 z l⟩)

/-- What `detach` hands on. -/
theorem SPar.prog {Q : α → InstrState → Prop} {m : Sem α} (p : SPar s G r Q m x) :
    Par s G Q ((m s.env r).bind fun p => .ret p.1) x :=
  .bind ((p.frame (R := fun _ => True) fun _ _ => trivial).mono fun _ _ ok z l => (ok.1 z l).2)

theorem SPar.attempt {Q : α → InstrState → Prop} {m : Sem α} (p : SPar s G r Q m x) :
    SPar s G r (fun a y => match a with | .inr a => Q a y | .inl e => Faulted s e y)
      (Sem.attempt m) x :=
  .then (P := fun t _ => t = (m s.env r).bind fun p => .ret p.1) (.done rfl fun _ _ => rfl)
    fun _ _ l e => e ▸ .lift (p.prog.after l).attempt

theorem SPar.raise {Q : α → InstrState → Prop} {e : Exception} (p : Faulted s e x) :
    SPar s G r Q (Sem.raise e) x :=
  fun _ l => ⟨l.delayed p.1, p.2⟩

theorem SPar.shows {Q : Bool → InstrState → Prop} {d : Choice} (k : ∀ b y, G.Leads x y → Q b y) :
    SPar s G r Q (Sem.shows d) x := .lift (.shows k)

theorem SPar.showsIf {Q : Bool → InstrState → Prop} {d : Choice} {c : Bool}
    (k : ∀ b y, (b = true → c = true) → G.Leads x y → Q b y) :
    SPar s G r Q (Sem.showsIf d c) x := by
  cases c
  · exact .pure fun y l => k false y nofun l
  · exact .shows fun b y l => k b y (fun _ => rfl) l

variable {P : α → InstrState → Prop} {Q : β → InstrState → Prop} {m : Sem α} {n : Sem β}
  {d order : Choice}

theorem SPar.parUnder (p : SPar s G r P m x) (q : SPar s G r Q n x) :
    SPar s G r (fun a y => P a.1 y ∧ Q a.2 y) (Sem.parUnder order m n) x :=
  .then (P := fun t _ => t = (m s.env r).bind fun p => .ret p.1) (.done rfl fun _ _ => rfl)
    fun _ _ l e => .then (P := fun t _ => t = (n s.env r).bind fun p => .ret p.1)
      (.done rfl fun _ _ => rfl) fun _ _ l' e' =>
        e ▸ e' ▸ .lift (.par (p.prog.after (l.trans l')) (q.prog.after (l.trans l')))

theorem SPar.inTurnUnder (p : SPar s G r P m x) (q : SPar s G r Q n x) :
    SPar s G r (fun a y => P a.1 y ∧ Q a.2 y) (Sem.inTurnUnder order d m n) x := by
  refine .then (.shows (Q := fun _ _ => True) fun _ _ _ => trivial) fun b y l _ => ?_
  cases b
  · refine .then' ((p.after l).parUnder (order := order) (q.after l).attempt) fun ⟨a, c⟩ z l' ok => ?_
    cases c
    · exact .raise (ok _ (.refl _)).2
    · exact .pure ok
  · exact (p.after l).parUnder (q.after l)

/-! ## Addresses -/

/-- The operand starts at `la`: 64-bit addressing through a segment with base zero. -/
structure Starts (r : Regs) (a : Address) (la : U64) : Prop where
  flat : Segmentation.longModeBase r a.seg = 0#64
  width : a.addressSize = .b64
  value : a.origin.value r + a.disp = la

theorem Starts.offset {a : Address} {la : U64} (h : Starts r a la) {env : Env} :
    effectiveAddress a env r = .ret (la, r) := by
  refine bind_done rfl ?_
  show Prog.ret (Bits.zext 64 (Bits.zext a.addressSize.bits _), r) = _
  rw [h.value, h.width]
  simp [Bits.zext]

theorem Starts.plus {a : Address} {la : U64} (h : Starts r a la) (k : Nat) :
    Starts r (a.plus k) (la + Bits.ofNat 64 k) :=
  ⟨h.flat, h.width, by rw [← h.value, BitVec.add_assoc]; rfl⟩

/-! ## One access -/

variable {a : Address} {la : U64} {w : Nat} {at_ : Atomicity} {kind : StoreKind}

theorem SPar.readWide {v : Bits w} (o : Ordinary s.config r) (plain : Plain x.saved.user)
    (starts : Starts r a la) (low : la.toNat + w / 8 ≤ 2 ^ 47)
    (bytes : PointsTo s.space s.footprint x.mem .read la.toNat v.toBytes)
    (whole : w % 8 = 0) (some : 0 < w) (short : w / 8 ≤ pageBytes) :
    SPar s .none r (fun a _ => a = v) (readWide at_ w a) x := by
  have span : Span la (w / 8) := ⟨low, by omega⟩
  refine .then (P := fun l _ => la = l) (.done starts.offset fun _ _ => rfl) ?_
  rintro _ y l rfl
  refine .then (P := fun l _ => la = l)
    (.done (o.linearAligned (.flat starts.flat span) span) fun _ _ => rfl) ?_
  rintro _ z l' rfl
  refine .then (P := fun c _ => s.env.cpu = c) (.done rfl fun _ _ => rfl) ?_
  rintro _ u l'' rfl
  refine .then (P := fun c _ => user .read = c) (.done (o.programAccess _) fun _ _ => rfl) ?_
  rintro _ v l''' rfl
  exact .lift ((Par.loadLinear plain low bytes whole some short).after
    (((l.trans l').trans l'').trans l'''))

theorem SPar.writeWide {v : Bits w} (o : Ordinary s.config r) (plain : Plain x.saved.user)
    (starts : Starts r a la) (low : la.toNat + w / 8 ≤ 2 ^ 47)
    (mapped : Mapped s.space .write la.toNat (w / 8))
    (room : s.footprint.Writes (s.space.loc .write la.toNat (w / 8)))
    (takes : G.Takes s.space la.toNat v.toBytes) (some : 0 < w / 8) (short : w / 8 ≤ pageBytes) :
    SPar s G r (fun _ y => G.Done s.space la.toNat (w / 8) y.mem) (writeWide at_ kind a v) x := by
  have span : Span la (w / 8) := ⟨low, by omega⟩
  refine .then (P := fun l _ => la = l) (.done starts.offset fun _ _ => rfl) ?_
  rintro _ y l rfl
  refine .then (P := fun l _ => la = l)
    (.done (o.linearAligned (.flat starts.flat span) span) fun _ _ => rfl) ?_
  rintro _ z l' rfl
  refine .then (P := fun c _ => s.env.cpu = c) (.done rfl fun _ _ => rfl) ?_
  rintro _ u l'' rfl
  refine .then (P := fun c _ => user .write = c) (.done (o.programAccess _) fun _ _ => rfl) ?_
  rintro _ v l''' rfl
  exact .lift ((Par.storeLinear plain low mapped room takes some short).after
    (((l.trans l').trans l'').trans l'''))

/-- The place of a scalar operand. -/
theorem SPar.locateMem {n : Nat} {ak : AccessKind} (o : Ordinary s.config r)
    (plain : Plain x.saved.user) (starts : Starts r a la) (low : la.toNat + n ≤ 2 ^ 47)
    (mapped : Mapped s.space ak la.toNat n) (some : 0 < n) (short : n ≤ pageBytes) :
    SPar s G r (fun loc _ => loc = s.space.loc ak la.toNat n) (locateMem a n ak) x := by
  have span : Span la n := ⟨low, some⟩
  refine .then (P := fun l _ => la = l) (.done starts.offset fun _ _ => rfl) ?_
  rintro _ y l rfl
  refine .then (P := fun l _ => la = l)
    (.done (o.linearAligned (.flat starts.flat span) span) fun _ _ => rfl) ?_
  rintro _ z l' rfl
  refine .then (P := fun c _ => user ak = c) (.done (o.programAccess _) fun _ _ => rfl) ?_
  rintro _ u l'' rfl
  exact .lift ((Par.locate plain low mapped some short).after
    ((l.trans l').trans l''))

/-! ## Two halves -/

theorem getLsbD_slice (v : Bits w) (o u i : Nat) :
    (v.slice o u).getLsbD i = (decide (i < u) && v.getLsbD (o + i)) := by
  simp [Bits.slice, Bits.zext, BitVec.getLsbD_ushiftRight]

theorem toBytes_slice (v : Bits w) (o m : Nat) {u : Nat} (hu : u / 8 = m) (le : o + m ≤ w / 8) :
    Bits.toBytes (v.slice (8 * o) u) = (v.toBytes.drop o).take m := by
  refine List.ext_getElem? fun k => ?_
  by_cases lt : k < m
  · rw [List.getElem?_take_of_lt lt, List.getElem?_drop]
    simp only [Bits.toBytes, List.getElem?_map, List.getElem?_range (show k < u / 8 by omega),
      List.getElem?_range (show o + k < w / 8 by omega), Option.map_some]
    congr 1
    refine BitVec.eq_of_getLsbD_eq fun i small => ?_
    rw [getLsbD_lane, getLsbD_lane, getLsbD_slice]
    have : 8 * k + i < u := by omega
    simp only [this, decide_true, Bool.true_and]
    congr 2; omega
  · rw [List.getElem?_eq_none (by rw [size_toBytes]; omega),
      List.getElem?_eq_none (by simp [size_toBytes]; omega)]

theorem halves (v : Bits w) (even : w % 16 = 0) :
    Bits.zext w (v.slice (8 * (w / 16)) (w / 2) ++ v.slice 0 (w / 2)) = v := by
  refine BitVec.eq_of_getLsbD_eq fun i small => ?_
  rw [Bits.zext, BitVec.getLsbD_setWidth, BitVec.getLsbD_append, getLsbD_slice, getLsbD_slice]
  by_cases lt : i < w / 2
  · simp [lt, small]
  · have : i - w / 2 < w / 2 := by omega
    simp only [lt, small, this, decide_true, Bool.true_and, decide_false]
    simp; congr 1; omega

/-- A vector load gives the bytes, for any alignment, tearing and order of its halves. -/
theorem SPar.loadUnmasked {v : Bits w} (o : Ordinary s.config r) (plain : Plain x.saved.user)
    (starts : Starts r a la) (low : la.toNat + w / 8 ≤ 2 ^ 47)
    (bytes : PointsTo s.space s.footprint x.mem .read la.toNat v.toBytes)
    (even : w % 16 = 0) (some : 0 < w) (short : w / 8 ≤ pageBytes) :
    SPar s .none r (fun a _ => a = v) (loadUnmasked at_ w a) x := by
  refine .then (.showsIf (Q := fun _ _ => True) fun _ _ _ _ => trivial) fun b y l _ => ?_
  cases b
  · exact (SPar.readWide o plain starts low bytes (by omega) some short).after l
  · have part (i) (le : i < 2) : SPar s .none r (fun a _ => a = v.slice (8 * (w / 16 * i)) (w / 2))
        (Insn.readWide at_ (w / 2) (a.half w i)) x := by
      have at_i : (la + Bits.ofNat 64 (w / 16 * i)).toNat = la.toNat + w / 16 * i := by
        refine toNat_add ?_
        rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;> omega
      have le : w / 16 * i + w / 16 ≤ w / 8 := by
        rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;> omega
      refine .readWide o plain (starts.plus _) (by rw [at_i]; omega) ?_ (by omega) (by omega)
        (by omega)
      rw [at_i, toBytes_slice v _ (w / 16) (by omega) le]
      exact (bytes.drop _).take _
    refine .then (((part 0 (by omega)).inTurnUnder (part 1 (by omega))).after l) fun p z _ ok => ?_
    refine .pure fun _ _ => ?_
    obtain ⟨low, high⟩ := p
    obtain ⟨rfl, rfl⟩ := ok
    simpa using halves v even

theorem lane_slice (v : Bits w) (u i : Nat) : v.lane u i = v.slice (u * i) u := rfl

theorem Target.Takes.part {space : AddressSpace} {l : Nat} {bytes : List Byte}
    (t : G.Takes space l bytes) (o m : Nat) (le : o + m ≤ bytes.length) :
    G.Takes space (l + o) ((bytes.drop o).take m) := by
  intro k lt a found
  have lt : k < m := by simp at lt; omega
  rw [Nat.add_assoc] at found
  have ⟨inside, value⟩ := t (o + k) (by omega) a found
  refine ⟨inside, value.trans ?_⟩
  simp [List.getD_eq_getElem?_getD, List.getElem?_drop, lt]

/-- Once a vector store is done its bytes are in memory. Before that, at a fault too, some are. -/
theorem SPar.storeUnmasked {v : Bits w} (o : Ordinary s.config r) (plain : Plain x.saved.user)
    (starts : Starts r a la) (low : la.toNat + w / 8 ≤ 2 ^ 47)
    (mapped : Mapped s.space .write la.toNat (w / 8))
    (room : s.footprint.Writes (s.space.loc .write la.toNat (w / 8)))
    (takes : G.Takes s.space la.toNat v.toBytes)
    (even : w % 16 = 0) (some : 0 < w) (short : w / 8 ≤ pageBytes) :
    SPar s G r (fun _ y => G.Done s.space la.toNat (w / 8) y.mem) (storeUnmasked at_ kind a v) x := by
  have inside : overhang a 64 s.env r = .ret (0, r) := by rw [overhang, starts.width]; rfl
  have aligned : checkAlignedWrap a s.env r = .ret ((), r) := by
    refine bind_done rfl (bind_done inside (when_false ?_))
    rw [starts.width]; rfl
  refine .then (P := fun _ _ => True) (.done (when_done aligned) fun _ _ => trivial) fun _ y₀ l₀ _ => ?_
  refine .then (.showsIf (Q := fun _ _ => True) fun _ _ _ _ => trivial) fun b y l₁ _ => ?_
  have l := l₀.trans l₁
  cases b
  · exact (SPar.writeWide o plain starts low mapped room takes (by omega) short).after l
  · have at_i (i) (le : i < 2) : (la + Bits.ofNat 64 (w / 16 * i)).toNat = la.toNat + w / 16 * i := by
      refine toNat_add ?_
      rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;> omega
    have inside (i) (le : i < 2) : w / 16 * i + w / 16 ≤ w / 8 := by
      rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;> omega
    have part (i) (le : i < 2) : SPar s G r
        (fun _ y => G.Done s.space (la.toNat + w / 16 * i) (w / 16) y.mem)
        (Insn.writeWide at_ kind (a.half w i) (v.lane (w / 2) i)) x := by
      have fits := inside i le
      have half : w / 2 / 8 = w / 16 := by omega
      have := SPar.writeWide (at_ := at_) (kind := kind) (v := v.lane (w / 2) i) (G := G) o plain
        (starts.plus (w / 16 * i)) (by rw [at_i i le]; omega)
        (by rw [at_i i le, half]; exact mapped.part fits)
        (by
          rw [at_i i le, half]
          intro b m
          have ⟨k, lt, found⟩ := AddressSpace.mem_loc m
          rw [Nat.add_assoc] at found
          rw [← mapped.getElem? (by omega)] at found
          exact room b (List.mem_of_getElem? found))
        (by
          rw [at_i i le, lane_slice, show w / 2 * i = 8 * (w / 16 * i) by
              rw [show w / 2 = 8 * (w / 16) by omega, Nat.mul_assoc],
            toBytes_slice v _ (w / 16) (by omega) fits]
          exact takes.part _ _ (by rw [size_toBytes]; exact fits))
        (by omega) (by omega)
      rwa [at_i i le, half] at this
    have check : SPar s G r (fun _ _ => True) (checkHalves w a) x := by
      have one (i) (le : i < 2) : SPar s G r (fun _ _ => True)
          (Insn.locateMem (a.half w i) (w / 16) .write) x :=
        (SPar.locateMem o plain (starts.plus _) (by rw [at_i i le]; have := inside i le; omega)
          (by rw [at_i i le]; exact mapped.part (inside i le)) (by omega) (by omega)).mono
            fun _ _ _ => trivial
      refine .then (P := fun _ _ => True) (.then (one 0 (by omega)) fun _ _ _ _ => .pure fun _ _ => trivial) fun _ _ l _ => ?_
      refine .then (P := fun _ _ => True) (.then ((one 1 (by omega)).after l) fun _ _ _ _ => .pure fun _ _ => trivial) fun _ _ l _ => ?_
      exact .pure fun _ _ => trivial
    refine .then (P := fun _ _ => True) (.then (.shows (Q := fun _ _ => True) fun _ _ _ => trivial)
      fun b z l' _ => ?_) fun _ z l' _ => ?_
    · cases b
      · exact check.after (l.trans l')
      · exact .pure fun _ _ => trivial
    refine .then' (((part 0 (by omega)).parUnder (part 1 (by omega))).after (l.trans l'))
      fun p u _ ok => ?_
    refine .pure fun u l k lt a found => ?_
    have ⟨first, second⟩ := ok u l
    by_cases c : k < w / 16
    · exact first k c a (by simpa using found)
    · refine second (k - w / 16) (by omega) a ?_
      rw [← found]; congr 1; omega

/-! ## Memory after a store -/

/-- What a store of these bytes makes of `m`. -/
def Target.of (space : AddressSpace) (m : Contents) (l : Nat) (bytes : List Byte) : Target :=
  ⟨(· ∈ space.loc .write l bytes.length), space.store m l bytes⟩

variable {space : AddressSpace} {f : Footprint} {m m' : Contents} {l : Nat} {bytes old : List Byte}

theorem Target.takes (apart : space.Apart) (held : PointsTo space f m .write l old)
    (size : bytes.length = old.length) : (Target.of space m l bytes).Takes space l bytes := by
  intro k lt a found
  have stored := held.store held apart (Nat.le_of_eq size)
  have ⟨a', found', value, _⟩ := stored.byte k bytes[k] (by
    rw [List.getElem?_append_left lt, List.getElem?_eq_getElem lt])
  cases found.symm.trans found'
  refine ⟨?_, value.trans (by simp [List.getD_eq_getElem?_getD, lt])⟩
  have mapped := PointsTo.mapped held
  rw [← size] at mapped
  rw [← mapped.getElem? lt] at found
  exact List.mem_of_getElem? found

/-- Nothing but the store, once all of it is done. -/
theorem Target.Part.whole (p : (Target.of space m l bytes).Part m m')
    (d : (Target.of space m l bytes).Done space l bytes.length m') : m' = space.store m l bytes := by
  refine Table.ext _ _ fun a => ?_
  by_cases inside : a ∈ space.loc .write l bytes.length
  · have ⟨k, lt, found⟩ := AddressSpace.mem_loc inside
    exact d k lt a found
  · refine (p a).elim (fun e => e.trans ?_) fun e => (inside e.1).elim
    rw [AddressSpace.store, Contents.get_write, written_outside]
    exact fun m => inside (mem_of_zip m)

end Kernels
