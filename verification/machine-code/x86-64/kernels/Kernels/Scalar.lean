module

public import Kernels.Wide

/-! Scalar operands in memory at any alignment. Unlike those of a vector, all their bytes are
translated before the first access. -/

@[expose] public section
namespace Kernels
open X86 X86.User X86.User.WpEnv X86.Sem X86.Insn
variable {s : WpEnv} {G : Target} {x : InstrState} {r : Regs} {n l : Nat} {la : U64} {a : Address}
  {cpu : CpuModel} {atomicity : Atomicity} {kind : AccessKind}

theorem Par.split {isStore : Bool} (mapped : Mapped s.space kind l n) (some : 0 < n) :
    Par s G (fun ps _ => Blocks n (IsPiece s.space kind l) ps)
      (Physical.split cpu atomicity isStore ⟨0, s.space.loc kind l n⟩) x := by
  refine .then (P := fun _ _ => True) (.tears fun _ _ _ => trivial) fun b y _ _ => ?_
  cases b
  · refine .pure fun _ _ => ⟨fun p m => ?_, fun k lt => ?_⟩
    · cases List.mem_singleton.1 m
      exact ⟨0, n, by omega, some, rfl⟩
    · exact ⟨_, .head _, 0, n, by omega, by omega, by omega, some, rfl⟩
  · refine .then (P := fun _ _ => True) .grain fun each z _ _ => ?_
    exact Par.arrange.mono fun ts _ e => Blocks.same (cut_blocks mapped each) e

theorem Par.loadPiece {v : Bits n} {o m : Nat} (le : o + m ≤ n / 8)
    (bytes : PointsTo s.space s.footprint x.mem .read l v.toBytes) :
    Par s .none (fun c _ => IsPart v o m c)
      (Physical.loadPiece n ⟨o, s.space.loc .read (l + o) m⟩) x := by
  have mapped := Kernels.PointsTo.mapped bytes
  rw [size_toBytes] at mapped
  have part : PointsTo s.space s.footprint x.mem .read (l + o)
      ((v.toBytes.drop o).take m) := (bytes.drop o).take m
  have len : ((v.toBytes.drop o).take m).length = m := by simp [size_toBytes]; omega
  refine .bind' fun y k => ⟨trivial, .inl ⟨permits_loc, fun seen same => ⟨.refl _, fun _ _ _ _ => ?_⟩⟩⟩
  rw [k.mem.eq] at same
  have values := part.seen same
  rw [len] at values
  show IsPart v o m (Bits.zext n (Bits.ofBytes (8 * (s.space.loc .read (l + o) m).length)
    (List.map seen.get _)) <<< (8 * o))
  rw [values]
  exact part_of_bytes le (by rw [(mapped.part le).length])

/-- A load at a place found before, however it is torn. -/
theorem Par.load {v : Bits n} (bytes : PointsTo s.space s.footprint x.mem .read l v.toBytes)
    (whole : n % 8 = 0) (some : 0 < n) :
    Par s .none (fun a _ => a = v)
      (Physical.load cpu atomicity n (s.space.loc .read l (n / 8))) x := by
  have mapped := Kernels.PointsTo.mapped bytes
  rw [size_toBytes] at mapped
  refine .then (.split mapped (by omega)) fun ps y l₁ b => ?_
  refine .bind' ((Par.mapM (P := fun p c _ => ∀ o m, o + m ≤ n / 8 →
    IsPiece s.space .read l o m p → IsPart v o m c) fun p mem z l₂ => ?_).mono
    fun cs z e _ _ => (b.results e fun o m p c le f k => k o m le f).fold whole)
  have ⟨o, m, le, _, k⟩ := b.each p mem
  have : Nonempty {w : Nat × Nat // w.1 + w.2 ≤ n / 8 ∧ IsPiece s.space .read l w.1 w.2 p} :=
    ⟨⟨(o, m), le, k⟩⟩
  refine (Par.all fun w : {w : Nat × Nat // w.1 + w.2 ≤ n / 8 ∧
    IsPiece s.space .read l w.1 w.2 p} =>
      (?_ : Par s .none (fun c _ => IsPart v w.1.1 w.1.2 c) _ z)).mono
      fun c _ all o m le k => all ⟨(o, m), le, k⟩
  obtain ⟨w, le', k'⟩ := w
  have e : p = _ := k'
  subst e
  exact .loadPiece le' ((l₁.trans l₂).mem.eq ▸ bytes)

/-- A store at a place found before. -/
theorem Par.store {store : StoreKind} {v : Bits n} (mapped : Mapped s.space .write l (n / 8))
    (room : s.footprint.Writes (s.space.loc .write l (n / 8)))
    (takes : G.Takes s.space l v.toBytes) (some : 0 < n / 8) :
    Par s G (fun _ y => G.Done s.space l (n / 8) y.mem)
      (Physical.store cpu atomicity store (s.space.loc .write l (n / 8)) v) x := by
  refine .then (.split mapped some) fun ts y l₁ b => ?_
  refine .then (P := fun us _ => ∀ t, t ∈ us ↔ t ∈ ts) ?_ fun us y' l₂ same => ?_
  · refine .bind' (.showsIf fun twice _ _ _ => ?_)
    cases twice
    · exact fun _ _ _ => .rfl
    · exact fun _ _ _ => by simp
  have b := b.same same
  refine (Par.forM (P := fun t y => ∀ o m, o + m ≤ n / 8 →
    IsPiece s.space .write l o m t → G.Done s.space (l + o) m y.mem)
    fun t mem z l₃ => ?_).mono fun _ z all k lt a found => ?_
  · have ⟨o, m, le, _, k⟩ := b.each t mem
    have : Nonempty {w : Nat × Nat // w.1 + w.2 ≤ n / 8 ∧ IsPiece s.space .write l w.1 w.2 t} :=
      ⟨⟨(o, m), le, k⟩⟩
    refine (Par.all fun w : {w : Nat × Nat // w.1 + w.2 ≤ n / 8 ∧
      IsPiece s.space .write l w.1 w.2 t} =>
        (?_ : Par s G (fun _ y => G.Done s.space (l + w.1.1) w.1.2 y.mem) _ z)).mono
        fun c _ all o m le k => all ⟨(o, m), le, k⟩
    obtain ⟨w, le', k'⟩ := w
    have e : t = _ := k'
    subst e
    exact .storePiece le' mapped room takes
  · have ⟨t, mem, o, m, lo, hi, le, _, k'⟩ := b.all k lt
    refine all t mem o m le k' (k - o) (by omega) a ?_
    rw [← found]; congr 1; omega

/-- The value of a scalar memory operand. -/
theorem SPar.readMem {sz : Size} {v : Bits sz.bits} (o : Ordinary s.config r)
    (plain : Plain x.saved.user) (starts : Starts r a la) (low : la.toNat + sz.bits / 8 ≤ 2 ^ 47)
    (bytes : PointsTo s.space s.footprint x.mem .read la.toNat v.toBytes) :
    SPar s .none r (fun a _ => a = v) (readMem sz a) x := by
  have mapped := Kernels.PointsTo.mapped bytes
  rw [size_toBytes] at mapped
  have e : sz.bytes = sz.bits / 8 := by cases sz <;> rfl
  have ⟨whole, pos, short⟩ : sz.bits % 8 = 0 ∧ 0 < sz.bits ∧ sz.bits / 8 ≤ pageBytes := by
    cases sz <;> decide
  rw [Insn.readMem, e]
  refine .then (.locateMem o plain starts low mapped (by omega) short) ?_
  rintro _ y l₁ rfl
  refine .then (P := fun c _ => s.env.cpu = c) (.done rfl fun _ _ => rfl) ?_
  rintro _ u l₂ rfl
  exact .lift (Par.load ((l₁.trans l₂).mem.eq ▸ bytes) whole pos)

theorem SPar.writeMem {sz : Size} {v : Bits sz.bits} (o : Ordinary s.config r)
    (plain : Plain x.saved.user) (starts : Starts r a la) (low : la.toNat + sz.bits / 8 ≤ 2 ^ 47)
    (mapped : Mapped s.space .write la.toNat (sz.bits / 8))
    (room : s.footprint.Writes (s.space.loc .write la.toNat (sz.bits / 8)))
    (takes : G.Takes s.space la.toNat v.toBytes) :
    SPar s G r (fun _ y => G.Done s.space la.toNat (sz.bits / 8) y.mem) (writeMem sz a v) x := by
  have e : sz.bytes = sz.bits / 8 := by cases sz <;> rfl
  have ⟨pos, short⟩ : 0 < sz.bits / 8 ∧ sz.bits / 8 ≤ pageBytes := by cases sz <;> decide
  rw [Insn.writeMem, e]
  refine .then (.locateMem o plain starts low mapped pos short) ?_
  rintro _ y l₁ rfl
  refine .then (P := fun c _ => s.env.cpu = c) (.done rfl fun _ _ => rfl) ?_
  rintro _ u l₂ rfl
  exact .lift (Par.store mapped room takes pos)

end Kernels
