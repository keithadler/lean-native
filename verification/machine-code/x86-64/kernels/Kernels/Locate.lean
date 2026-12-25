module

public import Kernels.Par

/-! Translation of any run of mapped bytes, whatever its size up to a page, alignment, and the
lines and pages it crosses. -/

@[expose] public section
namespace Kernels
open X86 X86.User X86.User.WpEnv
variable {s : WpEnv} {G : Target} {x : InstrState} {space : AddressSpace} {kind : AccessKind}
  {l n : Nat} {la : U64}

/-- Each of the bytes has a promised access of this kind. -/
def Mapped (space : AddressSpace) (kind : AccessKind) (l n : Nat) : Prop :=
  ∀ k, k < n → (space.lookup kind (l + k)).isSome

theorem Mapped.part (h : Mapped space kind l n) {o m : Nat} (le : o + m ≤ n) :
    Mapped space kind (l + o) m := fun k lt => by
  rw [Nat.add_assoc]; exact h _ (by omega)

theorem Mapped.take (h : Mapped space kind l n) {m : Nat} (le : m ≤ n) :
    Mapped space kind l m := fun k lt => h k (by omega)

theorem PointsTo.mapped {f : Footprint} {m : Contents} {bytes : List Byte}
    (h : PointsTo space f m kind l bytes) : Mapped space kind l bytes.length := fun _ lt =>
  have ⟨_, found, _⟩ := h.at lt
  Option.isSome_of_eq_some found

theorem loc_append (a b : Nat) :
    space.loc kind l (a + b) = space.loc kind l a ++ space.loc kind (l + a) b := by
  rw [AddressSpace.loc, ← List.range'_append_1, List.filterMap_append]; rfl

theorem Mapped.length (h : Mapped space kind l n) : (space.loc kind l n).length = n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have ⟨a, found⟩ := Option.isSome_iff_exists.1 (h n (by omega))
    rw [loc_append, List.length_append, ih fun k lt => h k (by omega),
      AddressSpace.loc_succ (size := 0) found]
    rfl

theorem Mapped.getElem? (h : Mapped space kind l n) {k : Nat} (lt : k < n) :
    (space.loc kind l n)[k]? = space.lookup kind (l + k) := by
  have ⟨a, found⟩ := Option.isSome_iff_exists.1 (h k lt)
  obtain ⟨j, rfl⟩ : ∃ j, n = k + (j + 1) := ⟨n - k - 1, by omega⟩
  rw [loc_append, AddressSpace.loc_succ found, List.getElem?_append_right,
    (h.take (m := k) (by omega)).length]
  · simp [found]
  · rw [(h.take (m := k) (by omega)).length]; exact Nat.le_refl _

/-- Inside a page consecutive bytes have consecutive physical addresses. -/
theorem loc_page {a : PAddr} (found : space.lookup kind l = some a)
    (fits : l % pageBytes + n ≤ pageBytes) : space.loc kind l n = List.range' a n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    obtain ⟨m, mapped, rfl⟩ := Option.map_eq_some_iff.1 found
    have here : space.lookup kind (l + n) = some (m.frame * pageBytes + l % pageBytes + n) := by
      have page : (l + n) / pageBytes = l / pageBytes := by unfold pageBytes at *; omega
      rw [AddressSpace.lookup, page, mapped, Option.map_some]
      exact congrArg some (by unfold pageBytes PAddr at *; omega)
    rw [loc_append, ih (by omega), AddressSpace.loc_succ (size := 0) here,
      ← List.range'_append_1]
    rfl

abbrev user (kind : AccessKind) : Access := ⟨kind, .user, .b64⟩

theorem Par.translate {a : PAddr} (plain : Plain x.saved.user) (low : la.toNat < 2 ^ 47)
    (found : s.space.lookup kind la.toNat = some a) :
    Par s G (fun b _ => b = a) (Physical.translate la (user kind)) x := by
  have shadow : Access.isShadow (user kind) = false := by
    cases kind <;> simp_all [AddressSpace.lookup, Mapping.allows, Access.isShadow]
  rw [Physical.translate, wrap64]
  refine fun y l => ⟨?_, ⟨.refl _, ?_⟩, fun cause => ⟨⟨rfl, fun _ => rfl, .refl _⟩, ?_⟩,
    fun _ beyond => nomatch found.symm.trans beyond.refused⟩
  · simp [Req.Modelled, shadow, l.saved, plain.keys, canonical_low low, Access.isUser]
  · rw [AddressSpace.translate, found]
    exact fun _ _ => rfl
  · exact fun z l' => ⟨l'.delayed rfl, _, _, _, rfl, by rw [found]; rfl⟩

theorem Par.locateInPage (plain : Plain x.saved.user) (low : la.toNat < 2 ^ 47)
    (mapped : Mapped s.space kind la.toNat n) (some : 0 < n)
    (fits : la.toNat % pageBytes + n ≤ pageBytes) :
    Par s G (fun loc _ => loc = s.space.loc kind la.toNat n)
      (Physical.locateInPage la n (user kind)) x := by
  have ⟨a, found⟩ := Option.isSome_iff_exists.1 (mapped 0 some)
  refine .bind' ((Par.translate plain low found).mono ?_)
  rintro _ _ rfl _ _
  exact (loc_page found fits).symm

theorem Par.locateLines (plain : Plain x.saved.user) (low : la.toNat + n ≤ 2 ^ 47)
    (mapped : Mapped s.space kind la.toNat n) (some : 0 < n)
    (fits : la.toNat % pageBytes + n ≤ pageBytes) :
    Par s G (fun loc _ => loc = s.space.loc kind la.toNat n)
      (Physical.locateLines la n (user kind)) x := by
  unfold Physical.locateLines
  dsimp only
  split
  · exact .locateInPage plain (by omega) mapped some fits
  · next more =>
    have more := mt leb_iff.2 more
    refine .bind' (.shows fun b y l => ?_)
    have plain' : Plain y.saved.user := l.saved ▸ plain
    cases b
    · exact .locateInPage plain' (by omega) mapped some fits
    · have pos : 0 < lineBytes - la.toNat % lineBytes := by unfold lineBytes; omega
      generalize lineBytes - la.toNat % lineBytes = first at *
      have at_ : (la + Bits.ofNat 64 first).toNat = la.toNat + first := toNat_add (by omega)
      have next : (la.toNat + first) % pageBytes = la.toNat % pageBytes + first := by
        unfold pageBytes at *; omega
      refine .bind' (((Par.locateInPage plain' (by omega) (mapped.take (m := first)
        (by omega)) pos (by omega)).frame (R := fun y => Plain y.saved.user)
        fun z l' => l'.saved ▸ plain').mono fun head z ok => .bind' ?_)
      refine (Par.locateInPage ok.2 (by omega) (n := n - first) ?_ (by omega) ?_).mono ?_
      · rw [at_]; exact mapped.part (by omega)
      · rw [at_, next]; omega
      · rintro _ v rfl _ _
        rw [ok.1 _ (.refl _), at_, ← loc_append]
        exact congrArg _ (by omega)

theorem Par.retried {Q : List Loc → Prop} {pages : Prog (List Loc)}
    (p : ∀ y, G.Leads x y → Par s G (fun a _ => Q a) pages y) :
    Par s G (fun a _ => Q a) (Physical.retried pages) x := by
  refine .bind' (((p x (.refl _)).frame (R := fun y => G.Leads x y) fun _ l => l).mono
    fun a y ok => .bind' (.shows fun b z l => ?_))
  cases b
  · exact fun _ _ => ok.1 _ (.refl _)
  · exact p z (ok.2.trans l)

/-- An access of at most a page finds the bytes that the address space gives it. -/
theorem Par.locate (plain : Plain x.saved.user) (low : la.toNat + n ≤ 2 ^ 47)
    (mapped : Mapped s.space kind la.toNat n) (some : 0 < n) (short : n ≤ pageBytes) :
    Par s G (fun loc _ => loc = s.space.loc kind la.toNat n)
      (Physical.locate la n (user kind)) x := by
  unfold Physical.locate
  dsimp only
  split
  · next one =>
    simp only [beq_iff_eq] at one
    exact .locateLines plain low mapped some (by unfold pageBytes at *; omega)
  · next two =>
    simp only [beq_iff_eq] at two
    have cut : min n (pageBytes - la.toNat % pageBytes) = pageBytes - la.toNat % pageBytes := by
      omega
    have pos : 0 < pageBytes - la.toNat % pageBytes := by unfold pageBytes; omega
    have less : pageBytes - la.toNat % pageBytes < n := by omega
    have start : (la.toNat + (pageBytes - la.toNat % pageBytes)) % pageBytes = 0 := by
      unfold pageBytes at *; omega
    have fit : la.toNat % pageBytes + (pageBytes - la.toNat % pageBytes) ≤ pageBytes := by
      unfold pageBytes; omega
    rw [cut]
    clear cut
    generalize pageBytes - la.toNat % pageBytes = first at *
    have once : (n - first - 1) / pageBytes + 1 = 1 := by unfold pageBytes at *; omega
    have at_ : (la + Bits.ofNat 64 first).toNat = la.toNat + first := toNat_add (by omega)
    rw [once]
    refine .bind' ((Par.retried (Q := fun locs =>
      locs.flatten = s.space.loc kind la.toNat n) fun y l => ?_).mono fun _ _ e _ _ => e)
    have plain' : Plain y.saved.user := l.saved ▸ plain
    let parts : List (U64 × Nat) := [(la, first), (la + Bits.ofNat 64 first, n - first)]
    have list : (Physical.locateInPage la first (user kind) :: ((List.range 1).map
        (first + pageBytes * ·)).map fun k => Physical.locateInPage (la + Bits.ofNat 64 k)
          (min pageBytes (n - k)) (user kind)) =
        parts.map fun p => Physical.locateInPage p.1 p.2 (user kind) := by
      simp [parts, show min pageBytes (n - first) = n - first by omega]
    rw [list]
    refine (Par.parAll (P := fun p loc _ => loc = s.space.loc kind p.1.toNat p.2) ?_).mono
      fun locs z e => ?_
    · intro p m z l'
      have plain'' : Plain z.saved.user := l'.saved ▸ plain'
      simp only [parts, List.mem_cons, List.not_mem_nil, or_false] at m
      rcases m with rfl | rfl
      · exact .locateInPage plain'' (show la.toNat < _ by omega) (mapped.take (by omega)) pos fit
      · refine .locateInPage plain'' (by simp only [at_]; omega) ?_ (by simp only; omega) ?_
        · simp only [at_]; exact mapped.part (by omega)
        · simp only [at_, start]; omega
    · rw [e.eq_map (v := fun p : U64 × Nat => s.space.loc kind p.1.toNat p.2)]
      simp only [parts, List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil,
        List.append_nil, at_, ← loc_append]
      exact congrArg _ (by omega)

end Kernels
