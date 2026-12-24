import LeanNative.Roadmap.Loop.ParPhases
import LeanNative.Roadmap.Loop.ParSource
import LeanNative.Roadmap.Loop.ParSafe

/-!
# Where everything lies, and that no two threads meet

The caller's buffer is in an old block; cells, arguments and summaries are in the parent's own block.
-/

set_option linter.unusedSimpArgs false

namespace LeanNative.Loop

open LeanNative.Backend.TargetIR LeanNative.Backend.LLVMAst
open ThreadRules (startFn spawnFn joinFn startName spawnName joinName workerName)

/-- Parts one after the other, `part k` from `off k` on. -/
theorem glue_at {off : Nat → Nat} {part : Nat → ByteArray} (h0 : off 0 = 0) :
    ∀ W, (∀ k, k < W → off k + (part k).size = off (k + 1)) →
    (joinBytes ((List.range W).map part)).size = off W ∧
    ∀ k, k < W → ∀ p, p < (part k).size →
      getB (joinBytes ((List.range W).map part)) (off k + p) = getB (part k) p := by
  intro W
  induction W with
  | zero => intro _; exact ⟨by simp [joinBytes, h0], fun k hk => by omega⟩
  | succ W ih =>
    intro hs
    obtain ⟨i1, i2⟩ := ih fun k hk => hs k (by omega)
    simp only [List.range_succ, List.map_append, List.map_cons, List.map_nil, joinBytes_append,
      joinBytes, ByteArray.append_empty]
    refine ⟨by rw [size_append, i1, hs W (by omega)], fun k hk p hp => ?_⟩
    rw [getB_append, i1]
    by_cases h : k < W
    · have : ∀ m, k + 1 ≤ m → m ≤ W → off (k + 1) ≤ off m := by
        intro m h1
        induction h1 with
        | refl => intro _; exact Nat.le_refl _
        | @step m _ ih => intro h2; have := ih (by omega); have : off m + _ = off (m + 1) := hs m (by omega); show _ ≤ off (m + 1); omega
      have := this W h (Nat.le_refl _)
      have := hs k (by omega)
      rw [ite_eq_left (by omega), i2 k h p hp]
    · have : k = W := by omega
      subst this
      rw [ite_eq_right (by omega)]; congr 1; omega

/-- Every place below `off W` is in one of the `W` ranges. -/
theorem find_range {off : Nat → Nat} (h0 : off 0 = 0) {i : Nat} :
    ∀ W, i < off W → ∃ k, k < W ∧ off k ≤ i ∧ i < off (k + 1) := by
  intro W
  induction W with
  | zero => intro h; omega
  | succ W ih =>
    intro h
    by_cases h1 : i < off W
    · obtain ⟨k, h2, h3⟩ := ih h1; exact ⟨k, by omega, h3⟩
    · exact ⟨W, by omega, by omega, h⟩

theorem ArgsRep.ptr {m : ByteMem} {ps : List PTy} {xs : List Arg} {vs : List LLVMVal}
    (h : ArgsRep m ps xs vs) {q : BitVec 64} (hq : q ∈ inputPtrs xs vs) :
    ∃ b ∈ m.allocs, In q.toNat b := by
  induction h with
  | nil => cases hq
  | word w v _ ih => exact ih hq
  | bytes b p hbo _ ih =>
    simp only [inputPtrs] at hq
    split at hq
    · exact ih hq
    · rename_i h0
      rcases List.mem_cons.mp hq with rfl | hq
      · obtain ⟨k, h1, h2, h3⟩ := hbo.live h0
        exact ⟨k, h1, h2, by omega⟩
      · exact ih hq

namespace Par

/-- The results of the chunks start here: in the caller's buffer, or in the control block. -/
def resAt (P : Par) (W p c : Nat) : Nat := match P.kind with | .slices _ => p | .reduce _ _ _ => c + P.argsAt W W

/-- The result of chunk `k` starts at this offset. -/
def off (P : Par) (n W k : Nat) : Nat :=
  match P.kind with | .slices s => cut n W k * s | .reduce _ _ _ => k * (8 * P.width)

/-- What the parent passes to chunk `k`. (Only an empty slice can start at `2^64`.) -/
def call (P : Par) (n W p c k : Nat) : Call :=
  ⟨cut n W k, cut n W (k + 1), (P.resAt W p c + P.off n W k) % 2 ^ 64, BitVec.ofNat 64 (P.off n W (k + 1) - P.off n W k)⟩

/-- The size of the caller's buffer. -/
def total (P : Par) (n : Nat) : Nat := match P.kind with | .slices s => n * s | .reduce _ _ _ => 8 * P.width

variable {P : Par}

theorem off_zero (n W : Nat) : P.off n W 0 = 0 := by unfold off; split <;> simp [cut_zero]

theorem off_mono (n W : Nat) {j k : Nat} (h : j ≤ k) : P.off n W j ≤ P.off n W k := by
  unfold off
  split
  · exact Nat.mul_le_mul_right _ (cut_mono n W h)
  · exact Nat.mul_le_mul_right _ h

/-- The results of all chunks lie in the caller's buffer or in the area for summaries. -/
theorem off_all (n : Nat) {W : Nat} (hW : 0 < W) :
    ((∃ s, P.kind = .slices s) ∧ P.off n W W = P.total n ∧ ∀ p c, P.resAt W p c = p) ∨
    ((∃ u o j, P.kind = .reduce u o j) ∧ P.argsAt W W + P.off n W W = P.ctlSize W ∧
      ∀ p c, P.resAt W p c = c + P.argsAt W W) := by
  unfold off total resAt ctlSize sumAt
  cases P.kind with
  | slices s => exact .inl ⟨⟨s, rfl⟩, by simp only [cut_all hW], fun _ _ => rfl⟩
  | reduce u o j => exact .inr ⟨⟨u, o, j, rfl⟩, by simp only []; rw [Nat.mul_comm W], fun _ _ => rfl⟩

/-- All blocks and arguments, after `calloc` has given the block at `c` to a parent called in `m0`. -/
structure Site (P : Par) (W n : Nat) (xs : List Arg) (vs : List LLVMVal) (p : BitVec 64) (c : Nat)
    (m0 m : ByteMem) : Prop where
  W0 : 0 < W
  n0 : n = P.rounds xs
  wf : WF m
  old : WF m0
  mod : c % 8 = 0
  head : ∃ kc, m.allocs = kc :: m0.allocs ∧ kc.writable = true ∧ kc.base = c ∧ P.ctlSize W ≤ kc.size
  small : P.ctlSize W < 2 ^ 63
  args : ArgsRep m0 P.params xs vs
  total : P.total n < 2 ^ 63
  lent : Lent m0 xs vs p (BitVec.ofNat 64 (P.total n))

variable {W n c : Nat} {xs : List Arg} {vs : List LLVMVal} {p : BitVec 64} {m0 m : ByteMem}

theorem Site.off_lt (h : Site P W n xs vs p c m0 m) {k : Nat} (hk : k ≤ W) : P.off n W k < 2 ^ 63 := by
  have h1 := off_mono (P := P) n W hk
  have := h.total
  have := h.small
  rcases off_all (P := P) n h.W0 with ⟨_, h2, _⟩ | ⟨_, h2, _⟩ <;> omega

/-- The results of all chunks lie in one writable block, which holds no input. -/
theorem Site.res (h : Site P W n xs vs p c m0 m) (h0 : 0 < P.off n W W) :
    ∃ b ∈ m.allocs, b.writable = true ∧ b.base ≤ P.resAt W p.toNat c ∧
      P.resAt W p.toNat c + P.off n W W ≤ b.base + b.size ∧ ∀ q ∈ inputPtrs xs vs, ¬ In q.toNat b := by
  obtain ⟨kc, e, e0, e1, e2⟩ := h.head
  have ht := h.total
  rcases off_all (P := P) n h.W0 with ⟨_, h2, h4⟩ | ⟨_, h2, h4⟩
  · rw [h4]
    have hl := h.lent
    unfold Lent at hl
    rw [ofNat_toNat (by omega)] at hl
    obtain ⟨b, hb, g1, g2, g3, g4⟩ := hl (by omega)
    exact ⟨b, e ▸ List.mem_cons_of_mem _ hb, g1, g2, by omega, g4⟩
  · rw [h4]
    refine ⟨kc, e ▸ List.mem_cons_self .., e0, by omega, by omega, fun q hq hin => ?_⟩
    obtain ⟨b, hb, hin'⟩ := h.args.ptr hq
    have := h.wf.apart
    rw [e, List.pairwise_cons] at this
    exact (this.1 b hb).not_in hin hin'

theorem Site.res_lt (h : Site P W n xs vs p c m0 m) (h0 : 0 < P.off n W W) :
    P.resAt W p.toNat c + P.off n W W ≤ 2 ^ 64 := by
  obtain ⟨b, hb, _, _, h1, _⟩ := h.res h0
  have := (h.wf.sane b hb).2.2
  omega

theorem Site.own_iff (h : Site P W n xs vs p c m0 m) {k : Nat} (hk : k < W) (a : Nat) :
    (P.job xs vs (c + P.argsAt W k) (P.call n W p.toNat c k)).own a ↔
      P.resAt W p.toNat c + P.off n W k ≤ a ∧ a < P.resAt W p.toNat c + P.off n W (k + 1) := by
  have h1 := h.off_lt (k := k + 1) hk
  have h2 := off_mono (P := P) n W (show k ≤ k + 1 by omega)
  have h3 := off_mono (P := P) n W (show k + 1 ≤ W from hk)
  show ((P.resAt W p.toNat c + P.off n W k) % 2 ^ 64 ≤ a ∧
    a < (P.resAt W p.toNat c + P.off n W k) % 2 ^ 64 +
    (BitVec.ofNat 64 (P.off n W (k + 1) - P.off n W k)).toNat) ↔ _
  rw [ofNat_toNat (by omega)]
  by_cases h0 : P.off n W k = P.off n W (k + 1)
  · omega
  · have := h.res_lt (by omega)
    rw [Nat.mod_eq_of_lt (by omega)]; omega

/-- A byte that a chunk may write is in the caller's buffer, or among the summaries. -/
theorem Site.own_where (h : Site P W n xs vs p c m0 m) {k : Nat} (hk : k < W) {a : Nat}
    (ha : (P.job xs vs (c + P.argsAt W k) (P.call n W p.toNat c k)).own a) :
    ((∃ s, P.kind = .slices s) ∧ (p.toNat ≤ a ∧ a < p.toNat + P.total n) ∧
      ∃ b ∈ m0.allocs, In a b ∧ b.writable = true ∧ ∀ q ∈ inputPtrs xs vs, ¬ In q.toNat b) ∨
    ((∃ u o j, P.kind = .reduce u o j) ∧ c + P.argsAt W W ≤ a ∧ a < c + P.ctlSize W) := by
  rw [h.own_iff hk] at ha
  have h1 := off_mono (P := P) n W (show k + 1 ≤ W from hk)
  have ht := h.total
  rcases off_all (P := P) n h.W0 with ⟨h3, h2, h4⟩ | ⟨h3, h2, h4⟩
  · rw [h4] at ha
    have hl := h.lent
    unfold Lent at hl
    rw [ofNat_toNat (by omega)] at hl
    obtain ⟨b, hb, g1, g2, g3, g4⟩ := hl (by omega)
    exact .inl ⟨h3, ⟨by omega, by omega⟩, b, hb, ⟨by omega, by omega⟩, g1, g4⟩
  · rw [h4] at ha
    exact .inr ⟨h3, by omega, by omega⟩

/-- The control block has no byte in common with an old one. -/
theorem Site.ctl_old (h : Site P W n xs vs p c m0 m) {a : Nat} (h1 : c ≤ a) (h2 : a < c + P.ctlSize W)
    {b : AllocBlock} (hb : b ∈ m0.allocs) : ¬ In a b := by
  obtain ⟨kc, e, _, e1, e2⟩ := h.head
  have := h.wf.apart
  rw [e, List.pairwise_cons] at this
  exact (this.1 b hb).not_in ⟨by omega, by omega⟩

theorem Site.reads (h : Site P W n xs vs p c m0 m) {j k : Nat} (hj : j < W) (hk : k < W) {a : Nat}
    (ha : (P.job xs vs (c + P.argsAt W j) (P.call n W p.toNat c j)).own a)
    (hr : (P.job xs vs (c + P.argsAt W k) (P.call n W p.toNat c k)).reads a) : False := by
  have hc := ctl_cells P hk
  rcases h.own_where hj ha with ⟨_, _, b, hb, hin, _, hq⟩ | ⟨_, h1, h2⟩
  · rcases hr with hr | hr
    · exact h.ctl_old (by omega) (by omega) hb hin
    · obtain ⟨b', hb', hin', q, hq', hin2⟩ := h.args.touch hr
      obtain rfl := h.old.eq_of_in hb hb' hin hin'
      exact hq q hq' hin2
  · rcases hr with hr | hr
    · have : c + P.argsAt W k ≤ a ∧ a < c + P.argsAt W k + P.argBytes := hr
      omega
    · obtain ⟨b', hb', hin', _⟩ := h.args.touch hr
      exact h.ctl_old (by omega) (by omega) hb' hin'

theorem Site.plan (h : Site P W n xs vs p c m0 m) {M : LLVMModule} {gl : List (GlobalSym × BitVec 64)}
    (hM : Hosts M P W) (hq : Quiet P.chunk) (hn : reserved.contains (workerName P.name) = false)
    (args : ArgsRep m P.params xs vs)
    (slots : ∀ k, k < W → Slots m (c + P.argsAt W k) P.slotTys ((P.call n W p.toNat c k).vals vs))
    (ok : ∀ k, k < W → P.chunk.inBounds (chunkArgs xs (cut n W k) (cut n W (k + 1))) = true)
    (size : ∀ k, k < W → BitVec.ofNat 64 (P.off n W (k + 1) - P.off n W k) =
      P.chunk.outSize (chunkArgs xs (cut n W k) (cut n W (k + 1)))) :
    Plan M gl P W c (fun k => P.job xs vs (c + P.argsAt W k) (P.call n W p.toNat c k)) m := by
  obtain ⟨kc, e, e0, e1, e2⟩ := h.head
  have hkc : kc ∈ m.allocs := e ▸ List.mem_cons_self ..
  have hold : ∀ b ∈ m0.allocs, b ∈ m.allocs := fun b hb => e ▸ List.mem_cons_of_mem _ hb
  have h64 := (h.wf.sane kc hkc).2.2
  have hwin : ∀ k, k < W → ∀ a, (P.job xs vs (c + P.argsAt W k) (P.call n W p.toNat c k)).own a →
      ∃ b ∈ m.allocs, In a b ∧ b.writable = true := fun k hk a ha => by
    rcases h.own_where hk ha with ⟨_, _, b, hb, hin, hw, _⟩ | ⟨_, h1, h2⟩
    · exact ⟨b, hold b hb, hin, hw⟩
    · have := ctl_cells P hk
      exact ⟨kc, hkc, ⟨by omega, by omega⟩, e0⟩
  refine ⟨h.wf, h.mod, ⟨kc, _, e, e0, e1, e2⟩, h.small, fun _ _ => rfl, fun _ _ => rfl, fun k hk => ?_, fun k hk => ?_,
    fun j k hj hk hne a => ?_, fun k hk a h1 h2 => ?_⟩
  · have hc := ctl_cells P hk
    have hsm := h.small
    refine worker_works hq (by omega) hn (hM.fns (lower P.chunk) (by simp [parFns]))
      (hM.fns P.workerFn (by simp [parFns])) ⟨h.wf, args, slots k hk,
        ⟨kc, hkc, by omega, by omega⟩, fun a h1 h2 => h.reads hk hk h2 (.inl h1), size k hk, ?_, ?_, ok k hk⟩
    · exact Nat.mod_lt _ (by decide)
    · intro h0
      have h1 := h.off_lt (k := k + 1) hk
      have h0 : (BitVec.ofNat 64 (P.off n W (k + 1) - P.off n W k)).toNat ≠ 0 := h0
      rw [ofNat_toNat (by omega)] at h0
      have h3 := off_mono (P := P) n W (show k + 1 ≤ W from hk)
      obtain ⟨b, hb, g1, g2, g3, g4⟩ := h.res (by omega)
      have h4 := h.res_lt (by omega)
      refine ⟨b, hb, g1, ?_, ?_, g4⟩
      · show b.base ≤ (BitVec.ofNat 64 ((P.resAt W p.toNat c + P.off n W k) % 2 ^ 64)).toNat
        rw [Nat.mod_eq_of_lt (by omega), ofNat_toNat (by omega)]; omega
      · show (BitVec.ofNat 64 ((P.resAt W p.toNat c + P.off n W k) % 2 ^ 64)).toNat +
          (BitVec.ofNat 64 (P.off n W (k + 1) - P.off n W k)).toNat ≤ _
        rw [Nat.mod_eq_of_lt (by omega), ofNat_toNat (by omega), ofNat_toNat (by omega)]; omega
  · exact ⟨fun a ha => by
      rcases ha with ha | ha
      · have := ctl_cells P hk
        have : c + P.argsAt W k ≤ a ∧ a < c + P.argsAt W k + P.argBytes := ha
        exact ⟨kc, hkc, ⟨by omega, by omega⟩⟩
      · obtain ⟨b, hb, hin, _⟩ := h.args.touch ha; exact ⟨b, hold b hb, hin⟩, hwin k hk, fun a h1 h2 => h.reads hk hk h2 h1⟩
  · have hown : ∀ {i l}, i < W → l < W → i ≠ l →
        (P.job xs vs (c + P.argsAt W i) (P.call n W p.toNat c i)).own a →
        ¬ (P.job xs vs (c + P.argsAt W l) (P.call n W p.toNat c l)).own a := by
      intro i l hi hl hne h1 h2
      rw [h.own_iff hi] at h1
      rw [h.own_iff hl] at h2
      rcases Nat.lt_or_gt_of_ne hne with g | g
      · have := off_mono (P := P) n W (show i + 1 ≤ l from g); omega
      · have := off_mono (P := P) n W (show l + 1 ≤ i from g); omega
    exact ⟨fun h1 h2 => h2.elim (h.reads hj hk h1) (hown hj hk hne h1),
      fun h1 h2 => h2.elim (h.reads hk hj h1) (hown hk hj (Ne.symm hne) h1)⟩
  · have hc := ctl_cells P hk
    rintro (hr | ho)
    · rcases hr with hr | hr
      · have : c + P.argsAt W k ≤ a ∧ a < c + P.argsAt W k + P.argBytes := hr
        omega
      · obtain ⟨b, hb, hin, _⟩ := h.args.touch hr
        exact h.ctl_old h1 (by omega) hb hin
    · rcases h.own_where hk ho with ⟨_, _, b, hb, hin, _⟩ | ⟨_, h3, h4⟩
      · exact h.ctl_old h1 (by omega) hb hin
      · omega

end Par

end LeanNative.Loop
