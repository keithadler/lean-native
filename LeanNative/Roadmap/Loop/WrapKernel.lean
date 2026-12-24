import LeanNative.Roadmap.Loop.WrapFast
import LeanNative.Roadmap.Loop.WrapDesc

/-!
# The wrapper around the code of a `K`

`wrap_correct`: the wrapper around `lower k` returns `K.denote k`, as a word or a new object, if the
guard holds, and is the call of the original function otherwise.

What is left to show for a kernel is one statement about values, `Desc.Safe`: arguments that pass the
guard are in bounds, need at most `need` bytes and give a result of a possible size. No statement about
memory is left, besides those about the runtime: the arguments are objects, the caller holds a reference
to each owned one, and there is room.
-/

set_option linter.unusedSimpArgs false

namespace LeanNative.Loop

open LeanNative.Backend.TargetIR LeanNative.Backend.LLVMAst
open LeanNative.LoopABI (Ptr offset Object)

/-- `d` describes a wrapper around `lower k`. -/
structure Desc.Wraps (d : Desc) (k : K) : Prop where
  kernel : d.kernel = k.name
  params : d.params.map PKind.pty = k.params
  check : k.check = true
  out : match d.ret with
    | .word w => ∃ e, k.out = .word w e
    | .bytes s | .words s => k.out = .into s
    | .upto _ => False

/-- **The obligation for a guard.** -/
def Desc.Safe (d : Desc) (k : K) (xs : List Arg) (need : Nat) : Prop :=
  d.hit xs = true → k.inBounds xs = true ∧ k.used xs ≤ need ∧ d.Sized xs

theorem Desc.Wraps.contract {d : Desc} {k : K} (h : d.Wraps k) {A : Allocator} {M : LLVMModule}
    (hM : Hosts M k) (gl : List (GlobalSym × BitVec 64)) {xs : List Arg} {need : Nat}
    (hb : k.inBounds xs = true) (hu : k.used xs ≤ need) : d.Kernel A M gl xs (k.denote xs) need := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  have hbuf : ∀ s, k.out = .into s → d.size xs = k.outSize xs →
      FillsBuf A M gl d.kernel (d.params.map PKind.pty) xs (k.denote xs) (d.size xs) need := by
    intro s ho hs st us p dst hm _ ha hr hl
    rw [h2] at ha
    rw [hs] at hl
    obtain ⟨F, m', a1, a2⟩ := lower_into_correct A k M h3 hM st hm ha hb (A.room_mono hr hu)
      (by rw [ho]; rfl) hl
    refine ⟨m', hs ▸ a1, F, fun f hf => ?_⟩
    have := a2 f hf dst
    rw [show k.out.ty = ptrTy by rw [ho]; rfl] at this
    rw [h1, hs]; exact this
  unfold Desc.Kernel
  unfold Desc.size at hbuf ⊢
  cases hd : d.ret with
  | word w =>
    rw [hd] at h4
    obtain ⟨e, he⟩ := h4
    intro st us dst hm _ ha hr
    rw [h2] at ha
    obtain ⟨F, v, m', a1, a2⟩ := lower_correct A k M h3 hM st hm ha hb (A.room_mono hr hu)
      (by rw [he]; rfl)
    have hk : ∃ x, k.denote xs = .word w x := by simp only [K.denote, he]; exact ⟨_, rfl⟩
    obtain ⟨x, hx⟩ := hk
    rw [hx] at a1
    obtain ⟨b1, rfl, b3⟩ := a1
    refine ⟨x, m', hx, b3, b1, F, fun f hf => ?_⟩
    have := a2 f hf dst
    rw [show k.out.ty = .int w by rw [he]; rfl] at this
    rw [h1]; exact this
  | upto s => rw [hd] at h4; exact h4.elim
  | bytes s =>
    rw [hd] at h4 hbuf
    have h5 : k.out = .into s := h4
    exact hbuf s h5 (by
      show s.eval (d.env xs) = _
      rw [K.outSize, h5, Desc.env, h2])
  | words s =>
    rw [hd] at h4 hbuf
    have h5 : k.out = .into s := h4
    exact hbuf s h5 (by
      show s.eval (d.env xs) = _
      rw [K.outSize, h5, Desc.env, h2])

/-- **What a call of the wrapper does**, for the result `r` of the kernel. -/
structure Desc.Does (d : Desc) {A : Allocator} (R : Runtime A) (M : LLVMModule) (st : ExecState)
    (xs : List Arg) (vs : List LLVMVal) (r : Res) (rest : List Ptr) : Prop where
  /-- The guard holds: the call ends and returns the value for `r`. The owned arguments are given back,
  the caller's other references are still good, all blocks but those of owned arguments are as before. -/
  fast : d.hit xs = true → ∃ v m', d.Gives st.mem m' r v ∧
    Kept st.mem m' (ownedPtrs d.params vs) rest ∧ R.refs.Refs m' rest ∧ WF m' ∧
    ∃ F, ∀ f, F ≤ f → ∀ dst, runCallWith M f st (some dst) .ccc d.ret.ll d.name vs A.oracle =
      .inr (bindReg { st with mem := m' } dst v)
  /-- It fails: the call is the call of the original function. -/
  fallback : d.hit xs = false → ∀ f dst,
    runCallWith M (f + 2) st (some dst) .ccc d.ret.ll d.name vs A.oracle =
      runCallWith M (f + 1) st (some dst) .ccc d.ret.ll d.old vs A.oracle

/-- **The wrapper is correct**, for any function with the contract of a kernel. -/
theorem wrap_does {A : Allocator} (R : Runtime A) {d : Desc} {M : LLVMModule} (hL : d.Linked M)
    (st : ExecState) {xs : List Arg} {vs : List LLVMVal} (hm : WF st.mem)
    (ha : ObjRep st.mem d.params xs vs) {r : Res} {need : Nat}
    (hk : d.hit xs = true → d.Kernel A M st.globals xs r need ∧ d.Sized xs) {rest : List Ptr}
    (href : R.refs.Refs st.mem (ownedPtrs d.params vs ++ rest))
    (hr : d.hit xs = true → A.Room (need + d.cost xs) st.mem) : d.Does R M st xs vs r rest :=
  ⟨fun h => wrap_fast R hL st hm ha h (hk h).1 (hk h).2 href (hr h),
    fun h f dst => wrap_fallback hL A.oracle st hm ha h f dst⟩

/-- **The wrapper around `lower k` is correct.** -/
theorem wrap_correct {A : Allocator} (R : Runtime A) {d : Desc} {k : K} {M : LLVMModule}
    (hL : d.Linked M) (hw : d.Wraps k) (hM : Hosts M k) (st : ExecState) {xs : List Arg}
    {vs : List LLVMVal} (hm : WF st.mem) (ha : ObjRep st.mem d.params xs vs) {need : Nat}
    (hs : d.Safe k xs need) {rest : List Ptr}
    (href : R.refs.Refs st.mem (ownedPtrs d.params vs ++ rest))
    (hr : d.hit xs = true → A.Room (need + d.cost xs) st.mem) : d.Does R M st xs vs (k.denote xs) rest :=
  wrap_does R hL st hm ha (fun h => ⟨hw.contract hM _ (hs h).1 (hs h).2.1, (hs h).2.2⟩) href hr

/-! ## The module with the wrapper -/

theorem wrapInto_some {d : Desc} {M : LLVMModule} {g : String} {f : LLVMFn}
    (h : M.fns.find? (fun f => f.name == g) = some f) :
    (wrapInto d M).fns.find? (fun f => f.name == g) = some f := by
  show (M.fns ++ [wrap d]).find? _ = _
  rw [List.find?_append, h]; rfl

theorem wrapInto_none {d : Desc} {M : LLVMModule} {g : String} (hg : wrapTaken.contains g = true)
    (hd : wrapTaken.contains d.name = false) (h : M.fns.find? (fun f => f.name == g) = none) :
    (wrapInto d M).fns.find? (fun f => f.name == g) = none := by
  have : (d.name == g) = false := by
    rw [beq_eq_false_iff_ne]; rintro rfl; rw [hd] at hg; cases hg
  show (M.fns ++ [wrap d]).find? _ = _
  rw [List.find?_append, h, List.find?_cons, show (wrap d).name = d.name from rfl, this]; rfl

theorem Desc.fresh_name {d : Desc} {M : LLVMModule} (h : d.fresh M = true) :
    wrapTaken.contains d.name = false := by
  simp only [Desc.fresh, Bool.and_eq_true, Bool.not_eq_true'] at h; exact h.1.1.1.2

theorem wrapInto_linked {d : Desc} {M : LLVMModule} (h : d.fresh M = true) :
    d.Linked (wrapInto d M) := by
  have hn := d.fresh_name h
  have hn' := hn
  simp only [Desc.fresh, Bool.and_eq_true, Bool.not_eq_true', Bool.or_eq_false_iff] at h
  obtain ⟨⟨⟨_, h2, _⟩, _⟩, h3⟩ := h
  have hx : ∀ g, [d.name, d.old, mkArray, mkBytes, decRef].contains g = true →
      M.fns.find? (fun f => f.name == g) = none := fun g hg => by
    refine List.find?_eq_none.mpr fun f hf e => ?_
    have e' : f.name = g := by simpa using e
    have := List.all_eq_true.mp h3 f hf
    rw [e', hg] at this; cases this
  rw [wrapTaken, List.contains_append, Bool.or_eq_false_iff] at hn'
  refine ⟨?_, hn'.1, h2, fun g hg => wrapInto_none ?_ hn (hx g ?_)⟩
  · show (M.fns ++ [wrap d]).find? _ = _
    rw [List.find?_append, hx _ (by simp)]
    simp [wrap]
  · rcases hg with rfl | rfl | rfl <;> decide
  · rcases hg with rfl | rfl | rfl <;> simp

theorem wrapInto_hosts {d : Desc} {M : LLVMModule} {k : K} (h : d.fresh M = true) (hM : Hosts M k) :
    Hosts (wrapInto d M) k :=
  ⟨wrapInto_some hM.self, wrapInto_none (by decide) (d.fresh_name h) hM.calloc,
    wrapInto_none (by decide) (d.fresh_name h) hM.free⟩

/-- The check of a finished module gives the links. -/
theorem Desc.placed_links {d : Desc} {k : K} {M : LLVMModule} (h : d.placed k M = true) :
    d.Linked M ∧ Hosts M k := by
  simp only [Desc.placed, Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq, List.all_cons, List.all_nil,
    Option.isNone_iff_eq_none, and_true] at h
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5, h6, h7, h8, h9⟩ := h
  exact ⟨⟨h1, h3, h4, by rintro g (rfl | rfl | rfl) <;> assumption⟩, h2, h5, h6⟩

/-- The premise can hold: the module of the kernel and the wrapper passes the check. -/
theorem Desc.placed_wrapInto {d : Desc} {k : K} (hc : k.check = true) (h : d.fresh (lowerModule k) = true) :
    d.placed k (wrapInto d (lowerModule k)) = true := by
  have hL := wrapInto_linked h
  have hM := wrapInto_hosts h (lowerModule_hosts hc)
  simp only [Desc.placed, Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq, List.all_cons, List.all_nil,
    Option.isNone_iff_eq_none, and_true]
  exact ⟨⟨⟨⟨hL.self, hM.self⟩, hL.name⟩, hL.old⟩, hM.calloc, hM.free, hL.ext _ (.inl rfl),
    hL.ext _ (.inr (.inl rfl)), hL.ext _ (.inr (.inr rfl))⟩

/-- **The module of `lower k` and its wrapper.** The links are checked by `Desc.fresh`. -/
theorem wrapped_correct {A : Allocator} (R : Runtime A) {d : Desc} {k : K}
    (hf : d.fresh (lowerModule k) = true) (hw : d.Wraps k) (st : ExecState) {xs : List Arg}
    {vs : List LLVMVal} (hm : WF st.mem) (ha : ObjRep st.mem d.params xs vs) {need : Nat}
    (hs : d.Safe k xs need) {rest : List Ptr}
    (href : R.refs.Refs st.mem (ownedPtrs d.params vs ++ rest))
    (hr : d.hit xs = true → A.Room (need + d.cost xs) st.mem) :
    d.Does R (wrapInto d (lowerModule k)) st xs vs (k.denote xs) rest :=
  wrap_correct R (wrapInto_linked hf) hw (wrapInto_hosts hf (lowerModule_hosts hw.check)) st hm ha hs
    href hr

end LeanNative.Loop
