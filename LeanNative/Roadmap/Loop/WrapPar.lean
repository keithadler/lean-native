import LeanNative.Roadmap.Loop.WrapKernel
import LeanNative.Roadmap.Loop.ParCorrect

/-!
# The wrapper around a parallel kernel

`wrapPar d P W` is the module of `P` with `W` chunks and the wrapper `d` around it. The wrapper is the one
of `Wrap.lean`; it does not know that the kernel starts threads. `wrapped_par_correct`: if the guard holds,
the call returns a new object with `P.seq.denote xs`, whichever threads start; else it is the call of the
original function.

What a guard has to imply is `Desc.SafePar`, again a statement about values only. Besides the premises of
the sequential wrapper there are three about the system: `Threads`, the address of the start function, and
that `calloc` gives aligned blocks.
-/

set_option linter.unusedSimpArgs false

namespace LeanNative.Loop

open LeanNative.Backend.TargetIR LeanNative.Backend.LLVMAst
open LeanNative.LoopABI (Ptr offset Object)
open ThreadRules (startName)

/-- **The generator**: `P` with `W` chunks, and the wrapper. -/
def wrapPar (d : Desc) (P : Par) (W : Nat) : LLVMModule := wrapInto d (P.parModule W)

/-- `d` describes a wrapper around `P`. A `Par` fills a buffer, so the result is a new array. -/
structure Desc.WrapsPar (d : Desc) (P : Par) : Prop where
  kernel : d.kernel = P.name
  params : d.params.map PKind.pty = P.params
  out : match d.ret with
    | .word _ => False
    | .bytes s | .words s => P.seq.out = .into s
    | .upto _ => False

/-- What the kinds of `P` ask of the values: slices end below `2^63`; the summaries of a reduction split,
which `Splits.of_assoc` gives for an associative join. -/
def Par.Splittable (P : Par) (xs : List Arg) : Prop :=
  match P.kind with
  | .slices s => P.rounds xs * s < 2 ^ 63
  | .reduce u one join => ∃ S, Splits (P.joinW join) u (P.value one xs) (P.rounds xs) S

/-- **The obligation for a guard.** -/
def Desc.SafePar (d : Desc) (P : Par) (xs : List Arg) : Prop :=
  d.hit xs = true → P.seq.inBounds xs = true ∧ P.Splittable xs ∧ d.Sized xs

/-! ## Links -/

theorem wrapInto_only {d : Desc} {M : LLVMModule} (h : d.fresh M = true)
    (hM : ThreadRules.LL.onlyJoins M = true) : ThreadRules.LL.onlyJoins (wrapInto d M) = true := by
  simp only [Desc.fresh, Bool.and_eq_true, Bool.not_eq_true', Bool.or_eq_false_iff] at h
  have ho := h.1.1.2.2
  show (M.externs ++ d.externs).all _ = true
  rw [List.all_append, Bool.and_eq_true]
  refine ⟨hM, ?_⟩
  simp only [Desc.externs, List.all_cons, List.all_nil, ho]
  simp only [Bool.not_false, Bool.true_or, Bool.and_true]; decide

theorem wrapInto_shallow {d : Desc} {M : LLVMModule} (n : Nat) (g : GlobalSym)
    (h : ThreadRules.LL.shallow M n g = true) : ThreadRules.LL.shallow (wrapInto d M) n g = true := by
  induction n generalizing g with
  | zero => cases h
  | succ n ih =>
    rw [ThreadRules.LL.shallow] at h ⊢
    cases e : M.fns.find? (fun f => f.name == g) with
    | none => rw [e] at h; cases h
    | some fn =>
      rw [wrapInto_some e]
      simp only [e, List.all_eq_true] at h ⊢
      intro b hb i hi
      have := h b hb i hi
      cases i <;> first | exact ih _ this | exact this

theorem wrapInto_par {d : Desc} {M : LLVMModule} {P : Par} {W : Nat} (h : d.fresh M = true)
    (hL : Par.Linked M P W) : Par.Linked (wrapInto d M) P W where
  hosts := ⟨fun fn hf => wrapInto_some (hL.hosts.fns fn hf), fun g hg =>
    wrapInto_none (by rcases hg with rfl | rfl | rfl | rfl <;> decide) (d.fresh_name h) (hL.hosts.ext g hg)⟩
  threaded := {
    names := hL.threaded.names
    start := wrapInto_some hL.threaded.start
    spawn := wrapInto_some hL.threaded.spawn
    join := wrapInto_some hL.threaded.join
    finish := wrapInto_some hL.threaded.finish
    create_ext := wrapInto_none (by decide) (d.fresh_name h) hL.threaded.create_ext
    join_ext := wrapInto_none (by decide) (d.fresh_name h) hL.threaded.join_ext
    plain := ⟨wrapInto_only h hL.threaded.plain.only, wrapInto_shallow _ _ hL.threaded.plain.shallow⟩ }
  name := hL.name
  indep := hL.indep
  chunk := hL.chunk
  combine := hL.combine
  pos := hL.pos
  small := hL.small

/-! ## The contract -/

variable {A : Allocator} {d : Desc} {P : Par} {M : LLVMModule} {W : Nat} {e : BitVec 64}

theorem Desc.WrapsPar.contract (h : d.WrapsPar P) (hL : Par.Linked M P W)
    {gl : List (GlobalSym × BitVec 64)} (T : Threads A M gl (startName P.name) e)
    (he : gl.lookup (startName P.name) = some e) (hal : ∀ k, A.Heap k → k.base % 8 = 0) {xs : List Arg}
    (hb : P.seq.inBounds xs = true) (hs : P.Splittable xs) :
    d.Kernel A M gl xs (P.seq.denote xs) (W * T.cost + allocCost (P.ctlSize W)) := by
  obtain ⟨h1, h2, h3⟩ := h
  have hsize : ∀ s, P.seq.out = .into s → s.eval (d.env xs) = P.seq.outSize xs := by
    intro s hs
    have hp : P.seq.params = P.params := by unfold Par.seq; split <;> rfl
    rw [K.outSize, hs, Desc.env, h2, hp]
  have hbuf : d.size xs = P.seq.outSize xs → FillsBuf A M gl d.kernel (d.params.map PKind.pty) xs
      (P.seq.denote xs) (d.size xs) (W * T.cost + allocCost (P.ctlSize W)) := by
    intro hz st us p dst hm hg ha hr hl
    subst hg
    rw [h2] at ha
    rw [hz] at hl ⊢
    have : Par.RunsAsSeq M P A.oracle st xs us p := by
      unfold Par.Splittable at hs
      cases hk : P.kind with
      | slices s => rw [hk] at hs; exact Par.correct_slices hk hL st T he hal hm ha hb hs hl hr
      | reduce u o j =>
        rw [hk] at hs
        obtain ⟨S, hs⟩ := hs
        exact Par.correct_reduce hk hL st T he hal hm ha hb hs hl hr
    obtain ⟨F, m', a1, a2⟩ := this
    exact ⟨m', a1, F, fun f hf => by rw [h1]; exact a2 f hf dst⟩
  unfold Desc.Kernel
  unfold Desc.size at hbuf ⊢
  cases hd : d.ret with
  | word w => rw [hd] at h3; exact h3.elim
  | upto s => rw [hd] at h3; exact h3.elim
  | bytes s => rw [hd] at h3 hbuf; exact hbuf (hsize s h3)
  | words s => rw [hd] at h3 hbuf; exact hbuf (hsize s h3)

/-- **The wrapper around the parallel module is correct**, for every number `W` of chunks that `P.ok`
accepts. `P.ok W` and `d.fresh` are decidable checks of the program. -/
theorem wrapped_par_correct (R : Runtime A) (hp : P.ok W = true)
    (hf : d.fresh (P.parModule W) = true) (hw : d.WrapsPar P) (st : ExecState)
    (T : Threads A (wrapPar d P W) st.globals (startName P.name) e)
    (he : st.globals.lookup (startName P.name) = some e) (hal : ∀ k, A.Heap k → k.base % 8 = 0)
    {xs : List Arg} {vs : List LLVMVal} (hm : WF st.mem) (ha : ObjRep st.mem d.params xs vs)
    (hs : d.SafePar P xs) {rest : List Ptr}
    (href : R.refs.Refs st.mem (ownedPtrs d.params vs ++ rest))
    (hr : d.hit xs = true → A.Room (W * T.cost + allocCost (P.ctlSize W) + d.cost xs) st.mem) :
    d.Does R (wrapPar d P W) st xs vs (P.seq.denote xs) rest :=
  wrap_does R (wrapInto_linked hf) st hm ha (fun h =>
    ⟨hw.contract (wrapInto_par hf (Par.ok_linked hp)) T he hal (hs h).1 (hs h).2.1, (hs h).2.2⟩) href hr

end LeanNative.Loop
