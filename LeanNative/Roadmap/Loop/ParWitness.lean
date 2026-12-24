import LeanNative.Roadmap.Loop.ParCorrect
import LeanNative.Roadmap.Loop.ParExamples
import LeanNative.Roadmap.Loop.Examples

/-!
# The assumption about threads can be met

`sched` answers the allocator's calls like `bump`, and the two thread operations by running the start
function in one piece: when the thread is created, or, if `late` says so, when it is joined. `refuse`
says which threads do not start. Both are arbitrary, so the premise `Threads` holds for all these
schedules, and the theorems about the parallel code apply to each of them.
This shows that the premises are consistent, not that a system with real threads meets them.
-/

set_option linter.unusedSimpArgs false

namespace LeanNative.Loop

open LeanNative.Backend.TargetIR LeanNative.Backend.LLVMAst
open ThreadRules (ptrTy startName)

/-! ## The allocator with aligned blocks -/

theorem alignUp_mod (x : Nat) : ByteMem.alignUp x 16 % 16 = 0 := by
  unfold ByteMem.alignUp
  simp only [show ¬ (16 : Nat) ≤ 1 from by omega, ite_false]
  split
  · rename_i h; simpa using h
  · omega

theorem bump_base {n : BitVec 64} {m m' : ByteMem} {b : Nat} (hb : b < 2 ^ 64)
    (h : bumpOracle "calloc" [.bits .i64 n, .bits .i64 1#64] m =
      some ⟨some (.ptr (BitVec.ofNat 64 b)), m'⟩) : b % 16 = 0 := by
  have e16 : ByteMem.effectiveAlign 16 = 16 := by decide
  simp only [bumpOracle, ite_true, ByteMem.allocAligned, e16] at h
  split at h
  · simp only [Option.map_some, Option.some.injEq, ExtResult.mk.injEq, LLVMVal.ptr.injEq] at h
    have := congrArg BitVec.toNat h.1
    rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hb, Nat.mod_eq_of_lt (by omega)] at this
    rw [← this]; exact alignUp_mod _
  · cases h

/-! ## Running a job in one piece -/

section

variable (M : LLVMModule) (gl : List (GlobalSym × BitVec 64)) (g : GlobalSym) (e : BitVec 64)

/-- A call of `g` leads from memory `m` to `m'`, whatever the external functions do. -/
def Ran (arg : BitVec 64) (m m' : ByteMem) : Prop :=
  ∃ v, ∀ (O : Oracle) (st : ExecState) (dst : Option RegName), st.mem = m → st.globals = gl →
    Calls M O st dst ptrTy g [.ptr arg] (back st dst ptrTy (some v) m')

theorem Ran.unique {M : LLVMModule} {gl : List (GlobalSym × BitVec 64)} {g : GlobalSym}
    {arg : BitVec 64} {m m1 m2 : ByteMem} (h1 : Ran M gl g arg m m1) (h2 : Ran M gl g arg m m2) :
    m1 = m2 := by
  obtain ⟨_, h1⟩ := h1
  obtain ⟨_, h2⟩ := h2
  obtain ⟨F1, h1⟩ := h1 bumpOracle { mem := m, globals := gl } none rfl rfl
  obtain ⟨F2, h2⟩ := h2 bumpOracle { mem := m, globals := gl } none rfl rfl
  have h := (h1 (max F1 F2) (Nat.le_max_left _ _)).symm.trans (h2 _ (Nat.le_max_right _ _))
  exact congrArg ExecState.mem (Sum.inr.inj h)

open Classical in
/-- The memory after the call. -/
noncomputable def runNow (arg : BitVec 64) (m : ByteMem) : ByteMem :=
  if h : ∃ m', Ran M gl g arg m m' then h.choose else m

theorem runNow_step {M : LLVMModule} {gl : List (GlobalSym × BitVec 64)} {g : GlobalSym} {J : Job}
    {m : ByteMem} (h : J.Does M gl g m) : J.Step m (runNow M gl g J.arg m) := by
  obtain ⟨m', v, h1, h2⟩ := h m rfl fun _ _ => rfl
  have hr : Ran M gl g J.arg m m' := ⟨v, h2⟩
  have hx : ∃ m', Ran M gl g J.arg m m' := ⟨m', hr⟩
  have : runNow M gl g J.arg m = m' := by
    unfold runNow; rw [dite_eq_left hx]; exact hx.choose_spec.unique hr
  rw [this]; exact h1

variable (refuse : BitVec 64 → ByteMem → Bool) (late : BitVec 64 → Bool)

/-- The thread id is the pointer to the arguments. A refused start returns 11, `EAGAIN`. -/
noncomputable def schedOracle : Oracle := fun f args m =>
  if f = "pthread_create" then
    match args with
    | [.ptr t, .ptr _, .ptr e', .ptr arg] =>
      if e' = e then
        if refuse arg m then some ⟨some (.bits .i32 11), m⟩
        else some ⟨some (.bits .i32 0),
          storeTypedVal (if late arg then m else runNow M gl g arg m) t (.int .i64) (.bits .i64 arg)⟩
      else none
    | _ => none
  else if f = "pthread_join" then
    match args with
    | [.bits .i64 id, .ptr _] =>
      some ⟨some (.bits .i32 0), if late id then runNow M gl g id m else m⟩
    | _ => none
  else bumpOracle f args m

theorem sched_calloc (args : List LLVMVal) (m : ByteMem) :
    schedOracle M gl g e refuse late "calloc" args m = bumpOracle "calloc" args m := by
  simp [schedOracle]

theorem sched_free (args : List LLVMVal) (m : ByteMem) :
    schedOracle M gl g e refuse late "free" args m = bumpOracle "free" args m := by
  simp [schedOracle]

/-- The bump allocator together with these thread operations. -/
noncomputable def sched : Allocator where
  oracle := schedOracle M gl g e refuse late
  Room := BumpRoom
  Heap := fun k => k.base % 16 = 0
  room_mono := bump.room_mono
  room_cells := bump.room_cells
  calloc := by
    intro m n r hw hn hr
    obtain ⟨k, m', h1, _, h3, h4⟩ := bump_calloc m n r hw hn hr
    refine ⟨k, m', (sched_calloc M gl g e refuse late _ _).trans h1, bump_base ?_ h1, h3, ?_⟩
    · have := h3.1; have := h3.2.2; omega
    · obtain ⟨a1, a2, a3, a4, a5, a6, a7⟩ := h4
      exact ⟨a1, a2, a3, a4, a5, fun k' hk _ => a6 k' hk trivial, a7⟩
  free := by
    intro m k r hw hk _ hr
    rw [sched_free]
    exact bump.free m k r hw hk trivial hr

/-- Running jobs do not overlap; each has run already or will still do its job. -/
def SchedLive (m : ByteMem) (L : List (BitVec 64 × Job)) : Prop :=
  L.Pairwise (fun x y => x.2.Apart y.2) ∧ ∀ x ∈ L, x.1 = x.2.arg ∧ x.2.Inside m ∧
    if late x.1 then x.2.Does M gl g m else ∀ a, x.2.own a → m.readByte a = x.2.fin a

end

theorem Job.Does.congr {M : LLVMModule} {gl : List (GlobalSym × BitVec 64)} {g : GlobalSym} {J : Job}
    {m m' : ByteMem} (h : J.Does M gl g m) (ha : m'.allocs = m.allocs)
    (hr : ∀ a, J.reads a → m'.readByte a = m.readByte a) : J.Does M gl g m' :=
  fun m1 h1 h2 => h m1 (h1.trans ha) fun a h => (h2 a h).trans (hr a h)

theorem Job.Inside.congr {J : Job} {m m' : ByteMem} (h : J.Inside m) (ha : m'.allocs = m.allocs) :
    J.Inside m' := ⟨by rw [ha]; exact h.reads, by rw [ha]; exact h.own⟩

theorem Job.Inside.live {J : Job} {m : ByteMem} (h : J.Inside m) {a : Nat} (ha : J.touches a) :
    ∃ k ∈ m.allocs, In a k := by
  rcases ha with ha | ha
  · exact h.reads a ha
  · obtain ⟨k, h1, h2, _⟩ := h.own a ha; exact ⟨k, h1, h2⟩

variable {M : LLVMModule} {gl : List (GlobalSym × BitVec 64)} {g : GlobalSym} {e : BitVec 64}
  {refuse : BitVec 64 → ByteMem → Bool} {late : BitVec 64 → Bool}

theorem SchedLive.keep {m m' : ByteMem} {L : List (BitVec 64 × Job)} (h : SchedLive M gl g late m L)
    (ha : m'.allocs = m.allocs)
    (hr : ∀ x ∈ L, ∀ a, x.2.touches a → m'.readByte a = m.readByte a) :
    SchedLive M gl g late m' L := by
  refine ⟨h.1, fun x hx => ?_⟩
  obtain ⟨h1, h2, h3⟩ := h.2 x hx
  refine ⟨h1, h2.congr ha, ?_⟩
  split at h3
  · rename_i hl; rw [ite_eq_left hl]
    exact h3.congr ha fun a h => hr x hx a (.inl h)
  · rename_i hl; rw [ite_eq_right hl]
    exact fun a h => (hr x hx a (.inr h)).trans (h3 a h)

theorem store_word8 (m : ByteMem) (t v : BitVec 64) :
    (storeTypedVal m t (.int .i64) (.bits .i64 v)).allocs = m.allocs ∧
    (storeTypedVal m t (.int .i64) (.bits .i64 v)).nextAlloc = m.nextAlloc ∧
    ∀ a, ¬ Word8 t a →
      (storeTypedVal m t (.int .i64) (.bits .i64 v)).readByte a = m.readByte a := by
  refine ⟨(writeBytes_allocs _ _ _).1, (writeBytes_allocs _ _ _).2, fun a h => ?_⟩
  refine readByte_writeBytes_outside _ _ _ _ ?_
  rw [store_length (.int .i64 v)]
  unfold Word8 at h
  show _ ∨ t.toNat + 8 ≤ a
  omega

/-- **Every such schedule meets the assumption about threads.** -/
noncomputable def schedThreads : Threads (sched M gl g e refuse late) M gl g e where
  Live := SchedLive M gl g late
  none := fun _ => ⟨.nil, fun _ h => (List.not_mem_nil h).elim⟩
  keep := fun h ha hr => h.keep ha hr
  create := by
    intro m L J t hm hL hd hi hap hc hw
    simp only [sched, schedOracle, ite_true]
    cases hrf : refuse J.arg m with
    | true =>
      exact ⟨11, m, rfl, fun _ h => h, ⟨rfl, fun _ _ _ _ _ => rfl⟩, .inl ⟨by decide, hL⟩⟩
    | false =>
      -- the memory without the id
      obtain ⟨m1, e1, a1, a2, a3, a4⟩ : ∃ m1, m1 = (if late J.arg then m else runNow M gl g J.arg m) ∧
          m1.allocs = m.allocs ∧ m1.nextAlloc = m.nextAlloc ∧
          (∀ k ∈ m.allocs, ∀ a, In a k → ¬ J.own a → m1.readByte a = m.readByte a) ∧
          (if late J.arg then J.Does M gl g m1 else ∀ a, J.own a → m1.readByte a = J.fin a) := by
        refine ⟨_, rfl, ?_⟩
        cases late J.arg with
        | true => exact ⟨rfl, rfl, fun _ _ _ _ _ => rfl, hd⟩
        | false =>
          have := runNow_step hd
          exact ⟨this.allocs, this.next, this.other, this.own⟩
      rw [← e1]
      obtain ⟨b1, b2, b3⟩ := store_word8 m1 t J.arg
      refine ⟨0, _, rfl, fun r h => bump.room_cells h (b1.trans a1) (b2.trans a2),
        ⟨b1.trans a1, fun k hk a ha hn => ?_⟩, .inr ⟨rfl, J.arg, loadVal_store (.int .i64 J.arg) _ _, ?_⟩⟩
      · exact (b3 a fun h => hn (.inl h)).trans (a3 k hk a ha fun h => hn (.inr (.inl h)))
      · have keepL : SchedLive M gl g late (storeTypedVal m1 t (.int .i64) (.bits .i64 J.arg)) L := by
          refine hL.keep (b1.trans a1) fun x hx a ha => ?_
          obtain ⟨k, hk, hin⟩ := (hL.2 x hx).2.1.live ha
          exact (b3 a fun h => (hw a h).2 x hx ha).trans
            (a3 k hk a hin fun h => (hap x hx a).1 h ha)
        refine ⟨List.pairwise_append.mpr ⟨keepL.1, List.pairwise_singleton _ _, fun x hx y hy => ?_⟩,
          fun x hx => ?_⟩
        · obtain rfl := List.mem_singleton.mp hy
          exact fun a => ⟨(hap x hx a).2, (hap x hx a).1⟩
        · rcases List.mem_append.mp hx with hx | hx
          · exact keepL.2 x hx
          · obtain rfl := List.mem_singleton.mp hx
            refine ⟨rfl, hi.congr (b1.trans a1), ?_⟩
            show if late J.arg then _ else _
            split at a4
            · rename_i hl; rw [ite_eq_left hl]
              exact a4.congr b1 fun a h => b3 a fun h' => (hw a h').1 (.inl h)
            · rename_i hl; rw [ite_eq_right hl]
              exact fun a h => (b3 a fun h' => (hw a h').1 (.inr h)).trans (a4 a h)
  join := by
    intro m L L' J id q hm hL hc hw
    have hne : ("pthread_join" = "pthread_create") = False := by simp
    simp only [sched, schedOracle, hne, ite_true, ite_false]
    obtain ⟨h1, h2, h3⟩ := hL.2 (id, J) (by simp)
    simp only [] at h1 h2 h3
    have hp := List.pairwise_append.mp hL.1
    have hp2 := List.pairwise_cons.mp hp.2.1
    have hap : ∀ x ∈ L ++ L', J.Apart x.2 := fun x hx => by
      rcases List.mem_append.mp hx with hx | hx
      · have := hp.2.2 x hx (id, J) (List.mem_cons_self ..)
        exact fun a => ⟨(this a).2, (this a).1⟩
      · exact hp2.1 x hx
    have hsub : ∀ x ∈ L ++ L', x ∈ L ++ (id, J) :: L' := fun x hx => by
      rcases List.mem_append.mp hx with hx | hx
      · exact List.mem_append_left _ hx
      · exact List.mem_append_right _ (List.mem_cons_of_mem _ hx)
    have hrest : SchedLive M gl g late m (L ++ L') :=
      ⟨List.pairwise_append.mpr ⟨hp.1, hp2.2, fun x hx y hy => hp.2.2 x hx y (List.mem_cons_of_mem _ hy)⟩,
        fun x hx => hL.2 x (hsub x hx)⟩
    cases hl : late id with
    | false =>
      rw [hl] at h3
      exact ⟨m, rfl, fun _ h => h, hrest, h3, rfl, fun _ _ _ _ _ => rfl⟩
    | true =>
      rw [hl] at h3
      have h3' : J.Does M gl g m := h3
      have hs := runNow_step h3'
      rw [← h1] at hs
      refine ⟨_, rfl, fun r h => bump.room_cells h hs.allocs hs.next, ?_, hs.own, hs.allocs,
        fun k hk a ha hn => hs.other k hk a ha fun h => hn (.inr (.inl h))⟩
      refine hrest.keep hs.allocs fun x hx a ha => ?_
      obtain ⟨k, hk, hin⟩ := (hrest.2 x hx).2.1.live ha
      exact hs.other k hk a hin fun h => (hap x hx a).1 h ha

/-! ## Concrete calls -/

namespace Demo

/-- All demos pass the check of the module. -/
theorem demos_ok : parDemos.all (fun P => P.ok 1 && P.ok 3 && P.ok 8) = true := by decide +kernel

theorem refused_not_ok : refused.any (·.ok 3) = false := by decide +kernel

theorem lentMem_wf : WF lentMem :=
  ⟨fun k h => by
    rcases List.mem_cons.mp h with rfl | h
    · exact ⟨by decide, by decide, by decide⟩
    · exact threeMem_wf.sane k h,
    List.pairwise_cons.mpr ⟨fun k h => by
      obtain rfl := List.mem_singleton.mp h
      exact Or.inr (by decide), threeMem_wf.apart⟩⟩

theorem lentMem_borrowed : Borrowed lentMem 4096 threeWords :=
  ⟨by decide, fun _ => ⟨_, List.mem_cons_of_mem _ (List.mem_singleton.mpr rfl), by decide, by decide⟩,
    threeMem_borrowed.bytes⟩

theorem lentMem_room {r : Nat} (h : r < 2 ^ 63) : BumpRoom r lentMem :=
  ⟨fun k h => by
    rcases List.mem_cons.mp h with rfl | h
    · decide
    · obtain rfl := List.mem_singleton.mp h
      decide, by show max 8232 4096 + r < _; omega⟩

/-- The start function of `P` lies at 1048576. -/
def startAt (P : Par) : List (GlobalSym × BitVec 64) := [(startName P.name, 1048576)]

/-- The system for `P` with `W` chunks, for given refused and late threads. -/
noncomputable abbrev sys (P : Par) (W : Nat) (refuse : BitVec 64 → ByteMem → Bool)
    (late : BitVec 64 → Bool) : Allocator :=
  sched (P.parModule W) (startAt P) (startName P.name) 1048576 refuse late

theorem sys_heap {P : Par} {W : Nat} (k : AllocBlock) (h : (sys P W refuse late).Heap k) :
    k.base % 8 = 0 := by
  have : k.base % 16 = 0 := h
  omega

/-- (a) `max_subarray` of 5, -7, 3 with three threads: every premise is met, for all patterns of
refused and late threads. -/
theorem maxSubarray_threads (refuse : BitVec 64 → ByteMem → Bool) (late : BitVec 64 → Bool) :
    Par.RunsAsSeq (maxSubarrayP.parModule 3) maxSubarrayP (sys maxSubarrayP 3 refuse late).oracle
      { mem := lentMem, globals := startAt maxSubarrayP } [.bytes threeWords]
      [.ptr 4096, .bits .i64 24] 8200 := by
  obtain ⟨S, hS⟩ := maxSubarray_splits threeWords (B := 7) (by decide +kernel) (by decide +kernel)
  exact Par.correct_reduce (P := maxSubarrayP) (join := maxJoin) rfl
    (Par.ok_linked (by decide +kernel)) _ schedThreads (by simp [startAt]) sys_heap lentMem_wf
    (.bytes threeWords 4096 lentMem_borrowed .nil) (by decide +kernel) hS
    (fun _ => ⟨_, List.mem_cons_self .., rfl, by decide, by decide +kernel, fun q h => by
      obtain rfl := List.mem_singleton.mp h
      unfold In; decide⟩) (lentMem_room (by decide +kernel))

/-- (b) `out[i] = 2 * a[i] + a[2 - i]` with two threads that both read all of `a`. -/
theorem scale_threads (refuse : BitVec 64 → ByteMem → Bool) (late : BitVec 64 → Bool) :
    Par.RunsAsSeq (scaleP.parModule 2) scaleP (sys scaleP 2 refuse late).oracle
      { mem := lentMem, globals := startAt scaleP }
      [.bytes threeWords, .bytes threeWords, .word .i64 2]
      [.ptr 4096, .bits .i64 24, .ptr 4096, .bits .i64 24, .bits .i64 2] 8200 :=
  Par.correct_slices (P := scaleP) (s := 8) rfl
    (Par.ok_linked (by decide +kernel)) _ schedThreads (by simp [startAt]) sys_heap lentMem_wf
    (.bytes threeWords 4096 lentMem_borrowed (.bytes threeWords 4096 lentMem_borrowed
      (.word .i64 2 .nil))) (by decide +kernel) (by decide +kernel)
    (fun _ => ⟨_, List.mem_cons_self .., rfl, by decide, by decide +kernel, fun q h => by
      have h : q ∈ [4096#64, 4096#64] := h
      have : q = 4096#64 := by simpa using h
      subst this
      unfold In; decide⟩) (lentMem_room (by decide +kernel))

/-- What the two calls leave in the caller's buffer. -/
theorem threads_values :
    maxSubarrayP.seq.denote [.bytes threeWords] = .buf (ofWords [1, 5, 3, 5]) ∧
    scaleP.seq.denote [.bytes threeWords, .bytes threeWords, .word .i64 2] =
      .buf (ofWords [13, -21, 11]) := by decide +kernel

end Demo

end LeanNative.Loop
