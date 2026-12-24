import LeanNative.Proofs.Par.LL.Calc

/-!
# The premise about threads can be met

`sched` takes the answers of an oracle `O` and adds the two thread operations. The id of a thread is the
pointer to its arguments. `pthread_join` runs the start function on the memory it finds. What
`pthread_create` does before is a parameter: `refuse` says which threads do not start, and `mix` how far a
thread has come when `pthread_create` returns. It gives the content of every byte that the job changes, so
one byte may be done, the next not begun and a third hold an intermediate value:

* `atOnce`: every job is done before the parent goes on.
* `late`: nothing is done before the join.
* `halves`: of all jobs some bytes are done and some not, so the jobs overlap in time.
* `reversed`: a job is late if a later one is at once, so they finish in another order than they started.

`Schedule.threads`: `Threads` holds for every `refuse` and `mix`. What a thread does between two later calls
of the parent is not shown: the oracle keeps no record of who runs. By `Threads` no code of ours can see it.

This shows that the premise is consistent, not that a system with real threads meets it.
-/

set_option linter.unusedSimpArgs false
set_option autoImplicit false

namespace ThreadRules.LL

open LeanNative.Backend.TargetIR LeanNative.Backend.LLVMAst

/-! ## Stores -/

def put (m : ByteMem) (p : Nat) (v : BitVec 64) : ByteMem := storeTypedVal m (BitVec.ofNat 64 p) (.int .i64) (.bits .i64 v)

theorem put_allocs (m : ByteMem) (p : Nat) (v : BitVec 64) : (put m p v).allocs = m.allocs := (writeBytes_allocs _ _ _).1

theorem put_word (m : ByteMem) (p : Nat) (v : BitVec 64) : word (put m p v) p = .bits .i64 v := by
  have hlen : (serializeTypedVal (.int .i64) (.bits .i64 v)).length = 8 := rfl
  have hr := ByteMem.readBytesAt_writeBytesAt_same m (BitVec.ofNat 64 p).toNat (serializeTypedVal (.int .i64) (.bits .i64 v))
  rw [hlen] at hr
  have hs : serializeTypedVal (.int .i64) (.bits .i64 v) = ByteMem.initBytes (ByteMem.bvToLEBytes 8 v) := rfl
  have hb : IntWidth.i64.byteSize = 8 := rfl
  have hv : ByteMem.bvFromLEBytes IntWidth.i64.bits (ByteMem.bvToLEBytes 8 v) = v :=
    ByteMem.bvFromLEBytes_bvToLEBytes 8 v (by decide)
  unfold word loadVal put storeTypedVal
  rw [show (LLVMType.int IntWidth.i64).byteSize = 8 from rfl, hr]
  rw [hs] at hlen ⊢
  rw [deserializeVal, deserializeValAux, hb, List.take_of_length_le (by omega), ByteMem.bytesToBv?_initBytes, hv]

theorem put_other (m : ByteMem) {p : Nat} (hp : p < 2 ^ 64) (v : BitVec 64) {a : Nat} (h : ¬ Word8 p a) :
    (put m p v).readByte a = m.readByte a := by
  have hlen : (serializeTypedVal (.int .i64) (.bits .i64 v)).length = 8 := rfl
  refine readByte_writeBytes_outside _ _ _ _ ?_
  rw [hlen, ofNat_toNat hp]
  unfold Word8 at h; omega

theorem Cell.lt {m : ByteMem} (hm : Heap m) {p : Nat} (h : Cell m p) : p < 2 ^ 64 := by have := hm.lt h; omega

namespace Schedule

variable (O : Oracle) (Room : Nat → ByteMem → Prop) (M : LLVMModule) (gl : List (GlobalSym × BitVec 64))
  (g : GlobalSym) (e : BitVec 64)

/-! ## Running a job in one piece -/

/-- The start function, called with `a`, returns `x.1` and leaves `x.2`, whatever the oracle. -/
def StartRuns (m : ByteMem) (a : BitVec 64) (x : BitVec 64 × ByteMem) : Prop :=
  ∀ O : Oracle, Gives M O gl (.ptr 0) g [.ptr a] m (.ptr x.1) x.2

theorem runs_eq {m : ByteMem} {a : BitVec 64} {x y : BitVec 64 × ByteMem} (h : StartRuns M gl g m a x) (h' : StartRuns M gl g m a y) : x = y := by
  obtain ⟨F, h⟩ := h (fun _ _ _ => none) { mem := m, globals := gl } (some "r") rfl rfl
  obtain ⟨F', h'⟩ := h' (fun _ _ _ => none) { mem := m, globals := gl } (some "r") rfl rfl
  have e := (h (max F F') (by omega)).symm.trans (h' (max F F') (by omega))
  simp only [back, bindReg, Sum.inr.injEq, ExecState.mk.injEq, List.cons.injEq, Prod.mk.injEq, LLVMVal.ptr.injEq, true_and, and_true] at e
  exact Prod.ext (by simp [e]) (by simp [e])

open Classical in
/-- What the start function returns for `a`, and the memory after it. -/
noncomputable def run (m : ByteMem) (a : BitVec 64) : BitVec 64 × ByteMem :=
  if h : ∃ x, StartRuns M gl g m a x then (h.choose.1, { h.choose.2 with nextAlloc := m.nextAlloc })
  else (0, m)

theorem run_step {m : ByteMem} {J : Job} (hm : Heap m) (h : J.Does M gl g m) :
    (run M gl g m J.arg).1 = J.ret ∧ J.Step m (run M gl g m J.arg).2 ∧
      (run M gl g m J.arg).2.nextAlloc = m.nextAlloc := by
  obtain ⟨m1, hs, hg⟩ := h m hm (.same rfl) fun _ _ => rfl
  have hx : ∃ x, StartRuns M gl g m J.arg x := ⟨(J.ret, m1), hg⟩
  have hc : hx.choose = (J.ret, m1) := runs_eq M gl g hx.choose_spec hg
  have : run M gl g m J.arg = (J.ret, { m1 with nextAlloc := m.nextAlloc }) := by
    unfold run; rw [dite_eq_left hx, hc]
  rw [this]
  exact ⟨rfl, ⟨hs.allocs, hs.own, hs.other⟩, rfl⟩

/-! ## The oracle -/

variable (refuse : BitVec 64 → ByteMem → Bool) (mix : BitVec 64 → ByteMem → Nat → MemByte → MemByte)

/-- The memory when `pthread_create` returns, but for the id: a byte that the job changes holds what `mix`
says, given the memory before and the final byte; the others are as before. -/
noncomputable def begun (m : ByteMem) (a : BitVec 64) : ByteMem :=
  let r := (run M gl g m a).2
  { m with cells := (r.cells ++ m.cells).map fun c =>
      (c.1, if r.readByte c.1 = m.readByte c.1 then m.readByte c.1 else mix a m c.1 (r.readByte c.1)) }

/-- A refused start returns 11, `EAGAIN`. -/
noncomputable def sched : Oracle := fun f args m =>
  if f = "pthread_create" then
    match args with
    | [.ptr t, .ptr _, .ptr e', .ptr a] =>
      if e' = e then
        if refuse a m then some ⟨some (.bits .i32 11), m⟩
        else some ⟨some (.bits .i32 0), put (begun M gl g mix m a) t.toNat a⟩
      else none
    | _ => none
  else if f = "pthread_join" then
    match args with
    | [.bits .i64 id, .ptr q] =>
      some ⟨some (.bits .i32 0), put (run M gl g m id).2 q.toNat (run M gl g m id).1⟩
    | _ => none
  else O f args m

theorem sched_other {f : GlobalSym} (h1 : f ≠ "pthread_create") (h2 : f ≠ "pthread_join")
    (args : List LLVMVal) (m : ByteMem) : sched O M gl g e refuse mix f args m = O f args m := by
  simp [sched, h1, h2]

theorem readCells_map (f : Nat → MemByte) (p : Nat) (l : List (Nat × MemByte)) :
    ByteMem.readCells p (l.map fun c => (c.1, f c.1)) = (ByteMem.readCells p l).map fun _ => f p := by
  induction l with
  | nil => rfl
  | cons c l ih =>
    simp only [List.map_cons, ByteMem.readCells]
    split
    · rename_i h; rw [beq_iff_eq] at h; rw [h]; rfl
    · exact ih

theorem readCells_append (p : Nat) (l l' : List (Nat × MemByte)) :
    ByteMem.readCells p (l ++ l') = (ByteMem.readCells p l).or (ByteMem.readCells p l') := by
  induction l with
  | nil => rfl
  | cons c l ih =>
    simp only [List.cons_append, ByteMem.readCells]
    split
    · rfl
    · exact ih

theorem begun_byte (m : ByteMem) (a : BitVec 64) (p : Nat) :
    (begun M gl g mix m a).readByte p = if (run M gl g m a).2.readByte p = m.readByte p then m.readByte p
      else mix a m p ((run M gl g m a).2.readByte p) := by
  generalize hr : (run M gl g m a).2 = r
  let F q := if r.readByte q = m.readByte q then m.readByte q else mix a m q (r.readByte q)
  have e : (begun M gl g mix m a).readAt p = ((r.readAt p).or (m.readAt p)).map fun _ => F p := by
    unfold begun
    rw [hr]
    exact (readCells_map F p _).trans (by rw [readCells_append]; rfl)
  show (begun M gl g mix m a).readByte p = F p
  rw [ByteMem.readByte, e]
  cases h1 : r.readAt p <;> cases h2 : m.readAt p <;> try rfl
  have : r.readByte p = m.readByte p := by simp only [ByteMem.readByte, h1, h2]
  show _ = if r.readByte p = m.readByte p then m.readByte p else _
  rw [ite_eq_left this, ByteMem.readByte, h2]; rfl

/-- What `mix` says is really there: any byte that the job changes. -/
theorem begun_own {m : ByteMem} {J : Job} (hm : Heap m) (h : J.Does M gl g m) {p : Nat} (hp : J.own p)
    (hf : J.fin p ≠ m.readByte p) : (begun M gl g mix m J.arg).readByte p = mix J.arg m p (J.fin p) := by
  have := (run_step M gl g hm h).2.1.own p hp
  rw [begun_byte, this, ite_eq_right hf]

theorem begun_ok {m : ByteMem} {J : Job} (hm : Heap m) (h : J.Does M gl g m) :
    SameBut J.own m (begun M gl g mix m J.arg) ∧ (begun M gl g mix m J.arg).nextAlloc = m.nextAlloc := by
  refine ⟨⟨rfl, fun k hk a ha hn => ?_⟩, rfl⟩
  rw [begun_byte, ite_eq_left ((run_step M gl g hm h).2.1.other k hk a ha hn)]

/-! Some schedules -/

abbrev atOnce : BitVec 64 → ByteMem → Nat → MemByte → MemByte := fun _ _ _ b => b
abbrev late : BitVec 64 → ByteMem → Nat → MemByte → MemByte := fun _ m p _ => m.readByte p
/-- Bytes at even addresses are done, those at odd ones are not. -/
abbrev halves : BitVec 64 → ByteMem → Nat → MemByte → MemByte := fun _ m p b => if p % 2 = 0 then b else m.readByte p
/-- The threads with an argument below `a` are late, the others run at once. -/
abbrev reversed (a : BitVec 64) : BitVec 64 → ByteMem → Nat → MemByte → MemByte := fun x m p b =>
  if x.toNat < a.toNat then m.readByte p else b

/-! ## The premise -/

/-- Running jobs do not overlap, and each can still be run from its beginning. -/
def Live (m : ByteMem) (L : List (BitVec 64 × Job)) : Prop :=
  L.Pairwise (fun x y => x.2.Apart y.2) ∧
    ∀ x ∈ L, Heap m ∧ x.1 = x.2.arg ∧ x.2.Inside m ∧ x.2.Does M gl g m

variable {O Room M gl g e refuse mix} {H : List GlobalSym}

theorem Live.keep {m m' : ByteMem} {L : List (BitVec 64 × Job)} (h : Live M gl g m L) (hm' : Heap m')
    (hs : ∀ x ∈ L, x.2.Stays m m') (hr : ∀ x ∈ L, ∀ a, x.2.touches a → m'.readByte a = m.readByte a) :
    Live M gl g m' L := by
  refine ⟨h.1, fun x hx => ?_⟩
  obtain ⟨h0, h1, h2, h3⟩ := h.2 x hx
  exact ⟨hm', h1, h2.keep (hs x hx), h3.move h0 (hs x hx) fun a ha => hr x hx a (.inl ha)⟩

/-- A step that writes nothing a running job touches. -/
theorem Live.step {m m' : ByteMem} {L : List (BitVec 64 × Job)} {X : Nat → Prop} (h : Live M gl g m L)
    (hm : Heap m) (hs : SameBut X m m') (hX : ∀ x ∈ L, ∀ a, X a → ¬ x.2.touches a) : Live M gl g m' L :=
  h.keep (hm.same hs.1) (fun _ _ => .same hs.1) fun x hx a ha => by
    obtain ⟨k, hk, hin⟩ := (h.2 x hx).2.2.1.live ha
    exact hs.2 k hk a hin fun hx' => hX x hx a hx' ha

/-- Then store a word. -/
theorem put_same {m m' : ByteMem} {X : Nat → Prop} (h : SameBut X m m') {t : Nat} (ht : t < 2 ^ 64)
    (v : BitVec 64) : SameBut (fun a => Word8 t a ∨ X a) m (put m' t v) :=
  ⟨(put_allocs _ _ _).trans h.1, fun k hk a ha hn =>
    (put_other m' ht v fun h => hn (.inl h)).trans (h.2 k hk a ha fun h => hn (.inr h))⟩

theorem put_next (m : ByteMem) (t : Nat) (v : BitVec 64) : (put m t v).nextAlloc = m.nextAlloc :=
  (writeBytes_allocs _ _ _).2

/-- **Every such schedule meets the premise**, if the room depends on the allocator's data only. -/
noncomputable def threads (hR : ∀ {r : Nat} {m m' : ByteMem}, Room r m → m'.allocs = m.allocs →
    m'.nextAlloc = m.nextAlloc → Room r m') : Threads (sched O M gl g e refuse mix) Room H M gl g e where
  Live := Live M gl g
  cost := 0
  none := fun _ => ⟨.nil, fun _ h => nomatch h⟩
  call := fun _ _ h h1 h2 h3 => h.keep h1 h2 h3
  work := fun hm h _ _ ha hs _ => h.step hm ⟨hs.allocs, hs.other⟩ fun x hx a => (ha x hx a).1
  create := by
    intro m L J t _ hm hL hd hi hap hc hw
    have ht := Cell.lt hm hc
    simp only [sched, ite_true]
    cases hrf : refuse J.arg m with
    | true => exact ⟨11, m, rfl, fun _ h => h, ⟨rfl, fun _ _ _ _ _ => rfl⟩, .inl ⟨by decide, hL⟩⟩
    | false =>
      obtain ⟨h1, h2⟩ := begun_ok M gl g mix hm hd
      rw [ofNat_toNat ht]
      have h3 := put_same h1 ht J.arg
      have h4 : ∀ a, Word8 t a ∨ J.own a → ¬ J.reads a := fun a h ha => h.elim
        (fun h => (hw a h).1 (.inl ha)) (hi.apart a ha)
      refine ⟨0, _, rfl, fun r h => hR h h3.1 ((put_next _ _ _).trans h2),
        ⟨h3.1, fun k hk a ha hn => h3.2 k hk a ha fun h => hn (h.elim .inl fun h => .inr (.inl h))⟩,
        .inr ⟨rfl, J.arg, put_word _ _ _, ?_⟩⟩
      have keepL := hL.step hm h3 fun x hx a h => h.elim (fun h => (hw a h).2 x hx) ((hap x hx a).1)
      refine ⟨List.pairwise_append.mpr ⟨keepL.1, List.pairwise_singleton _ _, fun x hx y hy => ?_⟩,
        fun x hx => ?_⟩
      · obtain rfl := List.mem_singleton.mp hy
        exact fun a => ⟨(hap x hx a).2, (hap x hx a).1⟩
      · rcases List.mem_append.mp hx with hx | hx
        · exact keepL.2 x hx
        · obtain rfl := List.mem_singleton.mp hx
          refine ⟨hm.same h3.1, rfl, hi.keep (.same h3.1), hd.move hm (.same h3.1) fun a ha => ?_⟩
          obtain ⟨k, hk, hin⟩ := hi.reads a ha
          exact h3.2 k hk a hin fun h => h4 a h ha
  join := by
    intro m L L' J id q hm hL hc hw
    have hq := Cell.lt hm hc
    have hne : ("pthread_join" = "pthread_create") = False := by simp
    simp only [sched, hne, ite_true, ite_false]
    have hmem : (id, J) ∈ L ++ (id, J) :: L' := List.mem_append_right _ (List.mem_cons_self ..)
    obtain ⟨_, h1, _, h3⟩ := hL.2 _ hmem
    simp only [] at h1 h3
    subst h1
    have hp := List.pairwise_append.mp hL.1
    have hp2 := List.pairwise_cons.mp hp.2.1
    have hap : ∀ x ∈ L ++ L', J.Apart x.2 := fun x hx => by
      rcases List.mem_append.mp hx with hx | hx
      · have := hp.2.2 x hx (J.arg, J) (List.mem_cons_self ..)
        exact fun a => ⟨(this a).2, (this a).1⟩
      · exact hp2.1 x hx
    have hsub : ∀ x ∈ L ++ L', x ∈ L ++ (J.arg, J) :: L' := fun x hx => by
      rcases List.mem_append.mp hx with hx | hx
      · exact List.mem_append_left _ hx
      · exact List.mem_append_right _ (List.mem_cons_of_mem _ hx)
    have hrest : Live M gl g m (L ++ L') :=
      ⟨List.pairwise_append.mpr ⟨hp.1, hp2.2, fun x hx y hy => hp.2.2 x hx y (List.mem_cons_of_mem _ hy)⟩,
        fun x hx => hL.2 x (hsub x hx)⟩
    obtain ⟨g1, g2, g3⟩ := run_step M gl g hm h3
    have h5 := put_same (t := q) ⟨g2.allocs, g2.other⟩ hq (run M gl g m J.arg).1
    rw [ofNat_toNat hq]
    refine ⟨_, rfl, fun r h => hR h h5.1 ((put_next _ _ _).trans g3),
      hrest.step hm h5 fun x hx a h => h.elim (fun h => hw a h x (hsub x hx)) ((hap x hx a).1),
      fun a ha => (put_other _ hq _ fun h => hw a h _ hmem (.inr ha)).trans (g2.own a ha),
      by rw [put_word, g1],
      ⟨h5.1, fun k hk a ha hn => h5.2 k hk a ha fun h => hn (h.elim .inl fun h => .inr (.inl h))⟩⟩

end Schedule

end ThreadRules.LL
