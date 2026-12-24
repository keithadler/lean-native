import LeanNative.Roadmap.Loop.ParArgs
import LeanNative.Roadmap.Loop.ParKernel
import LeanNative.Roadmap.Loop.ParRound

/-! # The worker and the start function do their job -/

set_option linter.unusedSimpArgs false

namespace LeanNative.Loop

open LeanNative.Backend.TargetIR LeanNative.Backend.LLVMAst
open ThreadRules (startFn spawnFn joinFn startName spawnName joinName workerName)

/-- Address `a` holds a byte of an array among the arguments. -/
def Touch : List Arg → List LLVMVal → Nat → Prop
  | .word _ _ :: xs, _ :: vs, a => Touch xs vs a
  | .bytes b :: xs, .ptr p :: _ :: vs, a => (p.toNat ≤ a ∧ a < p.toNat + b.size) ∨ Touch xs vs a
  | _, _, _ => False

variable {m m' : ByteMem} {ps : List PTy} {xs : List Arg} {vs : List LLVMVal}

/-- The arrays may lie in other blocks, if each is still in one piece. -/
theorem ArgsRep.moved (h : ArgsRep m ps xs vs)
    (hk : ∀ k ∈ m.allocs, ∀ p n, 0 < n → k.base ≤ p → p + n ≤ k.base + k.size →
      (∀ a, p ≤ a → a < p + n → Touch xs vs a) → Readable m' p n)
    (hb : ∀ a, Touch xs vs a → m'.readByte a = m.readByte a) : ArgsRep m' ps xs vs := by
  induction h with
  | nil => exact .nil
  | word w v _ ih => exact .word w v (ih hk hb)
  | bytes b p hbo _ ih =>
    refine .bytes b p ⟨hbo.small, fun h0 => ?_, fun i hi => ?_⟩
      (ih (fun k h p n h0 h1 h2 h3 => hk k h p n h0 h1 h2 fun a g1 g2 => .inr (h3 a g1 g2))
        fun a ha => hb a (.inr ha))
    · obtain ⟨k, h1, h2, h3⟩ := hbo.live h0
      exact hk k h1 _ _ (by omega) h2 h3 fun a g1 g2 => .inl ⟨g1, g2⟩
    · rw [hb _ (.inl ⟨by omega, by omega⟩)]; exact hbo.bytes i hi

theorem ArgsRep.congr (h : ArgsRep m ps xs vs) (hk : ∀ k ∈ m.allocs, k ∈ m'.allocs)
    (hb : ∀ a, Touch xs vs a → m'.readByte a = m.readByte a) : ArgsRep m' ps xs vs :=
  h.moved (fun k h _ _ _ h1 h2 _ => ⟨k, hk k h, h1, h2⟩) hb

/-- A touched byte lies in a live block, in which the pointer lies too. -/
theorem ArgsRep.touch (h : ArgsRep m ps xs vs) {a : Nat} (ha : Touch xs vs a) :
    ∃ k ∈ m.allocs, In a k ∧ ∃ q ∈ inputPtrs xs vs, In q.toNat k := by
  induction h with
  | nil => exact ha.elim
  | word w v _ ih => exact ih ha
  | bytes b p hbo _ ih =>
    simp only [inputPtrs]
    rcases ha with ha | ha
    · have h0 : b.size ≠ 0 := by omega
      obtain ⟨k, h1, h2, h3⟩ := hbo.live h0
      exact ⟨k, h1, ⟨by omega, by omega⟩, p, by rw [ite_eq_right h0]; exact List.mem_cons_self ..,
        ⟨by omega, by omega⟩⟩
    · obtain ⟨k, h1, h2, q, h3, h4⟩ := ih ha
      refine ⟨k, h1, h2, q, ?_, h4⟩
      split
      · exact h3
      · exact List.mem_cons_of_mem _ h3

theorem ArgsRep.fits (h : ArgsRep m ps xs vs) : Fits (argTys ps) vs := by
  induction h with
  | nil => exact .nil
  | word w v _ ih => exact .cons (.int w v) ih
  | bytes b p _ _ ih => exact .cons (.ptr p) (.cons (.int .i64 _) ih)

theorem ArgsRep.append {qs : List PTy} {ys : List Arg} {us : List LLVMVal}
    (h : ArgsRep m ps xs vs) (h' : ArgsRep m qs ys us) :
    ArgsRep m (ps ++ qs) (xs ++ ys) (vs ++ us) := by
  induction h with
  | nil => exact h'
  | word w v _ ih => exact .word w v ih
  | bytes b p hb _ ih => exact .bytes b p hb ih

theorem ArgsRep.words (h : ArgsRep m ps xs vs) (a b : Nat) :
    Touch (Par.chunkArgs xs a b) (vs ++ [.bits .i64 (BitVec.ofNat 64 a), .bits .i64 (BitVec.ofNat 64 b)]) =
      Touch xs vs ∧
    inputPtrs (Par.chunkArgs xs a b)
      (vs ++ [.bits .i64 (BitVec.ofNat 64 a), .bits .i64 (BitVec.ofNat 64 b)]) = inputPtrs xs vs := by
  unfold Par.chunkArgs
  induction h with
  | nil => exact ⟨rfl, rfl⟩
  | word w v _ ih => exact ih
  | bytes c p _ _ ih =>
    refine ⟨?_, ?_⟩
    · funext x
      simp only [List.cons_append, Touch, ih.1]
    · simp only [List.cons_append, inputPtrs, ih.2]

/-- The same as `Job.Does` for the worker `g`, which returns the word 0; it does not allocate either. -/
def _root_.ThreadRules.LL.Job.Works (M : LLVMModule) (gl : List (GlobalSym × BitVec 64))
    (g : GlobalSym) (J : Job) (m : ByteMem) : Prop :=
  ∀ m1 : ByteMem, WF m1 → J.Stays m m1 → (∀ a, J.reads a → m1.readByte a = m.readByte a) →
    ∃ m', J.Step m1 m' ∧ m'.nextAlloc = m1.nextAlloc ∧
      ∀ (O : Oracle) (st : ExecState) (dst : Option RegName), st.mem = m1 →
        st.globals = gl → Calls M O st dst (.int .i64) g [.ptr J.arg]
          (back st dst (.int .i64) (some (.bits .i64 0#64)) m')

theorem _root_.ThreadRules.LL.Job.Works.runs {M : LLVMModule} {gl : List (GlobalSym × BitVec 64)}
    {g : GlobalSym} {J : Job} {m : ByteMem} (h : J.Works M gl g m) :
    J.Runs M gl (.int .i64) g [.ptr J.arg] (.bits .i64 0#64) m := fun m1 h1 h2 h3 =>
  have ⟨m', g1, _, g2⟩ := h m1 h1.wf h2 h3
  ⟨m', g1, g2⟩

namespace Par

theorem chunk_params (P : Par) : P.chunk.params = P.params ++ [.word .i64, .word .i64] := by
  unfold chunk; cases P.kind <;> rfl

theorem chunk_into (P : Par) : P.chunk.out.isInto = true := by
  unfold chunk; cases P.kind <;> rfl

theorem combine_into (P : Par) (W : Nat) : (P.combine W).out.isInto = true := by
  unfold combine; cases P.kind <;> rfl

theorem combine_params (P : Par) (W : Nat) : (P.combine W).params = [.bytes] := by
  unfold combine; cases P.kind <;> rfl

theorem chunk_args {P : Par} (h : ArgsRep m P.params xs vs) (a b : Nat) :
    ArgsRep m P.chunk.params (chunkArgs xs a b)
      (vs ++ [.bits .i64 (BitVec.ofNat 64 a), .bits .i64 (BitVec.ofNat 64 b)]) := by
  rw [chunk_params]
  exact h.append (.word .i64 _ (.word .i64 _ .nil))

/-- All external functions and the seven functions of `parModule P W` are where they should be. -/
structure Hosts (M : LLVMModule) (P : Par) (W : Nat) : Prop where
  fns : ∀ fn ∈ P.parFns W, M.fns.find? (fun f => f.name == fn.name) = some fn
  ext : ∀ g, g = "calloc" ∨ g = "free" ∨ g = "pthread_create" ∨ g = "pthread_join" →
    M.fns.find? (fun f => f.name == g) = none

/-- What a call of the chunk is given. -/
structure Call where
  a : Nat
  b : Nat
  p : Nat
  z : BitVec 64

/-- The LLVM values of a call of `P.chunk`. -/
def Call.vals (C : Call) (vs : List LLVMVal) : List LLVMVal :=
  (vs ++ [.bits .i64 (BitVec.ofNat 64 C.a), .bits .i64 (BitVec.ofNat 64 C.b)]) ++
    [.ptr (BitVec.ofNat 64 C.p), .bits .i64 C.z]

/-- The job of the chunk called with `C`, its arguments at address `at_`. -/
def job (P : Par) (xs : List Arg) (vs : List LLVMVal) (at_ : Nat) (C : Call) : Job where
  arg := BitVec.ofNat 64 at_
  reads a := (at_ ≤ a ∧ a < at_ + P.argBytes) ∨ Touch xs vs a
  own a := C.p ≤ a ∧ a < C.p + C.z.toNat
  fin a := .init (getB (P.chunk.denote (chunkArgs xs C.a C.b)).bytes (a - C.p)).toBitVec
  ret := 0

variable {P : Par} {M : LLVMModule} {gl : List (GlobalSym × BitVec 64)}

theorem fits_vals (h : ArgsRep m P.params xs vs) (C : Call) : Fits P.slotTys (C.vals vs) := by
  unfold slotTys
  exact (chunk_args h C.a C.b).fits.append (.cons (.ptr _) (.cons (.int .i64 _) .nil))

/-- What a chunk needs of the memory in which it is called. -/
structure Ready (P : Par) (xs : List Arg) (vs : List LLVMVal) (at_ : Nat) (C : Call) (m : ByteMem) :
    Prop where
  wf : WF m
  args : ArgsRep m P.params xs vs
  slots : Slots m at_ P.slotTys (C.vals vs)
  area : Readable m at_ P.argBytes
  apart : ∀ a, (at_ ≤ a ∧ a < at_ + P.argBytes) → ¬ (C.p ≤ a ∧ a < C.p + C.z.toNat)
  size : C.z = P.chunk.outSize (chunkArgs xs C.a C.b)
  small : C.p < 2 ^ 64
  lent : Lent m xs vs (BitVec.ofNat 64 C.p) C.z
  ok : P.chunk.inBounds (chunkArgs xs C.a C.b) = true

theorem argBytes_pos (P : Par) : 0 < P.argBytes := by
  simp [argBytes, slotTys, slot64]

/-- The chunk may be called later, in any memory that still has what it was given. -/
theorem Ready.stays {at_ : Nat} {C : Call} (h : Ready P xs vs at_ C m) (hm : WF m')
    (hs : (P.job xs vs at_ C).Stays m m')
    (hr : ∀ a, (P.job xs vs at_ C).reads a → m'.readByte a = m.readByte a) :
    Ready P xs vs at_ C m' where
  wf := hm
  args := h.args.moved (fun k hk p n h0 h1 h2 h3 => by
    obtain ⟨k', g1, _, _, g4, g5, _⟩ := hs.reads k hk p n h0 h1 h2 fun a g1 g2 => .inr (h3 a g1 g2)
    exact ⟨k', g1, g4, g5⟩) fun a ha => hr a (.inr ha)
  slots := h.slots.congr (fits_vals h.args C) (h.area.lt h.wf) fun a g1 g2 => hr a (.inl ⟨g1, g2⟩)
  area := by
    obtain ⟨k, hk, h1, h2⟩ := h.area
    obtain ⟨k', g1, _, _, g4, g5, _⟩ := hs.reads k hk at_ P.argBytes (argBytes_pos P) h1 h2
      fun a g1 g2 => .inl ⟨g1, g2⟩
    exact ⟨k', g1, g4, g5⟩
  apart := h.apart
  size := h.size
  small := h.small
  lent := fun h0 => by
    obtain ⟨k, hk, hw, h1, h2, h3⟩ := h.lent h0
    rw [ofNat_toNat h.small] at h1 h2 ⊢
    obtain ⟨k', g1, g2, g3, g4, g5, g6⟩ := hs.own k hk C.p C.z.toNat (by omega) h1 h2
      fun a g1 g2 => ⟨g1, g2⟩
    refine ⟨k', g1, g6 hw, g4, g5, fun q hq hin => h3 q hq ?_⟩
    unfold In at *; omega
  ok := h.ok

theorem worker_works {at_ : Nat} {C : Call} (hq : Quiet P.chunk) (hb : P.argBytes < 2 ^ 63)
    (hn : reserved.contains (workerName P.name) = false)
    (hc : M.fns.find? (fun f => f.name == P.chunk.name) = some (lower P.chunk))
    (hw : M.fns.find? (fun f => f.name == workerName P.name) = some P.workerFn)
    (h0 : Ready P xs vs at_ C m) :
    (P.job xs vs at_ C).Works M gl (workerName P.name) m := by
  intro m1 h1 h2 h3
  have h := h0.stays h1 h2 h3
  have hl : Lent m1 (chunkArgs xs C.a C.b)
      (vs ++ [.bits .i64 (BitVec.ofNat 64 C.a), .bits .i64 (BitVec.ofNat 64 C.b)])
      (BitVec.ofNat 64 C.p) (P.chunk.outSize (chunkArgs xs C.a C.b)) := by
    unfold Lent; rw [(h.args.words C.a C.b).2, ← h.size]; exact h.lent
  obtain ⟨m', hf, hx, hrun⟩ := quiet_call hq hc gl h.wf (chunk_args h.args C.a C.b) h.ok hl
  rw [← h.size] at hf hrun
  have ep : (BitVec.ofNat 64 C.p).toNat = C.p := ofNat_toNat h.small
  refine ⟨m', ⟨hf.1, fun a g => ?_, fun k hk a g1 g2 => ?_⟩, hx, fun O st dst e1 e2 => ?_⟩
  · obtain ⟨b, hb1, hb2, hb3⟩ := hf.2.2
    have g : C.p ≤ a ∧ a < C.p + C.z.toNat := g
    have := hb3 (a - C.p) (by omega)
    rw [ep, show C.p + (a - C.p) = a by omega] at this
    rw [this]
    simp only [job, hb1, Res.bytes]
  · refine hf.2.1 k hk a g1 ?_
    rw [ep]; exact g2
  · subst e1; subst e2
    let s0 : ExecState := { mem := st.mem, globals := st.globals }
    let s1 := bindReg s0 (rn 0) (.ptr (BitVec.ofNat 64 at_))
    obtain ⟨s2, r2, _, hm2, hg2, ho⟩ := getArgs_ok (fits_vals h.args C) (p := reg 0) (b := at_) (a := 0)
      (n := 1) (st := s1) h.wf (.reg 0 (by omega)) (eval_reg_bind _ _ _) (by rw [Nat.add_zero]; exact h.area)
      (by rw [Nat.zero_add]; exact hb) h.slots
    have hcall := hrun O s2 (some "x") hm2 hg2
    refine Calls.fn (fn := P.workerFn) (s := s1) hn hw rfl rfl rfl ?_
    exact Ends.ret (st' := back s2 (some "x") ptrTy (some (.ptr (BitVec.ofNat 64 C.p))) m') rfl
      ((Steps.of_all r2).append (Steps.call ho hcall)) fun _ _ => rfl

end Par

/-! ## The three functions for thread operations -/

section
variable {M : LLVMModule} {gl : List (GlobalSym × BitVec 64)} {f : String}

theorem start_does {J : Job} (hn : reserved.contains (startName f) = false)
    (hs : M.fns.find? (fun g => g.name == startName f) = some (startFn f))
    (hr : J.ret = 0) (h : J.Works M gl (workerName f) m) : J.Does M gl (startName f) m := by
  intro m1 h1 h2 h2'
  obtain ⟨m', h3, _, h4⟩ := h m1 h1.wf h2 h2'
  refine ⟨m', h3, fun O st dst e1 e2 => ?_⟩
  subst e1; subst e2; rw [hr]
  show Calls M O st dst ptrTy (startName f) [.ptr J.arg]
    (back st dst ptrTy (some (.ptr (BitVec.zeroExtend 64 0#64))) m')
  let s1 := bindReg { mem := st.mem, globals := st.globals } "a" (.ptr J.arg)
  refine Calls.fn (fn := startFn f) (s := s1) hn hs rfl rfl rfl ?_
  exact Ends.ret (st' := bindReg (back s1 (some "r") (.int .i64) (some (.bits .i64 0#64)) m') "p"
      (.ptr (BitVec.zeroExtend 64 0#64))) rfl
    ((Steps.call rfl (h4 O s1 (some "r") rfl rfl)).append (Steps.one fun _ => rfl)) fun _ _ => rfl

theorem step_gepi (rc : RunCall) (st : ExecState) (d : RegName) {p o : Operand} {a v : BitVec 64}
    (hp : evalOperand st p = .ptr a) (ho : evalOperand st o = .bits .i64 v) (hv : v.toNat < 2 ^ 63)
    (hin : st.mem.inboundsInAlloc a.toNat ((a.toNat + v.toNat : Nat) : Int) = true) :
    stepInstrBy rc st (.getelementptr d true (.int .i8) p [(.i64, o)]) =
      .inr (bindReg st d (.ptr (BitVec.ofNat 64 (a.toNat + v.toNat)))) := by
  have hi : bvSigned .i64 v = (v.toNat : Int) := (bvSigned_eq .i64 v).trans (toInt_small hv)
  simp only [stepInstrBy, hp, gepResult, List.any_cons, List.any_nil, ho, isPoison,
    Bool.or_false, Bool.false_eq_true, ite_false, List.mapM_cons, List.mapM_nil, ↓reduceDIte,
    Option.pure_def, Option.bind_eq_bind, Option.bind_some, gepOffset, gepIndexSigned, hi,
    LLVMType.byteSize, IntWidth.byteSize]
  have e : (Int.ofNat a.toNat + Int.ofNat 1 * (v.toNat : Int)) = ((a.toNat + v.toNat : Nat) : Int) := by
    simp
  rw [e, hin, ite_eq_right (by simp), ite_eq_right (by omega)]
  rfl

/-- `at_` inside the newest block: no poison. -/
theorem step_at (rc : RunCall) {st : ExecState} {r obj : String} {c n : Nat} {kc : AllocBlock}
    {rest : List AllocBlock} (h : evalOperand st (.reg obj) = .ptr (BitVec.ofNat 64 c))
    (hk : st.mem.allocs = kc :: rest) (h1 : kc.base ≤ c) (h2 : c + n ≤ kc.base + kc.size)
    (h3 : c < 2 ^ 64) (hn : n < 2 ^ 63) :
    stepInstrBy rc st (ThreadRules.at_ r obj n) = .inr (bindReg st r (.ptr (BitVec.ofNat 64 (c + n)))) := by
  have hv : (BitVec.ofNat 64 n).toNat = n := ofNat_toNat (by omega)
  have hin : st.mem.inboundsInAlloc c ((c + n : Nat) : Int) = true := by
    unfold ByteMem.inboundsInAlloc
    rw [ite_eq_right (by omega), hk, List.find?_cons_of_pos (by simp; omega)]
    simp; omega
  have := step_gepi rc st r h (eval_const st .i64 (BitVec.ofNat 64 n)) (by rw [hv]; exact hn)
    (by rw [hv, ofNat_toNat h3]; exact hin)
  rw [hv, ofNat_toNat h3] at this
  exact this

theorem load8 (rc : RunCall) {st : ExecState} (d : RegName) {p : Operand} {c : Nat}
    (hm : WF st.mem) (hp : evalOperand st p = .ptr (BitVec.ofNat 64 c)) (h : Cell st.mem c) :
    stepInstrBy rc st (.load d false (.int .i64) p 8) =
      .inr (bindReg st d (loadVal st.mem (BitVec.ofNat 64 c) (.int .i64))) := by
  obtain ⟨h8, k, hk, _, h1, h2⟩ := h
  have := (hm.sane k hk).2.2
  have ec : (BitVec.ofNat 64 c).toNat = c := ofNat_toNat (by omega)
  generalize BitVec.ofNat 64 c = a at *
  subst ec
  have he : effectiveAlign (.int .i64) 8 = 8 := rfl
  have h0 := access_ok hm hk (n := 8) (a := a) (by omega) h1 h2 false (fun h => by cases h)
  have hc : accessCheck st.mem a 8 8 false = none := by
    have ha : isAligned a 8 = true := by
      have : isPow2 8 = true := by decide
      simp only [isAligned, this, h8]; rfl
    unfold accessCheck at h0 ⊢
    rw [show isPow2 8 = true by decide, ha]
    rw [show isPow2 1 = true by decide, isAligned_one] at h0
    exact h0
  simp only [stepInstrBy, hp, he, show (LLVMType.int IntWidth.i64).byteSize = 8 from rfl, hc]

/-- A cell of 24 bytes at the start of the newest block or later. -/
structure Cell24 (m : ByteMem) (c : Nat) : Prop where
  wf : WF m
  mod : c % 8 = 0
  head : ∃ kc rest, m.allocs = kc :: rest ∧ kc.writable = true ∧ kc.base ≤ c ∧
    c + 24 ≤ kc.base + kc.size

theorem Cell24.lt {c : Nat} (h : Cell24 m c) : c + 24 ≤ 2 ^ 64 := by
  obtain ⟨kc, rest, h1, _, h2, h3⟩ := h.head
  have := (h.wf.sane kc (h1 ▸ List.mem_cons_self ..)).2.2
  omega

theorem Cell24.word {c n : Nat} (h : Cell24 m c) (hn : n = 8 ∨ n = 16) : Cell m (c + n) := by
  obtain ⟨kc, rest, h1, hw, h2, h3⟩ := h.head
  exact ⟨by have := h.mod; omega, kc, h1 ▸ List.mem_cons_self .., hw, by omega, by omega⟩

variable {A : Allocator} {e : BitVec 64}

theorem spawn_ok (T : Threads A M gl (startName f) e) (he : gl.lookup (startName f) = some e)
    (hn : reserved.contains (spawnName f) = false)
    (hs : M.fns.find? (fun g => g.name == spawnName f) = some (spawnFn f))
    (hx : M.fns.find? (fun g => g.name == "pthread_create") = none) (hp : ThreadRules.LL.Plain M (startName f))
    {L : List (BitVec 64 × Job)} {J : Job} {c : Nat} (hc : Cell24 m c) (hL : T.Live m L)
    (hJ : J.Does M gl (startName f) m) (hI : J.Inside m) (hA : ∀ x ∈ L, J.Apart x.2)
    (hw : ∀ a, Word8 (c + 8) a → ¬ J.touches a ∧ ∀ x ∈ L, ¬ x.2.touches a) :
    ∃ (s : BitVec 32) (m' : ByteMem), (∀ r, A.Room (r + T.cost) m → A.Room r m') ∧
      SameBut (fun a => Word8 (c + 8) a ∨ J.own a ∨ ∃ x ∈ L, x.2.own a) m m' ∧
      ((s ≠ 0 ∧ T.Live m' L) ∨ (s = 0 ∧ ∃ id : BitVec 64,
        loadVal m' (BitVec.ofNat 64 (c + 8)) (.int .i64) = .bits .i64 id ∧ T.Live m' (L ++ [(id, J)]))) ∧
      ∀ (st : ExecState) (dst : Option RegName), st.mem = m → st.globals = gl →
        Calls M A.oracle st dst (.int .i32) (spawnName f) [.ptr (BitVec.ofNat 64 c), .ptr J.arg]
          (back st dst (.int .i32) (some (.bits .i32 s)) m') := by
  obtain ⟨s, m', h1, h2, h3, h4⟩ := T.create hp hc.wf.heap hL hJ hI hA (hc.word (.inl rfl)) hw
  refine ⟨s, m', h2, h3, h4, fun st dst e1 e2 => ?_⟩
  subst e1; subst e2
  let s1 := bindReg (bindReg { mem := st.mem, globals := st.globals } "c" (.ptr (BitVec.ofNat 64 c)))
    "a" (.ptr J.arg)
  let s2 := bindReg s1 "t" (.ptr (BitVec.ofNat 64 (c + 8)))
  refine Calls.fn (fn := spawnFn f) (s := s1) hn hs rfl rfl rfl ?_
  obtain ⟨kc, rest, k1, _, k2, k3⟩ := hc.head
  have := hc.lt
  refine Ends.ret (st' := back s2 (some "s") (.int .i32) (some (.bits .i32 s)) m') rfl
    (Steps.cons (t := s2) (fun rc => step_at rc rfl k1 k2 (by omega) (by omega) (by omega))
      (Steps.call (vs := [.ptr (BitVec.ofNat 64 (c + 8)), .ptr 0, .ptr e, .ptr J.arg]) ?_ ?_)) fun _ _ => rfl
  · have : evalTypedOperand s2 ThreadRules.ptrTy (.global (startName f)) = .ptr e := by
      show (match st.globals.lookup (startName f) with | some p => LLVMVal.ptr p | none => .poison) = _
      rw [he]
    simp only [List.map_cons, List.map_nil, this]
    rfl
  · exact Calls.ext (by decide) (by unfold intrinsicResult; rfl) hx h1

theorem join_ok (T : Threads A M gl (startName f) e)
    (hn : reserved.contains (joinName f) = false)
    (hs : M.fns.find? (fun g => g.name == joinName f) = some (joinFn f))
    (hx : M.fns.find? (fun g => g.name == "pthread_join") = none)
    {L : List (BitVec 64 × Job)} {J : Job} {c : Nat} {id : BitVec 64} (hc : Cell24 m c)
    (hid : loadVal m (BitVec.ofNat 64 (c + 8)) (.int .i64) = .bits .i64 id)
    (hL : T.Live m ((id, J) :: L))
    (hw : ∀ a, Word8 (c + 16) a → ∀ x ∈ (id, J) :: L, ¬ x.2.touches a) :
    ∃ m' : ByteMem, (∀ r, A.Room r m → A.Room r m') ∧ T.Live m' L ∧
      (∀ a, J.own a → m'.readByte a = J.fin a) ∧
      SameBut (fun a => Word8 (c + 16) a ∨ J.own a ∨ ∃ x ∈ L, x.2.own a) m m' ∧
      ∀ (st : ExecState) (dst : Option RegName), st.mem = m → st.globals = gl →
        Calls M A.oracle st dst (.int .i32) (joinName f) [.ptr (BitVec.ofNat 64 c)]
          (back st dst (.int .i32) (some (.bits .i32 0#32)) m') := by
  obtain ⟨m', h1, h2, h3, h4, _, h5⟩ := T.join (L := []) hc.wf.heap hL (hc.word (.inr rfl)) hw
  refine ⟨m', h2, h3, h4, h5, fun st dst e1 e2 => ?_⟩
  subst e1; subst e2
  let s1 := bindReg { mem := st.mem, globals := st.globals } "c" (.ptr (BitVec.ofNat 64 c))
  let s2 := bindReg s1 "t" (.ptr (BitVec.ofNat 64 (c + 8)))
  let s3 := bindReg s2 "i" (.bits .i64 id)
  let s4 := bindReg s3 "q" (.ptr (BitVec.ofNat 64 (c + 16)))
  let s5 := back s4 (some "s") (.int .i32) (some (.bits .i32 0#32)) m'
  let s6 := bindReg s5 "z" (.bits .i1 (BitVec.ofBool (CmpOp.eq.eval 0#32 0#32)))
  refine Calls.fn (fn := joinFn f) (s := s1) hn hs rfl rfl rfl ?_
  obtain ⟨kc, rest, k1, _, k2, k3⟩ := hc.head
  have := hc.lt
  refine Ends.cond (st' := s6) (x := 1#1) rfl
    (Steps.cons (t := s2) (fun rc => step_at rc rfl k1 k2 (by omega) (by omega) (by omega))
      (Steps.cons (t := s3) (fun rc => ?_)
        (Steps.cons (t := s4) (fun rc => step_at rc rfl k1 k2 (by omega) (by omega) (by omega))
          (Steps.append (t := s5) (a := [_]) (Steps.call (vs := [.bits .i64 id, .ptr (BitVec.ofNat 64 (c + 16))]) rfl ?_)
            (Steps.one fun rc => step_icmp rc s5 "z" .eq .i32 rfl rfl))))) rfl rfl
    (b' := { label := "ok", term := .ret (some (.int .i32, .reg "s")) }) rfl ?_
  · have := load8 rc (st := s2) "i" (p := .reg "t") hc.wf rfl (hc.word (.inl rfl))
    exact this.trans (congrArg (fun v => Sum.inr (bindReg s2 "i" v)) hid)
  · exact Calls.ext (by decide) (by unfold intrinsicResult; rfl) hx h1
  · exact Ends.ret (st' := { s6 with prevBlock := some "entry" }) rfl (.nil _) fun _ _ => rfl

/-- Finish a chunk whose thread runs. -/
theorem finish_join (hn : reserved.contains (finishName f) = false)
    (hs : M.fns.find? (fun g => g.name == finishName f) = some (finishFn f)) {O : Oracle}
    {st : ExecState} {c a : BitVec 64} {v : LLVMVal}
    (h : ∀ (s : ExecState) (dst : Option RegName), s.mem = st.mem → s.globals = st.globals →
      Calls M O s dst (.int .i32) (joinName f) [.ptr c] (back s dst (.int .i32) (some v) m')) :
    Calls M O st none .void (finishName f) [.ptr c, .ptr a, .bits .i32 0#32]
      { st with mem := m' } := by
  let s1 := bindReg (bindReg (bindReg { mem := st.mem, globals := st.globals } "c" (.ptr c)) "a" (.ptr a))
    "s" (.bits .i32 0#32)
  let s2 := bindReg s1 "z" (.bits .i1 (BitVec.ofBool (CmpOp.eq.eval 0#32 0#32)))
  refine Calls.fn (fn := finishFn f) (s := s1) (rv := none) hn hs rfl rfl rfl ?_
  refine Ends.cond (st' := s2) (x := 1#1) rfl
    (Steps.one fun rc => step_icmp rc s1 "z" .eq .i32 rfl rfl) rfl rfl
    (b' := { label := "join", body := [.call none (.int .i32) (joinName f) [(ThreadRules.ptrTy, .reg "c")]],
             term := .ret none }) rfl ?_
  exact Ends.ret (st' := back { s2 with prevBlock := some "entry" } none (.int .i32) (some v) m') rfl
    (Steps.call rfl (h _ none rfl rfl)) fun _ _ => rfl

/-- Run a chunk whose thread was refused. -/
theorem finish_self (hn : reserved.contains (finishName f) = false)
    (hs : M.fns.find? (fun g => g.name == finishName f) = some (finishFn f)) {O : Oracle}
    {st : ExecState} {c a : BitVec 64} {v : LLVMVal} {s : BitVec 32} (h0 : s ≠ 0)
    (h : ∀ (s : ExecState) (dst : Option RegName), s.mem = st.mem → s.globals = st.globals →
      Calls M O s dst (.int .i64) (workerName f) [.ptr a] (back s dst (.int .i64) (some v) m')) :
    Calls M O st none .void (finishName f) [.ptr c, .ptr a, .bits .i32 s]
      { st with mem := m' } := by
  let s1 := bindReg (bindReg (bindReg { mem := st.mem, globals := st.globals } "c" (.ptr c)) "a" (.ptr a))
    "s" (.bits .i32 s)
  let s2 := bindReg s1 "z" (.bits .i1 (BitVec.ofBool (CmpOp.eq.eval s 0#32)))
  have hz : BitVec.ofBool (CmpOp.eq.eval s 0#32) = 0#1 := by
    have : CmpOp.eq.eval s 0#32 = false := by simpa [CmpOp.eval] using h0
    rw [this]; rfl
  refine Calls.fn (fn := finishFn f) (s := s1) (rv := none) hn hs rfl rfl rfl ?_
  refine Ends.cond (st' := s2) (x := 0#1) rfl
    (Steps.one fun rc => step_icmp rc s1 "z" .eq .i32 rfl rfl) (c := .reg "z")
    (show evalOperand s2 (.reg "z") = _ from congrArg (LLVMVal.bits .i1) hz) rfl
    (b' := { label := "self", body := [.call none (.int .i64) (workerName f) [(ThreadRules.ptrTy, .reg "a")]],
             term := .ret none }) rfl ?_
  exact Ends.ret (st' := back { s2 with prevBlock := some "entry" } none (.int .i64) (some v) m') rfl
    (Steps.call rfl (h _ none rfl rfl)) fun _ _ => rfl

end

end LeanNative.Loop
