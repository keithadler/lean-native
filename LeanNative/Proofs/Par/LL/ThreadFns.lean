import LeanNative.Proofs.Par.LL.Calc

/-!
# The three fixed functions: start, spawn, join
-/

namespace ThreadRules.LL

open LeanNative.Backend.TargetIR LeanNative.Backend.LLVMAst

theorem made_not_intrinsic (f : String) {s : String}
    (h : ∀ i ∈ intrinsics, i.toList.getLast? ≠ s.toList.getLast?) (hs : s.toList.getLast? ≠ none) :
    f ++ s ∉ intrinsics := by
  intro hm
  apply h _ hm
  rw [String.toList_append, List.getLast?_append]
  cases e : s.toList.getLast? with
  | none => exact absurd e hs
  | some c => rfl

theorem seq_ni (f : String) : seqName f ∉ intrinsics := made_not_intrinsic f (by decide) (by decide)
theorem worker_ni (f : String) : workerName f ∉ intrinsics := made_not_intrinsic f (by decide) (by decide)
theorem start_ni (f : String) : startName f ∉ intrinsics := made_not_intrinsic f (by decide) (by decide)
theorem spawn_ni (f : String) : spawnName f ∉ intrinsics := made_not_intrinsic f (by decide) (by decide)
theorem join_ni (f : String) : joinName f ∉ intrinsics := made_not_intrinsic f (by decide) (by decide)

variable {M : LLVMModule} {gl : List (GlobalSym × BitVec 64)} {f : String} {m : ByteMem}

/-- The start function returns the word of the worker as a pointer. -/
theorem start_gives (hs : M.fns.find? (fun g => g.name == startName f) = some (startFn f))
    {O : Oracle} {a v : BitVec 64} {m' : ByteMem}
    (h : Gives M O gl w64 (workerName f) [.ptr a] m (.bits .i64 v) m') :
    Gives M O gl (.ptr 0) (startName f) [.ptr a] m (.ptr v) m' := by
  intro st dst e1 e2
  subst e1; subst e2
  let s1 := bindReg { mem := st.mem, globals := st.globals } "a" (.ptr a)
  refine Calls.fn (fn := startFn f) (s := s1) (start_ni f) hs rfl rfl rfl ?_
  have hz : BitVec.zeroExtend 64 v = v := BitVec.setWidth_eq v
  have := Ends.ret (M := M) (O := O) (fn := startFn f)
    (b := { label := "entry", term := .ret (some (ptrTy, .reg "p")), body := [
      .call (some "r") w64 (workerName f) [(ptrTy, .reg "a")], .inttoptr "p" .i64 (.reg "r") 0] })
    (st := s1) (rv := some (.ptr (BitVec.zeroExtend 64 v)))
    (st' := bindReg (back s1 (some "r") w64 (some (.bits .i64 v)) m') "p" (.ptr (BitVec.zeroExtend 64 v)))
    rfl ((Steps.call rfl (h s1 (some "r") rfl rfl)).append (Steps.one fun _ => rfl)) fun _ _ => rfl
  rw [hz] at this
  exact this

/-- A thread cell: a writable block with an aligned start and three words. -/
structure CellAt (m : ByteMem) (k : AllocBlock) : Prop where
  mem : k ∈ m.allocs
  wr : k.writable = true
  mod : k.base % 8 = 0
  size : 24 ≤ k.size

theorem CellAt.cell {k : AllocBlock} (h : CellAt m k) {n : Nat} (hn : n = 8 ∨ n = 16) :
    Cell m (k.base + n) :=
  ⟨by have := h.mod; omega, k, h.mem, h.wr, by omega, by have := h.size; omega⟩

variable {O : Oracle} {Room : Nat → ByteMem → Prop} {H : List GlobalSym} {e : BitVec 64}

theorem spawn_ok (T : Threads O Room H M gl (startName f) e) (he : gl.lookup (startName f) = some e)
    (hs : M.fns.find? (fun g => g.name == spawnName f) = some (spawnFn f))
    (hx : M.fns.find? (fun g => g.name == "pthread_create") = none) (hp : Plain M (startName f))
    {L : List (BitVec 64 × Job)} {J : Job} {k : AllocBlock} (hm : WF m) (hc : CellAt m k)
    (hL : T.Live m L) (hJ : J.Does M gl (startName f) m) (hI : J.Inside m)
    (hA : ∀ x ∈ L, J.Apart x.2)
    (hw : ∀ a, Word8 (k.base + 8) a → ¬ J.touches a ∧ ∀ x ∈ L, ¬ x.2.touches a) :
    ∃ (s : BitVec 32) (m' : ByteMem), (∀ r, Room (r + T.cost) m → Room r m') ∧
      SameBut (fun a => Word8 (k.base + 8) a ∨ J.own a ∨ ∃ x ∈ L, x.2.own a) m m' ∧
      ((s ≠ 0 ∧ T.Live m' L) ∨ (s = 0 ∧ ∃ id : BitVec 64,
        word m' (k.base + 8) = .bits .i64 id ∧ T.Live m' (L ++ [(id, J)]))) ∧
      Gives M O gl w32 (spawnName f) [.ptr (BitVec.ofNat 64 k.base), .ptr J.arg] m (.bits .i32 s) m' := by
  obtain ⟨s, m', h1, h2, h3, h4⟩ := T.create hp hm.heap hL hJ hI hA (hc.cell (.inl rfl)) hw
  refine ⟨s, m', h2, h3, h4, fun st dst e1 e2 => ?_⟩
  subst e1; subst e2
  let s1 := bindReg (bindReg { mem := st.mem, globals := st.globals } "c" (.ptr (BitVec.ofNat 64 k.base)))
    "a" (.ptr J.arg)
  let s2 := bindReg s1 "t" (.ptr (BitVec.ofNat 64 (k.base + 8)))
  refine Calls.fn (fn := spawnFn f) (s := s1) (spawn_ni f) hs rfl rfl rfl ?_
  have := hc.size
  refine Ends.ret (st' := back s2 (some "s") (.int .i32) (some (.bits .i32 s)) m') rfl
    (Steps.cons (t := s2) (fun rc => step_at rc rfl hm.heap hc.mem (hm.lone hc.mem) (Nat.le_refl _) (by omega) (by omega))
      (Steps.call (vs := [.ptr (BitVec.ofNat 64 (k.base + 8)), .ptr 0, .ptr e, .ptr J.arg]) ?_ ?_)) fun _ _ => rfl
  · have : evalTypedOperand s2 ptrTy (.global (startName f)) = .ptr e := by
      show (match st.globals.lookup (startName f) with | some p => LLVMVal.ptr p | none => .poison) = _
      rw [he]
    simp only [List.map_cons, List.map_nil, this]
    rfl
  · exact Calls.ext (by decide) (by unfold intrinsicResult; rfl) hx h1

theorem join_ok (T : Threads O Room H M gl (startName f) e)
    (hs : M.fns.find? (fun g => g.name == joinName f) = some (joinFn f))
    (hx : M.fns.find? (fun g => g.name == "pthread_join") = none)
    {L : List (BitVec 64 × Job)} {J : Job} {k : AllocBlock} {id : BitVec 64} (hm : WF m)
    (hc : CellAt m k) (hid : word m (k.base + 8) = .bits .i64 id) (hL : T.Live m ((id, J) :: L))
    (hw : ∀ a, Word8 (k.base + 16) a → ∀ x ∈ (id, J) :: L, ¬ x.2.touches a) :
    ∃ m' : ByteMem, (∀ r, Room r m → Room r m') ∧ T.Live m' L ∧
      (∀ a, J.own a → m'.readByte a = J.fin a) ∧ word m' (k.base + 16) = .bits .i64 J.ret ∧
      SameBut (fun a => Word8 (k.base + 16) a ∨ J.own a ∨ ∃ x ∈ L, x.2.own a) m m' ∧
      Gives M O gl w32 (joinName f) [.ptr (BitVec.ofNat 64 k.base)] m (.bits .i32 0#32) m' := by
  obtain ⟨m', h1, h2, h3, h4, h5, h6⟩ := T.join (L := []) hm.heap hL (hc.cell (.inr rfl)) hw
  refine ⟨m', h2, h3, h4, h5, h6, fun st dst e1 e2 => ?_⟩
  subst e1; subst e2
  let s1 := bindReg { mem := st.mem, globals := st.globals } "c" (.ptr (BitVec.ofNat 64 k.base))
  let s2 := bindReg s1 "t" (.ptr (BitVec.ofNat 64 (k.base + 8)))
  let s3 := bindReg s2 "i" (.bits .i64 id)
  let s4 := bindReg s3 "q" (.ptr (BitVec.ofNat 64 (k.base + 16)))
  let s5 := back s4 (some "s") (.int .i32) (some (.bits .i32 0#32)) m'
  let s6 := bindReg s5 "z" (.bits .i1 1#1)
  refine Calls.fn (fn := joinFn f) (s := s1) (join_ni f) hs rfl rfl rfl ?_
  have := hc.size
  have := hc.mod
  refine Ends.cond (st' := s6) (x := 1#1) rfl
    (Steps.cons (t := s2) (fun rc => step_at rc rfl hm.heap hc.mem (hm.lone hc.mem) (Nat.le_refl _) (by omega) (by omega))
      (Steps.cons (t := s3) (fun rc => ?_)
        (Steps.cons (t := s4) (fun rc => step_at rc rfl hm.heap hc.mem (hm.lone hc.mem) (Nat.le_refl _) (by omega) (by omega))
          (Steps.append (t := s5) (a := [_])
            (Steps.call (vs := [.bits .i64 id, .ptr (BitVec.ofNat 64 (k.base + 16))]) rfl ?_)
            (Steps.one fun rc => rfl))))) rfl rfl
    (b' := { label := "ok", term := .ret (some (.int .i32, .reg "s")) }) rfl ?_
  · have := load8 rc (st := s2) (o := .reg "t") "i" hm.heap rfl (p := k.base + 8) (by omega) hc.mem (by omega) (by omega)
    exact this.trans (congrArg (fun v => Sum.inr (bindReg s2 "i" v)) hid)
  · exact Calls.ext (by decide) (by unfold intrinsicResult; rfl) hx h1
  · exact Ends.ret (st' := { s6 with prevBlock := some "entry" }) rfl (.nil _) fun _ _ => rfl

end ThreadRules.LL
