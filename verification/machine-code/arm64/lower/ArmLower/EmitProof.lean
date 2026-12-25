import ArmLower.InsProof

/-!
# Structured code on the machine

`emit_reaches`: a run of `c` is matched by the machine from any place where `emit c` sits.
-/

namespace ArmLower

open Arm64 AsmCore Feas LeanNative.Loop.Mach LeanNative.Backend.TargetIR
open LeanNative.Loop hiding St

variable {rd wr : BitVec 64 → Prop} {prog : CpuProgram} {done : St → Prop}

theorem x_b (o : BitVec 64) (s : St) : execInstPure (.b o) s = s.setPC (s.pc + o) := rfl

theorem x_bCond (c : CondCode) (o : BitVec 64) (s : St) : execInstPure (.bCond c o) s =
    s.setPC (s.pc + if ConditionHolds c s.pstate then o else 4#64) := by
  by_cases h : ConditionHolds c s.pstate = true <;>
    simp [execInstPure, h, CpuState.setPC, CpuState.advancePC]

theorem Sim.pc {t : MSt Nat} {s : St} (h : Sim t s) (p : BitVec 64) : Sim t (s.setPC p) := ⟨h.x, h.v, h.m⟩

theorem stay_pc (s : St) (p : BitVec 64) : Stay wr s (s.setPC p) :=
  ⟨rfl, .refl _, rfl, fun _ _ _ => rfl, fun _ _ _ => rfl⟩

/-- The comparison before a branch. -/
theorem cmp_str {c : Cond Nat} {t : MSt Nat} {s : St} (hc : okC c = true) (hs : Sim t s) :
    ∃ u, Str wr (cmp c) s u ∧ Sim t u ∧ Stay wr s u ∧ ConditionHolds (code c.op).1 u.pstate = c.eval t ∧
      ConditionHolds (code c.op).2 u.pstate = !c.eval t := by
  obtain ⟨u, h1, h2, h3⟩ := cmp_goes (wr := wr) (s := s) hc
  simp only [okC, Bool.and_eq_true] at hc
  refine ⟨u, h1, ⟨fun n hn => (h2.reg n (by omega) (by simp; omega)).trans (hs.x n hn),
      fun n hn => (h2.vreg _ (by omega) (by simp; omega)).trans (hs.v n hn), by rw [h2.mem]; exact hs.m⟩,
    h2.stay (by simp), ?_⟩
  rw [h3, Cond.eval, ← hs.ov hc.1, ← hs.ov hc.2]
  exact code_holds _ _ _

theorem ahead_neg (p : BitVec 64) (n : Nat) : p + ahead n + -ahead n = p := by
  rw [BitVec.add_assoc, BitVec.add_right_neg, BitVec.add_zero]

theorem four : (4#64) = ahead 1 := rfl

/-- The place of a part of code that has been moved by equal amounts. -/
theorem At.cast {m : Mem} {p q : BitVec 64} {is : Arm} (h : At wr m p is) (e : p = q) : At wr m q is := e ▸ h

/-- From `s`, with `Sim t s` and `is` at the program counter, the machine reaches what it reaches from
every state after `is` that corresponds to `t'`. -/
def Does (rd wr : BitVec 64 → Prop) (prog : CpuProgram) (done : St → Prop) (is : Arm) (t t' : MSt Nat) : Prop :=
  ∀ s : St, Sim t s → s.status = .Running → Perms rd wr s.mem → At wr s.mem s.pc is →
    (∀ u, Sim t' u → Stay wr s u → u.pc = s.pc + ahead is.length → StepReaches prog done u) →
    StepReaches prog done s

/-- The same for a loop that starts at its condition: behind the first jump and the body. -/
def Again (rd wr : BitVec 64 → Prop) (prog : CpuProgram) (done : St → Prop) (t t' : MSt Nat) : Code Nat → Prop
  | .loop pre c body => ∀ (s : St) (p : BitVec 64), Sim t s → s.status = .Running → Perms rd wr s.mem →
      At wr s.mem p (emit (.loop pre c body)) → s.pc = p + ahead ((emit body).length + 1) →
      (∀ u, Sim t' u → Stay wr s u → u.pc = p + ahead (emit (.loop pre c body)).length →
        StepReaches prog done u) → StepReaches prog done s
  | _ => True

theorem Again.does {pre body : Code Nat} {c : Cond Nat} {t t' : MSt Nat}
    (h : Again rd wr prog done t t' (.loop pre c body)) : Does rd wr prog done (emit (.loop pre c body)) t t' := by
  intro s hs hr hp ha k
  refine ha.step nofun hr ?_
  rw [x_b]
  exact h _ s.pc (hs.pc _) hr hp ha rfl fun u hu su pu => k u hu ((stay_pc _ _).trans su) pu

/-- One round of the condition, up to the branch. -/
theorem round {pre body : Code Nat} {c : Cond Nat} {t t' : MSt Nat} (hc : okC c = true)
    (ih : Does rd wr prog done (emit pre) t t') {s : St} {p : BitVec 64} (hs : Sim t s) (hr : s.status = .Running)
    (hp : Perms rd wr s.mem) (ha : At wr s.mem p (emit (.loop pre c body)))
    (e : s.pc = p + ahead ((emit body).length + 1))
    (k : ∀ u, Sim t' u → Stay wr s u →
      u.pc = p + ahead (if c.eval t' then 1 else (emit (.loop pre c body)).length) → StepReaches prog done u) :
    StepReaches prog done s := by
  have h1 := (ha.tail.right.cast (q := s.pc) (by rw [e, four, ahead_add, Nat.add_comm]))
  refine ih s hs hr hp h1.left.left fun u hu su pu => ?_
  obtain ⟨v, g1, g2, g3, g4, -⟩ := cmp_str (wr := wr) hc hu
  have h2 := (List.append_assoc _ _ _ ▸ h1).right.keep su.mem |>.cast pu.symm
  refine g1.reach h2 (su.status.trans hr) fun h3 => h3.step nofun (g3.status.trans (su.status.trans hr)) ?_
  rw [x_bCond, g4]
  refine k _ (g2.pc _) ((su.trans g3).trans (stay_pc _ _)) ?_
  simp only [CpuState.setPC, g1.pc, pu, e, ahead_add]
  split
  · rw [show (emit body).length + 1 + (emit pre).length + (cmp c).length =
        1 + ((emit body).length + (emit pre ++ cmp c).length) by rw [List.length_append]; omega, ← ahead_add]
    exact ahead_neg _ _
  · rw [four, ahead_add]
    congr 2
    simp only [emit, List.length_append, List.length_cons, List.length_nil]
    omega

theorem ite_does_a {c : Cond Nat} {a b : Code Nat} {t t' : MSt Nat} (hf : okC c = true) (hc : c.eval t = true)
    (ih : Does rd wr prog done (emit a) t t') : Does rd wr prog done (emit (.ite c a b)) t t' := by
  intro s hs hr hp ha k
  obtain ⟨u, h1, h2, h3, -, h5⟩ := cmp_str (wr := wr) hf hs
  rw [hc] at h5
  by_cases e : emit b = []
  · simp only [emit, e, ite_true] at ha k
    refine h1.reach ha hr fun ha' => ha'.step nofun (h3.status.trans hr) ?_
    rw [x_bCond, h5]
    refine ih _ (h2.pc _) (h3.status.trans hr) (hp.keep h3.mem) ha'.tail fun v hv sv pv =>
      k v hv ((h3.trans (stay_pc _ _)).trans sv) ?_
    rw [pv]
    simp only [CpuState.setPC, h1.pc, four, ahead_add, Bool.not_true, Bool.false_eq_true, ite_false, List.length_append,
      List.length_cons]
    congr 2; omega
  · simp only [emit, e, ite_false] at ha k
    refine h1.reach ha hr fun ha' => ha'.step nofun (h3.status.trans hr) ?_
    rw [x_bCond, h5]
    refine ih _ (h2.pc _) (h3.status.trans hr) (hp.keep h3.mem) ha'.tail.left fun v hv sv pv => ?_
    have hb := (ha'.tail.right.keep sv.mem).cast pv.symm
    refine hb.step nofun (sv.status.trans (h3.status.trans hr)) ?_
    rw [x_b]
    refine k _ (hv.pc _) (((h3.trans (stay_pc _ _)).trans sv).trans (stay_pc _ _)) ?_
    simp only [CpuState.setPC] at pv
    simp only [CpuState.setPC, pv, h1.pc, four, ahead_add, Bool.not_true, Bool.false_eq_true, ite_false,
      List.length_append, List.length_cons]
    congr 2; omega

theorem ite_does_b {c : Cond Nat} {a b : Code Nat} {t t' : MSt Nat} (hf : okC c = true) (hc : c.eval t = false)
    (ih : Does rd wr prog done (emit b) t t') : Does rd wr prog done (emit (.ite c a b)) t t' := by
  intro s hs hr hp ha k
  obtain ⟨u, h1, h2, h3, -, h5⟩ := cmp_str (wr := wr) hf hs
  rw [hc] at h5
  by_cases e : emit b = []
  · simp only [emit, e, ite_true] at ha k
    refine h1.reach ha hr fun ha' => ha'.step nofun (h3.status.trans hr) ?_
    rw [x_bCond, h5]
    have h0 := ih
    rw [e] at h0
    refine h0 _ (h2.pc _) (h3.status.trans hr) (hp.keep h3.mem) ⟨?_, fun n i h => by simp at h⟩ fun v hv sv pv =>
      k v hv ((h3.trans (stay_pc _ _)).trans sv) ?_
    · have := ha.1
      simp only [CpuState.setPC, h1.pc, ahead, Bool.not_false, ite_true, BitVec.toNat_add, BitVec.toNat_ofNat]
      omega
    rw [pv]
    simp only [CpuState.setPC, h1.pc, ahead_add, Bool.not_false, ite_true, List.length_append, List.length_cons,
      List.length_nil]
    congr 2
  · simp only [emit, e, ite_false] at ha k
    refine h1.reach ha hr fun ha' => ha'.step nofun (h3.status.trans hr) ?_
    rw [x_bCond, h5]
    refine ih _ (h2.pc _) (h3.status.trans hr) (hp.keep h3.mem) (ha'.tail.right.tail.cast ?_)
      fun v hv sv pv => k v hv ((h3.trans (stay_pc _ _)).trans sv) ?_
    · simp only [CpuState.setPC, four, ahead_add, Bool.not_false, ite_true]
      congr 2; omega
    rw [pv]
    simp only [CpuState.setPC, h1.pc, ahead_add, Bool.not_false, ite_true, List.length_append, List.length_cons]
    congr 2; omega

theorem emit_again {c : Code Nat} {t t' : MSt Nat} (h : Runs rd wr c t t') :
    fit c = true → Does rd wr prog done (emit c) t t' ∧ Again rd wr prog done t t' c := by
  induction h with
  | skip => refine fun _ => ⟨?_, trivial⟩; intro s hs _ _ _ k; exact k s hs (.refl s) (BitVec.add_zero _).symm
  | @ins i t h =>
    refine fun hf => ⟨?_, trivial⟩
    intro s hs hr hp ha k
    obtain ⟨u, h1, h2, h3⟩ := ins_str hf hs hp h
    exact h1.reach (js := []) (by rw [List.append_nil]; exact ha) hr fun _ => k u h2 h3 h1.pc
  | @seq a b t t1 t2 _ _ ia ib =>
    refine fun hf => ⟨?_, trivial⟩
    intro s hs hr hp ha k
    simp only [fit, Bool.and_eq_true] at hf
    refine (ia hf.1).1 s hs hr hp ha.left fun u hu su pu => ?_
    refine (ib hf.2).1 u hu (su.status.trans hr) (hp.keep su.mem) ((ha.right.keep su.mem).cast pu.symm)
      fun v hv sv pv => k v hv (su.trans sv) ?_
    rw [pv, pu, ahead_add, emit, List.length_append]
  | iteT hc _ ia =>
    intro hf
    simp only [fit, Bool.and_eq_true] at hf
    exact ⟨ite_does_a hf.1.1 hc (ia hf.1.2).1, trivial⟩
  | iteF hc _ ib =>
    intro hf
    simp only [fit, Bool.and_eq_true] at hf
    exact ⟨ite_does_b hf.1.1 hc (ib hf.2).1, trivial⟩
  | stop _ hc ih =>
    intro hf
    simp only [fit, Bool.and_eq_true] at hf
    suffices h : Again _ _ _ _ _ _ (.loop _ _ _) from ⟨h.does, h⟩
    intro s p hs hr hp ha e k
    refine round hf.1.2 (ih hf.1.1).1 hs hr hp ha e fun u hu su pu => k u hu su ?_
    rwa [hc] at pu
  | @next pre c body _ _ _ _ _ hc _ _ ih ib il =>
    intro hf
    have hf' := hf
    simp only [fit, Bool.and_eq_true] at hf
    suffices h : Again _ _ _ _ _ _ (.loop _ _ _) from ⟨h.does, h⟩
    intro s p hs hr hp ha e k
    refine round hf.1.2 (ih hf.1.1).1 hs hr hp ha e fun u hu su pu => ?_
    rw [hc] at pu
    refine (ib hf.2).1 u hu (su.status.trans hr) (hp.keep su.mem) ((ha.tail.left.keep su.mem).cast pu.symm)
      fun v hv sv pv => ?_
    have sv := su.trans sv
    refine (il hf').2 v p hv (sv.status.trans hr) (hp.keep sv.mem) (ha.keep sv.mem) ?_
      fun w hw sw pw => k w hw (sv.trans sw) pw
    rw [pv, pu, ite_eq_left rfl, ahead_add, Nat.add_comm]

theorem emit_reaches {c : Code Nat} {t t' : MSt Nat} (h : Runs rd wr c t t') (hf : fit c = true) :
    Does rd wr prog done (emit c) t t' := (emit_again h hf).1

end ArmLower
