import ArmLower.VecOp

/-!
# One operation

`ins i` does on the machine what `i.exec` does on registers and flat memory.
-/

namespace ArmLower

open Arm64 AsmCore Feas LeanNative.Loop.Mach LeanNative.Backend.TargetIR
open LeanNative.Loop hiding St

variable {wr : BitVec 64 → Prop} {s : St}

theorem rhs_goes {rd : BitVec 64 → Prop} {t : MSt Nat} {d : Nat} {r : Rhs Nat} (hd : d < 16)
    (hr : okR r = true) (hs : Sim t s) (hp : Perms rd wr s.mem) (ho : r.Ok rd wr t) :
    Goes wr [d, 16, 17, 32] (ins (.set d r)) s fun u => rg u d = r.eval t := by
  have hd' : d < 31 := by omega
  cases r with
  | opd a =>
    cases a with
    | reg n =>
      have hn : n < 16 := of_decide_eq_true hr
      refine .val hd' (by simp) (x_logic .ORR _ _ _ (· ||| ·) fun _ _ _ => rfl) ?_ nofun
      rw [read_x _ (by omega), hs.x n hn]
      exact BitVec.zero_or
    | imm v => exact (movImm_goes v hd' (by simp)).imp fun _ h => h.2
  | bin op a b =>
    simp only [okR, Bool.and_eq_true] at hr
    rw [Rhs.eval, ← hs.ov hr.1, ← hs.ov hr.2]
    exact bin_goes hd (by simp) (by simp) (by simp) hr.1 hr.2
  | ext sg w a =>
    simp only [okR, Bool.and_eq_true, decide_eq_true_eq] at hr
    refine (opR_goes (k := 16) (by omega) hr.2).after (by simp) ?_
    rintro u hu ⟨-, h⟩
    refine .val hd' (by simp) rfl ?_ nofun
    refine (bf_ext sg _ _ w.bits (by cases w <;> decide) hr.1).trans ?_
    rw [Rhs.eval, ← hs.ov hr.2, ← h]; rfl
  | cset c =>
    refine (cmp_goes hr).after (by simp) ?_
    rintro u hu h
    refine .val hd' (by simp) rfl ?_ nofun
    simp only [okR, okC, Bool.and_eq_true] at hr
    rw [h, (code_holds _ _ _).2, Rhs.eval, Cond.eval, ← hs.ov hr.1, ← hs.ov hr.2]
    cases c.op.eval (ov s c.a) (ov s c.b) <;> rfl
  | csel c a b =>
    simp only [okR, Bool.and_eq_true] at hr
    refine (cmp_goes hr.1.1).after (by simp) ?_
    rintro u hu h
    refine two_goes hr.1.2 hr.2 (by simp) (by simp) fun v r q _ hf h1 h2 => ?_
    refine .val hd' (by simp) rfl ?_ nofun
    have hc := hr.1.1
    simp only [okC, Bool.and_eq_true] at hc
    rw [hf, h, (code_holds _ _ _).1, Rhs.eval, Cond.eval, ← hs.ov hc.1, ← hs.ov hc.2, ← hs.ov hr.1.2, ← hs.ov hr.2,
      ← hu.ov (by simp) hr.1.2, ← hu.ov (by simp) hr.2, ← h1, ← h2]
    rfl
  | pop a =>
    refine (opR_goes (k := 16) (by omega) hr).after (by simp) ?_
    rintro u hu ⟨-, h⟩
    refine (pop_goes hd (by simp) (by simp) (opR_reg hr)).imp fun t ht => ?_
    rw [ht, h, hs.ov hr]; rfl
  | lane k i a =>
    simp only [okR, Bool.and_eq_true, decide_eq_true_eq] at hr
    refine (lane_goes hd (by simp) hr.1.1 hr.1.2).imp fun t ht => ?_
    rw [ht, hs.v a (of_decide_eq_true hr.2)]; rfl
  | load w b o =>
    simp only [okR, Bool.and_eq_true, decide_eq_true_eq] at hr
    refine (address_goes hr.1.2 hr.2).after (by simp) ?_
    rintro u hu ⟨h1, h2⟩
    have ha : rg s b + ov s o = t.x b + o.eval t := by rw [hs.x b hr.1.2, hs.ov hr.2]
    refine .val hd' (by simp) (x_ldr hr.1.1 h1 h2 ?_) ?_ nofun
    · rw [canRead_iff, ha, hu.mem]
      intro i hi
      exact (ho i hi).elim (hp.rd _) fun h => (hp.wr _ h).1
    · rw [hu.mem, ha, ← hs.m]; rfl

/-- The machine may write where the program may. -/
theorem writable {rd : BitVec 64 → Prop} {u : St} {a : BitVec 64} {n : Nat} (hp : Perms rd wr s.mem)
    (hm : u.mem = s.mem) (h : Span wr a n) : u.mem.canWrite a n = true := by
  rw [canWrite_iff, hm]
  intro i hi
  have := hp.wr _ (h i hi)
  simp [this.2]

/-- A store, after the code `is` that computes its operands. -/
theorem store_str {t : MSt Nat} {u : St} {is : Arm} {i : Arm64.Instr} {m : Mem}
    {a : BitVec 64} {n w : Nat} (hs : Sim t s) (h1 : Str wr is s u)
    (h2 : Same [16, 17] s u) (hx : execInstPure i u = (u.setMem m).advancePC) (hk : Keep wr u.mem m)
    (hn : i ≠ .system false 0#16) (hm : m.read8 = wrN t.m a n w) :
    ∃ u, Str wr (is ++ [i]) s u ∧ Sim { t with m := wrN t.m a n w } u ∧ Stay wr s u := by
  refine ⟨(u.setMem m).advancePC, h1.append (.cons hn ?_ ?_ ?_ ?_), ⟨fun n hn => ?_, fun n hn => ?_, hm.symm⟩, ?_⟩
  · rw [hx]; rfl
  · rw [hx]; rfl
  · rw [hx]; exact hk
  · rw [hx]; exact .nil
  · exact (h2.reg n (by omega) (by simp; omega)).trans (hs.x n hn)
  · exact (h2.vreg _ (by omega) (by simp; omega)).trans (hs.v n hn)
  · exact (h2.stay (by simp)).trans ⟨rfl, hk, rfl, fun _ _ _ => rfl, fun _ _ _ => rfl⟩

theorem ins_str {rd : BitVec 64 → Prop} {t : MSt Nat} {i : Mach.Instr Nat} (hi : okI i = true) (hs : Sim t s)
    (hp : Perms rd wr s.mem) (ho : i.Ok rd wr t) :
    ∃ u, Str wr (ins i) s u ∧ Sim (i.exec t) u ∧ Stay wr s u := by
  cases i with
  | set d r =>
    simp only [okI, Bool.and_eq_true, decide_eq_true_eq] at hi
    obtain ⟨u, h1, h2, h3⟩ := rhs_goes hi.1 hi.2 hs hp ho
    refine ⟨u, h1, ⟨fun n hn => ?_, fun n hn => (h2.vreg _ (by omega) (by simp; omega)).trans (hs.v n hn),
      hs.m.trans (by rw [h2.mem])⟩, h2.stay (by simp; omega)⟩
    by_cases e : n = d
    · subst e; exact h3.trans (upd_same t.x n _).symm
    · refine Eq.trans ?_ (upd_ne t.x _ e).symm
      rw [← hs.x n hn]
      exact h2.reg n (by omega) (by simp; omega)
  | store w b o a =>
    simp only [okI, Bool.and_eq_true, decide_eq_true_eq] at hi
    have g : Goes wr [16, 17] ((opR 16 a).1 ++ ((address w.byteSize b o).1 ++ [])) s fun u =>
        u.readReg64 (opR 16 a).2 = ov s a ∧
          evalAddrMode u (address w.byteSize b o).2 = (rg s b + ov s o, none) ∧
            checkAddrSPAligned u (address w.byteSize b o).2 = true := by
      refine (opR_goes (k := 16) (by omega) hi.2).after (by simp) ?_
      rintro u hu ⟨-, h2⟩
      refine (address_goes hi.1.1.2 hi.1.2).after (by simp) ?_
      rintro v hv ⟨h3, h4⟩
      refine .nil ⟨?_, ?_, h4⟩
      · rw [hv.opR (by omega) (by simp) hi.2, h2]
      · rw [h3, hu.ov (by simp) hi.1.2, hu.reg b (by omega) (by simp; omega)]
    obtain ⟨u, h1, h2, h3, h4, h5⟩ := g
    rw [List.append_nil] at h1
    have ha : rg s b + ov s o = t.x b + o.eval t := by rw [hs.x b hi.1.1.2, hs.ov hi.1.2]
    rw [ha] at h4
    rw [ins, ← List.append_assoc]
    refine store_str hs h1 h2 (x_str (r := (opR 16 a).2) hi.1.1.1 h4 h5 (writable hp h2.mem ho))
      (write_keep _ _ w hi.1.1.1 _ ho) nofun ?_
    rw [write_word _ _ w hi.1.1.1, h3, hs.ov hi.2, h2.mem, ← hs.m]
  | vset d r =>
    simp only [okI, Bool.and_eq_true] at hi
    have hd : d < 16 := of_decide_eq_true hi.1
    obtain ⟨u, h1, h2, h3⟩ := vset_goes hd hi.2 hs hp ho
    refine ⟨u, h1, ⟨fun n hn => (h2.reg n (by omega) (by simp; omega)).trans (hs.x n hn), fun n hn => ?_,
      hs.m.trans (by rw [h2.mem])⟩, h2.stay (by simp; omega)⟩
    by_cases e : n = d
    · subst e; exact h3.trans (upd_same t.v n _).symm
    · refine Eq.trans ?_ (upd_ne t.v _ e).symm
      rw [← hs.v n hn]
      exact h2.vreg _ (by omega) (by simp; omega)
  | vstore b o a =>
    simp only [okI, Bool.and_eq_true, decide_eq_true_eq] at hi
    have hn : a < 16 := of_decide_eq_true hi.2
    obtain ⟨u, h1, h2, h3, h4⟩ := address_goes (n := 16) (wr := wr) (s := s) hi.1.1 hi.1.2
    rw [hs.x b hi.1.1, hs.ov hi.1.2] at h3
    refine store_str hs h1 (h2.mono (by simp)) (x_strQ h3 h4 (writable hp h2.mem ho)) (write_keepQ _ _ _ ho) nofun ?_
    rw [write_quad, h2.mem, ← hs.m]
    congr 2
    exact (h2.vreg _ (by omega) (by simp; omega)).trans (hs.v a hn)

end ArmLower
