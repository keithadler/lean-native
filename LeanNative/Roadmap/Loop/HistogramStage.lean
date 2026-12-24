import LeanNative.Roadmap.Loop.HistogramPar
import LeanNative.Roadmap.Loop.HistogramProof
import LeanNative.Roadmap.Loop.WrapFillStage

/-!
# The histogram on several threads: the obligation

After `k` rounds the 32 tables of the area together hold the counts of the bytes in front of block `k`; the last
round goes to the end of the input. `tablesK` adds the tables, so the answer is that of `hist`.
-/

namespace LeanNative.Loop.Hist

open LeanNative.Backend.TargetIR LeanNative.Loop.Demo LeanNative.Loop.Walsh
local notation "c64" => LeanNative.Loop.Demo.c64

/-- The 32 tables in `b` together hold the counts of the first `n` bytes. -/
structure Tabs (a : ByteArray) (n : Nat) (b : ByteArray) : Prop where
  size : b.size = 32768
  sum : ∀ v, v < 256 → sumT (fun k => rd .i32 b (256 * k + v)) 32 = cnt a v n

variable {inp : Nat → ByteArray}

theorem atP_ev {env : Env} {e : Exp .i64} {t i v : Nat} (h3 : EvN env (v64 3) i) (h : EvN env e v)
    (hi : i < 16) (hv : v < 256) (ht : t < 2) : EvN env (atP t e) ((256 * (2 * i + t) + v) * 4) :=
  ((h3.mul (.lit 2048 (by omega)) (by omega)).add
    ((h.shl (k := 2) (by omega) (by omega)).add (.lit (1024 * t) (by omega)) (by omega)) (by omega)).to (by omega)

/-- One byte is counted, in table `t` of round `i`. -/
theorem incP_exec {a : ByteArray} {n t i : Nat} {s : St} {e : Exp .i64} (ht : t < 2) (hi : i < 16)
    (h : Tabs a n (s.bufs.get 0)) (h3 : EvN s.vars (v64 3) i) (he : EvN s.vars e (getB a n).toNat)
    (he' : ∀ c, EvN (s.setVar (.int .i32, 0) c).vars e (getB a n).toNat) :
    ((incP t e).exec inp s).ok = s.ok ∧ Tabs a (n + 1) (((incP t e).exec inp s).bufs.get 0) := by
  have hv := (getB a n).toNat_lt
  generalize hx : (getB a n).toNat = v at he he' hv
  have z : (256 * (2 * i + t) + v) * 4 + 4 ≤ (s.bufs.get 0).size := by rw [h.size]; omega
  let c : BitVec 32 := rd .i32 (s.bufs.get 0) (256 * (2 * i + t) + v)
  let s2 := s.setVar (.int .i32, 0) c
  have l : (Stmt.load .i32 0 (.priv 0) (atP t e)).exec inp s = s2 :=
    exec_load (w := .i32) (src := .priv 0) (atP_ev h3 he hi hv ht) z
  have w : (Stmt.store .i32 0 (atP t e) (v32 0 + .lit 1#32)).exec inp s2 =
      s2.put .i32 0 (256 * (2 * i + t) + v) (c + 1#32) :=
    (exec_store (w := .i32) (atP_ev (ev_ne (.int .i32, 0) c (by simp) h3) (he' c) hi hv ht) z).trans
      (congrArg (s2.put .i32 0 (256 * (2 * i + t) + v))
        (congrArg (· + 1#32) (setVar_same s (.int .i32, 0) c)))
  have r : (incP t e).exec inp s = s2.put .i32 0 (256 * (2 * i + t) + v) (c + 1#32) := by
    show (Stmt.store .i32 0 (atP t e) (v32 0 + .lit 1#32)).exec inp
      ((Stmt.load .i32 0 (.priv 0) (atP t e)).exec inp s) = _
    rw [l, w]
  rw [r]
  have p : ∀ j, rd .i32 ((s2.put .i32 0 (256 * (2 * i + t) + v) (c + 1#32)).bufs.get 0) j =
      if j = 256 * (2 * i + t) + v then c + 1#32 else rd .i32 (s.bufs.get 0) j :=
    fun j => put_rd (s := s2) (by decide) _ j z
  refine ⟨rfl, (put_size (s := s2) _ 0 z).trans h.size, fun u hu => ?_⟩
  rw [cnt, hx, ← h.sum u hu]
  by_cases q : v = u
  · subst q
    rw [ite_eq_left rfl]
    exact sumT_one (k := 2 * i + t) (by omega) ((p _).trans (ite_eq_left rfl))
      fun t' ht' => (p _).trans (ite_eq_right (by omega))
  · rw [ite_eq_right q]
    exact sumT_congr fun t' _ => (p _).trans (ite_eq_right (by omega))

theorem byteP_ev {env : Env} {a : ByteArray} {o j : Nat} (hj : j < 8)
    (h : env.get (.i64, 9) = BitVec.ofNat 64 (readLE a o 8)) :
    EvN env (byteP j) (getB a (o + j)).toNat := by
  have hw : EvN env (v64 9) (readLE a o 8) :=
    (congrArg (BitVec.toNat (w := 64)) h).trans ((BitVec.toNat_ofNat _ _).trans
      (Nat.mod_eq_of_lt (readLE_lt a o 8)))
  have hs : EvN env (lshr (v64 9) (8 * j)) (readLE a o 8 / 2 ^ (8 * j)) := hw.lshr (by omega)
  have e : (byteP j).eval env = (show BitVec 64 from (lshr (v64 9) (8 * j)).eval env) &&& 255#64 := rfl
  unfold EvN at hs ⊢
  rw [e]
  refine (BitVec.toNat_and _ _).trans ?_
  rw [hs, ← readLE_digit a o 8 j hj, Nat.pow_mul]
  exact Nat.and_two_pow_sub_one_eq_mod _ 8

theorem eightP_exec {n i : Nat} {s : St} (hi : i < 16) (h : Tabs (inp 0) n (s.bufs.get 0))
    (h3 : EvN s.vars (v64 3) i) (h8 : EvN s.vars (v64 8) n) (hn : n + 8 ≤ (inp 0).size) :
    (eightP.exec inp s).ok = s.ok ∧ Tabs (inp 0) (n + 8) ((eightP.exec inp s).bufs.get 0) := by
  let w : BitVec 64 := BitVec.ofNat 64 (readLE (inp 0) n 8)
  let s1 := s.setVar (.i64, 9) w
  have l : (Stmt.load .i64 9 (.inp 0) (v64 8)).exec inp s = s1 := by
    unfold EvN at h8
    simp only [Stmt.exec, h8]
    rw [need_true _ (decide_eq_true (show n + IntWidth.i64.byteSize ≤ (Src.get inp s (.inp 0)).size from hn))]; rfl
  have k := block_rule (inp := inp) (f := fun j => incP (j % 2) (byteP j)) (n := 8) (s := s1)
    (fun j t => t.vars.get (.i64, 9) = w ∧ EvN t.vars (v64 3) i ∧ t.ok = s.ok ∧
      Tabs (inp 0) (n + j) (t.bufs.get 0))
    ⟨setVar_same s (.i64, 9) w, ev_ne (.i64, 9) w (by simp) h3, rfl, h⟩ fun j t hj ⟨p9, p3, pk, pt⟩ => by
      obtain ⟨r1, r2⟩ := incP_exec (inp := inp) (Nat.mod_lt j (by decide)) hi pt p3 (byteP_ev hj p9)
        fun c => byteP_ev hj ((get_ne t (.int .i32, 0) (.i64, 9) c (by simp)).trans p9)
      have keep : ∀ y, ((incP (j % 2) (byteP j)).exec inp t).vars.get (.i64, y) = t.vars.get (.i64, y) :=
        fun y => exec_vars inp (incP (j % 2) (byteP j)) (by simp [incP, Stmt.assigned]) t
      exact ⟨(keep 9).trans p9, (congrArg (BitVec.toNat (w := 64)) (keep 3)).trans p3, r1.trans pk, r2⟩
  have e : eightP.exec inp s =
      (block ((List.range 8).map fun j => incP (j % 2) (byteP j))).exec inp s1 := by
    rw [← l]; rfl
  rw [e]; exact k.2.2

theorem oneP_exec {n i : Nat} {s : St} (hi : i < 16) (h : Tabs (inp 0) n (s.bufs.get 0))
    (h3 : EvN s.vars (v64 3) i) (h8 : EvN s.vars (v64 8) n) (hn : n < (inp 0).size) :
    (oneP.exec inp s).ok = s.ok ∧ Tabs (inp 0) (n + 1) ((oneP.exec inp s).bufs.get 0) := by
  let w : BitVec 8 := BitVec.ofNat 8 (readLE (inp 0) n 1)
  let s1 := s.setVar (.int .i8, 0) w
  have l : (Stmt.load .i8 0 (.inp 0) (v64 8)).exec inp s = s1 := by
    unfold EvN at h8
    simp only [Stmt.exec, h8]
    rw [need_true _ (decide_eq_true (show n + IntWidth.i8.byteSize ≤ (Src.get inp s (.inp 0)).size from hn))]; rfl
  have hw : w.toNat = (getB (inp 0) n).toNat := by
    have := (getB (inp 0) n).toNat_lt
    show (BitVec.ofNat 8 _).toNat = _
    rw [BitVec.toNat_ofNat, readLE, readLE]; omega
  have ev : ∀ {env : Env}, env.get (.int .i8, 0) = w →
      EvN env (.conv false .i64 (.var 0 : Exp .i8)) (getB (inp 0) n).toNat := by
    intro env h0
    have e : (Exp.conv false .i64 (.var 0 : Exp .i8)).eval env = w.setWidth 64 :=
      congrArg (BitVec.setWidth 64) h0
    unfold EvN; rw [e]
    refine (BitVec.toNat_setWidth _ _).trans ?_
    rw [hw]
    exact Nat.mod_eq_of_lt (Nat.lt_trans (getB (inp 0) n).toNat_lt (by decide))
  have e : oneP.exec inp s = (incP 0 (.conv false .i64 (.var 0 : Exp .i8))).exec inp s1 := by
    rw [← l]; rfl
  rw [e]
  have g : s1.vars.get (.int .i8, 0) = w := setVar_same s (.int .i8, 0) w
  exact incP_exec (s := s1) (by decide) hi h (ev_ne (.int .i8, 0) w (by simp) h3) (ev g)
    fun c => ev ((get_ne s1 (.int .i32, 0) (.int .i8, 0) c (by simp)).trans g)

/-- The bytes in front of block `k`; behind the last one, all bytes. -/
def upTo (n k : Nat) : Nat := if k = 16 then n else k * (n / 128 * 8)

theorem blockP_exec {i : Nat} {s : St} (hi : i < 16) (small : (inp 0).size < 2 ^ 63) (ok : s.ok = true)
    (h : Tabs (inp 0) (upTo (inp 0).size i) (s.bufs.get 0)) (v0 : EvN s.vars (v64 0) (inp 0).size)
    (h3 : EvN s.vars (v64 3) i) :
    (blockP.exec inp s).ok = true ∧ Tabs (inp 0) (upTo (inp 0).size (i + 1)) ((blockP.exec inp s).bufs.get 0) := by
  generalize hn : (inp 0).size = n at small v0 h ⊢
  generalize hq : n / 128 * 8 = q at *
  have hq' : 16 * q ≤ n := by omega
  have hiq : i * q ≤ 15 * q := Nat.mul_le_mul_right q (by omega)
  rw [show upTo n i = i * q by unfold upTo; rw [ite_eq_right (by omega), hq]] at h
  let s1 := (Stmt.set .i64 7 (shl (lshr (v64 0) 7) 3)).exec inp s
  have a7 : EvN s1.vars (v64 7) q :=
    (congrArg (BitVec.toNat (w := 64)) (setVar_same s (.i64, 7) _)).trans
      (((v0.lshr (k := 7) (by omega)).shl (k := 3) (by omega) (by omega)).to hq)
  have a3 : EvN s1.vars (v64 3) i := ev_ne (.i64, 7) _ (by simp) h3
  have a0 : EvN s1.vars (v64 0) n := ev_ne (.i64, 7) _ (by simp) v0
  let s2 := (Stmt.set .i64 11 (v64 3 * v64 7)).exec inp s1
  have b11 : EvN s2.vars (v64 11) (i * q) :=
    (congrArg (BitVec.toNat (w := 64)) (setVar_same s1 (.i64, 11) _)).trans (a3.mul a7 (by omega))
  have b7 : EvN s2.vars (v64 7) q := ev_ne (.i64, 11) _ (by simp) a7
  have b3 : EvN s2.vars (v64 3) i := ev_ne (.i64, 11) _ (by simp) a3
  have b0 : EvN s2.vars (v64 0) n := ev_ne (.i64, 11) _ (by simp) a0
  let s3 := (Stmt.set .i64 12 (v64 11 + v64 7)).exec inp s2
  have c12 : EvN s3.vars (v64 12) (i * q + q) :=
    (congrArg (BitVec.toNat (w := 64)) (setVar_same s2 (.i64, 12) _)).trans (b11.add b7 (by omega))
  have c11 : EvN s3.vars (v64 11) (i * q) := ev_ne (.i64, 12) _ (by simp) b11
  have c3 : EvN s3.vars (v64 3) i := ev_ne (.i64, 12) _ (by simp) b3
  have c0 : EvN s3.vars (v64 0) n := ev_ne (.i64, 12) _ (by simp) b0
  have free8 : ∀ y, y ≠ 9 → (.i64, y) ∉ eightP.assigned := fun y hy h => by
    simp [Stmt.assigned, eightP, block, incP, List.range, List.range.loop] at h; omega
  obtain ⟨k4, t4⟩ := for_rule (inp := inp) (x := 8) (lo := v64 11) (hi := v64 12) (step := c64 8)
    (body := eightP) (s := s3) (l := i * q) (h := i * q + q) (d := 8)
    (fun k t => Tabs (inp 0) (i * q + 8 * k) (t.bufs.get 0)) c11 c12 (.lit 8 (by omega)) (by omega)
    (by omega) ok (fun _ _ _ h => h) h fun k t hk hP hok ar hv => by
      have r := eightP_exec (inp := inp) hi hP
        ((congrArg (BitVec.toNat (w := 64)) (ar.vars _ (by simp) (free8 3 (by omega)))).trans c3)
        (hv.trans (by omega)) (by omega)
      exact ⟨r.1.trans hok, r.2⟩
  have e4 : i * q + 8 * trip (i * q) (i * q + q) 8 = i * q + q := by
    unfold trip; split <;> omega
  rw [e4] at t4
  let s4 := (Stmt.for_ 8 (v64 11) (v64 12) (c64 8) eightP).exec inp s3
  have keep : ∀ y, y ≠ 9 → s4.vars.get (.i64, y) = s3.vars.get (.i64, y) := fun y h2 =>
    exec_vars inp _ (fun h => free8 y h2 (List.mem_filter.mp h).1) s3
  have d3 : EvN s4.vars (v64 3) i := (congrArg (BitVec.toNat (w := 64)) (keep 3 (by omega))).trans c3
  have d0 : EvN s4.vars (v64 0) n := (congrArg (BitVec.toNat (w := 64)) (keep 0 (by omega))).trans c0
  have d12 : EvN s4.vars (v64 12) (i * q + q) :=
    (congrArg (BitVec.toNat (w := 64)) (keep 12 (by omega))).trans c12
  have e : blockP.exec inp s = (Stmt.ite (.cmp .eq (v64 3) (c64 15))
      (.for_ 8 (v64 12) (v64 0) (c64 1) oneP) .skip).exec inp s4 := rfl
  rw [e]
  have hc : truth ((Exp.cmp .eq (v64 3) (c64 15)).eval s4.vars) = decide (i = 15) :=
    d3.eq (.lit 15 (by omega))
  rw [exec_ite hc]
  by_cases c : i = 15
  · subst c
    rw [ite_eq_left rfl]
    have free1 : ∀ y, (.i64, y) ∉ oneP.assigned := fun y h => by
      simp [Stmt.assigned, oneP, incP] at h
    obtain ⟨k5, t5⟩ := for_rule (inp := inp) (x := 8) (lo := v64 12) (hi := v64 0) (step := c64 1)
      (body := oneP) (s := s4) (l := 15 * q + q) (h := n) (d := 1)
      (fun k t => Tabs (inp 0) (15 * q + q + k) (t.bufs.get 0)) d12 d0 (.lit 1 (by omega)) (by omega)
      (by omega) k4 (fun _ _ _ h => h) t4 fun k t hk hP hok ar hv => by
        have r := oneP_exec (inp := inp) hi hP
          ((congrArg (BitVec.toNat (w := 64)) (ar.vars _ (by simp) (free1 3))).trans d3)
          (hv.trans (by omega)) (by omega)
        exact ⟨r.1.trans hok, r.2⟩
    have e5 : 15 * q + q + trip (15 * q + q) n 1 = upTo n (15 + 1) := by
      unfold trip upTo; split <;> simp <;> omega
    rw [e5] at t5
    exact ⟨k5, t5⟩
  · rw [ite_eq_right c]
    refine ⟨k4, ?_⟩
    rw [show upTo n (i + 1) = i * q + q by
      unfold upTo; rw [ite_eq_right (by omega), hq, Nat.succ_mul]]
    exact t4

theorem start_into {k : K} {xs : List Arg} {e : Exp .i64} {z : Nat} (ho : k.out = .into e)
    (hi : (initVars 0 k.params xs []).2 = true) (h : z < 2 ^ 63) (hz : (e.eval (initVars 0 k.params xs []).1).toNat = z) :
    (k.start xs).bufs.get 0 = zeros z ∧ (k.start xs).ok = true := by
  subst hz
  unfold K.start
  rw [ho]
  exact ⟨Bufs.get_put_same _ _ _, by simp [St.lend, hi, h]⟩

theorem into_result {k : K} {xs : List Arg} {e : Exp .i64} {b : ByteArray} (ho : k.out = .into e)
    (h : (k.body.exec (inputBuf xs) (k.start xs)).ok = true ∧
      (k.body.exec (inputBuf xs) (k.start xs)).bufs.get 0 = b) :
    k.inBounds xs = true ∧ k.denote xs = .buf b := by
  refine ⟨h.1, ?_⟩
  unfold K.denote; rw [ho]; exact congrArg Res.buf h.2

theorem tabs_zero (a : ByteArray) : Tabs a 0 (zeros 32768) := by
  refine ⟨size_zeros _, fun v _ => ?_⟩
  rw [cnt, ← sumT_zero 32]
  exact sumT_congr fun _ _ => rd_zeros _ _

/-- **The rounds**: the area holds 32 tables with the counts of all bytes. -/
theorem blocksP_seq (a : ByteArray) (small : a.size < 2 ^ 63) :
    blocksP.seq.inBounds [.bytes a] = true ∧
      ∃ b, blocksP.seq.denote [.bytes a] = .buf b ∧ Tabs a a.size b := by
  have hrun : blocksP.seq.run [.bytes a] = (Stmt.for_ 3 (c64 0) (c64 16) (c64 1) blockP).exec
      (inputBuf [.bytes a]) (blocksP.seq.start [.bytes a]) := rfl
  have hin : inputBuf [.bytes a] 0 = a := rfl
  have v0 : EvN (blocksP.seq.start [.bytes a]).vars (v64 0) a.size :=
    (BitVec.toNat_ofNat _ _).trans (Nat.mod_eq_of_lt (show a.size < 2 ^ 64 by omega))
  obtain ⟨b0, ok0⟩ := start_into (k := blocksP.seq) (xs := [.bytes a]) (z := 32768) rfl rfl (by decide)
    (by decide : (16#64 * 2048#64 : BitVec 64).toNat = 32768)
  suffices h : (blocksP.seq.run [.bytes a]).ok = true ∧
      Tabs a a.size ((blocksP.seq.run [.bytes a]).bufs.get 0) from ⟨h.1, _, rfl, h.2⟩
  rw [hrun]
  generalize blocksP.seq.start [.bytes a] = s at v0 b0 ok0 ⊢
  generalize inputBuf [.bytes a] = inp at hin ⊢
  subst hin
  have free : (.i64, 0) ∉ blockP.assigned := fun h => by
    simp [Stmt.assigned, blockP, eightP, oneP, block, incP, List.range, List.range.loop] at h
  obtain ⟨k, t⟩ := for_rule (inp := inp) (x := 3) (lo := c64 0) (hi := c64 16) (step := c64 1)
    (body := blockP) (s := s) (l := 0) (h := 16) (d := 1)
    (fun k t => Tabs (inp 0) (upTo (inp 0).size k) (t.bufs.get 0)) (.lit 0 (by omega)) (.lit 16 (by omega))
    (.lit 1 (by omega)) (by omega) (by omega) ok0 (fun _ _ _ h => h)
    (by rw [b0, show upTo (inp 0).size 0 = 0 by simp [upTo]]; exact tabs_zero _)
    fun k t hk hP hok ar hv => blockP_exec (inp := inp) (by omega) small hok hP
      ((congrArg (BitVec.toNat (w := 64)) (ar.vars _ (by simp) free)).trans v0) (hv.trans (by omega))
  exact ⟨k, t⟩

/-! ## The answer from the tables -/

theorem mergeP_exec {a : ByteArray} {n : Nat} {s : St} (h : Tabs a a.size (inp 1))
    (o : Out a n s) (h2 : EvN s.vars (v64 2) n) (hn : n < 256) :
    (mergeP.exec inp s).ok = s.ok ∧ Out a (n + 1) (mergeP.exec inp s) := by
  let f : Nat → BitVec 32 := fun k => rd .i32 (inp 1) (256 * k + n)
  let s1 := s.setVar (.int .i32, 1) 0#32
  obtain ⟨p1, p2, pk, pb⟩ := block_rule (inp := inp) (f := addP) (n := 32) (s := s1)
    (fun k t => t.vars.get (.int .i32, 1) = sumT f k ∧ EvN t.vars (v64 2) n ∧ t.ok = s.ok ∧
      t.bufs = s.bufs)
    ⟨setVar_same s (.int .i32, 1) _, ev_ne (.int .i32, 1) _ (by simp) h2, rfl, rfl⟩
    fun k t hk ⟨q1, q2, qk, qb⟩ => by
      let t1 := t.setVar (.int .i32, 0) (f k)
      have at32 : EvN t.vars (at_ k (v64 2)) ((256 * k + n) * 4) :=
        ((q2.shl (k := 2) (by omega) (by omega)).add (.lit (1024 * k) (by omega)) (by omega)).to (by omega)
      have l : (Stmt.load .i32 0 (.inp 1) (at_ k (v64 2))).exec inp t = t1 :=
        exec_load (inp := inp) (s := t) (w := .i32) (x := 0) (src := .inp 1) (i := 256 * k + n) at32 (by
          show _ ≤ (inp 1).size
          rw [h.size]; show (256 * k + n) * 4 + 4 ≤ _; omega)
      have e : (addP k).exec inp t = t1.setVar (.int .i32, 1) (sumT f (k + 1)) := by
        show (Stmt.set .i32 1 (v32 1 + v32 0)).exec inp
          ((Stmt.load .i32 0 (.inp 1) (at_ k (v64 2))).exec inp t) = _
        rw [l]
        refine congrArg (t1.setVar (.int .i32, 1)) ?_
        exact congr (congrArg HAdd.hAdd ((get_ne t (.int .i32, 0) (.int .i32, 1) _
          (by simp)).trans q1)) (setVar_same t (.int .i32, 0) _)
      rw [e]
      exact ⟨setVar_same t1 (.int .i32, 1) _,
        ev_ne (.int .i32, 1) _ (by simp) (ev_ne (.int .i32, 0) _ (by simp) q2), qk, qb⟩
  have e : mergeP.exec inp s = (Stmt.store .i64 0 (shl (v64 2) 3)
      (shl (.conv false .i64 (v32 1)) 1 + c64 1)).exec inp
        ((block ((List.range 32).map addP)).exec inp s1) := rfl
  rw [e]
  generalize (block ((List.range 32).map addP)).exec inp s1 = t at p1 p2 pk pb ⊢
  have z : n * 8 + 8 ≤ (t.bufs.get 0).size := by rw [pb, o.1]; omega
  have v : (shl (.conv false .i64 (v32 1)) 1 + c64 1).eval t.vars = box32 (cnt a n a.size) := by
    rw [← h.sum n hn, ← box32_eq, ← p1]; rfl
  have w : (Stmt.store .i64 0 (shl (v64 2) 3) (shl (.conv false .i64 (v32 1)) 1 + c64 1)).exec inp t =
      t.put .i64 0 n (box32 (cnt a n a.size)) :=
    (exec_store (w := .i64) (i := n) (p2.shl (k := 3) (by omega) (by omega)) z).trans
      (congrArg (t.put .i64 0 n) v)
  rw [w]
  refine ⟨pk, (put_size _ 0 z).trans (by rw [pb]; exact o.1), fun i hi => ?_⟩
  refine (put_rd (by decide) _ _ z).trans ?_
  by_cases c : i = n
  · exact (ite_eq_left c).trans (by rw [c])
  · exact (ite_eq_right c).trans (by rw [pb]; exact o.2 i (by omega))

theorem merges_exec {a : ByteArray} {s : St} (h : Tabs a a.size (inp 1)) (b0 : s.bufs.get 0 = zeros 2048)
    (ok0 : s.ok = true) : ((Stmt.for_ 2 (c64 0) (c64 256) (c64 1) mergeP).exec inp s).ok = true ∧
      ((Stmt.for_ 2 (c64 0) (c64 256) (c64 1) mergeP).exec inp s).bufs.get 0 =
        slots (Histogram.histogram a) := by
  obtain ⟨k, t⟩ := for_rule (inp := inp) (x := 2) (lo := c64 0) (hi := c64 256) (step := c64 1)
    (body := mergeP) (s := s) (l := 0) (h := 256) (d := 1) (fun k t => Out a k t) (.lit 0 (by omega))
    (.lit 256 (by omega)) (.lit 1 (by omega)) (by omega) (by omega) ok0 (fun _ _ _ h => h)
    ⟨by rw [b0, size_zeros], fun _ h => by omega⟩ fun k t hk hP hok _ hv => by
      have r := mergeP_exec (inp := inp) h hP (hv.trans (by omega)) (by omega)
      exact ⟨r.1.trans hok, r.2⟩
  refine ⟨k, ?_⟩
  rw [slots_histogram]
  exact eq_packW (by decide) t.1 t.2

theorem tablesK_ok (a b : ByteArray) (h : Tabs a a.size b) :
    tablesK.inBounds [.bytes a, .bytes b] = true ∧
      tablesK.denote [.bytes a, .bytes b] = .buf (slots (Histogram.histogram a)) := by
  have b0 := start_into (k := tablesK) (xs := [.bytes a, .bytes b]) (e := c64 2048) (z := 2048) rfl rfl
    (by decide) (EvN.lit (env := (initVars 0 tablesK.params [.bytes a, .bytes b] []).1) 2048 (by omega))
  exact into_result (k := tablesK) rfl (merges_exec (inp := inputBuf [.bytes a, .bytes b]) h b0.1 b0.2)

/-- **The obligation of the stage**, for every number of chunks. -/
theorem hist_fits (W : Nat) (a : ByteArray) (small : a.size < 2 ^ 63) : histS.Fits W [.bytes a] := by
  obtain ⟨h1, h2, _⟩ := histK_correct (T := 2) (by decide) (by decide) a small
  refine ⟨h1, fun _ => ?_⟩
  obtain ⟨q1, b, q2, q3⟩ := blocksP_seq a small
  refine ⟨q1, (by decide : 16 * 2048 < 2 ^ 63),
    Par.seq_outSize.trans (congrArg (BitVec.ofNat 64) (by decide : 16 * 2048 = 32768)), fun B hB => ?_⟩
  obtain rfl : b = B := Res.buf.inj (q2.symm.trans hB)
  obtain ⟨r1, r2⟩ := tablesK_ok a b q3
  exact ⟨r1, r2.trans h2.symm, rfl⟩


end LeanNative.Loop.Hist
