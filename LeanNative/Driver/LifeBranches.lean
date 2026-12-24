import LeanNative.Driver.LifeLargeOut

namespace LeanNative.Life
open Loop KRules

def smallBody := Stmt.seq smallInit (.seq (cycleQ smallStep) smallOut)
def largeBody := Stmt.seq largeInit (.seq (cycleQ largeStep) largeOut)
def oneQ := Exp.cmp .eq wQ 1
def bytesQ : Q := 8 * .sel oneQ (q 0+2) (q 0*pitchQ)
def workQ := Stmt.ite oneQ smallBody largeBody
def gridBody := Stmt.alloc 1 (bytesQ*2) (.seq (.set .i64 3 bytesQ) workQ)

set_option maxRecDepth 8192
set_option maxHeartbeats 2500000

theorem small_body (inp : Nat → ByteArray) (s : St) (a : Ready s 1 66 0 66)
    (b : Binary (64*1) (inp 1)) (sz : (s.bufs.get 0).size = 4096) :
    let t := smallBody.exec inp s
    t.ok = true ∧ t.bufs.get 0 = life (64*1) (inp 1) := by
  have h := init_small a b.1
  have l := cycles inp (inp 1) tall smallStep 4 (by decide) h (fun _ _ _ _ => step_small inp)
  exact out_small inp b ((exec_size ..).trans ((exec_size ..).trans sz)) l

theorem large_body (inp : Nat → ByteArray) (s : St) (w : Nat) (g : Good w) (a : Ready s w (space w) 0 (space w))
    (b : Binary (64*w) (inp 1)) (sz : (s.bufs.get 0).size = 64*cells w) :
    let t := largeBody.exec inp s
    t.ok = true ∧ t.bufs.get 0 = life (64*w) (inp 1) := by
  have h := init_large g a (b.1.trans (Nat.mul_left_comm ..))
  have l := cycles inp (inp 1) (padded w) largeStep 5 (by decide) h (fun _ _ _ _ => step_large inp g)
  exact out_large inp g b ((exec_size ..).trans ((exec_size ..).trans sz)) l

def capacity (w : Nat) := if w=1 then 66 else space w
theorem cap_lt {w : Nat} (g : Good w) : capacity w*16 < 2^63 := by
  have l := g.lim
  have a := Nat.mul_le_mul (show 64*w ≤ 2^31 by omega) (show w+2 ≤ 2^26 by omega)
  unfold capacity space; split <;> omega

theorem bytes_eval {s : St} {w : Nat} (g : Good w) (size : Val s 0 (64*w)) :
    EvN s.vars bytesQ (capacity w*8) := by
  have lim := cap_lt g; have l := g.lim
  have e : EvN s.vars (.sel oneQ (q 0+2) (q 0*pitchQ)) (capacity w) := by
    unfold EvN; rw [Exp.eval,oneQ,cmpEq (dimensions size).now (Eval.one.now)]
    by_cases h : w=1
    · subst w; rw [ite_eq_left (by decide)]; exact (size.ev (by decide) |>.add (show Eval s 2 2 from fun _ _ => rfl) (by omega)).now
    · rw [ite_eq_right (by simp [h]),capacity,ite_eq_right h]
      have p : Eval s pitchQ (w+2) := (dimensions size).add (fun _ _ => rfl) (by omega)
      exact mulN size p.now (by change space w < _; have := g.room.1;omega)
  exact (mulN (EvN.lit 8 (by decide)) e (by omega)).to (by omega)

theorem work_exec (inp : Nat → ByteArray) (s : St) (w : Nat) (g : Good w)
    (a : Ready s w (capacity w) 0 (capacity w)) (b : Binary (64*w) (inp 1))
    (sz : (s.bufs.get 0).size = 64*cells w) :
    let t := workQ.exec inp s
    t.ok = true ∧ t.bufs.get 0 = life (64*w) (inp 1) ∧ t.used = s.used := by
  have used : (workQ.exec inp s).used = s.used := exec_used inp workQ (by decide +kernel) s
  suffices r : (workQ.exec inp s).ok = true ∧ (workQ.exec inp s).bufs.get 0 = life (64*w) (inp 1) from ⟨r.1,r.2,used⟩
  unfold workQ oneQ; rw [exec_ite (cmpEq (dimensions a.size).now Eval.one.now)]
  split
  · next e => subst w; exact small_body inp s a b sz
  · next e => unfold capacity at a; rw [ite_eq_right e] at a; exact large_body inp s w g a b sz

#print axioms work_exec
end LeanNative.Life
