import LeanNative.Roadmap.Loop.Reason

/-!
# Prefetch ahead of regular reads

`Stmt.ahead` puts a `prefetch` before loads of an input in innermost loops. The rule looks at the access only: a load
of at least 8 bytes whose offset grows by the same `stride` in every round, by no less than it reads. The distance is
a function of the stride.

The meaning does not change (`ahead_exec`, `K.ahead_run`): the address of the prefetch is in range whenever that of the
load is, and when the load is out of range the run is not `ok` in either program.
-/

namespace LeanNative.Loop

open LeanNative.Backend.TargetIR

/-- By how much `off` grows when variable `x` grows by `step`, for an offset that is linear in `x`; 0 if two samples
differ. Only the choice of the distance depends on it, no proof does. -/
def strideOf (x : Nat) (step : BitVec 64) (off : Exp .i64) : Nat :=
  let at_ := fun v : BitVec 64 => off.eval (Env.set [] (.i64, x) v)
  let a := at_ step - at_ 0
  if a = at_ (step + step) - at_ step then a.toNat else 0

/-- Inputs below this number of bytes are read without prefetches at `off`: 8 MiB if the prefetch has a condition of its
own (`clamped`), 256 KiB if the loads of a round share it (`jumped`). Both are measured; no theorem depends on them. -/
def smallInput (off : Exp .i64) : Nat := match off with | .sel .. => 8388608 | _ => 262144

def litN (n : Nat) : Exp .i64 := .lit (BitVec.ofNat 64 n)

/-- `off + d` if that is below the size in variable `j`, else `off`. -/
def clamped (j d : Nat) (off : Exp .i64) : Exp .i64 :=
  .sel (.cmp .ult (.bin .add off (litN d)) (.var j)) (.bin .add off (litN d)) off

/-- `off + d` if `d + t` bytes are left after `x`, else `off`. -/
def jumped (x j t d : Nat) (off : Exp .i64) : Exp .i64 :=
  .bin .add off (.sel (.cmp .ule (litN (d + t)) (.bin .sub (.var j) (.var x))) (litN d) (.lit 0))

/-- An offset `d` bytes further, or a smaller one that is in range if `off` is; the size is in variable `j`.
For `x` and `x + c` with `c < t` the condition is the same for all loads of a round. -/
def further (x j t d : Nat) (off : Exp .i64) : Exp .i64 :=
  match off with
  | .var y => if y = x ∧ 0 < t ∧ d + t < 2 ^ 64 then jumped x j t d off else clamped j d off
  | .bin .add (.var y) (.lit c) =>
    if y = x ∧ c.toNat < t ∧ d + t < 2 ^ 64 then jumped x j t d off else clamped j d off
  | _ => clamped j d off

/-- The prefetch for a load of `m` bytes. -/
def aheadOf (dist : Nat → Nat) (A : List Nat) (x : Nat) (step : BitVec 64) (m j : Nat) (off : Exp .i64) : Stmt :=
  let t := strideOf x step off
  if A.contains j && decide (8 ≤ m ∧ m ≤ t) && dist t != 0 then .prefetch (.inp j) (further x j t (dist t) off) 3
  else .skip

/-- The loads of a round of the loop with counter `x`; `A` are the inputs whose size is still in its variable. -/
def Stmt.touch (dist : Nat → Nat) (A : List Nat) (x : Nat) (step : BitVec 64) : Stmt → Stmt
  | .seq a b => .seq (a.touch dist A x step) (b.touch dist A x step)
  | .load w y (.inp j) off => .seq (aheadOf dist A x step w.byteSize j off) (.load w y (.inp j) off)
  | .vload n w y (.inp j) off => .seq (aheadOf dist A x step (n * w.byteSize) j off) (.vload n w y (.inp j) off)
  | s => s

/-- The input of the first prefetch, and the size from which it is worth it. -/
def Stmt.fetched : Stmt → Option (Nat × Nat)
  | .prefetch (.inp j) off _ => some (j, smallInput off)
  | .seq a b | .ite _ a b => a.fetched <|> b.fetched
  | .for_ _ _ _ _ b | .alloc _ _ b | .while_ _ _ b => b.fetched
  | _ => none

/-- The loop `new` with prefetches if the input has at least the given size, else `old`. The caches hold a small input,
and there the prefetches only cost time. -/
def choose (from_ : Option (Nat × Nat)) (old new : Stmt) : Stmt :=
  match from_ with
  | some (j, size) => .ite (.cmp .ult (.var j) (litN size)) old new
  | none => old

def Stmt.loops : Stmt → Bool
  | .seq a b | .ite _ a b => a.loops || b.loops
  | .for_ .. | .while_ .. => true
  | .alloc _ _ body => body.loops
  | _ => false

/-- The variables changed anywhere inside, also the counters, which `assigned` leaves out because they get their old
value back. -/
def Stmt.inside : Stmt → List Var
  | .seq a b => a.inside ++ b.inside
  | .for_ x _ _ _ body => (.i64, x) :: body.inside
  | .alloc _ _ body => body.inside
  | s => s.assigned

/-- `touch` in every innermost loop with a constant step. -/
def Stmt.ahead (dist : Nat → Nat) (A : List Nat) : Stmt → Stmt
  | .seq a b => .seq (a.ahead dist A) (b.ahead dist A)
  | .for_ x lo hi (.lit step) body =>
    if body.loops then .for_ x lo hi (.lit step) (body.ahead dist A)
    else .for_ x lo hi (.lit step) (body.touch dist A x step)
  | .for_ x lo hi step body => .for_ x lo hi step (body.ahead dist A)
  | .alloc b size body => .alloc b size (body.ahead dist A)
  | s => s

/-- `ahead` for large inputs only. The choice is made once, before an outermost loop: with both inner loops inside one
outer loop, the compiler kept more of the plain one's values in memory. -/
def Stmt.aheadLarge (dist : Nat → Nat) (A : List Nat) : Stmt → Stmt
  | .seq a b => .seq (a.aheadLarge dist A) (b.aheadLarge dist A)
  | .for_ x lo hi step body =>
    let new := (Stmt.for_ x lo hi step body).ahead dist A
    choose new.fetched (.for_ x lo hi step body) new
  | .alloc b size body => .alloc b size (body.aheadLarge dist A)
  | s => s

/-- Eight rounds ahead, and nothing for strides below a cache line. -/
def eightSteps (stride : Nat) : Nat := if stride < 64 then 0 else 8 * stride

/-- The variables of the inputs `A` hold their sizes. -/
def Sized (A : List Nat) (inp : Nat → ByteArray) (s : St) : Prop :=
  ∀ j ∈ A, (s.vars.get (.i64, j)).toNat = (inp j).size

theorem clamped_lt {env : Env} {j d m z : Nat} {off : Exp .i64} (hz : (env.get (.i64, j)).toNat = z) (hm : 0 < m)
    (h : (off.eval env).toNat + m ≤ z) : ((clamped j d off).eval env).toNat < z := by
  have e := EvN.sel (c := .cmp .ult (.bin .add off (litN d)) (.var j))
    (p := ((Exp.bin .add off (litN d)).eval env).toNat < (env.get (.i64, j)).toNat)
    (truth_ofBool _) (rfl : EvN env (.bin .add off (litN d)) _) (rfl : EvN env off _)
  unfold clamped
  unfold EvN at e
  rw [e, hz]
  split <;> omega

theorem jump_num {o x z t d : Nat} (c m : Nat) (hz : z < 2 ^ 64) (hx : x < 2 ^ 64) (hm : 0 < m)
    (ho : o = (x + c) % 2 ^ 64) (h : o + m ≤ z) (hc : c < t) (hd : d + t < 2 ^ 64) :
    (o + if d + t ≤ (2 ^ 64 - x + z) % 2 ^ 64 then d else 0) % 2 ^ 64 < z := by
  split <;> omega

theorem jumped_lt {env : Env} {x j t d m z : Nat} {off : Exp .i64} (hz : (env.get (.i64, j)).toNat = z) (hm : 0 < m)
    (h : (off.eval env).toNat + m ≤ z) (c : Nat) (ho : (off.eval env).toNat = ((env.get (.i64, x)).toNat + c) % 2 ^ 64)
    (hc : c < t) (hd : d + t < 2 ^ 64) : ((jumped x j t d off).eval env).toNat < z := by
  have h1 : EvN env (litN (d + t)) (d + t) := EvN.lit _ hd
  have h2 : EvN env (.bin .sub (.var j) (.var x))
      ((2 ^ 64 - (env.get (.i64, x)).toNat + (env.get (.i64, j)).toNat) % 2 ^ 64) :=
    BitVec.toNat_sub (n := 64) (env.get (.i64, j)) (env.get (.i64, x))
  have e := EvN.sel (c := .cmp .ule (litN (d + t)) (.bin .sub (.var j) (.var x)))
    (p := d + t ≤ (2 ^ 64 - (env.get (.i64, x)).toNat + (env.get (.i64, j)).toNat) % 2 ^ 64)
    ((truth_ofBool _).trans (by
      show decide (((litN (d + t)).eval env).toNat ≤ ((Exp.bin .sub (.var j) (.var x)).eval env).toNat) = _
      rw [show ((litN (d + t)).eval env).toNat = _ from h1,
        show ((Exp.bin .sub (.var j) (.var x)).eval env).toNat = _ from h2]))
    (EvN.lit d (by omega) : EvN env (litN d) d) (rfl : EvN env (.lit 0) 0)
  have a := BitVec.toNat_add (w := 64) (off.eval env)
    ((Exp.sel (.cmp .ule (litN (d + t)) (.bin .sub (.var j) (.var x))) (litN d) (.lit 0)).eval env)
  refine Nat.lt_of_le_of_lt (Nat.le_of_eq (a.trans (congrArg (fun v => ((off.eval env).toNat + v) % 2 ^ 64) e))) ?_
  subst hz
  exact jump_num c m (env.get (.i64, j)).isLt (env.get (.i64, x)).isLt hm ho h hc hd

theorem further_lt {env : Env} {x j t d m z : Nat} {off : Exp .i64} (hz : (env.get (.i64, j)).toNat = z) (hm : 0 < m)
    (h : (off.eval env).toNat + m ≤ z) : ((further x j t d off).eval env).toNat < z := by
  unfold further
  split
  · rename_i y
    split
    · rename_i g
      obtain ⟨rfl, h0, hd⟩ := g
      exact jumped_lt hz hm h 0 (Nat.mod_eq_of_lt (env.get (.i64, y)).isLt).symm h0 hd
    · exact clamped_lt hz hm h
  · rename_i y c
    split
    · rename_i g
      obtain ⟨rfl, hc, hd⟩ := g
      exact jumped_lt hz hm h c.toNat (BitVec.toNat_add (w := 64) (env.get (.i64, y)) c) hc hd
    · exact clamped_lt hz hm h
  · exact clamped_lt hz hm h

/-- The prefetch changes only `ok`, and only if the load is out of range. -/
theorem aheadOf_exec (dist : Nat → Nat) {A : List Nat} (x : Nat) (step : BitVec 64) (m j : Nat) (off : Exp .i64)
    {inp : Nat → ByteArray} {s : St} (h : Sized A inp s) :
    ∃ p, (aheadOf dist A x step m j off).exec inp s = s.need p ∧
      ((off.eval s.vars).toNat + m ≤ (inp j).size → p = true) := by
  unfold aheadOf
  dsimp only
  split
  · rename_i g
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.contains_iff_mem] at g
    exact ⟨_, rfl, fun hl => decide_eq_true (further_lt (h j g.1.1) (by omega) hl)⟩
  · exact ⟨true, by simp [Stmt.exec, St.need], fun _ => rfl⟩

theorem need_need {p q : Bool} (s : St) (h : q = true → p = true) : (s.need p).need q = s.need q := by
  cases q <;> simp_all [St.need]

theorem touch_assigned (dist : Nat → Nat) (A : List Nat) (x : Nat) (step : BitVec 64) (t : Stmt) :
    (t.touch dist A x step).assigned = t.assigned := by
  induction t with
  | seq a b iha ihb => simp only [Stmt.touch, Stmt.assigned, iha, ihb]
  | load w y src off | vload n w y src off =>
    cases src with
    | priv => rfl
    | inp j => simp only [Stmt.touch, aheadOf]; split <;> simp [Stmt.assigned]
  | _ => rfl

theorem mem_inside {v : Var} : ∀ {t : Stmt}, v ∈ t.assigned → v ∈ t.inside := by
  intro t
  induction t with
  | seq a b iha ihb =>
    intro h
    exact List.mem_append.mpr ((List.mem_append.mp h).imp iha ihb)
  | for_ x lo hi step body ih => intro h; exact List.mem_cons_of_mem _ (ih (List.mem_filter.mp h).1)
  | alloc b size body ih => intro h; exact ih h
  | _ => exact fun h => h

theorem Sized.exec {A : List Nat} {inp : Nat → ByteArray} {s : St} (h : Sized A inp s) (t : Stmt)
    (ha : ∀ j ∈ A, (.i64, j) ∉ t.assigned) : Sized A inp (t.exec inp s) := fun j hj => by
  rw [exec_vars inp t (ha j hj)]; exact h j hj

theorem touch_exec (dist : Nat → Nat) {A : List Nat} (x : Nat) (step : BitVec 64) (inp : Nat → ByteArray) (t : Stmt) :
    (∀ j ∈ A, (.i64, j) ∉ t.assigned) → ∀ {s : St}, Sized A inp s →
    (t.touch dist A x step).exec inp s = t.exec inp s := by
  induction t with
  | seq a b iha ihb =>
    intro ha s h
    simp only [Stmt.assigned, List.mem_append, not_or] at ha
    simp only [Stmt.touch, Stmt.exec]
    rw [iha (fun j hj => (ha j hj).1) h, ihb (fun j hj => (ha j hj).2) (h.exec a fun j hj => (ha j hj).1)]
  | load w y src off =>
    intro _ s h
    cases src with
    | priv => rfl
    | inp j =>
      obtain ⟨p, e, hp⟩ := aheadOf_exec dist x step w.byteSize j off h
      simp only [Stmt.touch, Stmt.exec, e, Src.get]
      exact congrArg (St.setVar · _ _) (need_need s fun hq => hp (of_decide_eq_true hq))
  | vload n w y src off =>
    intro _ s h
    cases src with
    | priv => rfl
    | inp j =>
      obtain ⟨p, e, hp⟩ := aheadOf_exec dist x step (n * w.byteSize) j off h
      simp only [Stmt.touch, Stmt.exec, e, Src.get]
      exact congrArg (St.setVar · _ _) (need_need s fun hq => hp (of_decide_eq_true (Bool.and_eq_true_iff.mp hq).1))
  | _ => intros; rfl

theorem loop_sized {A : List Nat} {inp : Nat → ByteArray} {f g : Nat → St → St} (d : Nat)
    (h : ∀ i s, Sized A inp s → f i s = g i s ∧ Sized A inp (g i s)) :
    ∀ (n i : Nat) {s : St}, Sized A inp s → loop f d n i s = loop g d n i s := by
  intro n
  induction n with
  | zero => intros; rfl
  | succ n ih =>
    intro i s hs
    simp only [loop]
    rw [(h i s hs).1]; exact ih _ (h i s hs).2

theorem Sized.setVar {A : List Nat} {inp : Nat → ByteArray} {s : St} (h : Sized A inp s) {x : Nat} (hx : x ∉ A)
    (v : (Ty.i64).Val) : Sized A inp (s.setVar (.i64, x) v) := fun j hj => by
  have : ((.i64, j) : Var) ≠ (.i64, x) := fun e => hx (by injection e with _ e; exact e ▸ hj)
  simp only [St.setVar]; rw [Env.get_set_ne _ _ this]; exact h j hj

theorem for_ahead {A : List Nat} {inp : Nat → ByteArray} {x : Nat} {lo hi step : Exp .i64} {b b' : Stmt}
    (ha : ∀ j ∈ A, (.i64, j) ∉ (Stmt.for_ x lo hi step b).inside)
    (hb : ∀ {s : St}, Sized A inp s → b'.exec inp s = b.exec inp s) {s : St} (h : Sized A inp s) :
    (Stmt.for_ x lo hi step b').exec inp s = (Stmt.for_ x lo hi step b).exec inp s := by
  have hx : x ∉ A := fun hx => ha x hx List.mem_cons_self
  simp only [Stmt.exec]
  congr 1
  exact loop_sized (A := A) (inp := inp) _ (fun i t ht =>
    ⟨hb (ht.setVar hx _), (ht.setVar hx _).exec b fun j hj hm => ha j hj (List.mem_cons_of_mem _ (mem_inside hm))⟩)
    _ _ h

theorem choose_exec {inp : Nat → ByteArray} {old new : Stmt} {s : St} (j : Option (Nat × Nat))
    (h : new.exec inp s = old.exec inp s) : (choose j old new).exec inp s = old.exec inp s := by
  unfold choose
  split
  · simp only [Stmt.exec]; split
    · rfl
    · exact h
  · rfl

/-- **Prefetching changes nothing.** -/
theorem ahead_exec (dist : Nat → Nat) {A : List Nat} (inp : Nat → ByteArray) (t : Stmt) :
    (∀ j ∈ A, (.i64, j) ∉ t.inside) → ∀ {s : St}, Sized A inp s →
    (t.ahead dist A).exec inp s = t.exec inp s := by
  induction t with
  | seq a b iha ihb =>
    intro ha s h
    simp only [Stmt.inside, List.mem_append, not_or] at ha
    simp only [Stmt.ahead, Stmt.exec]
    rw [iha (fun j hj => (ha j hj).1) h,
      ihb (fun j hj => (ha j hj).2) (h.exec a fun j hj hm => (ha j hj).1 (mem_inside hm))]
  | for_ x lo hi step body ih =>
    intro ha s h
    have hb : ∀ j ∈ A, (.i64, j) ∉ body.inside := fun j hj hm => ha j hj (List.mem_cons_of_mem _ hm)
    cases step with
    | lit step =>
      simp only [Stmt.ahead]
      split
      · exact for_ahead ha (ih hb) h
      · exact for_ahead ha (touch_exec dist x _ inp body fun j hj hm => hb j hj (mem_inside hm)) h
    | _ => exact for_ahead ha (ih hb) h
  | alloc b size body ih =>
    intro ha s h
    simp only [Stmt.ahead, Stmt.exec]
    rw [ih ha (s := s.push b (size.eval s.vars).toNat) h]
  | _ => intros; rfl

theorem aheadLarge_exec (dist : Nat → Nat) {A : List Nat} (inp : Nat → ByteArray) (t : Stmt) :
    (∀ j ∈ A, (.i64, j) ∉ t.inside) → ∀ {s : St}, Sized A inp s →
    (t.aheadLarge dist A).exec inp s = t.exec inp s := by
  induction t with
  | seq a b iha ihb =>
    intro ha s h
    simp only [Stmt.inside, List.mem_append, not_or] at ha
    simp only [Stmt.aheadLarge, Stmt.exec]
    rw [iha (fun j hj => (ha j hj).1) h,
      ihb (fun j hj => (ha j hj).2) (h.exec a fun j hj hm => (ha j hj).1 (mem_inside hm))]
  | for_ x lo hi step body _ =>
    intro ha s h
    exact choose_exec _ (ahead_exec dist inp _ ha h)
  | alloc b size body ih =>
    intro ha s h
    simp only [Stmt.aheadLarge, Stmt.exec]
    rw [ih ha (s := s.push b (size.eval s.vars).toNat) h]
  | _ => intros; rfl

/-- The byte arrays among the parameters whose variable keeps the size. -/
def K.inputs (k : K) : List Nat :=
  (List.range k.params.length).filter fun j => k.params[j]? == some .bytes && !k.body.inside.contains (.i64, j)

/-- The kernel with prefetches; `dist` gives the distance for a stride, 0 for none. -/
def K.ahead (dist : Nat → Nat) (k : K) : K := { k with body := k.body.aheadLarge dist k.inputs }

theorem K.ahead_run (dist : Nat → Nat) (k : K) {xs : List Arg} (h : Sized k.inputs (inputBuf xs) (k.start xs)) :
    (k.ahead dist).run xs = k.run xs :=
  aheadLarge_exec dist _ k.body (fun j hj => by
    have := (List.mem_filter.mp hj).2
    simp only [Bool.and_eq_true, Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not] at this
    exact this.2) h

theorem K.ahead_eq (dist : Nat → Nat) (k : K) {xs : List Arg} (h : Sized k.inputs (inputBuf xs) (k.start xs)) :
    (k.ahead dist).denote xs = k.denote xs ∧ (k.ahead dist).inBounds xs = k.inBounds xs ∧
    (k.ahead dist).used xs = k.used xs := by
  have r := k.ahead_run dist h
  refine ⟨?_, congrArg St.ok r, congrArg St.used r⟩
  unfold K.denote
  rw [r]; rfl

#print axioms K.ahead_eq

end LeanNative.Loop
