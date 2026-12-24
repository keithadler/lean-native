import LeanNative.Driver.LifePlanes

namespace LeanNative.Life
open Loop KRules

def lq (i : Nat) := (q i <<< 1) ||| (q (i+1) >>> 63)
def rq (i : Nat) := (q i >>> 1) ||| (q (i+2) <<< 63)
def scalar := planes [lq 12,q 12,rq 12,lq 15,rq 15,lq 18,q 18,rq 18] (q 15) 3 2
def pairR (j : Nat) (x y z : Q) : List Stmt :=
  [.set .i64 j (x ^^^ y ^^^ z),.set .i64 (j+1) ((x &&& y) ||| ((x ^^^ y) &&& z))]

def codeR := pairR 30 (lq 12) (q 12) (rq 12) ++ pairR 32 (lq 15) (rq 15) (lq 18) ++
  pairR 34 (q 18) (rq 18) (q 30) ++ pairR 36 (q 32) (q 34) 0 ++
  pairR 38 (q 31) (q 33) (q 35) ++ pairR 40 (q 37) (q 38) 0 ++ pairR 42 (q 39) (q 41) 0

def outQ : Q :=
  let m : Q := lit (2^64-1)
  (m &&& q 36 &&& q 40 &&& (q 42 ^^^ m) &&& (q 43 ^^^ m)) |||
    (q 15 &&& (q 36 ^^^ m) &&& q 40 &&& (q 42 ^^^ m) &&& (q 43 ^^^ m))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
theorem scalar_eq : scalar = (block codeR,outQ) := by decide +kernel

theorem exec_append (l r : List Stmt) (inp : Nat → ByteArray) (s : St) :
    (block (l++r)).exec inp s = (block r).exec inp ((block l).exec inp s) := by
  induction l generalizing s with
  | nil => rfl
  | cons a l ih => exact ih (a.exec inp s)

def Unchanged (x : Q) (j : Nat) := ∀ s v, x.eval (setR s j v).vars = x.eval s.vars
theorem uq (i j : Nat) (h : i ≠ j) : Unchanged (q i) j := by
  intro s v; exact (reg_write s j v i).trans (ite_eq_right h)
theorem ul (i j : Nat) (h : i+2 < j) : Unchanged (lq i) j := by
  intro s v; change leftR (setR s j v) i = leftR s i
  simp [leftR,reg_write,show i+1 ≠ j by omega,show i ≠ j by omega]
theorem ur (i j : Nat) (h : i+2 < j) : Unchanged (rq i) j := by
  intro s v; change rightR (setR s j v) i = rightR s i
  simp [rightR,reg_write,show i+2 ≠ j by omega,show i ≠ j by omega]
theorem uz (j : Nat) : Unchanged 0 j := fun _ _ => rfl

theorem pair_exec (s : St) (inp : Nat → ByteArray) (j : Nat) (x y z : Q)
    (hx : Unchanged x j) (hy : Unchanged y j) (hz : Unchanged z j) :
    (block (pairR j x y z)).exec inp s = addR s j (x.eval s.vars) (y.eval s.vars) (z.eval s.vars) := by
  let t := setR s j (sum3 (x.eval s.vars) (y.eval s.vars) (z.eval s.vars))
  change setR t (j+1) (carry (x.eval t.vars) (y.eval t.vars) (z.eval t.vars)) = _
  rw [show x.eval t.vars = _ from hx s _,show y.eval t.vars = _ from hy s _,show z.eval t.vars = _ from hz s _]; rfl

theorem scalar_exec (s : St) (inp : Nat → ByteArray) : scalar.1.exec inp s = computeR s := by
  rw [scalar_eq]; simp only [codeR,exec_append]
  repeat' rw [pair_exec _ _ _ _ _ _ (by first | exact uq _ _ (by decide) | exact ul _ _ (by decide) | exact ur _ _ (by decide))
    (by first | exact uq _ _ (by decide) | exact ur _ _ (by decide))
    (by first | exact uq _ _ (by decide) | exact ul _ _ (by decide) | exact ur _ _ (by decide) | exact uz _)]
  rfl

theorem scalar_correct (s : St) (inp : Nat → ByteArray) :
    scalar.2.eval (scalar.1.exec inp s).vars = evolve (rowR s 12) (rowR s 15) (rowR s 18) := by
  rw [scalar_exec,scalar_eq]; exact computeR_correct s

#print axioms scalar_correct
end LeanNative.Life
