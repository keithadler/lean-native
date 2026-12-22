/-!
# Word programs

Straight-line programs over `UInt32`. The engine finds one by symbolic execution of the user's
code, the kernel checks that it computes the same words, and `Rewrite.Emit` prints it as SIMD C.
`evalLanes` is the semantics of the printed code: every instruction acts on all lanes at once.
-/

namespace LeanNative.Rewrite.Word

inductive Op where
  | add | sub | mul | and | or | xor | shl | shr
  deriving Repr, DecidableEq, Inhabited

def Op.eval : Op → UInt32 → UInt32 → UInt32
  | .add, a, b => a + b
  | .sub, a, b => a - b
  | .mul, a, b => a * b
  | .and, a, b => a &&& b
  | .or, a, b => a ||| b
  | .xor, a, b => a ^^^ b
  | .shl, a, b => a <<< b
  | .shr, a, b => a >>> b

/-- Operands count back from the newest value: `0` is the previous instruction's result. -/
inductive Ins where
  | const (c : UInt32)
  | bin (op : Op) (a b : Nat)
  deriving Repr, Inhabited

def Ins.eval (env : List UInt32) : Ins → UInt32
  | .const c => c
  | .bin op a b => op.eval (env.getD a 0) (env.getD b 0)

def run : List Ins → List UInt32 → List UInt32
  | [], env => env
  | i :: is, env => run is (i.eval env :: env)

/-- Instructions, and which of the final values are the outputs. -/
structure Prog where
  code : List Ins
  outs : List Nat
  deriving Repr, Inhabited

def Prog.eval (p : Prog) (env : List UInt32) : List UInt32 :=
  p.outs.map ((run p.code env).getD · 0)

/-! ## Lanes -/

/-- One value per lane. -/
abbrev Lanes (L : Nat) := Fin L → UInt32

def Ins.evalLanes {L : Nat} (env : List (Lanes L)) : Ins → Lanes L
  | .const c => fun _ => c
  | .bin op a b => fun l => op.eval (env.getD a (fun _ => 0) l) (env.getD b (fun _ => 0) l)

def runLanes {L : Nat} : List Ins → List (Lanes L) → List (Lanes L)
  | [], env => env
  | i :: is, env => runLanes is (i.evalLanes env :: env)

def Prog.evalLanes {L : Nat} (p : Prog) (env : List (Lanes L)) : List (Lanes L) :=
  p.outs.map ((runLanes p.code env).getD · fun _ => 0)

private theorem getD_lane {L : Nat} (env : List (Lanes L)) (i : Nat) (l : Fin L) :
    (env.map (· l)).getD i 0 = env.getD i (fun _ => 0) l := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
  cases env[i]? <;> rfl

private theorem runLanes_eq {L : Nat} (l : Fin L) (is : List Ins) (env : List (Lanes L)) :
    (runLanes is env).map (· l) = run is (env.map (· l)) := by
  induction is generalizing env with
  | nil => rfl
  | cons i is ih =>
    rw [runLanes, run, ih]
    congr 1
    cases i with
    | const c => rfl
    | bin op a b => simp only [List.map_cons, Ins.evalLanes, Ins.eval, getD_lane]

/-- Lane `l` of the SIMD execution is the scalar execution on lane `l`'s inputs. -/
theorem Prog.evalLanes_eq {L : Nat} (p : Prog) (env : List (Lanes L)) (l : Fin L) :
    (p.evalLanes env).map (· l) = p.eval (env.map (· l)) := by
  simp only [Prog.evalLanes, Prog.eval, List.map_map]
  apply List.map_congr_left
  intro i _
  simp only [Function.comp, ← runLanes_eq, getD_lane]

end LeanNative.Rewrite.Word
