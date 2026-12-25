import ArmLower.Encode
import ArmLower.Main

/-!
# The compiler: search, not proved, then the checker

Liveness with a fixpoint for each loop, then graph colouring with 16 registers of each file. Nothing is spilled:
a program that needs more registers is refused.
-/

namespace ArmLower

open Arm64 AsmCore Feas LeanNative.Loop.Mach
open LeanNative.Loop hiding St

/-! ## Liveness, in the way of `assign` -/

/-- The live set before `i`, when `L` is that after it. -/
def liveIns (L : Live VR) : Mach.Instr VR → Live VR
  | .set d r => if (false, d) ∈ L then r.uses.join (L.filter (· ≠ (false, d))) else L
  | .store _ b o a => Live.join ((false, b) :: (o.uses ++ a.uses)) L
  | .vset d r => if (true, d) ∈ L then r.uses.join (L.filter (· ≠ (true, d))) else L
  | .vstore b o a => Live.join ((false, b) :: (true, a) :: o.uses) L

/-- Grow a set until `f` adds nothing, at most `n` times. -/
def grow (f : Live VR → Live VR) : Nat → Live VR → Live VR
  | 0, H => H
  | n + 1, H => let N := (f H).join H; if N.length = H.length then H else grow f n N

def live : Code VR → Live VR → Hint VR × Live VR
  | .skip, L => (.leaf, L)
  | .ins i, L => (.leaf, liveIns L i)
  | .seq a b, L =>
    let (k, L) := live b L
    let (h, L) := live a L
    (.two h k, L)
  | .ite c a b, L =>
    let (h, La) := live a L
    let (k, Lb) := live b L
    (.two h k, c.uses.join (La.join Lb))
  | .loop pre c body, L =>
    let H := grow (fun H => (live pre (c.uses.join ((live body H).2.join L))).2) 64 []
    let (k, Lb) := live body H
    (.loop H (live pre (c.uses.join (Lb.join L))).1 k, H)

/-! ## Interference -/

/-- Pairs of registers that need different places, and moves, which are better in one place. -/
structure Graph where
  nodes : List VR := []
  edges : List (VR × VR) := []
  moves : List (VR × VR) := []

def Graph.add (g : Graph) (r : VR) : Graph := if r ∈ g.nodes then g else { g with nodes := r :: g.nodes }

/-- A definition of `d` in the file `f`, from `uses`. -/
def Graph.define (g : Graph) (L : Live VR) (f : Bool) (d : VR) (uses : Live VR) (src : Option VR) : Graph :=
  if (f, d) ∈ L then
    let g := (uses.map (·.2)).foldl Graph.add (g.add d)
    let es := (L.filter fun q => q.1 = f ∧ q.2 ≠ d ∧ some q.2 ≠ src).map fun q => (d, q.2)
    { g with edges := es ++ g.edges, moves := match src with | some s => (d, s) :: g.moves | none => g.moves }
  else g

def graphIns (L : Live VR) (g : Graph) : Mach.Instr VR → Graph
  | .set d r => g.define L false d r.uses r.src
  | .store _ b o a => (b :: (o.uses ++ a.uses).map (·.2)).foldl Graph.add g
  | .vset d r => g.define L true d r.uses r.src
  | .vstore b o a => (b :: a :: o.uses.map (·.2)).foldl Graph.add g

def graph : Code VR → Hint VR → Live VR → Graph → Graph × Live VR
  | .ins i, _, L, g => (graphIns L g i, liveIns L i)
  | .seq a b, .two h k, L, g =>
    let (g, L) := graph b k L g
    graph a h L g
  | .ite c a b, .two h k, L, g =>
    let (g, La) := graph a h L g
    let (g, Lb) := graph b k L g
    ((c.uses.map (·.2)).foldl Graph.add g, c.uses.join (La.join Lb))
  | .loop pre c body, .loop H h k, L, g =>
    let (g, Lb) := graph body k H g
    let (g, _) := graph pre h (c.uses.join (Lb.join L)) g
    ((c.uses.map (·.2)).foldl Graph.add g, H)
  | _, _, L, g => (g, L)

def neighbours (es : List (VR × VR)) (r : VR) : List VR :=
  (es.filterMap fun (a, b) => if a = r then some b else if b = r then some a else none).eraseDups

/-! ## Colouring -/

/-- The registers with a fixed place. -/
def fixed : VR → Option Nat
  | .arg p => some p
  | .res => some 0
  | _ => none

/-- Take away a register of least degree again and again; the last one is coloured first. -/
def order : Nat → List (VR × List VR) → List VR → List VR
  | 0, _, acc => acc
  | n + 1, g, acc =>
    match g with
    | [] => acc
    | p :: ps =>
      let m := (ps.foldl (fun m q => if q.2.length < m.2.length then q else m) p).1
      order n ((g.filter (·.1 ≠ m)).map fun (r, ns) => (r, ns.filter (· ≠ m))) (m :: acc)

/-- Follow moves, two steps far, to a place that would save them. -/
def wishes (g : Graph) (place : List (VR × Nat)) (r : VR) : List Nat :=
  let near := neighbours g.moves r
  (near ++ near.flatMap (neighbours g.moves)).filterMap (place.lookup ·)

def colour (g : Graph) : List VR → List (VR × Nat) → List (VR × Nat)
  | [], place => place
  | r :: rs, place =>
    let bad := (neighbours g.edges r).filterMap (place.lookup ·)
    let ok := (wishes g place r ++ List.range 16).filter (· ∉ bad)
    colour g rs ((r, ok.headD 99) :: place)

/-! ## The compiler -/

def search (k : K) : Found :=
  let zero := ((live (comp [] k) [(false, .res)]).2).filter fun r => r.1 || !isArg r.2
  let c := comp zero k
  let h := (live c [(false, .res)]).1
  let g := (graph c h [(false, .res)] {}).1
  let rest := g.nodes.filter fun r => (fixed r).isNone
  let place := g.nodes.filterMap fun r => (fixed r).map (r, ·)
  let place := if .res ∈ g.nodes then place else (.res, 0) :: place
  ⟨zero, colour g (order rest.length (rest.map fun r => (r, neighbours g.edges r |>.filter (· ∈ rest))) []) place, h⟩

/-- The bytes for the choices `f`. -/
def assemble (k : K) (f : Found) : Option (List (BitVec 8)) := do
  let (c, _) ← assign f.at (comp f.zero k) f.heads [(false, .res)]
  let ws ← (emit c ++ [Instr.ret (x 30)]).mapM encode
  return ws.flatMap bytesOf

def compile (k : K) : Option (List (BitVec 8)) := do
  let f := search k
  let bytes ← assemble k f
  if check k f bytes then some bytes else none

theorem compile_check {k : K} {bytes : List (BitVec 8)} (h : compile k = some bytes) :
    check k (search k) bytes = true := by
  simp only [compile, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨b, -, h⟩ := h
  split at h
  · cases h; assumption
  · cases h

/-- **Correctness of the compiler.** Every execution of compiled bytes, from every state that is a call
with arguments `xs` in the contract of `k`, returns to the caller with `K.denote k xs`. -/
theorem compile_correct {k : K} {bytes : List (BitVec 8)} (h : compile k = some bytes)
    {xs : List Arg} (hb : k.inBounds xs = true) (prog : CpuProgram) {s : St} (hs : Before k xs bytes s) :
    StepReaches prog (After k xs s) s :=
  check_correct (compile_check h) hb prog hs

end ArmLower
