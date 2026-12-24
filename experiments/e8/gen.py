"""gen.py: write trees/*.lean. Every program has its own type and `run`; the inputs are the same: full random trees of depth
0 to 20, left and right combs, shared subtrees, and a caller that keeps (and then checks) its input.
variant*: `run` must be replaced. near*/refuse*: it must not be. The outputs must equal stock Lean in all cases."""
import pathlib
out=pathlib.Path(__file__).resolve().parent/"trees"
TERM="""inductive Term where
  | leaf (v : UInt32)
  | plus (l r : Term)
  | times (l r : Term)
def mk0 (x : UInt64) : Term := .leaf x.toUInt32
def mk2 (x : UInt64) (l r : Term) : Term := if x &&& 1 == 0 then .plus l r else .times l r
def view : Term → UInt64 × List Term
  | .leaf v => (v.toUInt64 + 1, [])
  | .plus l r => (2, [l, r])
  | .times l r => (3, [l, r])
"""
MAIN="""
def rng (x : UInt64) : UInt64 :=
  let x := x ^^^ (x <<< 13); let x := x ^^^ (x >>> 7); x ^^^ (x <<< 17)
def full : Nat → UInt64 → TY
  | 0, s => mk0 s
  | d + 1, s => mk2 (s >>> 11) (full d (rng (s + 1))) (full d (rng (s + 2)))
/-- sharing: the two children are often the same object -/
def shared : Nat → UInt64 → TY
  | 0, s => mk0 s
  | d + 1, s => let t := shared d (rng s); if s &&& 2 == 0 then mk2 (s >>> 11) t t else mk2 (s >>> 11) (mk0 s) t
def comb (left : Bool) (n : Nat) : TY :=
  n.fold (fun i _ t => let s := rng (i.toUInt64 + 77); if left then mk2 (s >>> 9) t (mk0 s) else mk2 (s >>> 9) (mk0 s) t) (mk0 5)
/-- with an explicit stack: works for any shape -/
partial def digest (h : UInt64) : List TY → UInt64
  | [] => h
  | t :: ts => let (k, us) := view t; digest ((h ^^^ k) * 0x100000001b3) (us ++ ts)
@[noinline] def fresh (t : Unit → TY) : UInt64 := digest 7 [run (t ())]
@[noinline] def kept (t : TY) : UInt64 × UInt64 × UInt64 × UInt64 :=
  let a := digest 7 [t]; let r := run t; let b := digest 7 [t]; (a, b, digest 7 [r], digest 7 [run r])
/-- a part of the input is kept, the rest is not -/
@[noinline] def partly (d : Nat) (s : UInt64) : UInt64 × UInt64 × UInt64 :=
  let p := full d s; let q := full d (rng s); let t := mk2 s (mk2 3 p q) (mk2 4 (mk0 9) p)
  let r := run t; (digest 7 [p], digest 7 [r], digest 7 [p, r])
def main : IO Unit := do
  for d in [0:21] do
    if d ≤ 16 then for s in [1:4] do IO.println s!"full {d} {fresh fun _ => full d (rng (s * 977 + d).toUInt64)}"
    else IO.println s!"full {d} {fresh fun _ => full d (rng (977 + d).toUInt64)}"
  for d in [0:13] do for s in [1:6] do IO.println s!"kept {d} {kept (full d (rng (s * 31 + d).toUInt64))}"
  for d in [0:11] do for s in [1:6] do IO.println s!"partly {d} {partly d (rng (s * 37 + d).toUInt64)}"
  for d in [0:17] do for s in [1:6] do
    IO.println s!"shared {d} {fresh fun _ => shared d (rng (s * 41 + d).toUInt64)}"
    IO.println s!"shared kept {d} {kept (shared d (rng (s * 43 + d).toUInt64))}"
  for n in [0, 1, 2, 3, 10, 1000, 30000] do
    for l in [true, false] do
      IO.println s!"comb {l} {n} {fresh fun _ => comb l n}"
      IO.println s!"comb kept {l} {n} {kept (comb l n)}"
"""
def w(name,doc,body,ty="Term",main=MAIN): (out/f"{name}.lean").write_text(f"/-! {doc} -/\n"+body.strip("\n")+"\n"+main.replace("TY",ty))
FOLD="def run (t : Term) : Term := Nat.fold 6 (fun _ _ t => step t) t\n"
STEP="""def step : Term → Term
  | .leaf v => .leaf (LEAF)
  | .plus l r => .plus (step r) (step l)
  | .times l r => .times (step l) (step r)
"""
# ---- must be rewritten
w("variant1_ternary","three subterms rotated, data in several constructors, 5 passes with `Nat.repeat`, the argument last","""
inductive Shape where
  | none
  | dot (a : UInt64) (tag : UInt8) (keep : Bool)
  | tri (x : Shape) (w : UInt16) (y z : Shape)
def mk0 (x : UInt64) : Shape := if x &&& 7 == 0 then .none else .dot x x.toUInt8 (x &&& 8 == 0)
def mk2 (x : UInt64) (l r : Shape) : Shape := .tri l x.toUInt16 (mk0 (x >>> 5)) r
def view : Shape → UInt64 × List Shape
  | .none => (1, [])
  | .dot a g k => (a * 31 + g.toUInt64 * 2 + k.toUInt64, [])
  | .tri x w y z => (w.toUInt64 + 5, [x, y, z])
def turn : Shape → Shape
  | .none => .none
  | .dot a g k => .dot (7 - a * 5) ((g <<< 1) + g - 9) k
  | .tri x w y z => .tri (turn y) (w + 0x1234) (turn z) (turn x)
def run (t : Shape) : Shape := Nat.repeat turn 5 t
""","Shape")
w("variant2_mixed","different maps composed and nested, one with a parameter, one with a helper for the leaves","""
inductive Term where
  | leaf (v : BitVec 13) (n : Nat)
  | plus (l r : Term)
  | times (l r : Term)
def mk0 (x : UInt64) : Term := .leaf (BitVec.ofNat 13 x.toNat) (x.toNat % 1000)
def mk2 (x : UInt64) (l r : Term) : Term := if x &&& 1 == 0 then .plus l r else .times l r
def view : Term → UInt64 × List Term
  | .leaf v n => (v.toNat.toUInt64 * 77 + n.toUInt64, [])
  | .plus l r => (2, [l, r])
  | .times l r => (3, [l, r])
def bump (v : BitVec 13) : BitVec 13 := let w := v * 5#13; w - 3#13
def one : Term → Term
  | .leaf v n => .leaf (bump v) (2 * n + 1)
  | .plus l r => .plus (one r) (one l)
  | .times l r => .times (one l) (one r)
def two (k : Nat) : Term → Term
  | .leaf v n => .leaf (-v) (n + k * 10)
  | .plus l r => .plus (two k l) (two k r)
  | .times l r => .times (two k r) (two k l)
def run (t : Term) : Term :=
  let s := two 4 (one (two 3 t))
  Nat.fold 3 (fun _ _ x => one (Nat.fold 2 (fun _ _ x => two 1 x) x)) s
""")
w("variant3_identity","swapping twice is the identity: nothing is left to do",TERM+STEP.replace("LEAF","v")+"def run (t : Term) : Term := step (step t)\n")
w("variant4_odd","an odd number of passes: the swap stays",TERM+STEP.replace("LEAF","v * 3 + 1")+FOLD.replace("fold 6","fold 7"))
w("variant5_param","a type with a parameter, defined by recursion on a type family instance","""
inductive Tree (α : Type) where
  | leaf (v : α)
  | node (tag : Bool) (l r : Tree α)
abbrev T := Tree UInt32
def mk0 (x : UInt64) : T := .leaf x.toUInt32
def mk2 (x : UInt64) (l r : T) : T := .node (x &&& 1 == 0) l r
def view : T → UInt64 × List T
  | .leaf v => (v.toUInt64 + 1, [])
  | .node b l r => (if b then 2 else 3, [l, r])
def Tree.flip : T → T
  | .leaf v => .leaf (v ^^^ 0 + 9)
  | .node b l r => .node b r.flip l.flip
def Tree.grow : Tree UInt32 → Tree UInt32
  | .leaf v => .leaf (9 * v)
  | .node b l r => .node b l.grow r.grow
def run (t : T) : T := t.grow.flip.grow.flip.flip
""".replace("(v ^^^ 0 + 9)","(v + 9)"),"T")
w("variant6_list","a list-like type: one subterm","""
inductive Chain where
  | stop (v : UInt8)
  | more (v : UInt32) (next : Chain)
def mk0 (x : UInt64) : Chain := .stop x.toUInt8
def join : Chain → Chain → Chain
  | .stop v, b => .more v.toUInt32 b
  | .more v n, b => .more v (join n b)
def mk2 (x : UInt64) (l r : Chain) : Chain := match l with | .stop v => .more (v.toUInt32 + x.toUInt32) r | _ => match r with | .stop v => .more (v.toUInt32 * x.toUInt32) l | _ => .more x.toUInt32 r
def view : Chain → UInt64 × List Chain
  | .stop v => (v.toUInt64, [])
  | .more v n => (v.toUInt64 + 300, [n])
def adv : Chain → Chain
  | .stop v => .stop (v * 7)
  | .more v n => .more (v + v + 1) (adv n)
def run (t : Chain) : Chain := adv (adv (adv t))
""","Chain")
# ---- must stay
N=lambda n,doc,step,run=FOLD: w(n,doc,TERM+step+run)
N("near1_depth","the leaves change with the depth","""def go : Term → UInt32 → Term
  | .leaf v, d => .leaf (v * 3 + d)
  | .plus l r, d => .plus (go r (d + 1)) (go l (d + 1))
  | .times l r, d => .times (go r (d + 1)) (go l (d + 1))
def step (t : Term) : Term := go t 0
""")
N("near2_drop","one constructor drops a child","""def step : Term → Term
  | .leaf v => .leaf (v * 3 + 1)
  | .plus l r => .plus (step r) (step l)
  | .times l _ => .times (step l) (.leaf 7)
""")
N("near3_constructor","one constructor becomes another","""def step : Term → Term
  | .leaf v => .leaf (v * 3 + 1)
  | .plus l r => .times (step r) (step l)
  | .times l r => .plus (step r) (step l)
""")
N("near4_square","the leaf function is not affine",STEP.replace("LEAF","v * v + 1"))
N("near5_index","the pass uses the index of the loop","""def step (i : UInt32) : Term → Term
  | .leaf v => .leaf (v * 3 + i)
  | .plus l r => .plus (step i r) (step i l)
  | .times l r => .times (step i r) (step i l)
""","def run (t : Term) : Term := Nat.fold 6 (fun i _ t => step i.toUInt32 t) t\n")
N("near6_count","the number of passes depends on the input",STEP.replace("LEAF","v * 3 + 1"),"def size : Term → Nat | .leaf v => v.toNat % 4 | _ => 3\ndef run (t : Term) : Term := Nat.fold (size t) (fun _ _ t => step t) t\n")
N("near7_once","a single pass",STEP.replace("LEAF","v * 3 + 1"),"def run (t : Term) : Term := step t\n")
N("near8_grandchild","a child is not visited, only moved","""def step : Term → Term
  | .leaf v => .leaf (v * 3 + 1)
  | .plus l r => .plus (step r) l
  | .times l r => .times (step r) (step l)
""")
N("near9_special","one leaf value is special",STEP.replace("LEAF","if v == 5 then 6 else v * 3 + 1"))
N("near10_xor","looks affine but is not",STEP.replace("LEAF","(v ^^^ 1) * 3 + 1"))
w("near11_copy","a constructor copies a child; the inputs have no such cell, but the rule must not fire",TERM.replace("  | times (l r : Term)\n","  | times (l r : Term)\n  | both (l r : Term)\n").replace("  | .times l r => (3, [l, r])\n","  | .times l r => (3, [l, r])\n  | .both l r => (4, [l, r])\n")+STEP.replace("LEAF","v * 3 + 1")+"  | .both l _ => .both (step l) (step l)\n"+FOLD)
N("refuse1_trace","a side effect: the pass reports shared cells",STEP.replace(".leaf (LEAF)",'.leaf (dbgTraceIfShared "leaf" v * 3 + 1)'))
N("refuse2_implemented","compiled code that differs from the definition",STEP.replace("LEAF","v * 3 + 1")+"def other (t : Term) : Term := match t with | .leaf v => .leaf (v + 1) | t => t\nattribute [implemented_by other] step\n")
# ---- for the reuse step alone (E8.md, B): the names say whether the in-place code must be made
N("inplace1_once","a single pass, one constructor swaps, the other does not",STEP.replace("LEAF","v * v + 7"),"def run (t : Term) : Term := step t\n")
w("inplace2_mixed","constants, fields that stay (Nat, String), two data fields that need each other, moved children, the last one a constant","""
inductive Sh where
  | none
  | dot (a b : UInt64) (n : Nat) (c : UInt8)
  | tri (x : Sh) (s : String) (w : UInt16) (y z : Sh) (o : Bool)
  | end
  | one (f : Float) (k : UInt32) (x : Sh)
def mk0 (x : UInt64) : Sh := match (x % 5).toNat with | 0 => .none | 1 => .end | _ => .dot x (x * 3) x.toNat x.toUInt8
def mk2 (x : UInt64) (l r : Sh) : Sh := match (x % 3).toNat with
  | 0 => .tri l (toString (x % 100)) x.toUInt16 (mk0 (x >>> 5)) r (x &&& 8 == 0)
  | 1 => .tri l "k" x.toUInt16 r (mk0 (x >>> 6)) true
  | _ => .tri (.one 1.5 x.toUInt32 l) "j" 3 (.one 2.5 x.toUInt32 .end) r false
def view : Sh → UInt64 × List Sh
  | .none => (1, []) | .end => (2, [])
  | .dot a b n c => (a * 31 + b * 7 + n.toUInt64 * 3 + c.toUInt64, [])
  | .tri x s w y z o => (w.toUInt64 + 5 + s.hash + o.toUInt64, [x, y, z])
  | .one f k x => (f.toUInt64 + k.toUInt64 * 9, [x])
def step : Sh → Sh
  | .none => .none
  | .dot a b n c => .dot (b + c.toUInt64) (a * b) n (c + a.toUInt8)
  | .tri x s w y z o => .tri (step z) s (w * w) (step x) (step y) (!o)
  | .end => .end
  | .one f k x => .one f (if k < 1000 then k + 1 else k / 3) (step x)
def run (t : Sh) : Sh := step (step t)
""","Sh")
N("stay1_newcell","a subterm is replaced by a new cell",STEP.replace("LEAF","v * v + 7").replace("(step r) (step l)","(step r) (.leaf 1)"),"def run (t : Term) : Term := step t\n")
# ---- stress: constants, other threads, random graphs, many rounds; `stack.lean` takes the depth as argument
STRESS="""
instance : Inhabited Term := ⟨.leaf 0⟩
def rng (x : UInt64) : UInt64 :=
  let x := x ^^^ (x <<< 13); let x := x ^^^ (x >>> 7); x ^^^ (x <<< 17)
def full : Nat → UInt64 → Term
  | 0, s => mk0 s
  | d + 1, s => mk2 (s >>> 11) (full d (rng (s + 1))) (full d (rng (s + 2)))
partial def digest (h : UInt64) : List Term → UInt64
  | [] => h
  | t :: ts => let (k, us) := view t; digest ((h ^^^ k) * 0x100000001b3) (us ++ ts)
/-- closed: made once at start and never freed -/
def constant : Term := .plus (.times (.leaf 1) (.leaf 2)) (.plus (.leaf 3) (.times (.leaf 4) (.leaf 5)))
@[noinline] def d1 (t : Term) : UInt64 := digest 7 [t]
/-- a random graph: nodes point to random earlier nodes; some earlier nodes stay alive in the array -/
def graph (n : Nat) (s : UInt64) : Array Term := Id.run do
  let mut a := #[mk0 s, constant]; let mut s := s
  for _ in [0:n] do
    s := rng (s + 1); let i := (s >>> 20).toNat % a.size; s := rng (s + 1); let j := (s >>> 20).toNat % a.size
    a := if s &&& 0x300 == 0 then a.push (mk0 s) else a.push (mk2 (s >>> 3) a[i]! a[j]!)
  return a
def main : IO Unit := do
  IO.println s!"constant {d1 (run constant)} {d1 constant} {d1 (run (.plus constant (.times (.leaf 9) constant)))} {d1 constant}"
  for d in [0:15] do
    let t := full d (rng (d + 5).toUInt64)
    let a := Task.spawn fun _ => run t
    let b := Task.spawn fun _ => run (.plus t (full 3 1))
    let c := run t
    IO.println s!"tasks {d} {d1 a.get} {d1 b.get} {d1 c} {d1 t} {d1 (run a.get)}"
  let mut h : UInt64 := 0
  for i in [0:3000] do
    let a := graph (i % 24) (rng (i + 1).toUInt64)
    let keep := a[a.size / 2]!; let top := a.back!
    let before := d1 keep
    let r := if i % 2 == 0 then (let x := a.map run; x.foldl (fun h t => h * 31 + d1 t) 0) else d1 (run top)
    if d1 keep != before then IO.println s!"KEPT VALUE CHANGED {i}"
    h := h * 1000003 + r
    if i % 100 == 0 then IO.println s!"graph {i} {h}"
  -- memory must not grow
  for i in [0:300000] do h := h * 31 + d1 (run (.plus (full 3 i.toUInt64) constant))
  IO.println s!"rounds {h}"
"""
STACK="""
def comb (left : Bool) (n : Nat) : Term := n.fold (fun i _ t => if left then .plus t (.leaf i.toUInt32) else .plus (.leaf i.toUInt32) t) (.leaf 5)
partial def digest (h : UInt64) : List Term → UInt64
  | [] => h
  | t :: ts => let (k, us) := view t; digest ((h ^^^ k) * 0x100000001b3) (us ++ ts)
def main (a : List String) : IO Unit := do
  let n := a[1]!.toNat!; let t := comb (a[0]! == "left") n
  if a[2]? == some "keep" then IO.println s!"{digest 7 [run t]} {digest 7 [t]}" else IO.println s!"{digest 7 [run t]}"
"""
S=STEP.replace("LEAF","v * 3 + 1")
for nm,r in (("graph_once","def run (t : Term) : Term := step t\n"),("graph_fold",FOLD)): (out.parent/"stress"/f"inplace_{nm}.lean").write_text(TERM+S+r+STRESS)
for nm,st in (("stack_swap",S),("stack_stay",S.replace("(step r) (step l)","(step l) (step r)"))): (out.parent/"stress"/f"{nm}.lean").write_text(TERM+st+"def run (t : Term) : Term := step t\n"+STACK)
