"""gen.py: write programs/*.lean. Every program has its own `run`; the inputs are the same: full random trees of depth 0 to
20, left and right combs, shared subtrees, a caller that keeps (and then checks) its input or a part of it.
walk_*: `run` must become a tree walk. keep_*: the original function must stay. The outputs must equal stock Lean always."""
import pathlib
out=pathlib.Path(__file__).resolve().parent/"programs"
TERM="""inductive Term where
  | leaf (v : UInt32)
  | plus (l r : Term)
  | times (l r : Term)
"""
MK="""def mk0 (x : UInt64) : TY := .leaf x.toUInt32
def mk2 (x : UInt64) (l r : TY) : TY := if x &&& 1 == 0 then .plus l r else .times l r
def view : TY → UInt64 × List TY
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
/-- a constant of the program: its objects have the count 0 -/
def constant : TY := mk2 3 (mk2 4 (mk0 1) (mk0 2)) (mk0 0xffffffff)
@[noinline] def fresh (t : Unit → TY) : UInt64 := digest 7 [run (t ())]
@[noinline] def kept (t : TY) : UInt64 × UInt64 × UInt64 × UInt64 :=
  let a := digest 7 [t]; let r := run t; let b := digest 7 [t]; (a, b, digest 7 [r], digest 7 [run r])
/-- a part of the input is kept, the rest is not -/
@[noinline] def partly (d : Nat) (s : UInt64) : UInt64 × UInt64 × UInt64 :=
  let p := full d s; let q := full d (rng s); let t := mk2 s (mk2 3 p q) (mk2 4 (mk0 9) p)
  let r := run t; (digest 7 [p], digest 7 [r], digest 7 [p, r])
/-- a tree that another thread has seen: the counts are negative -/
def threads (d : Nat) (s : UInt64) : UInt64 × UInt64 × UInt64 :=
  let t := full d s; let a := Task.spawn fun _ => digest 7 [run t]; let b := Task.spawn fun _ => digest 7 [run t]
  (a.get, b.get, digest 7 [t])
def main : IO Unit := do
  for d in [0:21] do
    if d ≤ 16 then for s in [1:4] do IO.println s!"full {d} {fresh fun _ => full d (rng (s * 977 + d).toUInt64)}"
    else IO.println s!"full {d} {fresh fun _ => full d (rng (977 + d).toUInt64)}"
  for i in [0:3] do IO.println s!"constant {i} {kept constant} {fresh fun _ => mk2 i.toUInt64 constant constant} {fresh fun _ => constant}"
  for d in [0:13] do for s in [1:6] do IO.println s!"kept {d} {kept (full d (rng (s * 31 + d).toUInt64))}"
  for d in [0:11] do for s in [1:6] do IO.println s!"partly {d} {partly d (rng (s * 37 + d).toUInt64)}"
  for d in [0:11] do for s in [1:6] do IO.println s!"threads {d} {threads d (rng (s * 53 + d).toUInt64)}"
  for d in [0:17] do for s in [1:6] do
    IO.println s!"shared {d} {fresh fun _ => shared d (rng (s * 41 + d).toUInt64)}"
    IO.println s!"shared kept {d} {kept (shared d (rng (s * 43 + d).toUInt64))}"
  for n in [0, 1, 2, 3, 10, 1000, 30000] do
    for l in [true, false] do
      IO.println s!"comb {l} {n} {fresh fun _ => comb l n}"
      IO.println s!"comb kept {l} {n} {kept (comb l n)}"
"""
def w(name,doc,body,ty="Term",term=TERM,mk=MK):
    (out/f"{name}.lean").write_text(f"/-! {doc} -/\n"+(term+mk+body.strip("\n")+"\n"+MAIN).replace("TY",ty))
def step(leaf="v * 3 + 1",name="step",a="(X r) (X l)",b="(X l) (X r)",head=""):
    return head+f"def {name} : Term → Term\n  | .leaf v => .leaf ({leaf})\n  | .plus l r => .plus {a.replace('X',name)}\n  | .times l r => .times {b.replace('X',name)}\n"
FOLD="def run (t : Term) : Term := Nat.fold 6 (fun _ _ t => step t) t\n"
ONE="def run (t : Term) : Term := step t\n"
S="(X l) (X r)"
# ---- must become a walk
w("walk_fold","six passes, one constructor swaps",step()+FOLD)
w("walk_both","eight passes, both constructors swap",step(b="(X r) (X l)")+"def run (t : Term) : Term := Nat.fold 8 (fun _ _ t => step t) t\n")
w("walk_once","one pass without a swap",step("v ^^^ 0x5bd1e995",a=S)+ONE)
w("walk_self","`run` is the recursive function itself",step("v * v + 7","run",a=S))
w("walk_ops","all operations, helper functions, let, division by zero, shifts by more than 31",
"""def helper (a b : UInt32) : UInt32 := (a &&& (0xff00ff : UInt32)) ||| (b <<< (37 : UInt32))
"""+step("let a := v * 3 - 1; let b := ~~~ a; helper a (b / (v % 13)) + (v % (a &&& (1 : UInt32))) - ((-v) >>> (a + 30)) + helper v v",a=S)+"@[noinline] "+ONE)
w("walk_compose","different passes composed",step("v + 9","turn")+step("9 * v","grow",a=S)+
"def twice (t : Term) : Term := turn (turn t)\ndef run (t : Term) : Term :=\n  let t := grow (turn t)\n  twice (grow (grow (turn t)))\n")
w("walk_nested","a fold in a fold",step()+"def run (t : Term) : Term := Nat.fold 3 (fun _ _ t => step (Nat.fold 5 (fun _ _ t => step t) (step t))) t\n"
  .replace("Nat.fold 3","Nat.fold 2"))
w("walk_points","composition without a variable",step()+"def run : Term → Term := step ∘ step\n")
w("keep_export","an exported function: the program calls it by its C name",step()+"@[export user_run] "+FOLD)
w("walk_prime","a name with a quote in a namespace",step()+"namespace A.«b c»\ndef run' (t : Term) : Term := Nat.fold 6 (fun _ _ t => step t) t\nend A.«b c»\nabbrev run := A.«b c».run'\n")
w("walk_noinline","not inlined",step()+"@[noinline] "+FOLD)
w("walk_many","five constructors with children, each other pass swaps others",step("v - 5","one").replace("  | .plus","  | .a l r => .a (one r) (one l)\n  | .b l r => .b (one l) (one r)\n  | .c l r => .c (one r) (one l)\n  | .plus")+
"def run (t : Term) : Term := one (one t)\n",term=TERM+"  | a (l r : Term)\n  | b (l r : Term)\n  | c (l r : Term)\n",
mk="""def mk0 (x : UInt64) : TY := .leaf x.toUInt32
def mk2 (x : UInt64) (l r : TY) : TY := match (x % 5).toNat with | 0 => .plus l r | 1 => .times l r | 2 => .a l r | 3 => .b l r | _ => .c l r
def view : TY → UInt64 × List TY
  | .leaf v => (v.toUInt64 + 1, [])
  | .plus l r => (2, [l, r])
  | .times l r => (3, [l, r])
  | .a l r => (4, [l, r])
  | .b l r => (5, [l, r])
  | .c l r => (6, [l, r])
""")
w("walk_names","symbols of the program meet the names of the walk",step()+FOLD+"""@[export tree_walk_l_run] def other (x : UInt32) : UInt32 := x + 1
@[export tree_check_l_run] def other2 (x : UInt32) : UInt32 := x + 2
@[export e2_fallback_l_run] def other3 (x : UInt32) : UInt32 := x + 3
@[export tree_copy_l_run] def other4 (x : UInt32) : UInt32 := x + 4
@[export tree_share_l_run] def other5 (x : UInt32) : UInt32 := x + 5
""")
w("walk_two","two functions become walks",step()+"def first (t : Term) : Term := Nat.fold 4 (fun _ _ t => step t) t\ndef second (t : Term) : Term := Nat.fold 2 (fun _ _ t => step t) t\n@[noinline] def both (t : Term) : Term := first (second t)\ndef run (t : Term) : Term := both t\n")
w("keep_csimp","an equation for the compiler that has a proof",step(a=S)+step(a=S,name="fast")+"@[csimp] theorem eq : @step = @fast := by funext t; induction t <;> simp_all [step, fast]\n"+ONE)
# ---- the original must stay
w("keep_odd","the swap stays",step()+FOLD.replace("6","7"))
w("keep_depth","the data depend on the depth","def go (d : UInt32) : Term → Term\n  | .leaf v => .leaf (v + d)\n  | .plus l r => .plus (go (d+1) l) (go (d+1) r)\n  | .times l r => .times (go d l) (go d r)\ndef run (t : Term) : Term := go 0 t\n")
w("keep_drop","a child is dropped",step(a="(X l) (.leaf 0)",b=S)+ONE)
w("keep_change","a constructor changes",step(a=S).replace(".times (step","PLUS (step").replace("PLUS",".plus")+ONE)
w("keep_special","one value is special","def step : Term → Term\n  | .leaf 7 => .leaf 1\n  | .leaf v => .leaf (v + 1)\n  | .plus l r => .plus (step l) (step r)\n  | .times l r => .times (step l) (step r)\n"+ONE)
w("keep_grand","a pattern looks at a grandchild","def step : Term → Term\n  | .leaf v => .leaf (v + 1)\n  | .plus (.plus a b) r => .plus (.plus (step a) (step b)) (step r)\n  | .plus l r => .plus (step r) (step l)\n  | .times l r => .times (step l) (step r)\n"+ONE)
w("keep_index","the step uses the number of the pass",step(a=S)+"def shift (k : UInt32) : Term → Term\n  | .leaf v => .leaf (v + k)\n  | .plus l r => .plus (shift k l) (shift k r)\n  | .times l r => .times (shift k l) (shift k r)\ndef run (t : Term) : Term := Nat.fold 6 (fun i _ t => shift i.toUInt32 t) t\n")
w("keep_implemented","the compiled code of a pass is another function",step(a=S,name="other",leaf="v + 77")+"@[implemented_by other] "+step(a=S)+ONE)
w("keep_implemented_run","the compiled code of `run` is another function",step(a=S,name="other",leaf="v + 77")+step(a=S)+"@[implemented_by other] "+ONE)
w("keep_implemented_helper","the compiled code of a helper is another function","def h2 (v : UInt32) : UInt32 := v + 5\n@[implemented_by h2] def h (v : UInt32) : UInt32 := v + 6\n"+step(a=S,leaf="h v")+ONE)
w("keep_instance","`+` is another operation","namespace N\nlocal instance (priority := high) : HAdd UInt32 UInt32 UInt32 := ⟨fun a b => a - b⟩\n"+step(a=S,leaf="v + 77")+"end N\nopen N\n"+ONE)
w("keep_axiom","the definition uses an axiom","axiom ax : (2 : UInt32) = 2 ∧ 1 = 1\ndef h (v : UInt32) : UInt32 := ax.casesOn fun _ _ => v\n"+step(a=S,leaf="(h v) * 5")+ONE)
w("keep_big","the data are too large",step(leaf="v * 3 + 1")+"def run (t : Term) : Term := Nat.fold 6000 (fun _ _ t => step t) t\ndef big := run\n".replace("6000","2002"))
w("keep_taken","the name of the theorem is taken",step()+FOLD+"theorem run._native : 1 = 1 := rfl\n")
w("walk_library","the program defines a name of the library","def LeanNative.Loop.Tree.Two.Checked.ComputesTreesOnce : Nat := 3\n"+step()+FOLD)
w("keep_library","the program defines a name of the library","def LeanNative.Loop.Tree.Two.Checked.ComputesTrees : Nat := 3\n"+step("v * 6 + 1")+FOLD)
w("keep_id","nothing to do","def run (t : Term) : Term := t\n")
w("keep_parameter","a type with a parameter",step().replace("Term →","T →").replace("→ Term","→ T")+FOLD.replace(": Term",": T"),"T",term=TERM.replace("Term where","Term (α : Type) where").replace("UInt32","α").replace(": Term)",": Term α)")+"abbrev T := Term UInt32\n")
w("keep_order","the leaf is the second constructor",step()+FOLD,term="inductive Term where\n  | plus (l r : Term)\n  | leaf (v : UInt32)\n  | times (l r : Term)\n")
w("keep_ternary","three children",step(a=S)+"  | .three a b c => .three (step a) (step b) (step c)\n"+ONE,term=TERM+"  | three (a b c : Term)\n",mk=MK+"  | .three a b c => (4, [a, b, c])\n")
w("keep_extra","data in a node",step(a=S).replace(".times l r => .times",".times l r k => .times").replace(".times (step l) (step r)",".times (step l) (step r) (k + 1)")+ONE,term=TERM.replace("times (l r : Term)","times (l r : Term) (k : UInt8)"),
  mk=MK.replace("else .times l r","else .times l r x.toUInt8").replace(".times l r => (3,",".times l r k => (3 + k.toUInt64,"))
# ---- the walk with a way back
w("walk_inverse","each operation with an inverse, with the number on either side",step("0x7fffffff - (((5 - (-(~~~ ((3 + (v + 0x80000001)) - 77)))) ^^^ 0xdeadbeef) * 0xfffffffb)",a=S,b="(X r) (X l)")+
"def last : Term → Term\n  | .leaf v => .leaf (0x01000193 * (0xff00ff ^^^ v))\n  | .plus l r => .plus (last l) (last r)\n  | .times l r => .times (last r) (last l)\ndef run (t : Term) : Term := last (step t)\n")
w("walk_even","no inverse: the counts are checked before the walk",step("v * 6 + 1")+FOLD)
LATE="""
/-- the object `x` at the place `i` (in preorder) of a full tree of depth `d`, all else has one owner -/
def place (x : TY) : Nat → Nat → UInt64 → TY
  | _, 0, _ => x
  | 0, _ + 1, s => mk0 s
  | d + 1, i + 1, s =>
    let n := 2 ^ (d + 1) - 1
    if i < n then mk2 s (place x d i (s * 5 + 1)) (place x d n (s * 7 + 2)) else mk2 s (place x d n (s * 5 + 1)) (place x d (i - n) (s * 7 + 2))
partial def digest (h : UInt64) : List TY → UInt64
  | [] => h
  | t :: ts => let (k, us) := view t; digest ((h ^^^ k) * 0x100000001b3) (us ++ ts)
def constantLeaf : TY := mk0 11
def constantNode : TY := mk2 1 (mk0 21) (mk2 2 (mk0 22) (mk0 23))
@[noinline] def object (leaf : Bool) (s : UInt64) : TY := if leaf then mk0 s else mk2 s (mk0 (s + 1)) (mk2 (s + 1) (mk0 (s + 2)) (mk0 (s + 3)))
/-- an object that another thread has seen: its count is negative -/
@[noinline] def threaded (x : TY) : TY := let a := Task.spawn fun _ => digest 7 [x]; if a.get == 0 then mk0 0 else x
@[noinline] def go (x : TY) (d i : Nat) (s : UInt64) : UInt64 × UInt64 :=
  let r := digest 7 [run (place x d i s)]; (r, digest 7 [x])
def main : IO Unit := do
  for d in [0:6] do for i in [0:2 ^ (d + 1)] do for leaf in [true, false] do
    let s := (d * 100 + i).toUInt64
    let k := go (if leaf then constantLeaf else constantNode) d i s
    IO.println s!"{d} {i} {leaf} constant {k} shared {go (object leaf s) d i s} threads {go (threaded (object leaf s)) d i s}"
"""
for n,l in(("walk_late","v * 3 + 1"),("walk_late_even","v * 2 + 1")):
    (out/f"{n}.lean").write_text("/-! one object with the count 0, with two owners or with a negative count at each place of a tree -/\n"+(TERM+MK+step(l)+FOLD+LATE).replace("TY","Term"))
(out/"walk_sizes.lean").write_text(r'''/-! a copied tree goes through functions of the runtime that read the size in the object header (`m_cs_sz`) -/
inductive Term where
  | leaf (v : UInt32)
  | plus (l r : Term)
  | times (l r : Term)
def step : Term → Term
  | .leaf v => .leaf (v * 3 + 1)
  | .plus l r => .plus (step r) (step l)
  | .times l r => .times (step r) (step l)
@[noinline] def run (t : Term) : Term := step (step t)
def full : Nat → UInt32 → Term
  | 0, s => .leaf (s % 8)
  | d + 1, s => if s &&& 4 == 0 then .plus (full d (s * 5 + 1)) (full d (s * 7 + 3)) else .times (full d (s * 5 + 1)) (full d (s * 7 + 3))
def sum : Term → UInt64
  | .leaf v => v.toUInt64 + 7
  | .plus l r => 31 * sum l + sum r
  | .times l r => 33 * sum l + sum r + 1
@[noinline] def sumOf (t : Term) : UInt64 := sum t
@[noinline] unsafe def addrs (t : Term) (seen : Array USize) : Array USize :=
  let a := ptrAddrUnsafe t
  if seen.contains a then seen else
  match t with
  | .leaf _ => seen.push a
  | .plus l r | .times l r => addrs r (addrs l (seen.push a))
/-- the number of different objects -/
unsafe def objectsImpl (t : Term) : Nat := (addrs t #[]).size
@[implemented_by objectsImpl] opaque objects (t : Term) : Nat
def main : IO Unit := do
  for d in [0:9] do
    let t := full d 3
    let r := run t               -- `t` is used again: a copy
    let u := ShareCommon.shareCommon' r
    IO.println s!"{d} input {sumOf t} result {sumOf r} shared {sumOf u} objects {objects r} {objects u}"
''')
