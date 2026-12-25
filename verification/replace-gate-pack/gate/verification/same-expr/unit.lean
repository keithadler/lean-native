import Lean
open Lean
def sameSub (a b : Substring.Raw) : Bool :=
  a.str == b.str && a.startPos == b.startPos && a.stopPos == b.stopPos

def sameInfo : SourceInfo → SourceInfo → Bool
  | .original l p t e, .original l' p' t' e' => sameSub l l' && p == p' && sameSub t t' && e == e'
  | .synthetic p e c, .synthetic p' e' c' => p == p' && e == e' && c == c'
  | .none, .none => true
  | _, _ => false

/-- `==` on syntax ignores source positions and what surrounds the text of an identifier; A7.1 does not. -/
partial def sameSyntax : Syntax → Syntax → Bool
  | .missing, .missing => true
  | .node i k as, .node i' k' as' => sameInfo i i' && k == k' && as.isEqv as' sameSyntax
  | .atom i v, .atom i' v' => sameInfo i i' && v == v'
  | .ident i r v ps, .ident i' r' v' ps' => sameInfo i i' && sameSub r r' && v == v' && ps == ps'
  | _, _ => false

def sameData (a b : KVMap) : Bool :=
  a.entries.length == b.entries.length && (a.entries.zip b.entries).all fun ((k, v), (k', v')) =>
    k == k' && match v, v' with
      | .ofSyntax s, .ofSyntax s' => sameSyntax s s'
      | _, _ => v == v'

/-- `x.equal y`, and the metadata is the same to the last position. `Expr.equal` alone compares metadata with `==`. -/
unsafe def sameExpr (x y : Expr) : Bool := x.equal y && Id.run do
  let mut seen : Std.HashSet (USize × USize) := {}
  let mut todo := #[(x, y)]
  while h : todo.size > 0 do
    let (a, b) := todo.back
    todo := todo.pop
    let key := (ptrAddrUnsafe a, ptrAddrUnsafe b)
    if key.1 == key.2 || seen.contains key then continue
    seen := seen.insert key
    match a, b with
    | .mdata d a, .mdata d' b =>
      unless sameData d d' do return false
      todo := todo.push (a, b)
    | .app f a, .app f' a' => todo := (todo.push (f, f')).push (a, a')
    | .lam _ t b _, .lam _ t' b' _ => todo := (todo.push (t, t')).push (b, b')
    | .forallE _ t b _, .forallE _ t' b' _ => todo := (todo.push (t, t')).push (b, b')
    | .letE _ t v b _, .letE _ t' v' b' _ => todo := ((todo.push (t, t')).push (v, v')).push (b, b')
    | .proj _ _ a, .proj _ _ b => todo := todo.push (a, b)
    | .bvar _, .bvar _ | .fvar _, .fvar _ | .mvar _, .mvar _ | .sort _, .sort _ | .const .., .const ..
    | .lit _, .lit _ => pure ()
    | _, _ => return false
  return true


def n := mkConst ``Nat
def md (v : DataValue) := Expr.mdata (KVMap.empty.insert `k v) n
def sub (s : String) (a b : Nat) : Substring.Raw := ⟨s, ⟨a⟩, ⟨b⟩⟩
def syn (p : Nat) (c := false) := SourceInfo.synthetic ⟨p⟩ ⟨p+1⟩ c
def ori (l : Substring.Raw) (p : Nat) := SourceInfo.original l ⟨p⟩ (sub "x y" 1 2) ⟨p+1⟩
def atom (i : SourceInfo) := md (.ofSyntax (.node .none `k #[.atom i "a"]))
def idt (r : Substring.Raw) := md (.ofSyntax (.ident .none r `a []))
unsafe def main : IO UInt32 := do
  let wrap : List (Expr → Expr) := [id, fun e => .app (.app n n) e, fun e => .app e n, fun e => .lam `x e n .default, fun e => .lam `x n e .default,
    fun e => .forallE `x e n .default, fun e => .forallE `x n e .default, fun e => .letE `x e n n false, fun e => .letE `x n e n false, fun e => .letE `x n n e false, fun e => .proj `P 0 e, fun e => .mdata {} e]
  let pairs := [("start", atom (syn 1), atom (syn 2)), ("canonical", atom (syn 1), atom (syn 1 true)), ("kind", atom (syn 1), atom .none),
    ("leading", atom (ori (sub "ab" 0 1) 1), atom (ori (sub "ab" 0 2) 1)), ("leading string", atom (ori (sub "ab" 0 1) 1), atom (ori (sub "ac" 0 1) 1)), ("original pos", atom (ori (sub "ab" 0 1) 1), atom (ori (sub "ab" 0 1) 2)),
    ("raw string", idt (sub "ab" 0 1), idt (sub "a" 0 1)), ("raw place", idt (sub "aa" 0 1), idt (sub "aa" 1 2)), ("node info", md (.ofSyntax (.node (syn 1) `k #[])), md (.ofSyntax (.node (syn 2) `k #[])))]
  let mut bad := 0; let mut tot := 0
  for (what, a, b) in pairs do
    for w in wrap do
      -- a second build of `a`, so that pointer equality does not decide
      let a' := w (a.replace fun e => if e.isConst then some (mkConst (.mkSimple "Nat")) else none)
      tot := tot + 1
      unless (w a).equal (w b) && !sameExpr (w a) (w b) && !sameExpr (w b) (w a) && sameExpr (w a) a' do bad := bad + 1; IO.println s!"FAIL {what}"
  IO.println s!"{tot} pairs, {bad} bad"
  return if bad == 0 then 0 else 1
