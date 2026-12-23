import Lean

namespace LeanNative.Algorithm
open Lean

/- Elaborate the left sides in a scratch environment. Compare entire definitions,
   including generated recursion workers, modulo binder names and metadata. -/
private def value (env : Environment) (n : Name) : Option Expr := do
  let .defnInfo d ← env.find? n | none
  return d.value

private partial def clean (e : Expr) : Expr :=
  e.replace fun x => if x.isMData then some (clean x.mdataExpr!) else none

private def same (env pat : Environment) (names : List (Name × Name)) : Bool :=
  names.all fun (p,n) => Id.run do
    let some lhs := value pat p | return false
    let some rhs := value env n | return false
    let renamed := lhs.replace fun x => do
      let .const c u := x | none
      let (src,dst) ← names.find? (fun (src,_) => src == c || src ++ `_proof_1 == c)
      return .const (if src == c then dst else dst ++ `_proof_1) u
    return clean renamed == clean rhs

private def num (e : Expr) : Option Nat := do
  if let some n := e.rawNatLit? then return n
  guard (e.isAppOfArity ``OfNat.ofNat 3)
  e.getAppArgs[1]!.rawNatLit?

-- Reify a first-order, total map over one array read. Exclude arbitrary
-- calls (in particular tracing, partial functions and external primitives).
private partial def element (e : Expr) (x : String) : Option String := do
  if e.isAppOf ``GetElem.getElem then return x
  if let some k := num e then return toString k
  let some op := [( ``HAdd.hAdd, "+"), (``HSub.hSub, "-"), (``HMul.hMul, "*"),
    (``HXor.hXor, "^^^")].lookup (← e.getAppFn.constName?) | none
  guard (e.getAppNumArgs == 6)
  return s!"({← element e.getAppArgs[4]! x} {op} {← element e.appArg! x})"

structure Rule where
  tag : String
  pattern : String
  names : List (Name × Name)
  generate : String → String → String

private def scan (env : Environment) (n : Name) (body : Expr) : Option Rule := do
  guard (body.isAppOfArity ``Nat.fold 4)
  let f := body.getAppArgs[2]!
  let .lam _ _ (.lam _ _ (.lam _ _ call _) _) _ := f | none
  let worker ← call.getAppFn.constName?
  let recName := worker ++ `_unary
  let recBody ← value env recName
  let wide ← recBody.find? (·.isAppOfArity ``Int32.toInt64 1)
  let term ← element (clean wide.appArg!) "a[j]"
  let init ← num body.appArg!
  let p := s!"def ETwoInner (a : Array Int32) (j : Nat) (s b : Int64) : Int64 :=
  if h : j < a.size then
    let t := s + Int32.toInt64 ({term})
    ETwoInner a (j + 1) t (if t > b then t else b)
  else b
def ETwoRoot (a : Array Int32) : Int64 :=
  a.size.fold (fun i _ b => ETwoInner a i 0 b) {init}\n"
  let m ← element (clean wide.appArg!) "a[i]"
  return ⟨"suffix-max", p, [(`ETwoRoot,n), (`ETwoInner,worker), (`ETwoInner._unary,recName)], fun dest old =>
    s!"def {dest} (a : Array Int32) : Int64 :=
  if a.size > 4294967295 then {old} a else loop 0 0 {init}
where loop (i : Nat) (ending best : Int64) : Int64 :=
  if h : i < a.size then
    let t := ending + Int32.toInt64 ({m})
    loop (i + 1) (if t > 0 then t else 0) (if t > best then t else best)
  else best\n"⟩

private def walsh (n : Name) (body : Expr) : Option Rule := do
  guard (body.isAppOfArity ``Nat.fold 4)
  let .lam _ _ (.lam _ _ (.lam _ _ push _) _) _ := body.getAppArgs[2]! | none
  guard (push.isAppOfArity ``Array.push 3 && push.appArg!.isAppOfArity ``Nat.fold 4)
  let fold := push.appArg!
  let .lam _ _ (.lam _ _ (.lam _ _ sign _) _) _ := fold.getAppArgs[2]! | none
  guard (sign.isAppOfArity ``ite 5 && sign.getAppArgs[1]!.isAppOfArity ``Eq 3)
  let parity ← sign.getAppArgs[1]!.getAppArgs[1]!.getAppFn.constName?
  guard (sign.appArg!.isAppOfArity ``HAdd.hAdd 6)
  let term ← element sign.appArg!.appArg! "a[j]"
  let bias ← num fold.appArg!
  let shifts := String.join <| [32,16,8,4,2,1].map fun k => s!"  let x := x ^^^ (x >>> {k})\n"
  let pat := "def ETwoParity (x : UInt64) : Bool :=\n" ++ shifts ++ s!"  x &&& 1 == 1
def ETwoRoot (a : Array UInt32) : Array UInt32 :=
  a.size.fold (fun i _ out => out.push (a.size.fold (fun j _ acc =>
    if ETwoParity (i.toUInt64 &&& j.toUInt64) then acc - {term} else acc + {term}) {bias}))
    (Array.emptyWithCapacity a.size)\n"
  let x ← element sign.appArg!.appArg! "x"
  let start := if x == "x" then "a" else s!"a.map (fun x => {x})"
  let finish := if bias == 0 then "v" else s!"v.map (fun x => x + {bias})"
  return ⟨"parity-fold", pat, [(`ETwoRoot,n), (`ETwoParity,parity)], fun dest old =>
    s!"def {dest} (a : Array UInt32) : Array UInt32 :=
  let n := a.size
  if n == 0 || n > 18446744073709551615 || n &&& (n - 1) != 0 then {old} a else Id.run do
    let mut v := {start}
    for level in [0:n.log2] do
      let half := 1 <<< level
      for block in [0:n >>> (level + 1)] do
        let base := block <<< (level + 1)
        for i in [base:base+half] do
          let j := i + half
          let u := v[i]!
          let w := v[j]!
          v := v.set! i (u + w)
          v := v.set! j (u - w)
    return {finish}\n"⟩

def rewrite (env : Environment) (src file : String) (mod : Name) : IO Environment := do
  for (n,_) in (Compiler.LCNF.impureExt.getState env).toList do
    unless n.getPrefix.isAnonymous do continue
    let some e := value env n | continue
    let .lam _ _ body _ := clean e | continue
    let some r := scan env n body <|> walsh n body | continue
    let some loc := declRangeExt.find? env n | continue
    let map := src.toFileMap
    let a := map.ofPosition loc.range.pos
    let b := map.ofPosition loc.range.endPos
    let start := map.ofPosition loc.selectionRange.pos
    let stop := map.ofPosition loc.selectionRange.endPos
    unless a.extract src start == "def " && start.extract src stop == n.toString do continue
    let (pat,msgs) ← Elab.process r.pattern env {}
    if msgs.hasErrors || !same env pat r.names then continue
    let old := "ETwoFallback" ++ n.toString
    let code := String.Pos.Raw.extract src 0 start ++ old ++ stop.extract src b ++ "\n" ++
      r.generate n.toString old ++ b.extract src src.rawEndPos
    unsafe Lean.enableInitializersExecution
    if let some env' ← Elab.runFrontend code {} file mod then
      IO.eprintln s!"[E2] {r.tag} {n}"
      return env'
  return env

end LeanNative.Algorithm
