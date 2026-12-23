import Lean
import LeanNative.Driver.Packed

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
private partial def element (e : Expr) (x : String) (asC := false) : Option String := do
  if e.isAppOf ``GetElem.getElem then return x
  if let some k := num e then return if asC then s!"{k.toUInt32}u" else toString k
  let some op := [( ``HAdd.hAdd, "+"), (``HSub.hSub, "-"), (``HMul.hMul, "*"),
    (``HXor.hXor, "^^^")].lookup (← e.getAppFn.constName?) | none
  guard (e.getAppNumArgs == 6)
  return s!"({← element e.getAppArgs[4]! x asC} {op} {← element e.appArg! x asC})"

structure Rule where
  tag : String
  pattern : String
  names : List (Name × Name)
  generate : String → String → String
  lower : Option (String → String → String × String) := none

initialize emitted : EnvExtension String ← registerEnvExtension (pure "")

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
  let word := (← element (clean wide.appArg!) "x" true).replace "^^^" "^"
  guard (word.contains "x")
  return ⟨"suffix-max", p, [(`ETwoRoot,n), (`ETwoInner,worker), (`ETwoInner._unary,recName)], fun dest old =>
    s!"def {dest} (a : Array Int32) : Int64 :=
  if a.size > 4294967295 then {old} a else loop 0 0 {init}
where loop (i : Nat) (ending best : Int64) : Int64 :=
  if h : i < a.size then
    let t := ending + Int32.toInt64 ({m})
    loop (i + 1) (if t > 0 then t else 0) (if t > best then t else best)
  else best\n", some fun dest old =>
    (s!"@[extern \"e2_apply\"] def ETwoOwned (a : @& Array Int32) : Int64 := {old} a
def {dest} (a : Array Int32) : Int64 :=
  if a.size > 4294967295 || a.usize.toNat != a.size then {old} a else ETwoOwned a\n",
      Packed.scan word init)⟩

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
  let word := (← element sign.appArg!.appArg! "x" true).replace "^^^" "^"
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
    return {finish}\n", some fun dest old =>
    (s!"@[extern \"e2_apply\"] def ETwoOwned (a : Array UInt32) : Array UInt32 := {old} a
def {dest} (a : Array UInt32) : Array UInt32 :=
  if a.usize.toNat != a.size || a.size > 18446744073709551615 / 4 || 2^a.size.log2 != a.size then {old} a else ETwoOwned a\n",
        Packed.butterfly word bias)⟩

private def workers (p n : Name) := [(p,n),(p ++ `_f,n ++ `_f)]

private def queens (env : Environment) (n : Name) (body : Expr) : Option Rule := do
  guard (body.getAppNumArgs == 3 && body.appArg!.isAppOf ``List.nil)
  let place ← body.getAppFn.constName?
  let step := clean (← value env (place ++ `_f))
  let base ← step.find? fun e => e.isAppOfArity ``OfNat.ofNat 3 && e.getAppArgs[0]!.isConstOf ``UInt64
  let leaf ← num base
  let branch ← step.find? (·.isAppOfArity ``ite 5)
  guard (branch.getAppArgs[1]!.isAppOfArity ``Eq 3)
  let test := branch.getAppArgs[1]!.getAppArgs[1]!
  guard (test.getAppNumArgs == 3)
  let safe ← test.getAppFn.constName?
  let stride ← num test.getAppArgs[1]!
  guard (stride > 0 && stride ≤ 32)
  let .forallE _ inp out _ := (← env.find? n).type | none
  let i ← inp.constName?
  let o ← out.constName?
  let pat := s!"def ETwoTest (c d : UInt32) : List UInt32 → Bool
  | [] => true
  | q :: qs => q != c && q + d != c && q != c + d && ETwoTest c (d + {stride}) qs
def ETwoSearch (n : UInt32) : Nat → List UInt32 → UInt64
  | 0, _ => {leaf}
  | rows + 1, qs => n.toNat.fold (fun c _ acc =>
    if ETwoTest c.toUInt32 {stride} qs then acc + ETwoSearch n rows (c.toUInt32 :: qs) else acc) 0
def ETwoRoot (n : {i}) : {o} := ETwoSearch n n.toNat []\n"
  return ⟨"conflict-masks",pat, [(`ETwoRoot,n)] ++ workers `ETwoTest safe ++ workers `ETwoSearch place,
    fun dest old => s!"def {dest} (n : {i}) : {o} :=
  if n > 32 then {old} n else search ((1 <<< n.toUInt64) - 1) n.toNat 0 0 0
where search (mask : UInt64) : Nat → UInt64 → UInt64 → UInt64 → UInt64
  | 0, _, _, _ => {leaf}
  | r+1, cols, up, down => Id.run do
    let mut free := mask &&& ~~~(cols ||| up ||| down)
    let mut total : UInt64 := 0
    while free != 0 do
      let bit := free &&& (0 - free)
      free := free ^^^ bit
      total := total + search mask r (cols ||| bit) ((up ||| bit) <<< {stride}) ((down ||| bit) >>> {stride})
    return total\n", some fun dest old =>
    (s!"@[extern \"e2_apply\"] def ETwoOwned (n : UInt32) : UInt64 := {old} n
def {dest} (n : {i}) : {o} := if n > 32 then {old} n else ETwoOwned n\n",
      Packed.search stride leaf)⟩

-- Exponentiate the affine map in the literal's ring, including k=0.
private def power (k : Nat) (a b : UInt32) : UInt32 × UInt32 := Id.run do
  let mut u := a
  let mut v := b
  let mut m : UInt32 := 1
  let mut c : UInt32 := 0
  for j in [0:k.log2+1] do
    if k.testBit j then
      m := m * u
      c := c * u + v
    v := v * u + v
    u := u * u
  return (m,c)

private def trees (env : Environment) (n : Name) (body : Expr) : Option Rule := do
  guard (body.isAppOfArity ``Nat.fold 4)
  let k ← num body.getAppArgs[1]!
  let .lam _ _ (.lam _ _ (.lam _ _ call _) _) _ := body.getAppArgs[2]! | none
  let pass ← call.getAppFn.constName?
  let .forallE _ inp out _ := (← env.find? n).type | none
  let i ← inp.constName?
  let o ← out.constName?
  let .forallE _ ty _ _ := (← env.find? pass).type | none
  let tree ← ty.constName?
  let .inductInfo info ← env.find? tree | none
  let [leaf,l,r] := info.ctors | none
  let .forallE _ literal _ _ := (← env.find? leaf).type | none
  guard (literal.isConstOf ``UInt32)
  let step := clean (← value env (pass ++ `_f))
  let add ← step.find? (·.isAppOfArity ``HAdd.hAdd 6)
  let mul := add.getAppArgs[4]!
  guard (mul.isAppOfArity ``HMul.hMul 6)
  let a ← num mul.appArg!
  let b ← num add.appArg!
  let emit (fn : String) (a b : Nat) (flip : Bool) :=
    let (x,y) := if flip then ("r","l") else ("l","r")
    let arms := String.join <| [l,r].map fun ctor =>
      s!"  | {ctor} l r => {ctor} ({fn} {x}) ({fn} {y})\n"
    s!"def {fn} : {tree} → {tree}\n  | {leaf} v => {leaf} (v * {a} + {b})\n" ++ arms
  let pat := emit "ETwoPass" a b true ++
    s!"def ETwoRoot (t : {i}) : {o} := Nat.fold {k} (fun _ _ t => ETwoPass t) t\n"
  let (m,c) := power k a.toUInt32 b.toUInt32
  return ⟨"mirror-power", pat, [(`ETwoRoot,n)] ++ workers `ETwoPass pass, fun dest _ =>
    let fn := "ETwoMap" ++ dest
    let rhs := if k == 0 then "t" else fn ++ " t"
    emit fn m.toNat c.toNat (k % 2 == 1) ++ s!"def {dest} (t : {i}) : {o} := {rhs}\n", some fun dest old =>
    (s!"@[extern \"e2_apply\"] def ETwoOwned (t : {i}) : {o} := {old} t
def {dest} (t : {i}) : {o} := ETwoOwned t\n", Packed.tree m c (k % 2 == 1))⟩

-- A bit-plane counter. At most k bits of carry are live after 2^k-1 inputs.
private def countPlanes (inputs : List String) : String := Id.run do
  let mut code := ""
  for j in [0:inputs.length.log2+1] do
    code := code ++ s!"        let s{j} : UInt64 := 0\n"
  for (x,k) in inputs.zipIdx do
    code := code ++ s!"        let carry := {x}\n"
    for j in [0:(k+1).log2] do
      code := code ++ s!"        let next := s{j} &&& carry\n        let s{j} := s{j} ^^^ carry\n        let carry := next\n"
    let high := (k+1).log2
    code := code ++ s!"        let s{high} := s{high} ^^^ carry\n"
  return code

private def isCount (width k : Nat) : String :=
  String.intercalate " &&& " <| (List.range width).map fun j =>
    (if k.testBit j then "" else "~~~") ++ s!"s{j}"

private def stencil (env : Environment) (n : Name) (body : Expr) : Option Rule := do
  let .lam _ _ fold _ := body | none
  guard (fold.isAppOfArity ``Nat.fold 4)
  let k ← num fold.getAppArgs[1]!
  let .lam _ _ (.lam _ _ (.lam _ _ call _) _) _ := fold.getAppArgs[2]! | none
  let step ← call.getAppFn.constName?
  let e := clean (← value env step)
  let .letE _ _ count _ _ ← e.find? (·.isLet) | none
  let near ← count.getAppFn.constName?
  let cond ← e.find? (·.isAppOfArity ``Bool.or 2)
  let fst := cond.getAppArgs[0]!
  guard (fst.isAppOf ``BEq.beq && cond.appArg!.isAppOfArity ``Bool.and 2)
  let snd := cond.appArg!.getAppArgs[0]!
  guard (snd.isAppOf ``BEq.beq)
  let a ← num fst.appArg!
  let b ← num snd.appArg!
  guard (a ≤ 8 && b ≤ 8)
  let pat := s!"def ETwoNear (n : Nat) (g : ByteArray) (x y : Nat) : UInt8 :=
  Nat.fold 3 (fun dy _ c => Nat.fold 3 (fun dx _ c =>
    if dy != 1 || dx != 1 then c + g.get! ((y + n + dy - 1) % n * n + (x + n + dx - 1) % n) else c) c) 0
def ETwoStep (n : Nat) (g : ByteArray) : ByteArray :=
  n.fold (fun y _ out => n.fold (fun x _ out =>
    let c := ETwoNear n g x y
    out.push (if c == {a} || (c == {b} && g.get! (y * n + x) == 1) then 1 else 0)) out)
    (ByteArray.emptyWithCapacity (n * n))
def ETwoRoot (n : Nat) (g : ByteArray) : ByteArray := Nat.fold {k} (fun _ _ g => ETwoStep n g) g\n"
  let neighbors := ["above","row","below"].flatMap fun y =>
    let center := s!"v[{y} + x]!"
    let l := s!"(({center} <<< 1) ||| (v[{y} + prev]! >>> 63))"
    let r := s!"(({center} >>> 1) ||| (v[{y} + nextCol]! <<< 63))"
    if y == "row" then [l,r] else [l,center,r]
  let width := neighbors.length.log2 + 1
  let bits := s!"({isCount width a}) ||| (({isCount width b}) &&& v[row + x]!)"
  return ⟨"bit-stencil", pat, [(`ETwoRoot,n), (`ETwoNear,near), (`ETwoStep,step)], fun dest old =>
    s!"def {dest} (n : Nat) (g : ByteArray) : ByteArray := Id.run do
  if n == 0 || n % 64 != 0 || g.size != n*n then return {old} n g
  let w := n / 64
  let mut v : Array UInt64 := Array.emptyWithCapacity (n*w)
  for j in [0:n*w] do
    let mut word : UInt64 := 0
    for bit in [0:64] do
      let c := g.get! (j*64+bit)
      if c > 1 then return {old} n g
      word := word ||| (c.toUInt64 <<< bit.toUInt64)
    v := v.push word
  for _ in [0:{k}] do
    let mut out : Array UInt64 := Array.emptyWithCapacity (n*w)
    for y in [0:n] do
      let above := (y+n-1) % n * w
      let row := y*w
      let below := (y+1) % n * w
      for x in [0:w] do
        let prev := if x == 0 then w-1 else x-1
        let nextCol := if x+1 == w then 0 else x+1
{countPlanes neighbors}        out := out.push ({bits})
    v := out
  let mut result := ByteArray.emptyWithCapacity (n*n)
  for word in v do
    for bit in [0:64] do
      result := result.push ((word >>> bit.toUInt64).toUInt8 &&& 1)
  return result\n", some fun dest old =>
    (s!"@[extern \"e2_binary\"] def ETwoBinary (g : @& ByteArray) : Bool := g.data.all (· ≤ 1)
@[extern \"e2_apply\"] def ETwoOwned (n : USize) (g : ByteArray) : ByteArray := {old} n.toNat g
def {dest} (n : Nat) (g : ByteArray) : ByteArray :=
  if n == 0 || n % 64 != 0 || g.size != n*n || g.usize.toNat != g.size || n.toUSize.toNat != n then {old} n g
  else if ETwoBinary g then ETwoOwned n.toUSize g else {old} n g\n",
      Packed.stencil k neighbors a b)⟩

def rewrite (env : Environment) (src file : String) (mod : Name) : IO Environment := do
  for (n,_) in (Compiler.LCNF.impureExt.getState env).toList do
    unless n.getPrefix.isAnonymous do continue
    let some e := value env n | continue
    let .lam _ _ body _ := clean e | continue
    let some r := scan env n body <|> walsh n body <|> queens env n body <|> trees env n body <|>
      stencil env n body | continue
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
    let usePacked := System.Platform.numBits == 64 && (← IO.getEnv "LEAN_NATIVE_E2_LEAN_ONLY") != some "1"
    let (generated,c) := match if usePacked then r.lower else none with
      | some lower => lower n.toString old
      | none => (r.generate n.toString old, "")
    let code := String.Pos.Raw.extract src 0 start ++ old ++ stop.extract src b ++ "\n" ++
      generated ++ b.extract src src.rawEndPos
    unsafe Lean.enableInitializersExecution
    if let some env' ← Elab.runFrontend code {} file mod then
      IO.eprintln s!"[E2] {r.tag} {n}"
      return emitted.setState env' c
  return env

end LeanNative.Algorithm
