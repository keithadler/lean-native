import Lean
import LeanNative.Driver.KRules
import LeanNative.Driver.CompilerPasses
import LeanNative.Driver.Wrapped
import LeanNative.Driver.InPlace
import LeanNative.Driver.CrcFold

namespace LeanNative.Algorithm
open Lean

/- Elaborate the left sides in a scratch environment. Compare entire definitions,
   including generated recursion workers, modulo binder names and metadata. -/
private def value (env : Environment) (n : Name) : Option Expr := do
  let .defnInfo d ← env.find? n | none
  return d.value

private partial def clean (e : Expr) : Expr :=
  e.replace fun x => if x.isMData then some (clean x.mdataExpr!) else none

private def same (env pat : Environment) (names : List (Name × Name)) (aliases : List (Name × Name)) : Bool :=
  names.all fun (p,n) => Id.run do
    let some lhs := value pat p | return false
    let some rhs := value env n | return false
    let renamed := lhs.replace fun x => do
      let .const c u := x | none
      if let some dst := (aliases ++ names).lookup c then return .const dst u
      let .str parent suffix := c | none
      guard (suffix.startsWith "_proof_")
      let dst ← names.lookup parent
      guard ((pat.find? c).any (·.isTheorem) && (env.find? (.str dst suffix)).any (·.isTheorem))
      return .const (.str dst suffix) u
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

private partial def reify (e : Expr) : Option (KRules.D → KRules.D) := do
  if e.isAppOf ``GetElem.getElem then return id
  if let some k := num e then return fun _ => KRules.lit k
  let op ← [( ``HAdd.hAdd, Loop.BinOp.add), (``HSub.hSub, .sub), (``HMul.hMul, .mul),
    (``HXor.hXor, .xor)].lookup (← e.getAppFn.constName?)
  guard (e.getAppNumArgs == 6)
  let l ← reify e.getAppArgs[4]!
  let r ← reify e.appArg!
  return fun x => .bin op (l x) (r x)

structure Rule where
  tag : String
  pattern : String
  names : List (Name × Name)
  kernel : KRules.Plan
  aliases : List (Name × Name) := []

abbrev Plan := String × KRules.Plan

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
  let word ← element (clean wide.appArg!) "x"
  let f ← reify (clean wide.appArg!)
  guard (word.contains "x")
  -- The plain sum has a kernel whose wrapper is proved (`Wrapped.table`).
  let kernel := if term == "a[j]" && init == 0 then Loop.MaxSub.maxlanesK else KRules.ranges f init
  return ⟨"suffix-max", p, [(`ETwoRoot,n), (`ETwoInner,worker), (`ETwoInner._unary,recName)],
    { abi := .scan, kernel }, []⟩

/-- A sum over the divisors by trial division. The kernel is only used with the proved wrapper: `plans`
drops the proposal if the kernel of Lean does not accept it, so `abi` is never read. -/
private def divisors (n : Name) (body : Expr) : Option Rule := do
  guard (body.isAppOfArity ``Nat.fold 4)
  let .lam _ _ (.lam _ _ (.lam _ _ step _) _) _ := body.getAppArgs[2]! | none
  guard ((step.find? (·.isAppOfArity ``HMod.hMod 6)).isSome)
  let pat := "def ETwoRoot (n : UInt64) : UInt64 :=
  n.toNat.fold (fun i _ acc =>
    let d := i.toUInt64 + 1
    if n % d == 0 then acc + d else acc) 0\n"
  return ⟨"divisor-sum", pat, [(`ETwoRoot,n)], { abi := .board, kernel := Loop.Divisor.sieveK }, []⟩

/-- A table of counts. As for `divisors`, the kernel of Lean decides. -/
private def counts (n : Name) (body : Expr) : Option Rule := do
  guard (body.isAppOfArity ``Array.map 4)
  let .lam _ _ call _ := body.getAppArgs[2]! | none
  let count ← call.getAppFn.constName?
  guard (call.getAppNumArgs == 2)
  let pat := "def ETwoCount (a : ByteArray) (b : UInt8) : UInt32 :=
  a.size.fold (fun i h c => if a[i] == b then c + 1 else c) 0
def ETwoRoot (a : ByteArray) : Array UInt32 := (Array.range 256).map fun (b : Nat) => ETwoCount a b.toUInt8\n"
  return ⟨"byte-counts", pat, [(`ETwoRoot,n), (`ETwoCount,count)], { abi := .board, kernel := Loop.Hist.hist }, []⟩

/-- One search in a sorted array for each query. There is no pattern: any `x.b.map` for a structure of two
arrays and a proof is proposed, and the kernel of Lean decides as for `divisors`. -/
private def search (env : Environment) (type body : Expr) : Option Rule := do
  guard (body.isAppOfArity ``Array.map 4)
  guard ((Wrapped.projections env type).toOption.isSome)
  return ⟨"sorted-search", "", [], { abi := .board, kernel := Loop.lowerBoundInto }, []⟩

private def walsh (lanes : Bool) (n : Name) (body : Expr) : Option Rule := do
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
  -- The kernel in the order for large sizes is only for the map `a[j]` and the start value 0.
  let one := fun elt start =>
    let old := Loop.Walsh.callerK elt start
    if Loop.lower old == Loop.lower (Loop.Walsh.callerK (.var 0) (.lit 0)) then Loop.walshKernel else old
  let make := if lanes then KRules.WideWalsh.kernel else one
  let word ← reify sign.appArg!.appArg!
  return ⟨"parity-fold", pat, [(`ETwoRoot,n), (`ETwoParity,parity)],
    { abi := .slots, kernel := make (word (.var 0)) (KRules.lit bias) }, []⟩

private def crcRule (n : Name) (body : Expr) : Option Rule := do
  guard (body.isAppOf ``Complement.complement && body.appArg!.isAppOfArity ``Nat.fold 4)
  let .lam _ _ (.lam _ _ (.lam _ _ step _) _) _ := body.appArg!.getAppArgs[2]! | none
  let byte ← step.getAppFn.constName?
  let pat := "def EByte (c : UInt32) (b : UInt8) : UInt32 :=
  Nat.fold 8 (fun _ _ c => if c &&& 1 == 1 then (c >>> 1) ^^^ 0x82f63b78 else c >>> 1) (c ^^^ b.toUInt32)
def ERoot (a : ByteArray) : UInt32 := ~~~(a.size.fold (fun i h c => EByte c a[i]) 0xffffffff)\n"
  return ⟨"carryless-fold",pat,[(`EByte,byte),(`ERoot,n)],{abi := .crc, kernel := CrcFold.longKernel},[]⟩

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
  guard (i == ``UInt32 || (value env i).map clean == some (mkConst ``UInt32))
  guard (o == ``UInt64 || (value env o).map clean == some (mkConst ``UInt64))
  let pat := s!"def ETwoTest (c d : UInt32) : List UInt32 → Bool
  | [] => true
  | q :: qs => q != c && q + d != c && q != c + d && ETwoTest c (d + {stride}) qs
def ETwoSearch (n : UInt32) : Nat → List UInt32 → UInt64
  | 0, _ => {leaf}
  | rows + 1, qs => n.toNat.fold (fun c _ acc =>
    if ETwoTest c.toUInt32 {stride} qs then acc + ETwoSearch n rows (c.toUInt32 :: qs) else acc) 0
abbrev ETwoInput := UInt32
abbrev ETwoOutput := UInt64
def ETwoRoot (n : ETwoInput) : ETwoOutput := ETwoSearch n n.toNat []\n"
  let matchers := [(`ETwoTest.match_1, safe ++ `match_1), (`ETwoSearch.match_1, place ++ `match_1)]
  return ⟨"conflict-masks",pat, [(`ETwoRoot,n)] ++ workers `ETwoTest safe ++ workers `ETwoSearch place ++ matchers,
    { abi := .board, kernel := KRules.placements stride leaf }, [(`ETwoInput,i),(`ETwoOutput,o)]⟩

private def stencil (env : Environment) (n : Name) (body : Expr) : Option Rule := do
  let .lam _ _ fold _ := body | none
  guard (fold.isAppOfArity ``Nat.fold 4)
  let k ← num fold.getAppArgs[1]!
  guard (k < 2^64)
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
  return ⟨"bit-stencil", pat, [(`ETwoRoot,n), (`ETwoNear,near), (`ETwoStep,step)],
    { abi := .grid, kernel := KRules.grid k a b, checkInput := some KRules.binary }, []⟩

private def chain : Expr → List Expr
  | .letE _ _ v b _ => v :: chain b
  | e => [e]

private def streamRule (env : Environment) (n : Name) (body : Expr) : Option Rule := do
  let .lam _ _ (.lam _ _ outer _) _ := body | none
  guard (outer.isAppOfArity ``Nat.fold 4)
  let .lam _ _ (.lam _ _ (.lam _ _ (.letE _ _ call inner _) _) _) _ := outer.getAppArgs[2]! | none
  guard (call.getAppNumArgs == 3 && inner.isAppOfArity ``Nat.fold 4)
  let blk ← call.getAppFn.constName?
  guard (call.appArg!.isAppOfArity ``HAdd.hAdd 6)
  let start ← num call.appArg!.appArg!
  let byte ← (← inner.find? (·.isAppOfArity ``HXor.hXor 6)).appArg!.getAppFn.constName?
  let .lam _ _ (.lam _ _ (.lam _ _ (.letE _ _ seed (.letE _ _ fold _ _) _) _) _) _ := clean (← value env blk) | none
  let init ← seed.getAppFn.constName?
  guard (fold.isAppOfArity ``Nat.fold 4)
  let rounds ← num fold.getAppArgs[1]!
  guard (rounds < 2^32)
  let .lam _ _ (.lam _ _ (.lam _ _ step _) _) _ := fold.getAppArgs[2]! | none
  let dbl ← step.getAppFn.constName?
  let .lam _ state seq _ := clean (← value env dbl) | none
  let alias ← state.constName?
  let rows := chain seq
  let quarter ← (← rows.head?).getAppFn.constName?
  guard (rows.length == 8)
  let schedule ← rows.mapM fun row => do
    guard (row.getAppNumArgs == 5)
    let xs ← (row.getAppArgs.toList.drop 1).mapM num
    guard (xs.all (· < 16))
    return xs
  let .lam _ _ (.lam _ _ (.lam _ _ (.lam _ _ (.lam _ _ ops _) _) _) _) _ := clean (← value env quarter) | none
  let changes := chain ops
  let rotations ← [1,3,5,7].mapM fun i => do
    let set ← changes[i]?
    guard (set.isAppOfArity ``Vector.set 6)
    let rot := set.getAppArgs[4]!
    guard (rot.getAppNumArgs == 2)
    return (← rot.getAppFn.constName?, ← num rot.appArg!)
  let [(rot,r),(_,t),(_,u),(_,v)] := rotations | none
  guard (rotations.all fun x => x.2 > 0 && x.2 < 32)
  let mut list ← (← (clean (← value env init)).find? (·.isAppOfArity ``List.toArray 2)).getAppArgs.back?
  let mut constants := []
  for _ in [0:4] do
    guard (list.isAppOfArity ``List.cons 3)
    constants := constants ++ [← num list.getAppArgs[1]!]
    list := list.appArg!
  let cs := String.intercalate ", " (constants.map toString)
  let steps := String.intercalate "\n  " (schedule.zipIdx.map fun (row,i) =>
    (if i < 7 then "let s := " else "") ++ "EQ s " ++ String.intercalate " " (row.map toString))
  let pat := s!"abbrev ES := Vector UInt32 16
def ER (x r : UInt32) := (x <<< r) ||| (x >>> (32 - r))
def EQ (s : ES) (a b c d : Fin 16) : ES :=
  let s := s.set a (s[a] + s[b])
  let s := s.set d (ER (s[d] ^^^ s[a]) {r})
  let s := s.set c (s[c] + s[d])
  let s := s.set b (ER (s[b] ^^^ s[c]) {t})
  let s := s.set a (s[a] + s[b])
  let s := s.set d (ER (s[d] ^^^ s[a]) {u})
  let s := s.set c (s[c] + s[d])
  s.set b (ER (s[b] ^^^ s[c]) {v})
def ED (s : ES) : ES :=
  {steps}
def EI (k : Vector UInt32 8) (n : Vector UInt32 3) (ctr : UInt32) : ES :=
  #v[{cs}, k[0], k[1], k[2], k[3], k[4], k[5], k[6], k[7], ctr, n[0], n[1], n[2]]
def EB (k : Vector UInt32 8) (n : Vector UInt32 3) (ctr : UInt32) : ES :=
  let s := EI k n ctr
  let r := Nat.fold {rounds} (fun _ _ s => ED s) s
  r.zipWith (· + ·) s
def EY (s : ES) (i : Fin 64) : UInt8 := (s[i.val / 4] >>> (8 * (i.val % 4)).toUInt32).toUInt8
def EX (k : Vector UInt32 8) (n : Vector UInt32 3) (msg : ByteArray) : ByteArray :=
  (msg.size / 64).fold (fun b _ out =>
    let s := EB k n (b.toUInt32 + {start})
    Nat.fold 64 (fun i h out => out.push (msg.get! (64 * b + i) ^^^ EY s ⟨i, h⟩)) out)
    (ByteArray.emptyWithCapacity msg.size)\n"
  let s : KRules.Stream := ⟨constants,schedule,rotations.map Prod.snd,rounds,start⟩
  return ⟨"stream-fold",pat,[(`ES,alias),(`ER,rot),(`EQ,quarter),(`ED,dbl),(`EI,init),(`EB,blk),(`EY,byte),(`EX,n)],
    { abi := .stream, kernel := KRules.streamAll s },[]⟩

/-- The product of two square matrices of words. The text has no holes, so only this function matches. -/
private def product (n : Name) (body : Expr) : Option Rule := do
  let .lam _ _ (.lam _ _ rows _) _ := body | none
  guard (rows.isAppOfArity ``Nat.fold 4)
  let .lam _ _ (.lam _ _ (.lam _ _ cols _) _) _ := rows.getAppArgs[2]! | none
  guard (cols.isAppOfArity ``Nat.fold 4)
  let .lam _ _ (.lam _ _ (.lam _ _ push _) _) _ := cols.getAppArgs[2]! | none
  guard (push.isAppOfArity ``Array.push 3 && push.appArg!.isAppOfArity ``Nat.fold 4)
  let pat := "def ETwoRoot (n : Nat) (a b : Array UInt32) : Array UInt32 :=
  n.fold (fun i _ out =>
    n.fold (fun j _ out =>
      out.push (n.fold (fun k _ acc => acc + a[i * n + k]! * b[k * n + j]!) 0)) out)
    (Array.emptyWithCapacity (n * n))\n"
  return ⟨"matmul", pat, [(`ETwoRoot,n)], { abi := .product, kernel := Loop.E3.matmulK }, []⟩

/-- Snapshot the toolchain's Init before loading the user's imports. In particular
neither LEAN_PATH nor the input module's extension state supplies pattern syntax. -/
def patternBase (sysroot : System.FilePath) : IO Environment := do
  let saved ← searchPathRef.get
  try
    searchPathRef.set (← getBuiltinSearchPath sysroot)
    unsafe Lean.enableInitializersExecution
    let base ← importModules #[{module := `Init}] {} (loadExts := true)
    return base.setMainModule `E2Patterns
  finally
    searchPathRef.set saved

open Lean.Compiler.LCNF in
def ownStream (base : Environment) (borrowed : IO.Ref NameSet) : Pass := Pass.mkPerDeclaration `e2OwnStream .impure fun d => do
  let env ← getEnv
  unless d.params.size == 3 && d.params[2]!.borrow && d.name.getPrefix.isAnonymous do return d
  if (← borrowed.get).contains d.name then return d
  let some e := value env d.name | return d
  let .lam _ _ body _ := clean e | return d
  let some r := streamRule env d.name body | return d
  let (pat,msgs) ← Elab.process r.pattern base {}
  if msgs.hasErrors || !same env pat r.names r.aliases then return d
  let p ← d.params[2]!.updateBorrow false
  let d := { d with params := d.params.set! 2 p }
  d.saveImpure
  IO.eprintln s!"[E2] owned message {d.name}"
  return d

open Lean.Compiler.LCNF in
def frontend (base : Environment) (src file : String) (modName : Name) : IO (Option Environment) := do
  let ctx := Parser.mkInputContext src file
  let (header,state,msgs) ← Parser.parseHeader ctx
  let (env,msgs) ← Elab.processHeader header {} msgs ctx (mainModule := modName)
  let borrowed ← IO.mkRef ({} : NameSet)
  let remember := Pass.mkPerDeclaration `e2ExplicitBorrow .impure fun d => do
    if d.params.size == 3 && d.params[2]!.borrow then borrowed.modify (·.insert d.name)
    return d
  let env := passManagerExt.modifyState env fun (names,m) =>
    let ps := m.impurePasses.flatMap fun p => if p.name == `inferBorrow then #[remember,p,ownStream base borrowed] else #[p]
    (names,{m with impurePasses := ps})
  let s ← Elab.IO.processCommands ctx state (Elab.Command.mkState env msgs {})
  for msg in s.commandState.messages.toList do
    IO.eprintln (← msg.toString)
  return if s.commandState.messages.hasErrors then none else some s.commandState.env

/-- The compiler passes `frontend` adds. -/
def passes : List Name := Driver.CompilerPasses.ours

/-- `workers`: the number of threads that was asked for. A plan gets it if the kernel has a version for threads and
the theorem about it is accepted for the user's function. -/
def plans (base env : Environment) (workers : Nat := 1) : IO (List Plan) := do
  Wrapped.requireLibrary
  -- Such a program can give a function other code than its definition, and the theorems are about the definition.
  if let some why := Driver.CompilerPasses.changed? env then
    IO.eprintln s!"[E2] not used for programs that change the compiler: {why}"
    return []
  let lanes := (← IO.getEnv "LEAN_NATIVE_E2_WALSH_LANES") == some "1"
  let mut hits := []
  for (n,_) in (Compiler.LCNF.impureExt.getState env).toList do
    unless n.getPrefix.isAnonymous do continue
    let some e := value env n | continue
    let .lam _ _ body _ := clean e | continue
    let some type := (env.find? n).map (·.type) | continue
    let some r := scan env n body <|> divisors n body <|> counts n body <|> search env type body <|> walsh lanes n body <|> queens env n body <|>
      stencil env n body <|> streamRule env n body <|> product n body <|> crcRule n body | continue
    unless (declRangeExt.find? env n).isSome do continue
    -- Only decimal literals and the closed element grammar above vary in the text.
    let (pat,msgs) ← Elab.process r.pattern base {}
    if msgs.hasErrors || !same env pat r.names r.aliases then continue
    unless System.Platform.numBits == 64 do continue
    if r.kernel.abi == .slots then
      if let some (_,prior) := hits.find? (fun p : Plan => p.2.abi == .slots) then
        unless Loop.lower prior.kernel == Loop.lower r.kernel.kernel do
          IO.eprintln s!"[E2-skip] {n}: different map/bias requires the same fixed walshK symbol"
          continue
    IO.eprintln s!"[E2] {r.tag} {n}"
    -- The match is a proposal. Where the wrapper is proved, the kernel decides.
    let mut threads := 1
    if let some q := Wrapped.proved? r.kernel then
      unless ← Wrapped.certified env q n (n.mangle "l_") do continue
      if workers > 1 then
        if let some p := q.threads? then
          if ← Wrapped.certified env p n (n.mangle "l_") then threads := workers
      if r.kernel.abi == .crc then
        -- Also certify public eta-expansions of the matched loop, each under its own name.
        for (alias,_) in (Compiler.LCNF.impureExt.getState env).toList do
          unless alias.getPrefix.isAnonymous && (declRangeExt.find? env alias).isSome do continue
          let some e := value env alias | continue
          let .lam _ _ (.app (.const target _) (.bvar 0)) _ := clean e | continue
          unless target == n do continue
          if ← Wrapped.certified env q alias (alias.mangle "l_") then
            hits := (alias.mangle "l_",r.kernel) :: hits
    hits := (n.mangle "l_", { r.kernel with workers := threads }) :: hits
  return hits

def sequentialPlans (plans : List Plan) : List Plan :=
  plans.map fun (f, k) => (f, { k with workers := 1 })

end LeanNative.Algorithm
