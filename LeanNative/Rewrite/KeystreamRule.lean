import LeanNative.Rewrite.Sym
import LeanNative.Rewrite.Emit
import LeanNative.Rewrite.Kernel

/-!
# Recognizing counter-mode keystreams

Matches a loop over the blocks of a `ByteArray` that pushes message bytes xored with bytes of
words computed from the block number, and turns it into a `Keystream` kernel.
-/

namespace LeanNative.Rewrite.Engine
open Lean Meta Word

/-- Defined outside Lean's own library. -/
def isUserConst (n : Name) : CoreM Bool := do
  let env ← getEnv
  let some i := env.getModuleIdxFor? n | return true
  return ![`Init, `Std, `Lean].contains env.header.moduleNames[i]!.getRoot

/-- Inline lets, applied functions, and one level of the user's definitions. -/
def unfoldUser (e : Expr) : MetaM Expr := do
  let used ← e.getUsedConstants.filterM (isUserConst ·)
  Core.betaReduce (← zetaReduce (← deltaExpand e used.contains))

/-- The first loop over a word vector in `e` with a literal count, unfolding definitions as needed. -/
partial def findRounds (e : Expr) (fuel : Nat := 8) : MetaM (Expr × Option Expr) := do
  let e ← Core.betaReduce (← zetaReduce e)
  let mut found := #[]
  for t in collect e do
    if (← Sym.vecWidth? (← whnfR t.getAppArgs[0]!)).isSome then
      if ((← getNatValue? (← instantiateMVars (← whnf t.getAppArgs[1]!))).getD 0) > 0 then found := found.push t
  if let some t := found[0]? then return (e, some t)
  let e' ← unfoldUser e
  if fuel == 0 || e' == e then return (e, none)
  findRounds e' (fuel - 1)
where
  collect (e : Expr) : Array Expr :=
    (e.find? fun t => t.isAppOfArity ``Nat.fold 4 && !t.hasLooseBVars).toArray

/-- Proofs of simple facts, such as `0 < 2` or the length of a literal vector, may mention whatever
was in scope. Prove them afresh. -/
def cleanProofs (e : Expr) : MetaM Expr :=
  Meta.transform e (post := fun t => do
    if !t.hasFVar || t.isFVar || !(← isProof t) then return .done t
    let ty ← Core.betaReduce (← instantiateMVars (← inferType t))
    if ty.hasFVar then
      let some (_, l, r) := ty.eq? | return .done t
      if ← isDefEq l r then return .done (← mkEqRefl r) else return .done t
    try return .done (← mkDecideProof ty) catch _ => return .done t)

/-- `e` without its proofs, to see what its value depends on. -/
def eraseProofs (e : Expr) : MetaM Expr :=
  Meta.transform e (pre := fun t => do
    if t.hasFVar && !t.isFVar && (← isProof t) then return .done (mkConst ``True.intro) else return .continue)

/-- `h` for a hypothesis of a rewrite theorem, checked by the kernel right away. -/
def kernelProof (goal pf : Expr) : MetaM Expr := mkAuxTheorem goal pf

def runSym {α : Type} (args : Array Expr) (ctx : Sym.Ctx) (x : Sym.SymM α) : MetaM (α × Sym.State) :=
  (x.run ctx).run { args }

/-- Run `k` with `s` standing for inputs `0 … w - 1`. -/
def withState {α : Type} (w : Nat) (s : FVarId) (k : Sym.SymM α) : Sym.SymM α := do
  let ids ← (Array.range w).mapM fun i => Sym.node (.input i)
  withReader (fun c => { c with vals := c.vals.insert s (.vec ids) }) k

/-- Output words of the bytes `byteAt 0 … byteAt (size - 1)`; each must be `msg.get! _ ^^^ (word >>> 8 * t).toUInt8`. -/
def byteWords (size : Nat) (byteAt : Nat → MetaM Expr) : Sym.SymM (Array Nat) := do
  let mut outs := #[]
  for t in [0:size] do
    let mut e ← byteAt t
    let mut fuel := 16
    while fuel > 0 && !(e.isAppOfArity ``HXor.hXor 6) do e ← Sym.step e; fuel := fuel - 1
    let_expr HXor.hXor _ _ _ _ _ k := e | throwError "byte {t} is not a xor"
    let mut k := k
    fuel := 16
    while fuel > 0 && !(k.isAppOfArity ``UInt32.toUInt8 1) do k ← Sym.step k; fuel := fuel - 1
    let_expr UInt32.toUInt8 x := k | throwError "byte {t} does not come from a word"
    let i ← Sym.evalWord x
    let .bin .shr a c := (← get).nodes[i]! | throwError "byte {t} is not a shifted word"
    unless (← get).nodes[c]! == .const (8 * (t % 4)).toUInt32 do throwError "byte {t} is out of order"
    if t % 4 == 0 then outs := outs.push a
    else unless outs.back! == a do throwError "byte {t} comes from another word"
  return outs

def keystream : Rule where
  name := "counter-mode keystream: 16 blocks at a time in SIMD, on all threads"
  apply e := do
    let_expr Nat.fold α count f _ := e | return none
    unless α.isConstOf ``ByteArray do return none
    let_expr HDiv.hDiv _ _ _ _ total _ := count | return none
    let_expr ByteArray.size msg := total | return none
    let word := mkConst ``UInt32
    lambdaBoundedTelescope f 3 fun xs body => do
    let #[b, _, out] := xs | return none
    let mut body ← Core.betaReduce (← zetaReduce body)
    unless body.isAppOfArity ``Nat.fold 4 do body ← unfoldUser body
    let_expr Nat.fold _ size g out' := body | return none
    unless out' == out do return none
    let some size ← getNatValue? (← instantiateMVars (← whnf size)) | return none
    if size == 0 || size % 4 != 0 || size > 1024 then return none
    lambdaBoundedTelescope g 3 fun ys body => do
    let #[i, h, out'] := ys | return none
    let_expr ByteArray.push o byte := body | return none
    unless o == out' do return none
    let (byte, _) ← findRounds byte
    let (byte, loop?) ← findRounds (← cleanProofs byte)
    -- split into: initial state, round function, bytes of a finished state
    let (w, rounds, init, step) ← match loop? with
      | none => pure (0, 0, ← mkAppOptM ``Vector.emptyWithCapacity #[word, mkNatLit 0], none)
      | some l =>
        let a := l.getAppArgs
        let some w ← Sym.vecWidth? (← whnfR a[0]!) | return none
        let some r ← getNatValue? (← instantiateMVars (← whnf a[1]!)) | return none
        pure (w, r, a[3]!, some a[2]!)
    if init.containsFVar i.fvarId! || init.containsFVar h.fvarId! then return none
    let vecTy ← mkAppM ``Vector #[word, mkNatLit w]
    withLocalDeclD `s vecTy fun s => do
    let byteS := match loop? with
      | some l => byte.replace fun t => if t == l then some s else none
      | none => byte
    let stepS ← match step with
      | none => pure s
      | some g =>
        let r ← lambdaBoundedTelescope g 3 fun zs r => do
          if zs.size != 3 || (← eraseProofs r).containsFVar zs[0]!.fvarId! then
            throwError "the round function depends on the round number"
          let first ← mkDecideProof (← mkLt (mkNatLit 0) (mkNatLit rounds))
          let r := r.replaceFVars #[zs[0]!, zs[1]!] #[mkNatLit 0, first]
          mkLambdaFVars #[zs[2]!] r
        pure (r.beta #[s])
    let bad := #[xs[1]!, out, out', i, h].map (·.fvarId!)
    if stepS.hasAnyFVar bad.contains || byteS.hasAnyFVar (#[xs[1]!, out, out'].map (·.fvarId!)).contains then return none
    -- execute the three parts
    let locals : FVarIdSet := .ofList [b.fvarId!, s.fvarId!]
    let (o0, st0) ← runSym #[] { base := 1, block := (b.fvarId!, 0), locals } (Sym.evalVec init)
    let ctx : Sym.Ctx := { base := w + 1, block := (b.fvarId!, w), locals }
    let (o1, st1) ← runSym st0.args ctx (withState w s.fvarId! (Sym.evalVec stepS))
    let byteAt (t : Nat) : MetaM Expr := do
      let t' := mkNatLit t
      return byteS.replaceFVars #[i, h] #[t', ← mkDecideProof (← mkLt t' (mkNatLit size))]
    let (o2, st2) ← runSym st1.args ctx (withState w s.fvarId! (byteWords size byteAt))
    let K : Keystream := { init := Sym.toProg st0.nodes o0, rounds, body := Sym.toProg st1.nodes o1, fin := Sym.toProg st2.nodes o2 }
    if K.fin.outs.length * 4 != size then return none
    let wordArgs := st2.args
    if wordArgs.any fun a => a.hasAnyFVar (bad.push b.fvarId! |>.push s.fvarId!).contains then return none
    -- the kernel checks each part against the user's code
    let args ← mkListLit word wordArgs.toList
    let Kname ← mkAuxDeclName `_keystream
    addDecl <| .defnDecl { name := Kname, levelParams := [], type := mkConst ``Keystream, value := toExpr K, hints := .abbrev, safety := .safe }
    let thm ← mkAppOptM ``keystream_rewrite #[mkNatLit w, mkConst Kname, args, msg, ← mkLambdaFVars #[b] init,
      ← mkLambdaFVars #[b, s] stepS, ← mkLambdaFVars #[b, i, h, s] byteS]
    let hyp (thm : Expr) : MetaM Expr := do
      let .forallE _ t _ _ ← whnfCore (← inferType thm) | throwError "unexpected theorem shape"
      Core.betaReduce t
    let h0 ← hyp thm
    let p0 ← kernelProof h0 (← forallTelescope h0 fun x t => do mkLambdaFVars x (← mkEqRefl t.appArg!))
    let thm := mkApp thm p0
    let onVec (t : Expr) : MetaM Expr := forallBoundedTelescope t (some 2) fun x t => do
      let P ← mkLambdaFVars #[x[1]!] t
      let fTy ← mkArrow (← mkAppM ``Fin #[mkNatLit w]) word
      let pf ← withLocalDeclD `f fTy fun f => do
        let t := P.beta #[← mkAppM ``vecOf #[mkNatLit w, f]]
        mkLambdaFVars #[f] (← mkEqRefl t.appArg!)
      mkLambdaFVars x (mkAppN (mkConst ``vec_cases) #[word, mkNatLit w, P, pf, x[1]!])  -- unchecked here: the kernel does it
    let h1 ← hyp thm
    let thm := mkApp thm (← kernelProof h1 (← onVec h1))
    let h2 ← hyp thm
    let thm := mkApp thm (← kernelProof h2 (← onVec h2))
    -- the native kernel, applied to the fixed words and the message
    let decls := (Array.range wordArgs.size).map fun j => (Name.mkSimple s!"a{j}", fun _ => pure word)
    let kernel ← withLocalDeclsD decls fun as => withLocalDeclD `msg (mkConst ``ByteArray) fun m => do
      let val ← mkAppM ``Keystream.xorBytes #[mkConst Kname, ← mkListLit word as.toList, m]
      addKernel (← mkLambdaFVars (as.push m) val) fun sym => Emit.keystreamC sym K wordArgs.size
    let rhs := mkAppN kernel (wordArgs.push msg)
    let pf ← kernelProof (← mkEq e rhs) thm
    return some { expr := rhs, proof? := pf }

end LeanNative.Rewrite.Engine
