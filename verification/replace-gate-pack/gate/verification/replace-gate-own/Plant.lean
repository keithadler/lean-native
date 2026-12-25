/- Fixture builder, not part of the gate: rewrites a compiled module without any kernel check.
`Plant.lean <olean> <new olean> <module name> <operation>`; the result is saved under that module name. -/
import Lean.Environment
open Lean

def raw (f : Expr → Expr) (c : ConstantInfo) : ConstantInfo :=
  match c with
  | .thmInfo v => .thmInfo { v with type := f v.type, value := f v.value }
  | .defnInfo v => .defnInfo { v with type := f v.type, value := f v.value }
  | c => c

def lits (f : Nat → Expr) (e : Expr) : Expr :=
  e.replace fun x => match x with
    | .lit (.natVal n) => some (f n)
    | _ => none

partial def constsOnly (e : Expr) : Bool :=
  match e with
  | .lit (.natVal _) => true
  | .app f a => constsOnly f && constsOnly a
  | .const n _ => [`List.nil, `List.cons].contains n ||
      (`LeanNative.Replace).isPrefixOf n && !(toString n).endsWith "denote" &&
      ["mk", "u64", "arr64", "add", "sub", "mul", "div", "mod", "and", "or", "xor", "eq", "lt", "le",
       "lit", "param", "idx", "acc", "bin", "ite", "size", "read", "Ty"].contains n.components.getLast!.toString
  | _ => false

def swapConst (a b : Name) (e : Expr) : Expr :=
  e.replace fun x => if x.isConstOf a then some (mkConst b) else none

/-- The cached flag "contains a universe parameter" (bit 43 of the data word) cleared in the root node only. -/
unsafe def clearLevelParamBit (e : Expr) : Expr :=
  let d : UInt64 := unsafeCast e.data
  let d' : Expr.Data := unsafeCast (d &&& ~~~ (0x80000000000 : UInt64))
  match e with
  | .forallE n t b i => unsafeCast (Expr.forallE._impl d' n t b i)
  | .sort u => unsafeCast (Expr.sort._impl d' u)
  | e => e

/-- Clears one bit and turns the module's axiom into a theorem whose proof only that bit makes acceptable. -/
unsafe def forge (kind : String) (c : ConstantInfo) : ConstantInfo :=
  let prove (v : AxiomVal) (value : Expr) : ConstantInfo := .thmInfo { v with value }
  let k (n : Name) (us : List Level) : Expr := .const n us
  let u : Level := .param `u
  let one : Level := .succ .zero
  match kind, c with
  | "def", .defnInfo v => if v.name == `P then .defnInfo { v with value := clearLevelParamBit v.value } else c
  -- `P.{0}` and `P.{1}` unfold to the same term, because the parameter is not replaced.
  | "def", .axiomInfo v => prove v (mkApp2 (k ``Eq.refl [one]) (.sort .zero) (k `P [.zero]))
  | "ctor", .ctorInfo v => match v.type with
    | .forallE n t b i => .ctorInfo { v with type := .forallE n (clearLevelParamBit t) b i }
    | _ => c
  -- The field of `W.mk.{1}` keeps the parameter `u`, so it is the premise of `w01.{u}`, true for `u = 0`.
  | "ctor", .axiomInfo v => prove v (k `W.mk [one])
  | "type", .inductInfo v => .inductInfo { v with type := clearLevelParamBit v.type }
  -- `U.{u+1} : Type (u+1)`, although it holds every member of `Type (u+1)`.
  | "type", .axiomInfo v =>
      let l := [Level.succ u]
      -- The unused `PUnit.{u+1}` is there because Lean wants every universe parameter used.
      prove v (.lam `unit v.type.bindingDomain!
        (mkApp4 (k `cantor [u]) (k `U l) (k `U.mk l) (k `U.get l) (k `U.get_mk l)) .default)
  | _, c => c

unsafe def main (args : List String) : IO UInt32 := do
  let src :: dst :: mod :: rest := args | return 2
  let (d, _) ← readModuleData src
  let onExprs (f : Expr → Expr) := { d with constants := d.constants.map (raw f) }
  let d' ← match rest with
    | ["const", a, b] => pure <| onExprs (swapConst a.toName b.toName)
    | ["swaplit"] => pure <| onExprs (lits fun n => mkRawNatLit (if n == 0 then 1 else if n == 1 then 0 else n))
    | ["fvar"] => pure <| onExprs (lits fun _ => .fvar ⟨`loose⟩)
    | ["mdata"] => pure <| onExprs (lits fun n => .mdata (KVMap.empty.insert `x (.ofBool true)) (mkRawNatLit n))
    | ["import", a, b] => pure { d with imports := d.imports.map fun i =>
        if i.module == a.toName then { i with module := b.toName } else i }
    | ["rename", a, b] =>
        let cs := d.constants.map fun c => match c with
          | .defnInfo v => if v.name == a.toName then .defnInfo { v with name := b.toName, all := [b.toName] } else c
          | c => c
        pure { d with constants := cs, constNames := cs.map (·.name) }
    | ["forge", kind] => pure { d with constants := d.constants.map (forge kind) }
    | ["bogus", a, b] => -- `a` renamed to `b`, its proof replaced by `True.intro`
        let cs := d.constants.map fun c => match c with
          | .thmInfo v => if v.name == a.toName then
              .thmInfo { v with name := b.toName, all := [b.toName], value := mkConst ``True.intro } else c
          | c => c
        pure { d with constants := cs, constNames := cs.map (·.name) }
    | ["names_other"] => pure { d with constNames := d.constNames.set! 0 `somethingElse }
    | ["names_short"] => pure { d with constNames := d.constNames.pop }
    | ["is_module"] => pure { d with isModule := true }
    | ["save"] => pure d
    -- Evidence only, like the rest: header and lists of the module data.
    | ["names"] =>
        IO.println s!"constNames {d.constNames}; constants {d.constants.map (·.name)}"
        return 0
    | ["flag"] => IO.println s!"isModule={d.isModule}"; return 0
    | ["address"] =>
        let b ← IO.FS.readBinFile src
        let want : UInt64 := (mod.toName.hash % 0x7f0000000000) &&& ~~~0xffff
        IO.println s!"built as {mod}: {(b.extract 80 88).toUInt64LE! == want}"
        return 0
    -- Evidence only (`dst` unused): is `t` an `Eq` of `fn` with `K.denote k`, and is `k` raw?
    | ["shape", fn] =>
        let some c := d.constants.find? (·.name == `t) | IO.println "no t"; return 1
        let rhs := if c.type.isApp then c.type.appArg! else c.type
        let eq := c.type.isAppOfArity ``Eq 3 && c.type.appFn!.appArg!.isConstOf fn.toName &&
          rhs.isAppOfArity `LeanNative.Replace.K.denote 1
        IO.println s!"shape={eq} raw={eq && constsOnly rhs.appArg!}"
        return 0
    | ["imports"] => IO.println s!"{d.imports.map (·.module)}"; return 0
    -- Constants of `src` that differ from the same names in `dst`.
    | ["compare"] =>
        let (o, _) ← readModuleData dst
        let diff := d.constants.filter fun c => match o.constants.find? (·.name == c.name) with
          | some x => !(x.type == c.type && x.value? true == c.value? true)
          | none => true
        IO.println s!"differ {diff.map (·.name)}"
        return 0
    | _ => return 2
  -- Lean 4.37 `import` reads these indexes, not the arrays; `writeModule` derives them the same way.
  saveModuleData dst mod.toName { d' with
    constTrie? := some (.ofArrays d'.constNames d'.constants)
    extraConstTrie? := some (.ofNames d'.extraConstNames) }
  return 0
