/- Fixture builder, not part of the gate: rewrites a compiled module without any kernel check. -/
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

/-- Clears the cached has-level-parameter bit of the outer node only. -/
unsafe def forgeExpr (e : Expr) : Expr :=
  match e with
  | .forallE n d b bi =>
    let data : UInt64 := (unsafeCast e.data : UInt64) &&& ~~~0x80000000000
    unsafeCast (Expr.forallE._impl (unsafeCast data) n d b bi)
  | _ => e

/-- The same name with a wrong cached hash. -/
unsafe def forgeName : Name → Name
  | n@(.str p s) => unsafeCast (Name.str._impl (n.hash + 1) p s)
  | n => n

/-- Clears the cached has-level-parameter bit of one universe parameter. -/
unsafe def forgeLevelBit : Level → Level
  | l@(.param n) =>
    let data : UInt64 := (unsafeCast l.data : UInt64) &&& ~~~((1 : UInt64) <<< 33)
    unsafeCast (Level.param._impl (unsafeCast data) n)
  | l => l

/-- Changes the universe parameters inside `e`; the words of the terms around them stay honest. -/
unsafe def onParams (f : Level → Level) (e : Expr) : Expr :=
  e.replace fun x => match x with
    | .sort l@(.param _) => some (unsafeCast (Expr.sort._impl (unsafeCast x.data) (f l)))
    | .const n us =>
      if us.any (·.isParam) then some (unsafeCast (Expr.const._impl (unsafeCast x.data) n (us.map f))) else none
    | _ => none

unsafe def forgeParamName : Level → Level
  | l@(.param n) => unsafeCast (Level.param._impl (unsafeCast l.data) (forgeName n))
  | l => l

/-- Wrong cached hashes on the names of the constants in `targets`. -/
unsafe def forgeConsts (targets : List Name) (e : Expr) : Expr :=
  e.replace fun x => match x with
    | .const n us =>
      if targets.contains n then some (unsafeCast (Expr.const._impl (unsafeCast x.data) (forgeName n) us)) else none
    | _ => none

/-- Every name, level and term through its ordinary constructor. Evidence only. -/
def freshName : Name → Name
  | .anonymous => .anonymous
  | .str p s => .str (freshName p) s
  | .num p n => .num (freshName p) n

def freshLevel : Level → Level
  | .zero => .zero
  | .succ a => .succ (freshLevel a)
  | .max a b => .max (freshLevel a) (freshLevel b)
  | .imax a b => .imax (freshLevel a) (freshLevel b)
  | .param n => .param (freshName n)
  | .mvar n => .mvar n

partial def fresh : Expr → Expr
  | .bvar i => .bvar i
  | .sort l => .sort (freshLevel l)
  | .const n us => .const (freshName n) (us.map freshLevel)
  | .app f a => .app (fresh f) (fresh a)
  | .lam n d b bi => .lam (freshName n) (fresh d) (fresh b) bi
  | .forallE n d b bi => .forallE (freshName n) (fresh d) (fresh b) bi
  | .letE n t v b nd => .letE (freshName n) (fresh t) (fresh v) (fresh b) nd
  | .lit l => .lit l
  | .mdata m a => .mdata m (fresh a)
  | .proj s i a => .proj (freshName s) i (fresh a)
  | e => e

/-- Constants and universe parameters in `e` whose cached hash is not that of their text. -/
partial def wrongNames (e : Expr) : List String :=
  let level : Level → List String
    | .param n => if n == freshName n then [] else [s!"level {n}"]
    | _ => []
  match e with
  | .sort l => level l
  | .const n us => (if n == freshName n then [] else [s!"const {n}"]) ++ us.flatMap level
  | .app f a => wrongNames f ++ wrongNames a
  | .lam _ d b _ | .forallE _ d b _ => wrongNames d ++ wrongNames b
  | .letE _ t v b _ => wrongNames t ++ wrongNames v ++ wrongNames b
  | .mdata _ a | .proj _ _ a => wrongNames a
  | _ => []

/-- The template states each false step as an axiom; this gives it the proof only forged words allow. -/
unsafe def forged (kind bit : String) (c : ConstantInfo) : ConstantInfo :=
  let forge : Expr → Expr := match bit with
    | "cleared" => forgeExpr
    | "level" => onParams forgeLevelBit
    | "levelname" => onParams forgeParamName
    | _ => id
  let thm (v : ConstantVal) (value : Expr) : ConstantInfo :=
    .thmInfo { toConstantVal := v, value, all := [v.name] }
  match c with
  | .defnInfo v => if kind == "def" && v.name == `Forge.P then .defnInfo { v with value := forge v.value } else c
  | .ctorInfo v =>
    if kind == "ctor" && v.name == `Forge.S.mk then
      match v.type with
      | .forallE n d b bi => .ctorInfo { v with type := .forallE n (forge d) b bi }
      | _ => c
    else c
  | .axiomInfo v =>
    let w := v.levelParams.map Level.param
    if v.name == `Forge.p01 then
      thm v.toConstantVal (mkApp2 (mkConst ``Eq.refl [1]) (.sort .zero) (mkConst `Forge.P [.zero]))
    else if v.name == `Forge.foo then
      thm v.toConstantVal (.lam `h (mkConst `Forge.Q w) (mkApp (mkConst `Forge.S.mk [.zero]) (.bvar 0)) .default)
    else if v.name == `Forge.out then
      thm v.toConstantVal (.lam `s (mkConst `Forge.S [.zero]) (.proj `Forge.S 0 (.bvar 0)) .default)
    else c
  | c => c

def attrExts : List Name :=
  [`Lean.Compiler.implementedByAttr, `Lean.externAttr, `Lean.regularInitAttr, `Lean.builtinInitAttr]

/-- What the new table rules look at, for the files `(name, path)`. Evidence only. -/
unsafe def audit (lib : System.FilePath) (files : List (String × String)) : IO Unit := do
  initSearchPath (← findSysroot) [lib]
  let base ← importModules #[{ module := `Init }, { module := `Std },
    { module := `LeanNative.Roadmap.Replace.Kernel }] {} (trustLevel := 1024)
  let mut seen : Std.HashSet Name := {}
  let mut repeated : Array Name := #[]
  let mut identity : Array String := #[]
  let mut constNames : Array String := #[]
  let mut isModule : Array String := #[]
  for (m, path) in files do
    let name := m.toName
    let bytes ← IO.FS.readBinFile path
    let mut stored : UInt64 := 0
    for i in [0:8] do stored := stored ||| ((bytes[80 + i]!).toUInt64 <<< (8 * i).toUInt64)
    unless stored == ((name.hash % 0x7f0000000000) &&& ~~~0xffff) do identity := identity.push m
    let (d, _) ← readModuleData path
    unless d.constNames == d.constants.map (·.name) do constNames := constNames.push m
    if d.isModule then isModule := isModule.push m
    for c in d.constants do
      if seen.contains c.name || (base.find? c.name).isSome then repeated := repeated.push c.name
      seen := seen.insert c.name
  IO.println s!"identity={identity.toList} constNames={constNames.toList} isModule={isModule.toList}"
  IO.println s!"repeated={repeated.toList}"

/-- What `root` reaches through types, values and inductive blocks, importing without initializers. -/
unsafe def walk (paths : List System.FilePath) (root target : Name) : IO Unit := do
  initSearchPath (← findSysroot) paths
  let env ← importModules #[{ module := `Thm }] {} (trustLevel := 1024)
  let mut todo := [root]
  let mut seen : NameSet := {}
  let mut axioms : Array Name := #[]
  while !todo.isEmpty do
    let n := todo.head!
    todo := todo.tail!
    if seen.contains n then continue
    seen := seen.insert n
    if let some c := env.find? n then
      if c matches .axiomInfo _ then axioms := axioms.push n
      let more := match c with
        | .inductInfo v => v.ctors
        | .ctorInfo v => [v.induct]
        | .recInfo v => v.all
        | _ => []
      todo := more ++ c.type.getUsedConstants.toList
        ++ ((c.value? true).map (·.getUsedConstants.toList)).getD [] ++ todo
  IO.println s!"reached={seen.contains target}"
  IO.println s!"axioms={axioms.toList}"

def pairs : List String → List (String × String)
  | a :: b :: r => (a, b) :: pairs r
  | _ => []

/-- `gone` plus every definition or theorem that uses one of them. -/
partial def dependents (cs : Array ConstantInfo) (gone : NameSet) : NameSet :=
  let more := cs.foldl (init := gone) fun g c =>
    match c with
    | .inductInfo _ | .ctorInfo _ | .recInfo _ => g
    | c =>
      let used := c.type.getUsedConstants ++ ((c.value? true).map (·.getUsedConstants)).getD #[]
      if used.any g.contains then g.insert c.name else g
  if more.toList.length == gone.toList.length then gone else dependents cs more

/-- The recursors the kernel makes for the inductive blocks of `cs`, added to `Init`. Evidence only. -/
unsafe def recursors (cs : Array ConstantInfo) : IO Unit := do
  initSearchPath (← findSysroot)
  let base ← importModules #[{ module := `Init }] {}
  for c in cs do
    let .inductInfo v := c | continue
    unless v.name == v.all.head! do continue
    let types ← v.all.mapM fun n => do
      let some (.inductInfo t) := cs.find? (·.name == n) | throw (IO.userError s!"no type {n}")
      let ctors ← t.ctors.mapM fun k => do
        let some x := cs.find? (·.name == k) | throw (IO.userError s!"no constructor {k}")
        pure { name := k, type := x.type : Constructor }
      pure { name := n, type := t.type, ctors : InductiveType }
    let .ok env := base.toKernelEnv.addDeclCore 0 0 (.inductDecl v.levelParams v.numParams types false) none
      | throw (IO.userError s!"the kernel rejects the block of {v.name}")
    let nested := (List.range v.numNested).map fun i => v.name.str s!"rec_{i + 1}"
    let made := v.all.map (·.str "rec") ++ nested
    unless made.all (env.find? · matches some (.recInfo _)) do throw (IO.userError s!"not all made: {made}")
    let lacking := made.filter fun n => !cs.any (·.name == n)
    IO.println s!"block={v.all} nested={v.numNested} lacking={lacking}"

def cut (s : String) (a b : Nat) : Substring.Raw := ⟨s, ⟨a⟩, ⟨b⟩⟩

/-- Syntax for `syn:<carrier>:<variant>`. Variants of one base differ in one field, which `==` does not see. -/
def mdSyntax (carrier variant : String) : Option Syntax := do
  let synth (p e : Nat) (canonical : Bool) := SourceInfo.synthetic ⟨p⟩ ⟨e⟩ canonical
  let orig (lead : String) (p : Nat) (trail : String) (e : Nat) :=
    SourceInfo.original (cut lead 0 1) ⟨p⟩ (cut trail 0 1) ⟨e⟩
  let (info, raw) ← match variant with
    | "synth" => some (synth 1 2 false, cut "x" 0 1)
    | "synth_pos" => some (synth 0 2 false, cut "x" 0 1)
    | "synth_end" => some (synth 1 3 false, cut "x" 0 1)
    | "synth_canonical" => some (synth 1 2 true, cut "x" 0 1)
    | "orig" => some (orig " " 1 " " 2, cut "x" 0 1)
    | "orig_leading" => some (orig "\n" 1 " " 2, cut "x" 0 1)
    | "orig_pos" => some (orig " " 0 " " 2, cut "x" 0 1)
    | "orig_trailing" => some (orig " " 1 "\n" 2, cut "x" 0 1)
    | "orig_end" => some (orig " " 1 " " 3, cut "x" 0 1)
    -- The raw text of an identifier: the same letters every time.
    | "raw" => some (.none, cut "x x" 0 1)
    | "raw_string" => some (.none, cut "x y" 0 1)
    | "raw_place" => some (.none, cut "x x" 2 3)
    | _ => none
  match carrier with
  | "node" => some (.node info `k #[.atom .none "x"])
  | "atom" => some (.atom info "x")
  | "ident" => some (.ident info raw `x [])
  | _ => none

/-- The metadata a planted node gets, by label. -/
def mdValue (label : String) : Option MData :=
  if let ["syn", carrier, variant] := label.splitOn ":" then
    (mdSyntax carrier variant).map fun s => ⟨[(`key, .ofSyntax s)]⟩
  else match label with
  | "nat1" => some ⟨[(`key, .ofNat 1)]⟩
  | "nat2" => some ⟨[(`key, .ofNat 2)]⟩
  | "name1" => some ⟨[(`key, .ofName `a)]⟩
  | "name2" => some ⟨[(`key, .ofName `b)]⟩
  | "str1" => some ⟨[(`key, .ofString "a")]⟩
  | "str2" => some ⟨[(`key, .ofString "b")]⟩
  | "syn1" => some ⟨[(`key, .ofSyntax (mkAtom "a"))]⟩
  | "syn2" => some ⟨[(`key, .ofSyntax (mkAtom "b"))]⟩
  | "false" => some ⟨[(`noindex, .ofBool false)]⟩
  | "otherkey" => some ⟨[(`kez, .ofNat 1)]⟩
  | "extra" => some ⟨[(`key, .ofNat 1), (`more, .ofNat 2)]⟩
  | _ => none

/-- Gives every metadata node in the term the content `m`; nothing else changes. -/
partial def remap (m : MData) : Expr → Expr
  | .mdata _ a => .mdata m (remap m a)
  | .app f a => .app (remap m f) (remap m a)
  | .lam n d b bi => .lam n (remap m d) (remap m b) bi
  | .forallE n d b bi => .forallE n (remap m d) (remap m b) bi
  | .letE n t v b nd => .letE n (remap m t) (remap m v) (remap m b) nd
  | .proj s i a => .proj s i (remap m a)
  | e => e

/-- `part`: everywhere, in recursor types only, or in recursor rules only. -/
def meta' (part : String) (m : MData) (c : ConstantInfo) : ConstantInfo :=
  let f := remap m
  let v' (v : ConstantVal) : ConstantVal := { v with type := f v.type }
  let rules (rs : List RecursorRule) := rs.map fun r => { r with rhs := f r.rhs }
  match part, c with
  | "rec", .recInfo v => .recInfo { v with toConstantVal := v' v.toConstantVal }
  | "rules", .recInfo v => .recInfo { v with rules := rules v.rules }
  | "all", .recInfo v => .recInfo { v with toConstantVal := v' v.toConstantVal, rules := rules v.rules }
  | "all", .inductInfo v => .inductInfo { v with toConstantVal := v' v.toConstantVal }
  | "all", .ctorInfo v => .ctorInfo { v with toConstantVal := v' v.toConstantVal }
  | "all", .defnInfo v => .defnInfo { v with toConstantVal := v' v.toConstantVal, value := f v.value }
  | "all", .thmInfo v => .thmInfo { v with toConstantVal := v' v.toConstantVal, value := f v.value }
  | _, c => c

def showCut (s : Substring.Raw) : String := s!"[{repr s.str} {s.startPos.byteIdx} {s.stopPos.byteIdx}]"

def showInfo : SourceInfo → String
  | .original l p t e => s!"original({showCut l} {p.byteIdx} {showCut t} {e.byteIdx})"
  | .synthetic p e c => s!"synthetic({p.byteIdx} {e.byteIdx} {c})"
  | .none => "none"

/-- Every stored field of a piece of syntax; `repr` leaves out where a substring is cut. -/
partial def showSyntax : Syntax → String
  | .missing => "missing"
  | .node i k args => s!"node({showInfo i} {k} {args.toList.map showSyntax})"
  | .atom i v => s!"atom({showInfo i} {repr v})"
  | .ident i r v p => s!"ident({showInfo i} {showCut r} {v} {reprStr p})"

partial def syntaxIn : Expr → List String
  | .mdata m a => m.entries.filterMap (fun (k, v) => match v with
      | .ofSyntax s => some s!"{k}={showSyntax s}"
      | _ => none) ++ syntaxIn a
  | .app f a => syntaxIn f ++ syntaxIn a
  | .lam _ d b _ | .forallE _ d b _ => syntaxIn d ++ syntaxIn b
  | .letE _ t v b _ => syntaxIn t ++ syntaxIn v ++ syntaxIn b
  | .proj _ _ a => syntaxIn a
  | _ => []

/-- One line with everything stored about a constant, metadata content included. Evidence only. -/
def dumpLine (c : ConstantInfo) : String :=
  let one (s : String) := " ".intercalate ((s.splitOn "\n").map (·.trimAscii.toString))
  let body := match c with
    | .defnInfo v => s!"def safety={repr v.safety} {reprStr v.value}"
    | .thmInfo v => s!"thm {reprStr v.value}"
    | .opaqueInfo v => s!"opaque unsafe={v.isUnsafe} {reprStr v.value}"
    | .axiomInfo v => s!"axiom unsafe={v.isUnsafe}"
    | .inductInfo v => s!"induct unsafe={v.isUnsafe} all={v.all} ctors={v.ctors} nested={v.numNested}"
    | .ctorInfo v => s!"ctor unsafe={v.isUnsafe} of={v.induct}"
    | .recInfo v => s!"rec unsafe={v.isUnsafe} all={v.all} " ++
        " ".intercalate (v.rules.map fun (r : RecursorRule) => s!"{r.ctor}/{r.nfields}: {reprStr r.rhs}")
    | .quotInfo _ => "quot"
  let rest := match c with
    | .recInfo v => v.rules.flatMap fun (r : RecursorRule) => syntaxIn r.rhs
    | c => ((c.value? true).map syntaxIn).getD []
  let inType := syntaxIn c.type
  let syn := if inType.isEmpty && rest.isEmpty then "" else s!" §type {inType} §rest {rest}"
  one s!"{c.name}\t{c.levelParams}\t{reprStr c.type}\t{body}{syn}"

/-- Recursors of `cs` that are not, to the last metadata entry, the kernel's. With `parts`, constructors too, and the
block is made unsafe if its type is stored so. Evidence only. -/
unsafe def unlikeKernel (cs : Array ConstantInfo) (parts : Bool := false) : IO Unit := do
  initSearchPath (← findSysroot)
  let base ← importModules #[{ module := `Init }] {}
  let mut differ : Array Name := #[]
  for c in cs do
    let .inductInfo v := c | continue
    unless v.name == v.all.head! do continue
    let types ← v.all.mapM fun n => do
      let some (.inductInfo t) := cs.find? (·.name == n) | throw (IO.userError s!"no type {n}")
      let ctors ← t.ctors.mapM fun k => do
        let some x := cs.find? (·.name == k) | throw (IO.userError s!"no constructor {k}")
        pure { name := k, type := x.type : Constructor }
      pure { name := n, type := t.type, ctors : InductiveType }
    let .ok env := base.toKernelEnv.addDeclCore 0 0 (.inductDecl v.levelParams v.numParams types (parts && v.isUnsafe)) none
      | throw (IO.userError s!"the kernel rejects the block of {v.name}")
    for r in cs do
      match r with
      | .recInfo x => unless x.all == v.all do continue
      | .ctorInfo x => unless parts && v.all.contains x.induct do continue
      | _ => continue
      let some made := env.find? r.name | throw (IO.userError s!"the kernel makes no {r.name}")
      unless dumpLine made == dumpLine r do differ := differ.push r.name
  IO.println s!"differ={differ.toList}"

def swapConst (a b : Name) (e : Expr) : Expr :=
  e.replace fun x => if x.isConstOf a then some (mkConst b) else none

unsafe def main (args : List String) : IO UInt32 := do
  if let "audit" :: lib :: files := args then
    audit lib (pairs files)
    return 0
  if let ["walk", stage, lib, root, target] := args then
    walk [stage, lib] root.toName target.toName
    return 0
  -- `mod`: the name the result is saved under, which the file records.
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
    | ["resave"] => pure d
    -- The saved per-declaration axiom lists still name the template's axioms, so they go too.
    | ["forge", kind, bit] => pure { d with
        constants := d.constants.map (forged kind bit)
        entries := d.entries.filter fun (ext, _) => !ext.toString.endsWith "exportedAxiomsExt" }
    -- A second copy of `a` under the name `b`; with `b` = `a` the module holds one constant twice.
    | ["twice", a, b] =>
        let some c := d.constants.find? (·.name == a.toName) | return 2
        let copy ← match c with
          | .defnInfo v => pure <| ConstantInfo.defnInfo { v with name := b.toName, all := [b.toName] }
          | .thmInfo v => pure <| .thmInfo { v with name := b.toName, all := [b.toName] }
          | _ => return 2
        let cs := d.constants.push copy
        pure { d with constants := cs, constNames := cs.map (·.name) }
    | ["bogus", a, b] =>
        let cs := d.constants.map fun c => match c with
          | .thmInfo v => if v.name == a.toName then
              .thmInfo { v with name := b.toName, all := [b.toName], value := mkConst ``True.intro } else c
          | c => c
        pure { d with constants := cs, constNames := cs.map (·.name) }
    | ["constnames", "other"] => pure { d with constNames := d.constNames.map (·.appendAfter "_other") }
    | ["constnames", "shorter"] => pure { d with constNames := d.constNames.pop }
    | ["ismodule"] => pure { d with isModule := true }
    -- Removes what uses the recursor `r`, and with `drop` also `r`: the two results differ in `r` alone.
    | ["cut", r, mode] =>
        unless d.constants.any (fun c => c.name == r.toName &&
          (c matches .recInfo _ || c matches .ctorInfo _ || c matches .inductInfo _)) do return 2
        let gone := dependents d.constants (NameSet.empty.insert r.toName)
        let cs := d.constants.filter fun c => !gone.contains c.name || (mode != "drop" && c.name == r.toName)
        pure { d with constants := cs, constNames := cs.map (·.name) }
    | ["recursors"] => recursors d.constants; return 0
    -- Appends the named constants of the file `donor`, as they are there.
    | "adopt" :: donor :: names =>
        let (o, _) ← readModuleData donor
        let add := o.constants.filter fun c => (names.map (·.toName)).contains c.name
        unless add.size == names.length do return 2
        let cs := d.constants ++ add
        pure { d with constants := cs, constNames := cs.map (·.name) }
    -- Sets the stored `isUnsafe` flag of a type, constructor or recursor.
    | ["unsafe", a, b] =>
        let flag := b == "true"
        unless d.constants.any (fun c => c.name == a.toName &&
          (c matches .recInfo _ || c matches .ctorInfo _ || c matches .inductInfo _)) do return 2
        let cs := d.constants.map fun c => if c.name != a.toName then c else match c with
          | .inductInfo v => .inductInfo { v with isUnsafe := flag }
          | .ctorInfo v => .ctorInfo { v with isUnsafe := flag }
          | .recInfo v => .recInfo { v with isUnsafe := flag }
          | c => c
        pure { d with constants := cs }
    | ["meta", part, label] =>
        let some m := mdValue label | return 2
        pure { d with constants := d.constants.map (meta' part m) }
    | ["dump"] => d.constants.forM (fun c => IO.println (dumpLine c)); return 0
    | ["unlikekernel"] => unlikeKernel d.constants; return 0
    | ["unlikekernelparts"] => unlikeKernel d.constants true; return 0
    | ["forgename", target] =>
        pure { d with entries := d.entries.map fun (ext, es) =>
          if !attrExts.contains ext then (ext, es) else
          (ext, es.map fun e =>
            let (n, x) := (unsafeCast e : Name × Nat)
            if n == target.toName then unsafeCast (forgeName n, x) else e) }
    -- The attribute entry of `a` now names `b`, as no attribute command allows for an imported `b`.
    | ["retarget", a, b] =>
        pure { d with entries := d.entries.map fun (ext, es) =>
          if !attrExts.contains ext then (ext, es) else
          (ext, es.map fun e =>
            let (n, x) := (unsafeCast e : Name × Nat)
            if n == a.toName then unsafeCast (b.toName, x) else e) }
    | "forgeconsts" :: targets => pure (onExprs (forgeConsts (targets.map (·.toName))))
    | ["fresh"] => pure (onExprs fresh)
    -- The rest is evidence only (`dst` unused).
    | ["wrongnames"] =>
        let found := d.constants.toList.flatMap fun c =>
          wrongNames c.type ++ (match c.value? true with | some v => wrongNames v | none => [])
        IO.println s!"wrong {found.eraseDups}"
        return 0
    | ["entry", target] =>
        for (ext, es) in d.entries do
          if attrExts.contains ext then
            for e in es do
              let n := (unsafeCast e : Name × Nat).1
              if n.toString == target then IO.println s!"{ext}: {n}, equal={n == target.toName}"
        return 0
    | ["recheck", n] =>
        initSearchPath (← findSysroot)
        let base ← importModules #[{ module := `Init }] {}
        let some (.thmInfo v) := d.constants.find? (·.name == n.toName) | IO.println "absent"; return 1
        let decl := Declaration.thmDecl { v with name := `recheck, all := [`recheck] }
        match base.toKernelEnv.addDeclCore 0 0 decl none with
        | .ok _ => IO.println "kernel accepts"
        | .error _ => IO.println "kernel rejects"
        return 0
    -- Is `t` an `Eq` of `fn` with `K.denote k`, and is `k` raw?: is `t` an `Eq` of `fn` with `K.denote k`, and is `k` raw?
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
