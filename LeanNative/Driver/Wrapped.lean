import LeanNative.Driver.RuleEngine
import LeanNative.Roadmap.Loop.WrapViewDesc
import LeanNative.Roadmap.Loop.SieveK
import LeanNative.Roadmap.Loop.OwnDesc
import LeanNative.Roadmap.Loop.CheckDesc
import LeanNative.Roadmap.Loop.Consume
import LeanNative.Roadmap.Loop.MatmulDesc
import LeanNative.Roadmap.Loop.CompactDesc
import LeanNative.Backend.ExtAttrs
import LeanNative.Backend.ParLLVMCheck
import LeanNative.Roadmap.Loop.SSA
import LeanNative.Roadmap.Loop.WrapUserPar
import LeanNative.Roadmap.Loop.MatmulParDesc
import LeanNative.Roadmap.Loop.WalshPar
import LeanNative.Roadmap.Loop.LifeParDesc

/-!
# Kernels whose wrapper is proved

* `proved?` finds the kernels that have a theorem about the wrapper `wrap d` (`Roadmap/Loop/WrapUser.lean`,
  `WrapUserMatmul.lean`).
* `wrapper?` builds this wrapper (for a record: the two functions of `WrapViewDesc.lean`, for an owned object that is
  reused: those of `OwnDesc.lean`, for `matmul`: those of `MatmulDesc.lean`) for one function and makes the checks that are possible before linking.
* `certify` proves with the kernel of Lean that the user's function computes what the emitted function returns.

The matcher in `Algorithm.lean` only proposes. The environment of the user is not changed.
-/

namespace LeanNative.Wrapped

open Lean LeanNative.Backend.LLVMAst LeanNative.Driver
open LeanNative.Loop (K Threaded Desc View Owned Checked walshDesc queensDesc intsDesc sumDesc histDesc gridChecked searchView walshKernel ssaCheck)

/-- What stands for the user's function. -/
inductive Shape where
  /-- `wrap d` -/
  | plain (d : Desc)
  /-- `wrapView v`, which calls `wrap v.inner` -/
  | record (v : View)
  /-- `wrapOwn v`, which calls the kernel `k` in place, or `wrap v.inner` for a shared object -/
  | inPlace (v : Owned) (k : K)
  /-- `v.front`, which calls the kernel `c` to read the input and then `wrap v.inner` -/
  | checked (v : Checked) (c : K)
  /-- As `checked`, but `v.midFn` calls the kernel `k` in place if the caller's reference to the array is the only one -/
  | consuming (v : Loop.CheckedOwn) (k c : K)
  /-- `matmulFns`: `name` takes the `Nat` apart, `word` is the wrapper, `back` makes the `Nat` again for `old` -/
  | product (name word back old : String)
  /-- `wrap d` around the stage `s`, which runs its rounds on `W` threads or calls the kernel -/
  | staged (d : Desc) (s : Threaded) (W : Nat)
  /-- As `product`, with the stage `matmulS` on `W` threads in the place of the kernel -/
  | productPar (name word back old : String) (W : Nat)
  /-- As `checked`, with the stage `s` on `W` threads in the place of the kernel -/
  | checkedPar (v : Checked) (c : K) (s : Threaded) (W : Nat)
  /-- As `consuming`; the kernel `k` works in place only where the stage does not use threads -/
  | consumingPar (v : Loop.CheckedOwn) (k c : K) (s : Threaded) (W : Nat)

/-- The new functions. The last one has the name that Lean code calls. -/
def Shape.fns : Shape → List LLVMFn
  | .plain d => [Loop.wrap d]
  | .record v => [Loop.wrap v.inner, Loop.wrapView v]
  | .inPlace v _ => [Loop.wrap v.inner, Loop.wrapOwn v]
  | .checked v _ => v.fns
  | .consuming v _ _ => v.fns
  | .product name word back old => Loop.E3.matmulFns name word back old
  | .staged d s W => (s.fns W).filter (·.name != s.whole.name) ++ [Loop.wrap (d.staged s)]
  | .productPar name word back old W => Loop.E3.matmulFnsPar name word back old W
  | .checkedPar v _ s W => (s.fns W).filter (·.name != s.whole.name) ++ (v.staged s).fns
  | .consumingPar v _ _ s W => (s.fns W).filter (·.name != s.whole.name) ++ (v.staged s W).fns

/-- The stage and the number of threads. -/
def Shape.threads? : Shape → Option (Threaded × Nat)
  | .staged _ s W => some (s, W)
  | .productPar _ _ _ _ W => some (Loop.E3.matmulS, W)
  | .checkedPar _ _ s W | .consumingPar _ _ _ s W => some (s, W)
  | _ => none

/-- The names of the wrapper are not those of a stage, and the module has none of the stage's functions. -/
def stageFresh (s : Threaded) (W : Nat) (mine : List String) (M : LLVMModule) : Bool :=
  !(s.fns W).any fun f => mine.contains f.name || (f.name != s.whole.name && (Loop.fnOf M f.name).isSome)

def productFresh (name word back old : String) (M : LLVMModule) : Bool :=
  (Loop.E3.matmulDesc word back).fresh M && !Loop.wrapTaken.contains name && !Loop.reserved.contains old &&
  [name, word, back, old].Nodup && M.fns.all fun f => ![name, old].contains f.name

/-- The names are free. -/
def Shape.fresh : Shape → LLVMModule → Bool
  | .plain d => d.fresh
  | .record v => v.fresh
  | .inPlace v _ => v.fresh
  | .checked v _ => v.fresh
  | .consuming v _ _ => v.fresh
  | .product name word back old => productFresh name word back old
  | .staged d s W => fun M => (d.staged s).fresh M && stageFresh s W [d.name, d.old] M
  | .productPar name word back old W => fun M => productFresh name word back old M &&
      stageFresh Loop.E3.matmulS W [name, word, back, old] M
  | .checkedPar v _ s W => fun M => (v.staged s).fresh M && stageFresh s W [v.name, v.inner.name, v.inner.old, v.old] M
  | .consumingPar v _ _ s W => fun M => (v.staged s W).fresh M &&
      stageFresh s W [v.base.name, v.mid, v.base.inner.name, v.base.inner.old, v.base.old] M

/-- The check of the finished module, which is a premise of the theorems. -/
def Shape.placed : Shape → K → LLVMModule → Bool
  | .plain d => d.placed
  | .record v => v.placed
  | .inPlace v k => (v.placed · k)
  | .checked v c => (v.placed · c)
  | .consuming v k c => (v.placed · k c)
  | .product name word back old => fun _ => Loop.E3.matmulPlaced name word back old
  | .staged d s W => fun k M => Loop.lower k == Loop.lower s.whole && d.stagePlaced s W M
  | .productPar name word back old W => fun k M => Loop.lower k == Loop.lower Loop.E3.matmulK &&
      Loop.E3.matmulPlacedPar name word back old W M
  | .checkedPar v c s W => fun k M => Loop.lower k == Loop.lower s.whole && v.stagePlaced s W c M
  | .consumingPar v k' c s W => fun k M => Loop.lower k == Loop.lower s.whole && v.stagePlaced s W k' c M

/-- `wrap v.inner` names this function in a branch that is never taken. -/
def externs : List LLVMExtern := [⟨"abort", .ptr 0, [.ptr 0, .ptr 0], none, []⟩]

/-- The version of a kernel for threads. -/
structure Parallel where
  stage : Threaded
  /-- When threads are used, for the receipt. -/
  pays : Nat → String
  library : Name := `LeanNative.Roadmap.Loop.WrapUserPar
  lib : Name
  statement : Name

structure Proved where
  kernel : K
  /-- A second program for the same function. -/
  more : List K := []
  /-- The functions, from the names of the wrapper and of the original function, whether the last argument is owned,
  a source of free names for more functions, and how the target returns 8 bits. -/
  shape : String → String → Bool → (String → String) → Option ParamAttr → Except String Shape
  /-- What the theorem asks of the parameters, given which of them are borrowed. -/
  borrowed : List Bool → Bool := fun _ => true
  /-- The module with `lib` and `statement`. -/
  library : Name := `LeanNative.Roadmap.Loop.WrapUser
  /-- `f = <library function> → ∀ name, <statement> f name` -/
  lib : Name
  statement : Name
  /-- The argument is a structure with two arrays and a proof; `lib` and `statement` take its projections. -/
  projections : Bool := false
  /-- Closed arguments that `lib` and `statement` take first, and proofs that only `lib` takes after them. -/
  args : Array Expr := #[]
  proofs : Array Expr := #[]
  /-- Functions of the toolchain that write a message for an argument out of range, and the library function for
  which a theorem says that this does not happen where the kernel runs. The user's function must then have the same
  text (`sameText`). -/
  silent : List Name := []
  text : Name := .anonymous
  parallel : Option Parallel := none

def Proved.kernels (q : Proved) : List K := q.kernel :: q.more

/-- The second function of a wrapper. -/
def innerName (new : String → String) (name : String) : String := new ("k1_inner_" ++ name)

def table : List Proved := [
  { kernel := CrcFold.longKernel, shape := fun name old owned _ _ => .ok (.plain (Loop.crcDesc name old owned))
    lib := `LeanNative.Loop.user_crc, statement := `LeanNative.Loop.ComputesCRC },
  { kernel := walshKernel, shape := fun name old owned _ _ => .ok (.plain (walshDesc name old owned))
    lib := `LeanNative.Loop.user_walsh, statement := `LeanNative.Loop.ComputesWords
    parallel := some {
      stage := Loop.WalshP.walshS
      pays := fun W => s!"{Loop.WalshP.walshPays W / 8} <= elements <= 2^24"
      library := `LeanNative.Roadmap.Loop.WrapUserWalshPar
      lib := `LeanNative.Loop.user_walsh_par, statement := `LeanNative.Loop.ComputesWordsPar } },
  { kernel := KRules.placements 1 1, shape := fun name old _ _ _ => .ok (.plain (queensDesc name old))
    lib := `LeanNative.Loop.user_queens, statement := `LeanNative.Loop.ComputesCount },
  { kernel := Loop.MaxSub.maxlanesK, shape := fun name old owned _ _ => .ok (.plain (intsDesc name old owned))
    lib := `LeanNative.Loop.user_ints, statement := `LeanNative.Loop.ComputesInts
    parallel := some {
      stage := Loop.MaxSub.maxsubS
      pays := fun W => s!"elements >= {Loop.MaxSub.payFrom W}"
      lib := `LeanNative.Loop.user_ints_par, statement := `LeanNative.Loop.ComputesIntsPar } },
  { kernel := Loop.Divisor.sieveK, shape := fun name old _ _ _ => .ok (.plain (sumDesc name old))
    lib := `LeanNative.Loop.user_sieve, statement := `LeanNative.Loop.ComputesSieved
    parallel := some {
      stage := Loop.Divisor.divisorS
      pays := fun W => s!"root of the odd part >= {Loop.Divisor.payFrom W}"
      lib := `LeanNative.Loop.user_sum_par, statement := `LeanNative.Loop.ComputesWordPar } },
  { kernel := Loop.lowerBoundInto
    shape := fun name old owned new _ =>
      if owned then .ok (.record (searchView name old (innerName new name))) else .error "borrowed record"
    lib := `LeanNative.Loop.user_lowerBounds
    statement := `LeanNative.Loop.ComputesRecord
    projections := true },
  { kernel := Loop.streamInto Loop.chachaS
    more := [Loop.streamOwn Loop.chachaS]
    shape := fun name old owned new ext =>
      if owned then .ok (.inPlace (Loop.streamOwned name old (innerName new name) ext) (Loop.streamOwn Loop.chachaS))
      else .error "borrowed message"
    lib := `LeanNative.Loop.user_chacha20
    statement := `LeanNative.Loop.ComputesStream
    -- `ChaCha.chacha20_reads`
    silent := [``ByteArray.get!]
    text := `ChaCha.chacha20 },
  { kernel := Loop.Hist.hist, shape := fun name old owned _ _ => .ok (.plain (histDesc name old owned))
    lib := `LeanNative.Loop.user_histogram, statement := `LeanNative.Loop.ComputesBytes
    parallel := some {
      stage := Loop.Hist.histS
      pays := fun W => s!"bytes >= {Loop.Hist.payFrom W}"
      lib := `LeanNative.Loop.user_histogram_par, statement := `LeanNative.Loop.ComputesBytesPar } },
  { kernel := Life.bands
    more := [KRules.binary, Loop.gridOwn]
    shape := fun name old owned new ext => .ok <|
      if owned then .consuming (Loop.gridCheckedOwn name old (innerName new name) (new ("k2_mid_" ++ name)) ext) Loop.gridOwn KRules.binary
      else .checked (gridChecked name old (innerName new name) owned) KRules.binary
    lib := `LeanNative.Loop.user_grid_both
    statement := `LeanNative.Loop.ComputesGridBoth
    -- `Grid.life_reads`
    silent := [``ByteArray.get!]
    text := `LeanNative.Loop.Grid.life
    parallel := some {
      stage := Life.slabStage
      pays := fun W => if Life.slabSides W == [] then "never" else s!"n in {Life.slabSides W}"
      library := `LeanNative.Roadmap.Loop.WrapUserLifePar
      lib := `LeanNative.Loop.user_grid_both_par, statement := `LeanNative.Loop.ComputesGridBothPar } },
  { kernel := Loop.E3.matmulK
    shape := fun name old _ new _ => .ok (.product name (new (name ++ "__word")) (new (name ++ "__back")) old)
    -- the kernel path does not release the arrays
    borrowed := fun bs => bs.length == 3 && (bs.drop 1).all id
    library := `LeanNative.Roadmap.Loop.WrapUserMatmul
    lib := `LeanNative.Loop.E3.user_matmul
    statement := `LeanNative.Loop.E3.ComputesProduct
    -- `matmul_quiet`
    silent := [``GetElem?.getElem!]
    text := `LeanNative.Loop.E3.matmul
    parallel := some {
      stage := Loop.E3.matmulS
      pays := fun W => s!"n > {Loop.E3.matmulPays W}, n % 128 = 0"
      library := `LeanNative.Roadmap.Loop.WrapUserMatmulPar
      lib := `LeanNative.Loop.E3.user_matmul_par, statement := `LeanNative.Loop.E3.ComputesProductPar } }]

/-- A filter of packed numbers with the test `p`. The two proofs are evaluations: the constants in the test are good, and
the kernel passes its check. -/
def filterEntry (kernel : String) (p : Loop.Compact.Pred) : Proved :=
  let yes := mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Bool) (mkConst ``true)
  { kernel := Loop.Compact.compactK kernel p
    shape := fun name old owned _ _ => .ok (.plain (Loop.Compact.compactDesc kernel name old owned))
    library := `LeanNative.Roadmap.Loop.WrapCompact
    lib := `LeanNative.Loop.user_compact
    statement := `LeanNative.Loop.ComputesKept
    args := #[FilterKernel.exprOf p, mkStrLit kernel]
    proofs := #[yes, yes] }

/-- The plan for filter number `i`. -/
def filterPlan (i : Nat) (p : Loop.Compact.Pred) : KRules.Plan :=
  { abi := .scan, kernel := Loop.Compact.compactK s!"v4_compact_{i}" p, filter := some p }

/-- Plans with the same code as a proved kernel. A kernel that reads the input first must belong to the entry. -/
def proved? (p : KRules.Plan) : Option Proved :=
  if let some t := p.filter then some (filterEntry p.kernel.name t) else
  table.find? fun q => Loop.lower q.kernel == Loop.lower p.kernel &&
    p.checkInput.all fun c => q.more.any (Loop.lower · == Loop.lower c)

def isProved (p : KRules.Plan) : Bool := (proved? p).isSome

/-- The entry for the theorem about threads. -/
def Proved.threads? (q : Proved) : Option Proved := q.parallel.map fun p =>
  { q with library := p.library, lib := p.lib, statement := p.statement }

/-- The wrapper for `fn`, or the reason why there is none. `M` is the module without `fn`, `new` makes
names that are not in it, `bs` says which parameters are borrowed. -/
def wrapper? (q : Proved) (fn : LLVMFn) (old : String) (owned : Bool) (bs : List Bool) (new : String → String)
    (arch : LeanNative.IR.TargetArch) (M : LLVMModule) (workers : Nat := 1) : Except String Shape := do
  let d ← q.shape fn.name old owned new (if Backend.ExtAttrs.extendsNarrowArgs arch then some .zeroext else none)
  let d := match d, q.parallel with
    | .plain d, some p => if workers > 1 then .staged d p.stage workers else .plain d
    | .product name word back old, some _ => if workers > 1 then .productPar name word back old workers else d
    | .checked v c, some p => if workers > 1 then .checkedPar v c p.stage workers else d
    | .consuming v k c, some p => if workers > 1 then .consumingPar v k c p.stage workers else d
    | _, _ => d
  let w := d.fns.getLast!
  unless w.params.map (·.ty) == fn.params.map (·.ty) && w.retTy == fn.retTy && w.cc == fn.cc &&
      w.retExtAttr == fn.retExtAttr do throw "signature"
  unless q.borrowed bs do throw "owned parameter"
  unless q.kernels.all fun k => (Loop.fnOf M k.name).all (· == Loop.lower k) do throw "kernel name taken"
  unless d.fresh M do throw "Desc.fresh"
  unless d.fns.all ssaCheck do throw "ssaCheck"
  return d

/-- Only the functions of the stages name the thread functions, and only the functions of one stage name each other;
the others may name a stage and its sequential kernel. `Threads` speaks about the thread functions,
`Threaded.placed` about the text of these functions. -/
def soleThreads (M : LLVMModule) (stages : List (Threaded × Nat)) : Bool :=
  let quiet (mine : List LLVMFn) (hidden : List String) :=
    M.fns.all (fun f => mine.contains f || (ThreadRules.fnSyms f).all (!hidden.contains ·)) &&
    M.globals.all fun g => (g.init.toList.flatMap ThreadRules.opSyms).all (!hidden.contains ·)
  M.triple == LeanNative.IR.TargetArch.x86_64.triple && ThreadRules.threadExterns.all (M.externs.contains ·) &&
  quiet (stages.flatMap fun (s, W) => s.fns W) ["pthread_create", "pthread_join"] &&
  stages.all fun (s, W) => quiet (s.fns W) (((s.fns W).map (·.name)).filter fun n => n != s.name && n != s.whole.name)

/-! ## The user's function -/

/-- The modules with the theorems. -/
def libraries : List Name :=
  (`LeanNative.Roadmap.Loop.WrapCompact ::
    table.flatMap fun q => q.library :: (q.parallel.map (·.library)).toList).eraseDups

/-- The driver is `.lake/build/bin/lean-native`; this is `.lake/build`. -/
def buildDir : IO System.FilePath := return ((← IO.appPath).parent.bind (·.parent)).getD "."

/-- Our library and the one package it uses. -/
def libraryDirs (build : System.FilePath) : List System.FilePath :=
  [build / "lib" / "lean", build / ".." / "packages" / "lean-sys" / ".lake" / "build" / "lib" / "lean"]

/-- The driver imports one of `libraries` when it runs, so building the driver does not build it. If a module of it is
missing, no program can be checked: this is an error of the installation, not a reason to keep the original
function. -/
def requireLibrary (libraries : List Name := libraries) : IO Unit := do
  let dirs := libraryDirs (← buildDir)
  let mut todo := libraries
  let mut seen : NameSet := {}
  while true do
    let m :: rest := todo | break
    todo := rest
    if seen.contains m then continue
    seen := seen.insert m
    -- the toolchain has its own modules
    if [`Init, `Std, `Lean, `Lake].contains m.getRoot then continue
    let files := dirs.map (modToFilePath · m "olean")
    let some file ← files.findM? (·.pathExists) |
      throw <| IO.userError s!"[lean-native] LEAN_NATIVE_E2=1 needs the proof library, and {m} is not built \
        ({files.head!} is missing). Run: lake build lean-native {" ".intercalate (libraries.map toString)}"
    let (data, _) ← readModuleData file
    todo := (data.imports.map (·.module)).toList ++ todo

/-- The axioms below `n`. -/
def axiomsOf (env : Kernel.Environment) (n : Name) : Except String (List Name) := do
  let mut todo := [n]
  let mut seen : Std.HashSet Name := {}
  let mut found := []
  while true do
    let c :: rest := todo | break
    todo := rest
    if seen.contains c then continue
    seen := seen.insert c
    let some i := env.find? c | throw s!"{c} not found"
    if let .axiomInfo _ := i then found := c :: found
    todo := i.getUsedConstantsAsSet.toList ++ (match i with | .inductInfo i => i.ctors | _ => []) ++ todo
  return found

/-- For `f : I → _`: `I`, the projections to its first two fields, and to the third. The fields are taken by
position, because the position decides where the pointer is in the object. The first two must be arrays of
`UInt32`, the third a proof. -/
def projections (env : Environment) (type : Expr) : Except String (Array Expr × Expr) := do
  let .forallE _ (.const I []) _ _ := type | throw "the argument is not a plain structure"
  let some info := getStructureInfo? env I | throw s!"{I} is not a structure"
  let #[a, b, p] := info.fieldNames | throw s!"{I} does not have three fields"
  let words := mkApp (mkConst ``Array [0]) (mkConst ``UInt32)
  let proj (field : Name) : Except String (Expr × Expr) := do
    let some fn := getProjFnForField? env I field | throw s!"{field} has no projection"
    let some c := env.find? fn | throw s!"{fn} not found"
    unless c.levelParams.isEmpty do throw "universe parameters"
    return (mkConst fn, c.type)
  let (ea, ta) ← proj a
  let (eb, tb) ← proj b
  let (ep, _) ← proj p
  unless [ta, tb].all fun t => match t with | .forallE _ _ r _ => r == words | _ => false do
    throw s!"the first two fields of {I} are not arrays of UInt32"
  return (#[mkConst I, ea, eb], ep)

/-- For a structure with a proof the theorem speaks about its values. A program can make a false value with an
axiom (`sorry`, `native_decide`) or with code that does not follow from its definition, in functions that `f`
does not use. So nothing in the user's file may do this. -/
def faithful (env : Environment) : Except String Unit := do
  let mine := env.constants.map₂.toList
  let mut todo := mine.map (·.1)
  let mut seen : Std.HashSet Name := {}
  while true do
    let c :: rest := todo | break
    todo := rest
    if seen.contains c then continue
    seen := seen.insert c
    let some i := env.find? c | continue
    if let .axiomInfo _ := i then
      unless RuleEngine.allowedAxioms.contains c do throw s!"the program uses the axiom {c}"
    todo := i.getUsedConstantsAsSet.toList ++ todo
  for (c, i) in mine do
    if c.isInternal then continue
    if i.isUnsafe then throw s!"{c} is unsafe"
    if isExtern env c then throw s!"{c} is extern"
    if let some d := Compiler.getImplementedBy? env c then
      unless d.isInternal do throw s!"{c} is implemented by {d}"
  if let e :: _ := (Compiler.CSimp.ext.getState env).map.map₂.toList then throw s!"csimp for {e.1}"

/-- Do `f` and `g` have the same text, up to the names of functions and variables and up to proofs? This is stronger than
`f = g` by `rfl`: also what is evaluated is the same. -/
def sameText (find? : Name → Option ConstantInfo) (f g : Name) : Bool := Id.run do
  let mut consts := [(f, g)]
  let mut seen : Std.HashSet (Name × Name) := {}
  while true do
    let (a, b) :: rest := consts | break
    consts := rest
    if a == b || seen.contains (a, b) then continue
    seen := seen.insert (a, b)
    let some i := find? a | return false
    let some j := find? b | return false
    unless i.levelParams == j.levelParams do return false
    let mut todo := [(i.type, j.type)]
    match i, j with
    | .defnInfo i, .defnInfo j => todo := (i.value, j.value) :: todo
    | .thmInfo _, .thmInfo _ => pure ()
    | _, _ => return false
    let mut done : Std.HashSet (Expr × Expr) := {}
    while true do
      let (x, y) :: rest := todo | break
      todo := rest
      let (x, y) := (x.consumeMData, y.consumeMData)
      if x == y || done.contains (x, y) then continue
      done := done.insert (x, y)
      match x, y with
      | .const a us, .const b vs => unless us == vs do return false
                                    consts := (a, b) :: consts
      | .app p q, .app r s => todo := (p, r) :: (q, s) :: todo
      | .lam _ t p _, .lam _ u q _ | .forallE _ t p _, .forallE _ u q _ => todo := (t, u) :: (p, q) :: todo
      | .letE _ t v p _, .letE _ u w q _ => todo := (t, u) :: (v, w) :: (p, q) :: todo
      | .proj a i p, .proj b j q => unless a == b && i == j do return false
                                    todo := (p, q) :: todo
      | _, _ => return false
  return true

/-- Prove `<statement> f sym` by `lib (Eq.refl f) sym`, on a fresh import of the user's imports and of the
library. Throws if anything fails. `build` is `.lake/build` of this repository. -/
def certify (build sysroot : System.FilePath) (q : Proved) (f : Name) (sym : String) : CoreM Unit := do
  let t0 ← IO.monoMsNow
  let env ← getEnv
  let info ← getConstInfo f
  unless info.levelParams.isEmpty do throwError "universe parameters"
  let program ← RuleEngine.Program.ofEnv env sysroot
  if let some why ← RuleEngine.checkCone program [mkConst f] q.silent then
    throwError "{why}"
  let thm := f ++ `_native
  if env.contains thm then throwError "{thm} exists"
  let s := mkStrLit sym
  -- a wrong projection gives a proof that the kernel refuses
  let (head, proof) ← if q.projections then
      let (es, p) ← ofExcept (projections env info.type)
      ofExcept (faithful env)
      -- the same question for the modules the program imports
      if let some why ← RuleEngine.distrust program then throwError "{why}"
      pure (es, #[p])
    else pure (q.args, q.proofs)
  let c : ConstantInfo := .thmInfo {
    name := thm
    levelParams := []
    type := mkAppN (mkConst q.statement) (head ++ #[mkConst f, s])
    value := mkAppN (mkConst q.lib) (head ++ proof ++
      #[mkConst f, mkApp2 (mkConst ``Eq.refl [1]) info.type (mkConst f), s]) }
  let dirs := libraryDirs build
  -- a module of the program must not stand for one of ours, or the reverse
  for m in env.header.moduleNames do
    if ← dirs.anyM fun dir => (modToFilePath dir m "olean").pathExists then throwError "the program imports {m}"
  let saved ← searchPathRef.get
  let k ← try
      searchPathRef.set (dirs ++ saved)
      -- the text is compared first: on a wrong constant the kernel would start to evaluate the rounds
      RuleEngine.recheck #[thm] #[{ module := q.library }] #[c] fun find? => do
        unless q.silent.isEmpty || sameText find? f q.text do
          throw s!"{f} uses {q.silent} and does not have the text of {q.text}"
    finally searchPathRef.set saved
  let axs ← ofExcept (axiomsOf k thm)
  for a in axs do
    unless RuleEngine.allowedAxioms.contains a do throwError "the proof depends on the axiom {a}"
  IO.eprintln s!"[K1] theorem {thm} : {q.statement} {String.join (head.toList.drop 1 |>.map fun e => s!"{e} ")}{f} {repr sym} -- accepted by the kernel, axioms {axs}, {(← IO.monoMsNow) - t0} ms"

/-- `certify`, with a line instead of an exception. -/
def certified (env : Environment) (q : Proved) (f : Name) (sym : String) : IO Bool := do
  let root := (← searchPathRef.get).getLast!
  let sysroot := (root.parent.bind (·.parent)).getD root
  let build ← buildDir
  let act : CoreM Bool := try certify build sysroot q f sym; return true catch e =>
    IO.eprintln s!"[K1] {f}: original function kept, {(← e.toMessageData.toString).replace "\n" " "}"
    return false
  let (ok, _) ← act.toIO { fileName := "<K1>", fileMap := default, maxHeartbeats := 0, maxRecDepth := 100000 } { env }
  return ok

end LeanNative.Wrapped
