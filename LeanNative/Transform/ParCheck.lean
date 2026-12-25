import LeanNative.IR.LNIR0
import LeanNative.Transform.Replace.Lower
import LeanNative.Backend.RuntimeAbi

/-! # P1: the parallel declarations, their check and their installation

The theorems about these definitions are in `Proofs/Par`. -/

namespace LeanNative.Replace
open LeanNative.IR LeanNative.IR.LNIR0

/-- Variables and join points bound in word-only code. -/
def binders : Code → List VarId × List JoinPointId
  | .letLit x _ _ k | .letOp x _ _ _ k => (x :: (binders k).1, (binders k).2)
  | .jp j ps body k => (ps.map (·.id) ++ (binders body).1 ++ (binders k).1,
      j :: (binders body).2 ++ (binders k).2)
  | .guard _ a b => ((binders a).1 ++ (binders b).1, (binders a).2 ++ (binders b).2)
  | _ => ([], [])

/-- The list around the first declaration of that name. -/
def splitAtName (name : String) : List Decl → Option (List Decl × Decl × List Decl)
  | [] => none
  | d :: ds =>
      if d.name = name then some ([], d, ds)
      else (splitAtName name ds).map fun (pre, e, post) => (d :: pre, e, post)

end LeanNative.Replace

namespace ThreadRules
open LeanNative.IR LeanNative.IR.LNIR0
open LeanNative.Replace (K Exp Ty lower)

def startOf (d : Decl) : String := "thread_start:" ++ d.name

abbrev i64 : LNIRType := .scalar .i64
abbrev i32 : LNIRType := .scalar .i32

/-- Variable `i` of chunk `k`. Variables 0, 1 and 2 hold n, w and zero. -/
def V (k i : Nat) : Nat := 10 * (k + 1) + i

/-- Allocate and start every chunk in `ks`, then `r`. -/
def startAll (d : Decl) : List Nat → Code → Code
  | [], r => r
  | k :: ks, r =>
    .letLit (V k 0) i64 (.word .i64 (BitVec.ofNat 64 k)) <|
    .alloc (V k 1) 0 [] [(2, .i64), (2, .i64)] <| .alloc (V k 2) 0 [] [(0, .i64), (1, .i64), (V k 0, .i64)] <|
    .call (V k 3) i32 (startOf d) [V k 1, V k 2] <| startAll d ks r

/-- In order: join the chunk, or run it here if it was refused; free both objects; add. -/
def collectAll (d : Decl) : List Nat → VarId → Code
  | [], s => .ret s
  | k :: ks, s =>
    .jp k [{ id := V k 4, ty := i64 }]
      (.rcDec (V k 1) 1 <| .rcDec (V k 2) 1 <| .letOp (V k 5) i64 (.add .i64) [s, V k 4] <| collectAll d ks (V k 5)) <|
    .cases (V k 3) [.litAlt (.word .i32 0)
        (.call (V k 6) i32 "thread_join" [V k 1] <| .letOp (V k 7) i64 (.projScalar 8 .i64) [V k 1] <| .jmp k [V k 7])]
      (some (.call (V k 8) i64 d.name [V k 2] <| .jmp k [V k 8]))

def chunks (d : Decl) (W : Nat) : Code :=
  .letLit 2 i64 (.word .i64 0) <| startAll d (List.range W) <| collectAll d (List.range W) 2

/-- Loads n, w and k into the variables 0, 1, 2 and then runs the loop. `args` gets the first number
    that the loop does not use. -/
def loopWorker (name : String) (k : K) : Decl :=
  let a := 3 + (LeanNative.Replace.binders k.body).1.length
  { name, params := [{ id := a, ty := .obj, borrow := true }], retTy := i64,
    body := .letOp 0 i64 (.projScalar 0 .i64) [a] <| .letOp 1 i64 (.projScalar 8 .i64) [a] <|
      .letOp 2 i64 (.projScalar 16 .i64) [a] k.body }

def three : List Ty := [.u64, .u64, .u64]

/-- The loop `for i < n: acc += e(n, i)`. -/
def seqK (e : Exp) : K :=
  { params := [.u64], count := .param 0, init := .lit 0, step := .bin .add .acc e, result := .acc }

/-- First index of chunk k: `k * (n / w)`. -/
def loE : Exp := .bin .mul (.param 2) (.bin .div (.param 0) (.param 1))

/-- `e` with the index moved to the chunk. -/
def shift : Exp → Exp
  | .idx => .bin .add loE .idx
  | .bin op a b => .bin op (shift a) (shift b)
  | .ite c a b t e => .ite c (shift a) (shift b) (shift t) (shift e)
  | e => e

/-- Chunk k: `n / w` turns from `k * (n / w)` on; the last chunk goes up to n. -/
def chunkK (e : Exp) : K :=
  { params := three, init := .lit 0, step := .bin .add .acc (shift e), result := .acc,
    count := .ite .eq (.bin .add (.param 2) (.lit 1)) (.param 1) (.bin .sub (.param 0) loE) (.bin .div (.param 0) (.param 1)) }

/-- What `e` may use: n and the index. -/
def ownE (e : Exp) : Bool := e.wf [.u64] true false

/-- Sum of squares. -/
def sqE : Exp := .bin .mul .idx .idx

def reserved (s : String) : Bool := s == "thread_join" || "thread_start:".toList.isPrefixOf s.toList

/-- A declaration named like a runtime shim would hide it from the code generator. -/
def namesOk (m : Module) : Bool :=
  m.decls.all (fun d => (LeanNative.Backend.RuntimeAbi.lookupRuntimeShim? d.name).isNone) &&
  decide (m.decls.map (·.name)).Nodup && m.decls.all (!reserved ·.name) &&
  m.externSigs.all (!reserved ·.1) && m.constReads.all (!reserved ·.1)

def seqName (f : String) : String := f ++ "__seq"
def workerName (f : String) : String := f ++ "__par_worker"
def startName (f : String) : String := f ++ "__par_start"
def spawnName (f : String) : String := f ++ "__par_spawn"
def joinName (f : String) : String := f ++ "__par_join"
/-- The declarations and LLVM functions made for `f`. -/
def madeNames (f : String) : List String := [seqName f, workerName f, startName f, spawnName f, joinName f]

/-- Below `minN` the sequential loop, else `W` chunks. The chunks use the variables 0, 1, 2 and those from 10 on. -/
def parDecl (f : String) (e : Exp) (W minN : Nat) : Decl :=
  { name := f, params := [{ id := 0, ty := i64 }], retTy := i64,
    body := .letLit 3 i64 (.word .i64 (BitVec.ofNat 64 minN)) <|
      .guard (.wordUlt .i64 0 3)
        (.call 4 i64 (seqName f) [0] (.ret 4))
        (.letLit 1 i64 (.word .i64 (BitVec.ofNat 64 W)) <| chunks (loopWorker (workerName f) (chunkK e)) W) }

def parallelParts (f : String) (e : Exp) (W minN : Nat) : List Decl :=
  [lower (seqName f) (seqK e), loopWorker (workerName f) (chunkK e), parDecl f e W minN]

mutual
def takenAddrsAlt : Alt Code → List String
  | .ctorAlt _ _ _ body => takenAddrs body
  | .litAlt _ body => takenAddrs body
def takenAddrsAlts : List (Alt Code) → List String
  | [] => []
  | a :: rest => takenAddrsAlt a ++ takenAddrsAlts rest
/-- Every function whose address the code takes (`Code.callees` has only the called ones). -/
def takenAddrs : Code → List String
  | .letOp _ _ op _ k => (match op with | .fnAddr s => [s] | _ => []) ++ takenAddrs k
  | .letLit _ _ _ k | .alloc _ _ _ _ k | .reuse _ _ _ _ _ k | .rcInc _ _ k | .rcDec _ _ k | .call _ _ _ _ k => takenAddrs k
  | .cases _ alts d => takenAddrsAlts alts ++ (match d with | some d => takenAddrs d | none => [])
  | .jp _ _ body k => takenAddrs body ++ takenAddrs k
  | .guard _ a b => takenAddrs a ++ takenAddrs b
  | .jmp _ _ | .ret _ | .unreachable => []
end

/-- The C identifiers in a piece of C text. -/
def cWords (s : String) : List String :=
  (s.toList.foldr (fun c ws =>
    if c.isAlphanum || c == '_' then (match ws with | w :: r => (c :: w) :: r | [] => [[c]]) else [] :: ws)
    ([[]] : List (List Char))).map String.ofList

/-- The names of a module outside its declarations. An `LNIR0.Module` holds symbol names in: declaration
    names (`namesOk`: unique), called names and `fnAddr` (checked per declaration), and here `externSigs`, the wrapper
    names of `constReads`, and the C type and C expression of `constReads`. -/
def outsideNames (m : Module) : List String :=
  m.externSigs.map (·.1) ++ m.constReads.flatMap fun r => r.1 :: (cWords r.2.1 ++ cWords r.2.2)

/-- Only `f` may name the made functions and the thread operations, in a call or as an address, and nothing outside
    the declarations names `f`, a made function or a thread operation. The code of `f` itself is compared exactly.
    No declaration has the name of a function that exists only as LLVM code. -/
def sitesOk (m : Module) (f : String) : Bool :=
  (m.decls.all fun d => ![startName f, spawnName f, joinName f].contains d.name) &&
  (m.decls.all fun d => d.name == f ||
    (d.body.callees ++ takenAddrs d.body).all fun c => !reserved c && !(madeNames f).contains c) &&
  (outsideNames m).all fun c => !reserved c && c != f && !(madeNames f).contains c

/-- Rule 8 on the stock C text before stripping: a made name there is the program's own (`@[export]`, `@[extern]`,
    an imported module, a Lean name with `_`), and stripping would remove its definition as if ours replaced it. -/
def madeNamesFree (stockC f : String) : Bool :=
  let words := cWords stockC
  (madeNames f).all fun n => !words.contains n

/-- The check of a finished module. -/
def parOk (m : Module) (f : String) (e : Exp) (W minN : Nat) : Bool :=
  ownE e && decide (0 < W) && decide (W < 2 ^ 64) && decide (minN < 2 ^ 64) && namesOk m && sitesOk m f &&
  (parallelParts f e W minN).all fun d => m.decls.any (Decl.exactEq d)

/-- Ingestion lists called functions of the same module in `externSigs` too. Entries of the target are
    dropped, because the call now goes to the new declaration. -/
def without (f : String) (s : List (String × List LNIRType × LNIRType)) := s.filter fun s => decide (s.1 ≠ f)

/-- Replaces the declaration `f` by the parent and adds the two helpers. The replaced declaration must be,
    as exact code, the sequential loop for the same `f` and `e`. Entries of `f` in `externSigs`
    must have the type of `f`; a helper name may not occur there. The answer is checked by `parOk`,
    which also refuses a helper name that is already taken by a declaration. -/
def installPar (m : Module) (f : String) (e : Exp) (W minN : Nat) : Option Module :=
  match LeanNative.Replace.splitAtName f m.decls with
  | none => none
  | some (pre, d, post) =>
    let m' := { m with decls := pre ++ parallelParts f e W minN ++ post, externSigs := without f m.externSigs }
    let new := [seqName f, workerName f]
    if Decl.exactEq d (lower f (seqK e)) = true ∧ (∀ s ∈ m.externSigs, (s.1 = f → s.2 = ([i64], i64)) ∧ s.1 ∉ new) ∧
        (∀ c ∈ m.constReads, c.1 ∉ f :: new) ∧ parOk m' f e W minN = true then some m' else none

end ThreadRules
