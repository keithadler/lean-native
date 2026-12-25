import LeanNative.IR.LNIR0
import LeanNative.Transform.Replace.Lower
import LeanNative.Transform.ParFold
import LeanNative.Backend.RuntimeAbi

/-! # P1 and P2: the parallel declarations, their check and their installation

A `Plan` says what is folded: `sum` is the sum over `i < n` of a word expression (P1), `fold` a fold over a
borrowed byte array (P2). Everything after it is common: the sequential loop, the worker, start, join, the
schedule, installation and the checks. A plan supplies only the words below.

The theorems about these definitions are in `Proofs/Par`. -/

namespace LeanNative.Replace
open LeanNative.IR LeanNative.IR.LNIR0

/-- Variables and join points bound in word-only code. -/
def binders : Code → List VarId × List JoinPointId
  | .letLit x _ _ k | .letOp x _ _ _ k | .call x _ _ _ k => (x :: (binders k).1, (binders k).2)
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

/-! ## Plans -/

/-- The sum of `e` over the indices below the parameter, or a fold over a byte array. -/
inductive Plan where
  | sum (e : Exp)
  | fold (F : Fold)

instance : Coe Exp Plan := ⟨.sum⟩

namespace Plan

/-- Parameters of the loop besides the number of turns. They follow n, w and k in the arguments of a worker. -/
def extra : Plan → List Ty
  | .sum _ => []
  | .fold _ => [.bytes]
/-- One turn, with the number of turns as parameter 0 and `extra` behind it. -/
def step : Plan → Exp
  | .sum e => .bin .add .acc e
  | .fold F => F.step
/-- The accumulator before the first element. A chunk starts from 0. -/
def seed : Plan → Nat
  | .sum _ => 0
  | .fold F => F.seed
/-- The accumulator after a chunk, from the one before it (`acc`), the result of the chunk (`idx`) and its length. -/
def join : Plan → Exp → Exp
  | .sum _, _ => .bin .add .acc .idx
  | .fold F, L => F.join .acc .idx L
/-- The result of the function from the last accumulator (`acc`). -/
def finish : Plan → Exp
  | .sum _ => .acc
  | .fold F => F.result .acc
/-- Type of the result. -/
def ret : Plan → LNIRType
  | .sum _ => .scalar .i64
  | .fold F => match F.finish.width F.widths with | .w64 => .scalar .i64 | .w32 => .scalar .i32 | .w8 => .scalar .i8
/-- Types of the parameters of the function. -/
def params : Plan → List LNIRType
  | .sum _ => [.scalar .i64]
  | .fold _ => [.obj]

/-- Returns the word `r` as the type of the result. -/
def fin (p : Plan) (r c : VarId) : Code :=
  match p.ret with
  | .scalar .i64 => .ret r
  | .scalar t => .letOp c (.scalar t) (.trunc .i64 t) [r] (.ret c)
  | _ => .unreachable

end Plan

/-! ## Reading the byte array -/

/-- The operations on the borrowed array: its size, the address of its first byte, a byte at an index. The
    backend writes each as loads and address arithmetic; no function has these names. -/
def sizeOp : String := "thread_size"
def viewOp : String := "thread_view"
def readOps : List (String × List LNIRType × LNIRType) :=
  [(sizeOp, [.obj], i64), (viewOp, [.obj], i64), (LeanNative.Replace.readByte, [i64, i64], i64)]

/-! ## The code -/

/-- Variable `i` of chunk `k`. The variables below 256 belong to `parDecl`. -/
def V (k i : Nat) : Nat := 256 * (k + 1) + i

/-- Words in the arguments of a worker behind n, w and k. -/
def extraVars : Plan → List VarId
  | .sum _ => []
  | .fold _ => [6]

/-- Allocate and start every chunk in `ks`, then `r`. -/
def startAll (d : Decl) (xs : List VarId) : List Nat → Code → Code
  | [], r => r
  | k :: ks, r =>
    .letLit (V k 0) i64 (.word .i64 (BitVec.ofNat 64 k)) <|
    .alloc (V k 1) 0 [] [(2, .i64), (2, .i64)] <|
    .alloc (V k 2) 0 [] ([(0, .i64), (1, .i64), (V k 0, .i64)] ++ xs.map (·, .i64)) <|
    .call (V k 3) i32 (startOf d) [V k 1, V k 2] <| startAll d xs ks r

/-- Length of chunk `k` of `W`, from the parameters n and w. -/
def chunkLenExp (W k : Nat) : Exp :=
  let t := .bin .div (.param 0) (.param 1)
  if k + 1 = W then .bin .sub (.param 0) (.bin .mul (.lit k) t) else t

/-- In order: join the thread, or run the chunk here if it was refused; free both objects; join the results. -/
def collectAll (p : Plan) (d : Decl) (W : Nat) : List Nat → VarId → Code
  | [], s => p.finish.code 2 s 7 p.fin
  | k :: ks, s =>
    .jp k [{ id := V k 4, ty := i64 }]
      (.rcDec (V k 1) 1 <| .rcDec (V k 2) 1 <|
        (p.join (chunkLenExp W k)).code (V k 4) s (V k 9) fun s _ => collectAll p d W ks s) <|
    .cases (V k 3) [.litAlt (.word .i32 0)
        (.call (V k 6) i32 "thread_join" [V k 1] <| .letOp (V k 7) i64 (.projScalar 8 .i64) [V k 1] <| .jmp k [V k 7])]
      (some (.call (V k 8) i64 d.name [V k 2] <| .jmp k [V k 8]))

def chunks (p : Plan) (d : Decl) (W : Nat) : Code :=
  .letLit 2 i64 (.word .i64 (BitVec.ofNat 64 p.seed)) <|
    startAll d (extraVars p) (List.range W) <| collectAll p d W (List.range W) 2

/-- Loads the words `i, i + 1, ..` of the arguments `a` into the variables of the same numbers. -/
def loadWords (a : VarId) : Nat → Nat → Code → Code
  | 0, _, r => r
  | n + 1, i, r => .letOp i i64 (.projScalar (8 * i) .i64) [a] <| loadWords a n (i + 1) r

/-- Loads n, w, k and the extra words into the variables 0, 1, 2, .. and then runs the loop. `args` gets the
    first number that the loop does not use. -/
def loopWorker (name : String) (k : K) : Decl :=
  let a := k.params.length + (LeanNative.Replace.binders k.body).1.length
  { name, params := [{ id := a, ty := .obj, borrow := true }], retTy := i64,
    body := loadWords a k.params.length 0 k.body }

def three : List Ty := [.u64, .u64, .u64]

/-- The whole loop, from the seed; its result is the accumulator. -/
def seqK (p : Plan) : K :=
  { params := .u64 :: p.extra, count := .param 0, init := .lit p.seed, step := p.step, result := .acc }

/-- First index of chunk k: `k * (n / w)`. -/
def loE : Exp := .bin .mul (.param 2) (.bin .div (.param 0) (.param 1))

/-- `e` with the index moved to the chunk, and the extra parameters behind n, w and k. -/
def shift : Exp → Exp
  | .idx => .bin .add loE .idx
  | .bin op a b => .bin op (shift a) (shift b)
  | .ite c a b t e => .ite c (shift a) (shift b) (shift t) (shift e)
  | .read p j => .read (p + 2) (shift j)
  | e => e

/-- Chunk k: `n / w` turns from `k * (n / w)` on; the last chunk goes up to n. -/
def chunkK (p : Plan) : K :=
  { params := three ++ p.extra, init := .lit 0, step := shift p.step, result := .acc,
    count := .ite .eq (.bin .add (.param 2) (.lit 1)) (.param 1) (.bin .sub (.param 0) loE) (.bin .div (.param 0) (.param 1)) }

/-- What the term of a sum may use: n and the index. -/
def ownE (e : Exp) : Bool := e.wf [.u64] true false

/-- The array is read at the index of the loop and nowhere else, so every read is inside. -/
def readsAtIdx : Exp → Bool
  | .read _ j => match j with | .idx => true | _ => false
  | .bin _ a b => readsAtIdx a && readsAtIdx b
  | .ite _ a b t e => readsAtIdx a && readsAtIdx b && readsAtIdx t && readsAtIdx e
  | .size _ => false
  | .lit _ | .param _ | .idx | .acc => true

/-- The numbers of variables fit into the ranges of `V` and `parDecl`. -/
def roomOk (p : Plan) : Bool :=
  let L : Exp := .bin .sub (.param 0) (.bin .mul (.lit 0) (.bin .div (.param 0) (.param 1)))
  decide ((p.join L).fresh ≤ 247) && decide (p.finish.fresh < 249)

/-- The condition on a plan. For a fold it holds the derivation of the joining law. -/
def Plan.ok (p : Plan) : Bool :=
  (match p with | .sum e => ownE e | .fold F => F.ok && (seqK p).wf && readsAtIdx p.step) && roomOk p

/-- The code of every join and of the result uses only the variables it is given, and stays in its range. -/
def codeOk (p : Plan) (W : Nat) : Bool :=
  p.finish.wf [] false true && (List.range W).all fun k =>
    let j := p.join (chunkLenExp W k)
    j.wf [.u64, .u64] true true && decide (j.fresh ≤ 247)

/-- Sum of squares. -/
def sqE : Exp := .bin .mul .idx .idx

def reserved (s : String) : Bool := s == "thread_join" || (readOps.map (·.1)).contains s || "thread_start:".toList.isPrefixOf s.toList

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

/-- Below `minN` the sequential loop, else `W` chunks. Variable 0 is the number of turns; for a fold 5 is the
    borrowed array, which the parent holds until it returns, and 6 the address of its first byte. -/
def parBody (f : String) (p : Plan) (W minN : Nat) : Code :=
  .letLit 3 i64 (.word .i64 (BitVec.ofNat 64 minN)) <|
    .guard (.wordUlt .i64 0 3)
      (.call 4 i64 (seqName f) (0 :: extraVars p) (p.finish.code 2 4 7 p.fin))
      (.letLit 1 i64 (.word .i64 (BitVec.ofNat 64 W)) <| chunks p (loopWorker (workerName f) (chunkK p)) W)

def parDecl (f : String) (p : Plan) (W minN : Nat) : Decl :=
  match p with
  | .sum _ => { name := f, params := [{ id := 0, ty := i64 }], retTy := i64, body := parBody f p W minN }
  | .fold _ => { name := f, params := [{ id := 5, ty := .obj, borrow := true }], retTy := p.ret,
                 body := .call 0 i64 sizeOp [5] <| .call 6 i64 viewOp [5] <| parBody f p W minN }

def parallelParts (f : String) (p : Plan) (W minN : Nat) : List Decl :=
  [lower (seqName f) (seqK p), loopWorker (workerName f) (chunkK p), parDecl f p W minN]

/-- The sequential form of the whole function, which stands for it until the parallel parts are installed. -/
def seqDecl (f : String) (p : Plan) : Decl :=
  match p with
  | .sum _ => lower f (seqK p)
  | .fold _ =>
    let body := (seqK p).body fun r c => p.finish.code 0 r c p.fin
    let a := 2 + (LeanNative.Replace.binders body).1.length
    { name := f, params := [{ id := a, ty := .obj, borrow := true }], retTy := p.ret,
      body := .call 0 i64 sizeOp [a] <| .call 1 i64 viewOp [a] body }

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
    The sequential loop and the worker, compared exactly too, may read bytes.
    No declaration has the name of a function that exists only as LLVM code. -/
def sitesOk (m : Module) (f : String) : Bool :=
  (m.decls.all fun d => ![startName f, spawnName f, joinName f].contains d.name) &&
  (m.decls.all fun d => d.name == f ||
    (d.body.callees ++ takenAddrs d.body).all fun c => (!reserved c && !(madeNames f).contains c) ||
      (c == LeanNative.Replace.readByte && [seqName f, workerName f].contains d.name)) &&
  (outsideNames m).all fun c => !reserved c && c != f && !(madeNames f).contains c

/-- Rule 8 on the stock C text before stripping: a made name there is the program's own (`@[export]`, `@[extern]`,
    an imported module, a Lean name with `_`), and stripping would remove its definition as if ours replaced it. -/
def madeNamesFree (stockC f : String) : Bool :=
  let words := cWords stockC
  (madeNames f).all fun n => !words.contains n

/-- The check of a finished module. -/
def parOk (m : Module) (f : String) (p : Plan) (W minN : Nat) : Bool :=
  p.ok && codeOk p W && decide (0 < W) && decide (W < 2 ^ 64) && decide (minN < 2 ^ 64) && namesOk m && sitesOk m f &&
  (parallelParts f p W minN).all fun d => m.decls.any (Decl.exactEq d)

/-- Ingestion lists called functions of the same module in `externSigs` too. Entries of the target are
    dropped, because the call now goes to the new declaration, and those of the array operations, which
    are there for `seqDecl`. -/
def without (f : String) (s : List (String × List LNIRType × LNIRType)) :=
  s.filter fun s => decide (s.1 ≠ f) && !readOps.contains s

/-- `m` with the array operations declared, as `seqDecl` needs it. -/
def withReadOps (p : Plan) (m : Module) : Module :=
  match p with
  | .sum _ => m
  | .fold _ => { m with externSigs := readOps ++ m.externSigs }

/-- Replaces the declaration `f` by the parent and adds the two helpers. The replaced declaration must be,
    as exact code, the sequential form for the same `f` and `p`. Entries of `f` in `externSigs`
    must have the type of `f`; a helper name may not occur there. The answer is checked by `parOk`,
    which also refuses a helper name that is already taken by a declaration. -/
def installPar (m : Module) (f : String) (p : Plan) (W minN : Nat) : Option Module :=
  match LeanNative.Replace.splitAtName f m.decls with
  | none => none
  | some (pre, d, post) =>
    let m' := { m with decls := pre ++ parallelParts f p W minN ++ post, externSigs := without f m.externSigs }
    let new := [seqName f, workerName f]
    if Decl.exactEq d (seqDecl f p) = true ∧ (∀ s ∈ m.externSigs, (s.1 = f → s.2 = (p.params, p.ret)) ∧ s.1 ∉ new) ∧
        (∀ c ∈ m.constReads, c.1 ∉ f :: new) ∧ parOk m' f p W minN = true then some m' else none

end ThreadRules
