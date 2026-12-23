import LeanNative.IR.LNIR0
import LeanNative.Par.Recognise

/-! # LNIR0 for a plan: sequential loop, thread worker and parent -/
namespace LeanNative.Par
open LeanNative.IR LeanNative.IR.LNIR0

def seqName (f : String) := f ++ "__seq"
def workerName (f : String) := f ++ "__par_worker"
def origName (f : String) := f ++ "__orig"
def startName (f : String) := f ++ "__par_start"
def spawnName (f : String) := f ++ "__par_spawn"
def joinName (f : String) := f ++ "__par_join"
def storeName (f : String) := f ++ "__par_store"

/-! ## Bounds: what a `!` read needs, and that index arithmetic cannot wrap -/

def natLimit : Nat := 2 ^ 62

structure Need where
  arr : ArrRef
  last : Exp
  deriving Inhabited, BEq

/-- Loop indices and `let`s in scope: number, largest value, count expression of a loop index. -/
abbrev Scope := List (Nat × Nat × Option Exp)

partial def bound (sc : Scope) : Exp → Option Nat
  | .lit _ v => some v
  | .var t k =>
    match sc.lookup k with
    | some (b, _) => some b
    | none => some (match t with | .nat => 2 ^ 20 | .u32 => 2 ^ 32 | .u8 => 2 ^ 8 | _ => 2 ^ 64)
  | .size _ => some (2 ^ 40)
  | .cast _ _ a => bound sc a
  | .ite _ _ a b => do some (max (← bound sc a) (← bound sc b))
  | .bin .add .nat a b => do
    let v := (← bound sc a) + (← bound sc b)
    guard (v < natLimit); some v
  | .bin .mul .nat a b => do
    let v := (← bound sc a) * (← bound sc b)
    guard (v < natLimit); some v
  -- only in `lastIndex`; a zero count wraps upward, or guards a loop that does not run
  | .bin .sub .nat a _ => bound sc a
  | .bin _ .nat _ _ => none
  | _ => some (2 ^ 64)

/-- The largest value of an index built from `+`, `*`, loop indices and parameters. -/
partial def lastIndex (sc : Scope) : Exp → Option Exp
  | .lit .nat v => some (.lit .nat v)
  | .var .nat k =>
    match sc.lookup k with
    | some (_, some c) => some (.bin .sub .nat c (.lit .nat 1))
    | some (_, none) => none
    | none => some (.var .nat k)
  | .bin .add .nat a b => do some (.bin .add .nat (← lastIndex sc a) (← lastIndex sc b))
  | .bin .mul .nat a b => do some (.bin .mul .nat (← lastIndex sc a) (← lastIndex sc b))
  | _ => none

partial def needs (sc : Scope) (e : Exp) : Option (List Need) := do
  let list (sc : Scope) (es : List Exp) : Option (List Need) := do
    some (← es.mapM (needs sc)).flatten
  let looped (count : Exp) (idx : Nat) : Option Scope := do
    let b ← bound sc count
    some ((idx, b, if wholeCount count then some count else none) :: sc)
  let _ ← bound sc e
  match e with
  | .read a _ i bang =>
    let here ← if bang then do
        let l ← lastIndex sc i
        let _ ← bound sc l
        some [{ arr := a, last := l : Need }]
      else some []
    some (here ++ (← needs sc i))
  | .letE i v b =>
    let bv ← bound sc v
    some ((← needs sc v) ++ (← needs ((i, bv, none) :: sc) b))
  | .loop _ n i _ z b => some ((← list sc [n, z]) ++ (← needs (← looped n i) b))
  | .find n i p => some ((← needs sc n) ++ (← needs (← looped n i) p))
  | e => list sc e.children

def Outer.needs (o : Outer) : Option (List Need) := do
  let looped (sc : Scope) (count : Exp) (idx : Nat) : Option Scope := do
    let b ← bound sc count
    some ((idx, b, some count) :: sc)
  let ns ← match o with
    | .reduce _ _ n i body => Par.needs (← looped [] n i) body
    | .build n i none body =>
      let b ← bound [] n
      guard (b < natLimit)
      Par.needs (← looped [] n i) body
    | .build n i (some (m, j)) body =>
      let b := (← bound [] n) * (← bound [] m)
      guard (b < natLimit)
      Par.needs (← looped (← looped [] n i) m j) body
  some ns.eraseDups

partial def arrays : Exp → List ArrRef
  | .size a => [a]
  | .read a _ i _ => a :: arrays i
  | .lowerBound a q => a :: arrays q
  | e => e.children.flatMap arrays

def Outer.exps : Outer → List Exp
  | .reduce _ _ n _ b => [n, b]
  | .build n _ inner b => n :: (inner.map (·.1)).toList ++ [b]

/-- Counts of the loop nest inside one item, for the decision to use threads. -/
partial def innerCounts : Exp → List Exp
  | .loop _ n _ _ _ b => (if wholeCount n then [n] else []) ++ innerCounts b
  | e => (e.children.map innerCounts).foldl (fun a b => if b.length > a.length then b else a) []

/-! ## Code generation -/

structure GState where
  v : Nat
  j : Nat := 0

abbrev G := StateM GState

def newVar : G VarId := modifyGet fun s => (s.v, { s with v := s.v + 1 })
def newJp : G Nat := modifyGet fun s => (s.j, { s with j := s.j + 1 })

structure Env where
  vars : List (Nat × VarId) := []
  arrs : List (ArrRef × VarId) := []

def Env.var (e : Env) (k : Nat) : VarId := (e.vars.lookup k).getD 0
def Env.arr (e : Env) (a : ArrRef) : VarId := (e.arrs.lookup a).getD 0
def Env.bind (e : Env) (k : Nat) (v : VarId) : Env := { e with vars := (k, v) :: e.vars }

def scalarOf : Ty → ScalarTy
  | .u8 => .i8 | .u32 => .i32 | .u64 => .i64 | .nat => .i64 | .bool => .i1
def lty (t : Ty) : LNIRType := .scalar (scalarOf t)
abbrev i64 : LNIRType := .scalar .i64
abbrev i1 : LNIRType := .scalar .i1

abbrev Cont := VarId → G Code

def word (t : Ty) (v : Nat) (k : Cont) : G Code := do
  let d ← newVar
  return .letLit d (lty t) (.word (scalarOf t) (BitVec.ofNat 64 v)) (← k d)

def op (ty : LNIRType) (o : PrimOp) (args : List VarId) (k : Cont) : G Code := do
  let d ← newVar
  return .letOp d ty o args (← k d)

def call (ty : LNIRType) (f : String) (args : List VarId) (k : Cont) : G Code := do
  let d ← newVar
  return .call d ty f args (← k d)

/-- `if c then a else b`, joined with one value of type `ty`. -/
def branch (c : VarId) (ty : LNIRType) (a b : Cont → G Code) (k : Cont) : G Code := do
  let j ← newJp
  let r ← newVar
  let rest ← k r
  let exit : Cont := fun v => pure (.jmp j [v])
  return .jp j [{ id := r, ty }] rest (.guard (.varTrue c) (← a exit) (← b exit))

/-- `acc = init; for i in [lo, hi): acc = body i acc`. -/
def forRange (lo hi init : VarId) (ty : LNIRType) (body : VarId → VarId → Cont → G Code)
    (k : Cont) : G Code := do
  let exitJ ← newJp
  let loopJ ← newJp
  let r ← newVar
  let i ← newVar
  let acc ← newVar
  let rest ← k r
  let step ← op i1 (.ult .i64) [i, hi] fun c => do
    let again ← body i acc fun a => word .u64 1 fun one => op i64 (.add .i64) [i, one] fun i' =>
      pure (.jmp loopJ [i', a])
    pure (.guard (.varTrue c) again (.jmp exitJ [acc]))
  return .jp exitJ [{ id := r, ty }] rest
    (.jp loopJ [{ id := i, ty := i64 }, { id := acc, ty }] step (.jmp loopJ [lo, init]))

def arith (o : BinOp) (s : ScalarTy) : PrimOp :=
  match o with
  | .add => .add s | .sub => .sub s | .mul => .mul s | .div => .udiv s | .mod => .urem s
  | .and => .band s | .or => .bor s | .xor => .bxor s | .shl => .shl s | .shr => .lshr s

partial def Exp.ty : Exp → Ty
  | .lit t _ | .var t _ | .read _ t _ _ | .bin _ t _ _ | .ite t _ _ _ | .cast _ t _ | .loop t _ _ _ _ _ => t
  | .size _ | .find .. | .lowerBound .. => .nat
  | .cmp .. | .not _ => .bool
  | .letE _ _ b => b.ty

def arrSize (a : ArrRef) (v : VarId) (k : Cont) : G Code :=
  call i64 (if a.bytes then "lean_native_rt_sarray_size" else "lean_native_rt_array_size") [v] k

def readElem (a : ArrRef) (arr i : VarId) (k : Cont) : G Code :=
  if a.bytes then call (lty .u8) "lean_native_rt_byte_array_uget" [arr, i] k
  else call .obj "lean_native_rt_array_uget_borrowed" [arr, i] fun o => op (lty .u32) (.unbox .i32) [o] k

partial def gen (env : Env) (e : Exp) (k : Cont) : G Code :=
  match e with
  | .lit t v => word t v k
  | .var _ i => k (env.var i)
  | .size a => arrSize a (env.arr a) k
  | .read a _ i _ => gen env i fun i => readElem a (env.arr a) i k
  | .bin o t a b => gen env a fun a => gen env b fun b => op (lty t) (arith o (scalarOf t)) [a, b] k
  | .cmp o t a b => gen env a fun a => gen env b fun b =>
      op i1 (match o with | .eq => .eq (scalarOf t) | .lt => .ult (scalarOf t) | .le => .ule (scalarOf t)) [a, b] k
  | .not a => gen env a fun a => word .bool 1 fun one => op i1 (.bxor .i1) [a, one] k
  | .ite t c a b =>
    gen env c fun c =>
      if a.pure && b.pure then
        gen env a fun a => gen env b fun b => op (lty t) (.select (scalarOf t)) [c, a, b] k
      else branch c (lty t) (gen env a) (gen env b) k
  | .cast src dst a =>
    gen env a fun v =>
      let s := scalarOf src
      let d := scalarOf dst
      if s == d then k v
      else op (lty dst) (if s.bits ≤ d.bits then .zext s d else .trunc s d) [v] k
  | .letE i v b => gen env v fun v => gen (env.bind i v) b k
  | .loop t n i acc z b =>
    gen env n fun n => gen env z fun z => word .u64 0 fun zero =>
      forRange zero n z (lty t) (fun iv av next => gen ((env.bind i iv).bind acc av) b next) k
  | .find n i p =>
    gen env n fun n => do
      let exitJ ← newJp
      let loopJ ← newJp
      let r ← newVar
      let iv ← newVar
      let rest ← k r
      let step ← op i1 (.ult .i64) [iv, n] fun c => do
        let test ← gen (env.bind i iv) p fun hit => do
          let next ← word .u64 1 fun one => op i64 (.add .i64) [iv, one] fun i' => pure (.jmp loopJ [i'])
          pure (.guard (.varTrue hit) (.jmp exitJ [iv]) next)
        pure (.guard (.varTrue c) test (.jmp exitJ [n]))
      let enter ← word .u64 0 fun zero => pure (.jmp loopJ [zero])
      return .jp exitJ [{ id := r, ty := i64 }] rest (.jp loopJ [{ id := iv, ty := i64 }] step enter)
  | .lowerBound a q =>
    gen env q fun q => arrSize a (env.arr a) fun n => do
      let exitJ ← newJp
      let loopJ ← newJp
      let r ← newVar
      let lo ← newVar
      let hi ← newVar
      let rest ← k r
      let step ← op i1 (.ult .i64) [lo, hi] fun c => do
        let test ← op i64 (.add .i64) [lo, hi] fun s => word .u64 1 fun one =>
          op i64 (.lshr .i64) [s, one] fun mid => readElem a (env.arr a) mid fun x =>
            op i1 (.ule .i32) [q, x] fun left => do
              let right ← op i64 (.add .i64) [mid, one] fun m1 => pure (.jmp loopJ [m1, hi])
              pure (.guard (.varTrue left) (.jmp loopJ [lo, mid]) right)
        pure (.guard (.varTrue c) test (.jmp exitJ [lo]))
      let enter ← word .u64 0 fun zero => pure (.jmp loopJ [zero, n])
      return .jp exitJ [{ id := r, ty := i64 }] rest
        (.jp loopJ [{ id := lo, ty := i64 }, { id := hi, ty := i64 }] step enter)

/-! ## The three functions -/

def Plan.paramTy : PKind → LNIRType
  | .u64 => i64
  | _ => .obj

def Plan.retTy (p : Plan) : LNIRType :=
  match p.outer with
  | .reduce _ t .. => lty t
  | .build .. => .obj

def arrayRefs (p : Plan) (ns : List Need) : List ArrRef :=
  (p.outer.exps.flatMap arrays ++ ns.map (·.arr)).eraseDups

/-- Loads the arrays and unboxes `Nat` parameters; `vals` are the parameter values. -/
def enter (p : Plan) (refs : List ArrRef) (vals : List VarId) (k : Env → G Code) : G Code := do
  let rec nats : List (PKind × Nat × VarId) → Env → (Env → G Code) → G Code
    | [], env, k => k env
    | (.u64, i, v) :: r, env, k => nats r (env.bind i v) k
    | (.nat, i, v) :: r, env, k => call i64 "lean_native_rt_unbox" [v] fun n => nats r (env.bind i n) k
    | _ :: r, env, k => nats r env k
  let rec arrs : List ArrRef → Env → (Env → G Code) → G Code
    | [], env, k => k env
    | a :: r, env, k =>
      let base := vals.getD a.param 0
      match a.field with
      | none => arrs r { env with arrs := (a, base) :: env.arrs } k
      | some i => op .obj (.projObj i) [base] fun v => arrs r { env with arrs := (a, v) :: env.arrs } k
  nats (p.params.zip ((List.range p.params.length).zip vals)) {} fun env => arrs refs env k

/-- Items `[lo, hi)`: folds them into the identity, or writes their slots of `out`. -/
def body (f : String) (p : Plan) (env : Env) (lo hi out : VarId) (k : Cont) : G Code :=
  match p.outer with
  | .reduce o t _ i e =>
    word t (identity o t) fun z =>
      forRange lo hi z (lty t) (fun iv acc next =>
        gen (env.bind i iv) e fun x => op (lty t) (arith o (scalarOf t)) [acc, x] next) k
  | .build _ i inner e =>
    let put (env : Env) (slot : VarId) (acc : VarId) (next : Cont) : G Code :=
      gen env e fun x => op .obj (.box .i32) [x] fun bx =>
        call (.scalar .i32) (storeName f) [out, slot, bx] fun _ => next acc
    word .u64 0 fun z =>
      forRange lo hi z i64 (fun iv acc next =>
        match inner with
        | none => put (env.bind i iv) iv acc next
        | some (m, j) =>
          gen env m fun m => op i64 (.mul .i64) [iv, m] fun base => word .u64 0 fun zero =>
            forRange zero m acc i64 (fun jv acc' next' =>
              op i64 (.add .i64) [base, jv] fun slot =>
                put ((env.bind i iv).bind j jv) slot acc' next') next) k

def countOf : Outer → Exp
  | .reduce _ _ n .. => n
  | .build n .. => n

/-- A new array with one slot per result. -/
def newOut (p : Plan) (env : Env) (n : VarId) (k : Cont) : G Code :=
  let alloc (size : VarId) : G Code :=
    call .obj "lean_native_rt_box" [size] fun bn => word .u64 0 fun z =>
      call .obj "lean_native_rt_box" [z] fun bz => call .obj "lean_native_rt_mk_array" [bn, bz] k
  match p.outer with
  | .build _ _ (some (m, _)) _ => gen env m fun m => op i64 (.mul .i64) [n, m] alloc
  | _ => alloc n

def seqDecl (p : Plan) (refs : List ArrRef) (f : String) : Decl :=
  let np := p.params.length
  let params : List Param := p.params.zipIdx.map fun (k, i) => { id := i, ty := Plan.paramTy k, borrow := true }
  let code := (enter p refs (List.range np) fun env =>
    gen env (countOf p.outer) fun n => word .u64 0 fun zero =>
      match p.outer with
      | .reduce .. => body f p env zero n 0 fun r => pure (.ret r)
      | .build .. => newOut p env n fun out => body f p env zero n out fun _ => pure (.ret out)).run' { v := np }
  { name := seqName f, params, retTy := p.retTy, body := code }

/-- Positions of the object and of the word parameters. -/
def objParams (p : Plan) : List Nat := (p.params.zipIdx.filter (·.1 != .u64)).map (·.2)
def wordParams (p : Plan) : List Nat := (p.params.zipIdx.filter (·.1 == .u64)).map (·.2)

def isBuild (p : Plan) : Bool := match p.outer with | .build .. => true | _ => false

/-- The argument object: object parameters (and the result array), then `n, w, k` and word parameters. -/
def workerDecl (p : Plan) (refs : List ArrRef) (f : String) : Decl :=
  let objs := objParams p
  let nObj := objs.length + (if isBuild p then 1 else 0)
  let np := p.params.length
  let args : VarId := 0
  let load : G Code := do
    let vals : List VarId ← (List.range np).mapM fun _ => newVar
    let out ← newVar
    let n ← newVar
    let w ← newVar
    let kv ← newVar
    let main ← enter p refs vals fun env =>
      op i64 (.udiv .i64) [n, w] fun chunk => op i64 (.mul .i64) [kv, chunk] fun lo =>
        word .u64 1 fun one => op i64 (.add .i64) [kv, one] fun k1 => op i1 (.eq .i64) [k1, w] fun last =>
          op i64 (.add .i64) [lo, chunk] fun end_ => op i64 (.select .i64) [last, n, end_] fun hi =>
            body f p env lo hi out fun r =>
              match p.outer with
              | .reduce _ t .. =>
                if t == .u64 then pure (.ret r) else op i64 (.zext .i32 .i64) [r] fun r => pure (.ret r)
              | .build .. => word .u64 0 fun z => pure (.ret z)
    let words := n :: w :: kv :: (wordParams p).map fun i => vals.getD i 0
    let loadWords := words.zipIdx.foldr
      (fun (v, s) acc => .letOp v i64 (.projScalar (8 * nObj + 8 * s) .i64) [args] acc) main
    let loadOut := if isBuild p then .letOp out .obj (.projObj objs.length) [args] loadWords else loadWords
    return objs.zipIdx.foldr (fun (i, s) acc => .letOp (vals.getD i 0) .obj (.projObj s) [args] acc) loadOut
  { name := workerName f, params := [{ id := args, ty := .obj, borrow := true }], retTy := i64
    body := load.run' { v := 1 } }

def parentDecl (p : Plan) (ns : List Need) (refs : List ArrRef) (f : String) (W minN : Nat)
    (params : List Param) : Decl :=
  let vals := params.map (·.id)
  let owned := (params.filter fun q => q.ty == .obj && !q.borrow).map (·.id)
  let objs := objParams p
  let first := vals.foldl max 0 + 1
  let z2 := first
  let finish (r : VarId) : G Code := pure (owned.foldr (fun v acc => .rcDec v 1 acc) (.ret r))
  let seqCall (k : Cont) : G Code := call p.retTy (seqName f) vals k
  let fallback : G Code := call p.retTy (origName f) vals fun r => pure (.ret r)
  let parallel (env : Env) (n : VarId) (k : Cont) : G Code := do
    let t : Ty := match p.outer with | .reduce _ t .. => t | _ => .u64
    let run (out : VarId) : G Code := do
      word .u64 W fun w => do
        let rec collect (z : VarId) : List (Nat × VarId × VarId × VarId) → Cont → G Code
          | [], k => k z
          | (_, c, a, s) :: rest, k => do
            let jn ← newJp
            let got ← newVar
            let narrow (v : VarId) (k : Cont) : G Code :=
              if t == .u32 then op (lty .u32) (.trunc .i64 .i32) [v] k else k v
            let after ← narrow got fun x =>
              match p.outer with
              | .reduce o .. => op (lty t) (arith o (scalarOf t)) [z, x] fun z' => collect z' rest k
              | .build .. => collect z rest k
            let joined ← call (.scalar .i32) (joinName f) [c] fun _ => op i64 (.projScalar 8 .i64) [c] fun v =>
              pure (.jmp jn [v])
            let inline_ ← call i64 (workerName f) [a] fun v => pure (.jmp jn [v])
            return .jp jn [{ id := got, ty := i64 }] (.rcDec c 1 (.rcDec a 1 after))
              (.cases s [.litAlt (.word .i32 0) joined] (some inline_))
        let rec start : List Nat → List (Nat × VarId × VarId × VarId) → Cont → G Code
          | [], done_, k =>
            let init := match p.outer with | .reduce o t .. => (t, identity o t) | _ => (.u64, 0)
            word init.1 init.2 fun z => collect z done_.reverse k
          | i :: rest, done_, k =>
            word .u64 i fun kv => do
              let c ← newVar
              let a ← newVar
              let s ← newVar
              let objVals := objs.map (fun i => vals.getD i 0) ++ (if isBuild p then [out] else [])
              let words := n :: w :: kv :: (wordParams p).map fun i => vals.getD i 0
              let tail ← start rest ((i, c, a, s) :: done_) k
              let started : Code := .alloc c 0 [] [(z2, .i64), (z2, .i64)]
                (.alloc a 0 objVals (words.map (·, .i64)) (.call s (.scalar .i32) (spawnName f) [c, a] tail))
              return (objs.map (fun i => vals.getD i 0)).foldr (fun v acc => .rcInc v 1 acc)
                (if isBuild p then .rcInc out 1 started else started)
        -- `start` needs a zero word for the thread cell; bound below.
        start (List.range W) [] fun r =>
          match p.outer with
          | .reduce .. => k r
          | .build .. => k out
    match p.outer with
    | .reduce .. => run 0
    | .build .. => newOut p env n run
  let main : G Code :=
    enter p refs vals fun env =>
      gen env (countOf p.outer) fun n => do
        let inner : List Exp := match p.outer with
          | .reduce _ _ _ _ e => innerCounts e
          | .build _ _ m e => (m.map (·.1)).toList ++ innerCounts e
        let rec work (acc : VarId) : List Exp → Cont → G Code
          | [], k => k acc
          | c :: r, k => gen env c fun c => op i64 (.mul .i64) [acc, c] fun a => work a r k
        work n inner fun total => word .u64 minN fun mn => word .u64 W fun w =>
          op i1 (.ule .i64) [mn, total] fun big => op i1 (.ule .i64) [w, n] fun wide =>
            op i1 (.band .i1) [big, wide] fun go =>
              branch go p.retTy (parallel env n) seqCall finish
  let guarded : G Code := do
    let z2Init ← main
    pure (.letLit z2 i64 (.word .i64 0) z2Init)
  let natChecks (rest : G Code) : G Code :=
    let rec chk : List (PKind × VarId) → G Code
      | [] => rest
      | (.nat, v) :: r => call (.scalar .i8) "lean_native_rt_is_scalar" [v] fun sc => do
          let small ← call i64 "lean_native_rt_unbox" [v] fun n => word .u64 (2 ^ 20) fun lim =>
            op i1 (.ule .i64) [n, lim] fun ok => do
              pure (.guard (.varTrue ok) (← chk r) (← fallback))
          pure (.guard (.varTrue sc) small (← fallback))
      | _ :: r => chk r
    chk (p.params.zip vals)
  let boundsChecks (rest : G Code) : G Code :=
    if ns.isEmpty then rest
    else enter p refs vals fun env =>
      let rec chkB : List Need → G Code
        | [] => rest
        | n :: r => gen env n.last fun last => arrSize n.arr (env.arr n.arr) fun sz =>
            op i1 (.ult .i64) [last, sz] fun ok => do
              pure (.guard (.varTrue ok) (← chkB r) (← fallback))
      chkB ns
  { name := f, params, retTy := p.retTy
    body := (natChecks (boundsChecks guarded)).run' { v := first + 1 } }

def needsOrig (p : Plan) (ns : List Need) : Bool := !ns.isEmpty || p.params.contains .nat

end LeanNative.Par
