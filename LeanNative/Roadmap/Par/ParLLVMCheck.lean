import LeanNative.Roadmap.Par.ParLower
/-! # P1: the check of the finished LLVM module

`threadsOk` reads the module that is printed. It does not trust `lowerPar`: it looks at every function,
declaration, global and instruction. It decides the generated-code part of clause (5) of the trust text
and checks 4 to 8 of the assessment as far as one module can show them. There is NO theorem that it
implies clause (5): LLVM code with calls has no semantics in this repository.
Campaign file, not product code yet. -/
namespace ThreadRules
open LeanNative.IR LeanNative.IR.LNIR0
open LeanNative.Backend.LLVMAst LeanNative.Backend.LLVMLower

def opSyms : Operand → List String
  | .global g => [g]
  | .aggCons a b => opSyms a ++ opSyms b
  | _ => []

/-- Every operand of an instruction; no wildcard, so a new instruction must be added here. -/
def operands : LLVMInstr → List Operand
  | .alloca .. => []
  | .load _ _ _ a _ _ | .bitcast _ _ a _ | .zext _ _ a _ | .sext _ _ a _ | .trunc _ _ a _
  | .inttoptr _ _ a _ | .ptrtoint _ _ a _ | .extractvalue _ _ a _ => [a]
  | .store _ _ a b _ _ | .add _ _ _ a b | .sub _ _ _ a b | .mul _ _ _ a b | .udiv _ _ _ a b | .sdiv _ _ _ a b
  | .urem _ _ a b | .srem _ _ a b | .and_ _ _ a b | .or_ _ _ a b | .xor _ _ a b | .shl _ _ _ a b
  | .lshr _ _ _ a b | .ashr _ _ _ a b | .icmp _ _ _ a b | .fadd _ _ a b | .fsub _ _ a b | .fmul _ _ a b
  | .fdiv _ _ a b | .fcmp _ _ _ a b | .atomicrmw _ _ a _ b _ _ _ | .extractelement _ _ _ a _ b
  | .shufflevector _ _ _ _ a b _ | .insertvalue _ _ a _ b _ | .vbin _ _ _ _ a b => [a, b]
  | .getelementptr _ _ _ a is _ => a :: is.map (·.2)
  | .select _ c _ a b | .insertelement _ _ _ a b _ c => [c, a, b]
  | .call _ _ _ args _ _ _ => args.map (·.2)

def callee : LLVMInstr → List String | .call _ _ g .. => [g] | _ => []

def termOps : Terminator → List Operand
  | .br _ | .brNoUnroll _ | .unreachable | .ret none => []
  | .condBr c _ _ | .switch _ c _ _ => [c]
  | .ret (some (_, v)) => [v]

/-- Every symbol a function names, called or not. -/
def fnSyms (fn : LLVMFn) : List String := fn.blocks.flatMap fun b =>
  (b.phis.flatMap fun p => p.incomings.flatMap (opSyms ·.1)) ++
  (b.body.flatMap fun i => callee i ++ (operands i).flatMap opSyms) ++ (termOps b.term).flatMap opSyms

/-- Word code only: arithmetic without flags, comparisons, choices, and aligned loads of the three
    argument words. `ps` are the addresses made so far, each `args + 8`, `+ 16` or `+ 24`. -/
def wordInstr (arg : String) (ps : List String) : LLVMInstr → Option (List String)
  | .getelementptr r true (.int .i8) (.reg a) [(.i64, .constInt .i64 n)] 0 =>
    if a = arg ∧ n.toNat ∈ [8, 16, 24] then some (r :: ps) else none
  | .load _ false (.int .i64) (.reg p) 8 0 => if p ∈ ps then some ps else none
  | .add _ fl .i64 _ _ | .sub _ fl .i64 _ _ | .mul _ fl .i64 _ _ => if fl == .none then some ps else none
  | .udiv _ false .i64 _ _ | .urem _ .i64 _ _ | .and_ _ .i64 _ _ | .or_ _ .i64 _ _ | .xor _ .i64 _ _
  | .icmp _ _ (.int .i64) _ _ | .select _ _ (.int .i64) _ _ => some ps
  | _ => none

def wordOp : Operand → Bool | .reg _ | .constInt .. => true | _ => false

/-- The worker: one pointer parameter, used for nothing but the three loads. -/
def workerFnOk (fn : LLVMFn) : Bool :=
  match fn.params with
  | [⟨a, .ptr 0, []⟩] =>
    let isArg (o : Operand) := o == .reg a
    fn.retTy == w64 && fn.retExtAttr.isNone && fn.cc == .ccc &&
    fn.blocks.all fun b =>
      (b.body.foldlM (wordInstr a) []).isSome &&
      (b.body.all fun i => match i with
        | .getelementptr .. | .load .. => true
        | i => (operands i).all fun o => wordOp o && !isArg o) &&
      (b.phis.all fun p => p.ty == w64 && p.incomings.all fun (o, _) => wordOp o && !isArg o) &&
      match b.term with
      | .br _ | .brNoUnroll _ => true
      | .condBr c _ _ => wordOp c && !isArg c
      | .ret (some (.int .i64, v)) => wordOp v && !isArg v
      | _ => false
  | _ => false

/-- Every division is by a register set two instructions earlier to `d = 0 ? 1 : d`, and the value for
    zero is chosen afterwards: zero for the quotient, the dividend for the remainder. -/
def divsOk : List LLVMInstr → Bool
  | .icmp z .eq (.int w) d c0 :: .select s (.reg z1) (.int w1) c1 d1 ::
      .udiv q ex w3 _ (.reg s1) :: .select _ (.reg z2) (.int w4) c2 (.reg q1) :: k =>
    c0 == .constInt w 0 && c1 == .constInt w 1 && c2 == .constInt w 0 &&
      z == z1 && z == z2 && s == s1 && q == q1 && z != s && z != q && d == d1 && !ex &&
      [w1, w3, w4].all (· == w) && divsOk k
  | .icmp z .eq (.int w) d c0 :: .select s (.reg z1) (.int w1) c1 d1 ::
      .urem q w3 a (.reg s1) :: .select _ (.reg z2) (.int w4) a1 (.reg q1) :: k =>
    c0 == .constInt w 0 && c1 == .constInt w 1 &&
      z == z1 && z == z2 && s == s1 && q == q1 && z != s && z != q && d == d1 && a == a1 &&
      [w1, w3, w4].all (· == w) && divsOk k
  | .udiv .. :: _ | .sdiv .. :: _ | .urem .. :: _ | .srem .. :: _ => false
  | _ :: k => divsOk k
  | [] => true

def plainCall : LLVMInstr → Bool
  | .call _ _ _ _ cc r as => cc == .ccc && r.isNone && as.all Option.isNone
  | _ => true

/-- A call of `f` as `f` is defined: one word in, one word out, C convention, no attribute. -/
def callOfOk (f : String) : LLVMInstr → Bool
  | i@(.call _ ty g args _ _ _) => g != f || (plainCall i && ty == w64 && args.map (·.1) == [w64])
  | _ => true

/-- `m` is the last LNIR0 module, `ll` the module that is printed. -/
def threadsOk (m : Module) (ll : LLVMModule) (f : String) (e : LeanNative.Replace.Exp) (W minN : Nat) : Bool :=
  let sigs := m.decls.map fun d => (d.name, d.params.map (·.ty), d.retTy)
  let libc := ["pthread_create", "pthread_join", "abort"]
  let own := [seqName f, workerName f, startName f, spawnName f, joinName f]
  let get (n : String) := ll.fns.find? (·.name == n)
  let names := ll.fns.map (·.name) ++ ll.externs.map (·.name) ++ ll.globals.map (·.name)
  parOk m f e W minN && decide names.Nodup &&
  -- the fixed functions and the exact types of the three libc functions
  [startFn f, spawnFn f, joinFn f].all (fun g => get g.name == some g) &&
  threadExterns.all (fun x => ll.externs.contains x) &&
  names.all (fun n => !reserved n) &&
  -- the target of the trust text, and every call of `f` in the module
  ll.triple == TargetArch.x86_64.triple && ll.dataLayout == TargetArch.x86_64.dataLayout &&
  ll.fns.all (fun g => g.blocks.all (·.body.all (callOfOk f))) &&
  -- who may name what
  ll.fns.all (fun g =>
    let s := fnSyms g
    let may : List String :=
      if g.name = f then [seqName f, workerName f, spawnName f, joinName f]
      else if g.name = startName f then [workerName f]
      else if g.name = spawnName f then ["pthread_create", startName f]
      else if g.name = joinName f then ["pthread_join", "abort"]
      else []
    -- nothing names a symbol that the module neither defines nor declares, or a removed thread operation
    s.all (fun n => names.contains n && !reserved n) &&
    (libc ++ own).all fun n => !s.contains n || may.contains n) &&
  ll.globals.all (fun g => (g.init.toList.flatMap opSyms).all fun n => !(libc ++ own).contains n) &&
  -- `f`, `f__seq` and the worker are the code of the checked declarations
  (match get (workerName f), lowerDeclToFn sigs (loopWorker (workerName f) (chunkK e)) with
    | some g, some (g0, _) => workerFnOk g && pureWorker g0 == some g
    | _, _ => false) &&
  (match get (seqName f), lowerDeclToFn sigs (LeanNative.Replace.lower (seqName f) (seqK e)) with
    | some g, some (g0, _) => g0 == g && g.blocks.all (·.body.all (!isCall ·))
    | _, _ => false) &&
  (match get f, lowerDeclToFn sigs (parDecl f e W minN)
      (externSigs := [("thread_start:" ++ workerName f, [.obj, .obj], .scalar .i32), ("thread_join", [.obj], .scalar .i32)]) with
    | some g, some (g0, _) =>
      { g0 with blocks := g0.blocks.map fun b => { b with body := b.body.map (redirect f) } } == g &&
      g.blocks.all fun b => b.body.all fun i => plainCall i && (callee i).all fun c =>
        [seqName f, workerName f, spawnName f, joinName f, "lean_native_rt_alloc_ctor", "lean_native_rt_ctor_set_uint64",
         "lean_native_rt_ctor_get_uint64", "lean_native_rt_dec"].contains c
    | _, _ => false) &&
  [f, seqName f, workerName f].all fun n => (get n).any fun g => g.blocks.all (divsOk ·.body)

/-! ## The check answers both ways -/

def llOf (e : LeanNative.Replace.Exp) : Option (Module × LLVMModule) := do
  let m ← installPar (beforeE e) "f" e 4 65536
  return (m, ← lowerPar m "f" e 4 65536)
def onFn (n : String) (g : LLVMFn → LLVMFn) (ll : LLVMModule) : LLVMModule :=
  { ll with fns := ll.fns.map fun x => if x.name = n then g x else x }
def onBody (n : String) (g : List LLVMInstr → List LLVMInstr) : LLVMModule → LLVMModule :=
  onFn n fun x => { x with blocks := x.blocks.map fun b => { b with body := g b.body } }
def modE : LeanNative.Replace.Exp := .bin .mod (.param 0) (.bin .add .idx (.lit 1))
def try_ (e : LeanNative.Replace.Exp) (g : LLVMModule → LLVMModule) : Option Bool :=
  (llOf e).map fun (m, ll) => threadsOk m (g ll) "f" e 4 65536
def firstIn (n : String) (i : LLVMInstr) := onFn n fun x => { x with blocks := match x.blocks with
  | b :: k => { b with body := i :: b.body } :: k | [] => [] }

#eval [sqE, modE, .bin .div (.param 0) .idx].map fun e => try_ e id -- all true
#eval try_ sqE (firstIn "g" (.call (some "q") w64 "f" [(w64, .constInt .i64 1)])) -- control: true
#eval -- every line must be false
  [ try_ sqE (firstIn "g" (.call none .void "abort" [])),
    try_ sqE (firstIn "g" (.call (some "q") w64 "f__seq" [(w64, .constInt .i64 1)])),
    try_ sqE (firstIn "g" (.call none .void "puts" [(ptrTy, .global "f__par_start")])),
    try_ sqE (firstIn "g" (.ptrtoint "q" 0 (.global "pthread_join") .i64)),
    try_ sqE (firstIn "g" (.ptrtoint "q" 0 (.global "thread_join") .i64)),
    try_ sqE (firstIn "g" (.ptrtoint "q" 0 (.global "nowhere") .i64)),
    try_ sqE (firstIn "g" (.call (some "q") w64 "f" [(w64, .constInt .i64 1)] .fastcc)),
    try_ sqE (firstIn "g" (.call (some "q") w64 "f" [(ptrTy, .constNull)])),
    try_ sqE (firstIn "g" (.call (some "q") w32 "f" [(w64, .constInt .i64 1)])),
    try_ sqE (firstIn "g" (.call (some "q") w64 "f" [(w64, .constInt .i64 1)] .ccc (some .noundef))),
    try_ sqE (firstIn "g" (.call (some "q") w64 "f" [(w64, .constInt .i64 1)] .ccc none [some .noundef])),
    try_ sqE (fun l => { l with triple := "i686-unknown-linux-gnu" }),
    try_ sqE (fun l => { l with dataLayout := "" }),
    try_ sqE (firstIn "f__par_worker" (.call none .void "puts" [])),
    try_ sqE (firstIn "f__par_worker" (.store false w64 (.constInt .i64 1) (.reg "v25_0") 8)),
    try_ sqE (firstIn "f__par_start" (.alloca "x" w64 8)),
    try_ sqE (firstIn "f" (.call none .void "lean_native_rt_inc" [])),
    try_ sqE (onFn "f__par_worker" fun x => { x with params := x.params.map fun p => { p with ty := w64 } }),
    try_ sqE (onFn "f__par_join" fun x => { x with blocks := x.blocks.take 2 }),
    try_ sqE (onBody "f__par_worker" (·.map fun | .mul r _ w a b => .mul r .nuw w a b | i => i)),
    try_ modE (onBody "f__par_worker" (·.map fun | .urem r w a _ => .urem r w a (.constInt .i64 0) | i => i)),
    try_ modE (onBody "f__seq" (·.map fun | .select r c t _ b => .select r c t (.constInt .i64 0) b | i => i)),
    try_ sqE (fun l => { l with externs := l.externs.map fun x => if x.name = "pthread_join" then { x with retTy := w64 } else x }),
    try_ sqE (fun l => { l with externs := l.externs ++ [{ name := "f__seq", retTy := w64, paramTys := [] }] }),
    try_ sqE (fun l => { l with globals := [{ name := "p", ty := ptrTy, init := some (.global "f__par_worker") }] }),
    try_ sqE (fun l => { l with fns := l.fns.filter (·.name ≠ "f__par_spawn") }),
    (llOf sqE).map fun (m, ll) => threadsOk m ll "f" sqE 3 65536,
    (llOf sqE).map fun (m, ll) => threadsOk m ll "f" sqE 4 65535,
    (llOf sqE).map fun (m, ll) => threadsOk m ll "f" modE 4 65536 ]
end ThreadRules
