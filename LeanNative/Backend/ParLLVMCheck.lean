import LeanNative.Backend.ParLower
/-! # P1: the check of the finished LLVM module

`threadsOk` reads the module that is printed. It does not trust `lowerPar`: it looks at every function,
declaration, global and instruction. It decides the generated-code part of clause (5) of the trust text
that one module can show. Proved (`Proofs/Par/LL/Check.lean`: `threads_ok_checked` for a sum, `threads_ok_fold`
for a fold): in an accepted module a call of `f` returns the value of the sequential loop (for a fold: of the
source's step over the bytes, then its last expression), given the premises `Runtime` and `Threads`.
No theorem says that real threads satisfy `Threads`; that is what clause (5) trusts.
-/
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
  | .inttoptr _ _ a _ | .ptrtoint _ _ a _ | .extractvalue _ _ a _ | .prefetch a _ _ => [a]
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

/-- The registers that hold the word at byte 32 of the arguments `a`: the address of the first byte of the array. -/
def viewRegs (a : String) (fn : LLVMFn) : List String :=
  let is := fn.blocks.flatMap (·.body)
  let ps := is.filterMap fun
    | .getelementptr r false (.int .i8) (.reg x) [(.i64, .constInt .i64 n)] 0 => if x = a ∧ n.toNat = 32 then some r else none
    | _ => none
  is.filterMap fun
    | .load r false (.int .i64) (.reg p) 8 0 => if p ∈ ps then some r else none
    | _ => none

/-- Removes the reads of single bytes behind the address `view`: the only form in which a worker touches memory
    outside its arguments. A register of one read is used in the next instruction and, but for the byte itself,
    nowhere else, or the instruction that uses it is refused later. -/
def dropReads (view : List String) : List LLVMInstr → List LLVMInstr
  | .inttoptr b .i64 (.reg v) 0 :: .getelementptr q false (.int .i8) (.reg b1) [(.i64, j)] 0 ::
      .load c false (.int .i8) (.reg q1) 1 0 :: .zext r .i8 (.reg c1) .i64 :: k =>
    if v ∈ view ∧ b1 = b ∧ q1 = q ∧ c1 = c then
      -- the index stays, as an operand to check
      .add r .none .i64 j (.constInt .i64 0) :: dropReads view k
    else .inttoptr b .i64 (.reg v) 0 :: dropReads view
      (.getelementptr q false (.int .i8) (.reg b1) [(.i64, j)] 0 :: .load c false (.int .i8) (.reg q1) 1 0 :: .zext r .i8 (.reg c1) .i64 :: k)
  | i :: k => i :: dropReads view k
  | [] => []

/-- Word code only: arithmetic without flags, comparisons, choices, and aligned loads of the three
    argument words. `ps` are the addresses made so far, each `args + 8`, `+ 16`, `+ 24` or, for a view, `+ 32`. -/
def wordInstr (arg : String) (view : Bool) (ps : List String) : LLVMInstr → Option (List String)
  | .getelementptr r false (.int .i8) (.reg a) [(.i64, .constInt .i64 n)] 0 =>
    if a = arg ∧ (n.toNat ∈ [8, 16, 24] ∨ (view = true ∧ n.toNat = 32)) then some (r :: ps) else none
  | .load _ false (.int .i64) (.reg p) 8 0 => if p ∈ ps then some ps else none
  | .add _ fl .i64 _ _ | .sub _ fl .i64 _ _ | .mul _ fl .i64 _ _ => if fl == .none then some ps else none
  | .udiv _ false .i64 _ _ | .urem _ .i64 _ _ | .and_ _ .i64 _ _ | .or_ _ .i64 _ _ | .xor _ .i64 _ _
  | .icmp _ _ (.int .i64) _ _ | .select _ _ (.int .i64) _ _ => some ps
  | _ => none

def wordOp : Operand → Bool | .reg _ | .constInt .. => true | _ => false

/-- The worker: one pointer parameter, used for nothing but the loads of its words, and with `view` reads of
    single bytes behind the address in the last word. -/
def workerFnOk (view : Bool) (fn : LLVMFn) : Bool :=
  match fn.params with
  | [⟨a, .ptr 0, []⟩] =>
    let isArg (o : Operand) := o == .reg a
    let plain := if view then dropReads (viewRegs a fn) else id
    fn.retTy == w64 && fn.retExtAttr.isNone && fn.cc == .ccc &&
    fn.blocks.all fun b =>
      ((plain b.body).foldlM (wordInstr a view) []).isSome &&
      ((plain b.body).all fun i => match i with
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

/-- A call of `f` as `f` is defined: one word or object in, one word out, C convention, no attribute. -/
def callOfOk (f : String) (p : Plan) : LLVMInstr → Bool
  | i@(.call _ ty g args _ _ _) => g != f || (plainCall i && match p with
      | .sum _ => ty == w64 && args.map (·.1) == [w64]
      | .fold _ => ty == llvmTypeOfLNIR p.ret && args.map (·.1) == [ptrTy])
  | _ => true

/-- The runtime functions that the parent calls, with the types of the C code. -/
def rtExterns : List LLVMExtern :=
  [{ name := "lean_native_rt_alloc_ctor", retTy := ptrTy, paramTys := [w32, w32, w32] },
   { name := "lean_native_rt_ctor_set_uint64", retTy := .void, paramTys := [ptrTy, w32, w64] },
   { name := "lean_native_rt_ctor_get_uint64", retTy := w64, paramTys := [ptrTy, w32] },
   { name := "lean_native_rt_dec", retTy := .void, paramTys := [ptrTy] }]

/-- They are declared, not defined, `f` is not named like an LLVM intrinsic, and nothing but create and
join is done to threads: a detached or cancelled thread cannot be joined as the proof assumes. -/
def rtOk (ll : LLVMModule) (f : String) : Bool :=
  (ll.externs.all fun x => !"pthread_".toList.isPrefixOf x.name.toList ||
    x.name == "pthread_create" || x.name == "pthread_join") &&
  rtExterns.all (fun x => ll.externs.contains x) && !"llvm.".toList.isPrefixOf f.toList

/-- `m` is the last LNIR0 module, `ll` the module that is printed. -/
def threadsOk (m : Module) (ll : LLVMModule) (f : String) (p : Plan) (W minN : Nat) : Bool :=
  let sigs := m.decls.map fun d => (d.name, d.params.map (·.ty), d.retTy)
  let libc := ["pthread_create", "pthread_join", "abort"]
  let own := madeNames f
  let get (n : String) := ll.fns.find? (·.name == n)
  let names := ll.fns.map (·.name) ++ ll.externs.map (·.name) ++ ll.globals.map (·.name)
  parOk m f p W minN && decide names.Nodup &&
  -- the fixed functions and the exact types of the three libc functions
  [startFn f, spawnFn f, joinFn f].all (fun g => get g.name == some g) &&
  threadExterns.all (fun x => ll.externs.contains x) &&
  names.all (fun n => !reserved n) &&
  -- the target of the trust text, and every call of `f` in the module
  ll.triple == TargetArch.x86_64.triple && ll.dataLayout == TargetArch.x86_64.dataLayout &&
  ll.fns.all (fun g => g.blocks.all (·.body.all (callOfOk f p))) &&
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
  (match get (workerName f), lowerDeclToFn sigs (loopWorker (workerName f) (chunkK p)) (externSigs := opSigs f p) with
    | some g, some (g0, _) => workerFnOk (!p.extra.isEmpty) g && pureWorker (onBlocks readOp g0) == some g
    | _, _ => false) &&
  (match get (seqName f), lowerDeclToFn sigs (LeanNative.Replace.lower (seqName f) (seqK p)) (externSigs := opSigs f p) with
    | some g, some (g0, _) => onBlocks readOp g0 == g && g.blocks.all (·.body.all (!isCall ·))
    | _, _ => false) &&
  (match get f, lowerDeclToFn sigs (parDecl f p W minN)
      (externSigs := opSigs f p) with
    | some g, some (g0, _) =>
      let g0 := onBlocks readOp g0
      { g0 with blocks := g0.blocks.map fun b => { b with body := b.body.map (redirect f) } } == g &&
      g.blocks.all fun b => b.body.all fun i => plainCall i && (callee i).all fun c =>
        [seqName f, workerName f, spawnName f, joinName f, "lean_native_rt_alloc_ctor", "lean_native_rt_ctor_set_uint64",
         "lean_native_rt_ctor_get_uint64", "lean_native_rt_dec"].contains c
    | _, _ => false) &&
  ([f, seqName f, workerName f].all fun n => (get n).any fun g => g.blocks.all (divsOk ·.body)) && rtOk ll f

end ThreadRules
