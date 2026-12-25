import LeanNative.Backend.ParLLVMCheck
import LeanNative.Driver.ParRecognise
import LeanNative.Proofs.Par.Recognise
import LeanNative.Driver.Par

/-! `parOk`, `installPar`, `threadsOk` and `markPar` answer both ways. -/
namespace ThreadRules.Tests
open ThreadRules LeanNative.IR LeanNative.IR.LNIR0
open LeanNative.Replace (Exp K lower)
open LeanNative.Backend.LLVMAst LeanNative.Backend.LLVMLower

def beforeE (e : Exp) : Module := { moduleName := "Main", decls := [
  { name := "g", params := [{ id := 0, ty := i64 }], retTy := i64, body := .ret 0 }, lower "f" (seqK e)] }
def before : Module := beforeE sqE
def after (W minN : Nat) : Module := (installPar before "f" sqE W minN).getD before
def spoil (g : Decl → Decl) (m : Module) (name : String) : Module :=
  { m with decls := m.decls.map fun d => if d.name = name then g d else d }

#guard [1, 2, 3, 4, 8, 16].all fun W => (installPar before "f" sqE W 65536).isSome

/-- `h` calls `f`, listed as ingestion does it. -/
def called (t : List LNIRType × LNIRType) : Module :=
  { before with
    decls := before.decls ++ [{ name := "h", params := [{ id := 0, ty := i64 }], retTy := i64, body := .call 1 i64 "f" [0] (.ret 1) }]
    externSigs := [("f", t), ("lean_other", [.obj], .obj)] }

#guard ((installPar (called ([i64], i64)) "f" sqE 4 65536).map fun m => (m.externSigs.map (·.1), m.decls.map (·.name)))
  == some (["lean_other"], ["g", "f__seq", "f__par_worker", "f", "h"])
-- an entry with another type
#guard !(installPar (called ([.obj], i64)) "f" sqE 4 65536).isSome
#guard !(installPar (called ([i64], .obj)) "f" sqE 4 65536).isSome

/-- Another declaration with this body. -/
def withG (c : Code) : Bool := parOk (spoil (fun d => { d with body := c }) (after 4 65536) "g") "f" sqE 4 65536

#guard withG (.call 1 i64 "f" [0] (.ret 1))
#guard [ Code.call 1 i64 "thread_start:f__par_worker" [0, 0] (.ret 0), .call 1 i64 "thread_start:x" [0, 0] (.ret 0),
  .call 1 i64 "thread_join" [0] (.ret 0),
  .guard (.wordUlt .i64 0 0) (.ret 0) (.call 1 i64 "thread_join" [0] (.ret 0)) ].all (!withG ·)
-- every made name, called and taken as an address
#guard (madeNames "f").all fun s => !withG (.call 1 i64 s [0] (.ret 1)) && !withG (.letOp 1 .obj (.fnAddr s) [] (.ret 0))
#guard (madeNames "f").all fun s =>
  !parOk { after 4 65536 with externSigs := [(s, [], i64)] } "f" sqE 4 65536
-- every made name, declared by the program: `parOk` refuses it, not a later step
#guard (madeNames "f").all fun s =>
  let taken := { before with decls := before.decls ++ [{ name := s, params := [], retTy := i64, body := .ret 0 }] }
  !(installPar taken "f" sqE 4 65536).isSome &&
    !parOk { after 4 65536 with decls := (after 4 65536).decls ++ taken.decls.drop before.decls.length } "f" sqE 4 65536

#guard
  let m := after 4 65536
  [ parOk before "f" sqE 4 65536, parOk m "f" sqE 3 65536, parOk m "f" sqE 4 65535,
    parOk m "f" (.bin .add .idx .idx) 4 65536, parOk m "g" sqE 4 65536,
    parOk (spoil (fun d => { d with body := .ret 0 }) m "f") "f" sqE 4 65536,
    parOk (spoil (fun d => lower d.name (chunkK sqE)) m "f__seq") "f" sqE 4 65536,
    parOk (spoil (fun d => loopWorker d.name (seqK sqE)) m "f__par_worker") "f" sqE 4 65536,
    parOk (spoil (fun d => { d with recursive := true }) m "f__par_worker") "f" sqE 4 65536,
    parOk { m with decls := m.decls ++ m.decls.take 1 } "f" sqE 4 65536,
    parOk { m with externSigs := [("thread_join", [], i64)] } "f" sqE 4 65536,
    parOk { m with constReads := [("thread_start:f__par_worker", "", "")] } "f" sqE 4 65536,
    (installPar before "f" sqE 0 65536).isSome, (installPar before "h" sqE 4 65536).isSome,
    (installPar (beforeE .acc) "f" .acc 4 65536).isSome, (installPar (beforeE (.bin .add .idx .idx)) "f" sqE 4 65536).isSome,
    (installPar (spoil (fun d => { d with body := .ret 0 }) before "f") "f" sqE 4 65536).isSome,
    (installPar (spoil (fun d => { d with recursive := true }) before "f") "f" sqE 4 65536).isSome,
    (installPar { before with externSigs := [("f__seq", [i64], i64)] } "f" sqE 4 65536).isSome,
    (installPar (after 4 65536) "f" sqE 4 65536).isSome ].all (!·)

-- a declaration named like a runtime shim: the code generator would declare no extern for a call of it
def shimNamed : Decl :=
  { name := "lean_native_rt_dec", params := [{ id := 0, ty := .obj }], retTy := .obj, body := .ret 0 }
#guard !parOk { after 4 65536 with decls := (after 4 65536).decls ++ [shimNamed] } "f" sqE 4 65536
#guard !(installPar { before with decls := before.decls ++ [shimNamed] } "f" sqE 4 65536).isSome
#guard !(lowerPar { after 4 65536 with decls := (after 4 65536).decls ++ [shimNamed] } "f" sqE 4 65536).isSome

/-! ## Made names in the program's own C text and objects -/

#guard madeNamesFree "uint64_t l_f(uint64_t); uint64_t l_f___boxed(uint64_t); int l_f__seq2; int xl_f__seq;" "l_f"
#guard (madeNames "l_f").all fun n =>
  [s!"LEAN_EXPORT uint64_t {n}(uint64_t x)\{", s!"uint64_t {n}(uint64_t);", s!"  x_1 = {n}(x_2);", s!"&{n}"].all
    fun c => !madeNamesFree c "l_f"

/-- `objectsOk` with `lnir.o` as it should be and one more object. -/
def linked (other : List (String × String)) : Bool :=
  let ours := ("l_f" :: madeNames "l_f").map (("T", ·)) ++ LeanNative.Driver.Par.libcNames.map (("U", ·))
  LeanNative.Driver.Par.objectsOk #[("d/lnir.o", some ours), ("d/imported.o", some other)] "l_f"

#guard linked [("T", "l_other"), ("U", "l_f__seq")]
#guard (madeNames "l_f").all fun n => !linked [("T", n)] && !linked [("W", n)]

/-! ## `threadsOk` -/

def llOf (e : Exp) : Option (Module × LLVMModule) := do
  let m ← installPar (beforeE e) "f" e 4 65536
  return (m, ← lowerPar m "f" e 4 65536)
def onFn (n : String) (g : LLVMFn → LLVMFn) (ll : LLVMModule) : LLVMModule :=
  { ll with fns := ll.fns.map fun x => if x.name = n then g x else x }
def onBody (n : String) (g : List LLVMInstr → List LLVMInstr) : LLVMModule → LLVMModule :=
  onFn n fun x => { x with blocks := x.blocks.map fun b => { b with body := g b.body } }
def modE : Exp := .bin .mod (.param 0) (.bin .add .idx (.lit 1))
def try_ (e : Exp) (g : LLVMModule → LLVMModule) : Option Bool :=
  (llOf e).map fun (m, ll) => threadsOk m (g ll) "f" e 4 65536
def firstIn (n : String) (i : LLVMInstr) := onFn n fun x => { x with blocks := match x.blocks with
  | b :: k => { b with body := i :: b.body } :: k | [] => [] }

#guard [sqE, modE, .bin .div (.param 0) .idx].all fun e => try_ e id == some true
#guard try_ sqE (firstIn "g" (.call (some "q") w64 "f" [(w64, .constInt .i64 1)])) == some true
#guard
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
    try_ sqE (onBody "f__par_worker" (·.map fun | .getelementptr r _ t a is k => .getelementptr r true t a is k | i => i)),
    try_ modE (onBody "f__par_worker" (·.map fun | .urem r w a _ => .urem r w a (.constInt .i64 0) | i => i)),
    try_ modE (onBody "f__seq" (·.map fun | .select r c t _ b => .select r c t (.constInt .i64 0) b | i => i)),
    try_ sqE (fun l => { l with externs := l.externs.map fun x => if x.name = "pthread_join" then { x with retTy := w64 } else x }),
    try_ sqE (fun l => { l with externs := l.externs ++ [{ name := "f__seq", retTy := w64, paramTys := [] }] }),
    try_ sqE (fun l => { l with externs := l.externs ++ [{ name := "pthread_detach", retTy := w32, paramTys := [w64] }] }),
    try_ sqE (fun l => { l with globals := [{ name := "p", ty := ptrTy, init := some (.global "f__par_worker") }] }),
    try_ sqE (fun l => { l with fns := l.fns.filter (·.name ≠ "f__par_spawn") }),
    -- a runtime function defined in the module, or declared with other types
    try_ sqE (fun l => { l with
      externs := l.externs.filter (·.name ≠ "lean_native_rt_ctor_get_uint64")
      fns := l.fns ++ [{ name := "lean_native_rt_ctor_get_uint64", retTy := w64, params := [{ name := "p", ty := ptrTy }, { name := "n", ty := w32 }], blocks := [{ label := "entry", term := .ret (some (w64, .constInt .i64 0)) }] }] }),
    try_ sqE (fun l => { l with externs := l.externs.map fun x => if x.name = "lean_native_rt_ctor_get_uint64" then { x with retTy := w32 } else x }),
    (llOf sqE).map fun (m, ll) => threadsOk m ll "f" sqE 3 65536,
    (llOf sqE).map fun (m, ll) => threadsOk m ll "f" sqE 4 65535,
    (llOf sqE).map fun (m, ll) => threadsOk m ll "f" modE 4 65536 ].all (· == some false)

/-! ## Receipt text and object check -/

open LeanNative.Driver.Par (workersOf) in
def refusal (glibc : Bool) (v : String) : Option String :=
  match workersOf ["--dataflow-workers=" ++ v] .hybrid true false glibc with
  | .error e => some e
  | .ok _ => none
#guard refusal true "4" == none
#guard ["1", "4"].all fun v =>
  refusal false v == some "[lean-native] --dataflow-workers needs an x86-64 Linux host with glibc"
-- the first `--lto` or `--opt` wins in the driver, so a second one must not pass unread
#guard ["--lto=thin", "--lto", "--opt=-O2"].all fun x =>
  match LeanNative.Driver.Par.workersOf ["--dataflow-workers=1", "--lto=off", "--opt=-O3", x] .hybrid true false true with
  | .error e => e.endsWith "given twice"
  | .ok _ => false
-- coreutils marks a digest whose path contains a backslash or a newline
run_cmd do
  let dir ← IO.FS.createTempDir
  for name in ["plain", "a\\b", "a\nb", "-c"] do
    IO.FS.writeFile (dir / name) "abc"
    let got ← LeanNative.Driver.Par.sha256Of (dir / name).toString
    unless got == "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad" do
      throwError "sha256Of {name.quote}: {got}"
  IO.FS.removeDirAll dir
-- W, min_n and the interface version are in every parallel cache key
#guard (LeanNative.Driver.Par.cacheTag 4 != LeanNative.Driver.Par.cacheTag 8) && LeanNative.Driver.Par.cacheTag 4 != ""
#guard LeanNative.Driver.Par.minItems 4 == 65536 && LeanNative.Driver.Par.minItems 5 == 1048576

#guard LeanNative.Driver.escJson "a\"\\\n\t\r\x00\x1f é" == "a\\\"\\\\\\n\\u0009\\u000d\\u0000\\u001f é"

open LeanNative.Driver.Par (objectsOk)
def ourSyms : List (String × String) :=
  ("f" :: madeNames "f").map ("T", ·) ++ ["pthread_create", "pthread_join", "abort"].map ("U", ·)
def objs (ours other : List (String × String)) : Array LeanNative.Driver.Par.Input :=
  #[("/w/lnir.o", some ours), ("/w/stock.o", some other)]

#guard objectsOk (objs ourSyms [("U", "f"), ("T", "main")]) "f"
#guard
  [ objs ourSyms [("T", "f__seq")], objs ourSyms [("t", "f__par_join")], objs ourSyms [("W", "abort")],
    objs (ourSyms.drop 1) [], objs (("t", "f__seq") :: ourSyms) [], objs (("T", "abort") :: ourSyms) [],
    objs (ourSyms.filter (·.2 != "pthread_join")) [], #[("/w/stock.o", some [])],
    #[("/w/lnir.o", some ourSyms), ("/w/stock.o", none)] ].all (!objectsOk · "f")

/-! ## `threadStackOk` -/

open LeanNative.Driver.Par (threadStackOk threadStack? asmOf) in
/-- A dump with these bodies; the instructions stand at 100, 101, …, at 200, 201, … and at 300, 301, … (hexadecimal). -/
def stackOfAll (bodies : List (List String)) : Option Nat × Bool :=
  let fn (name : String) (at_ : String) (is : List String) :=
    s!"0000000000000{at_}00 <{name}>:\n" ++ "\n".intercalate (is.zipIdx.map fun (i, k) => s!"     {at_}0{k}:\t{i}") ++ "\n\n"
  let dump := "\nd/a.out:     file format elf64-x86-64\n\n" ++
    String.join (bodies.zipIdx.map fun (b, k) => fn s!"f{k + 1}" s!"{k + 1}" b)
  let names := bodies.zipIdx.map fun (_, k) => s!"f{k + 1}"
  (do threadStack? (← names.mapM (asmOf dump)), threadStackOk dump names)
def stackOf (start worker : List String) : Option Nat × Bool := stackOfAll [start, worker]

def callW : List String := ["push   %rax", "call   200 <w>", "pop    %rcx", "ret"]
def leaf : List String := ["xor    %eax,%eax", "ret"]

#guard stackOf leaf leaf == (some 136, true)
#guard stackOf callW leaf == (some 152, true)
#guard stackOf ["jmp    200 <w>"] ["sub    $0x18,%rsp", "mov    %rax,0x8(%rsp)", "add    $0x18,%rsp", "ret"] == (some 168, true)
-- `add` of a negative constant lowers the stack too
#guard stackOf callW ["add    $0xffffffffffffff80,%rsp", "sub    $0xffffffffffffff80,%rsp", "ret"] == (some 280, true)
#guard stackOf callW ["push   %rbp", "mov    %rsp,%rbp", "pop    %rbp", "ret"] == (some 160, true)
-- a loop below the pushes
#guard stackOf callW ["push   %rbx", "dec    %rdi", "jne    201 <w+0x1>", "pop    %rbx", "ret"] == (some 160, true)
-- the limit
#guard stackOf leaf ["ret"] == (some 136, true) && stackOf callW ["sub    $0x368,%rsp", "ret"] == (some 1024, true)
#guard stackOf callW ["sub    $0x370,%rsp", "ret"] == (some 1032, false)
-- refused: a push in a loop, other ways to move the stack pointer, calls, unknown goals, no end, no code
#guard
  [ ["push   %rbx", "jne    200 <w>", "ret"], ["sub    %rax,%rsp", "ret"], ["and    $0xffffffffffffffc0,%rsp", "ret"],
    ["mov    %rbp,%rsp", "ret"], ["lea    -0x28(%rbp),%rsp", "ret"], ["pop    %rsp", "ret"], ["xchg   %rax,%rsp", "ret"],
    ["leave", "ret"], ["pushf", "ret"], ["call   300 <memset@plt>", "ret"], ["call   200 <w>", "ret"], ["call   *%rax", "ret"],
    ["jmp    *%rax"], ["notrack jmp *%rax"], ["jmp    300 <g>"], ["jne    300 <g>", "ret"], ["(bad)", "ret"],
    ["xor    %eax,%eax"], [] ].all fun w => stackOf callW w == (none, false)
#guard stackOf ["call   201 <w+0x1>", "ret"] leaf == (none, false) && stackOf ["call   100 <s>", "ret"] leaf == (none, false)
-- three functions: the frames of a chain add up; the start function may also call the last one, then the deeper call counts
def callC : List String := ["sub    $0x18,%rsp", "call   300 <c>", "add    $0x18,%rsp", "ret"]
#guard stackOfAll [callW, callC, ["push   %rbx", "pop    %rbx", "ret"]] == (some 192, true)
#guard stackOfAll [["push   %rax", "call   300 <c>", "call   200 <w>", "ret"], callC, leaf] == (some 184, true)
#guard stackOfAll [callW, callC, ["sub    $0x340,%rsp", "ret"]] == (some 1016, true)
#guard stackOfAll [callW, callC, ["sub    $0x350,%rsp", "ret"]] == (some 1032, false)
-- refused: the last one calls `memset`, or a function before it, or itself
#guard ["call   400 <memset@plt>", "call   100 <s>", "call   200 <w>", "call   300 <c>", "jmp    400 <memset@plt>"].all fun i =>
  stackOfAll [callW, callC, [i, "ret"]] == (none, false)
#guard stackOfAll [] == (none, false)
#guard !LeanNative.Driver.Par.threadStackOk "" ["s", "w"]
-- below `rsp`: up to the red zone and not lower, and the constant has to be readable
#guard [ "mov    %rax,-0x80(%rsp)", "mov    -0x8(%rsp,%rcx,8),%rax", "mov    %rax,(%rsp)", "vmovups %zmm0,0x40(%rsp)" ].all
  fun i => stackOf callW [i, "ret"] == (some 152, true)
#guard [ "mov    %rax,-0x81(%rsp)", "mov    %rax,-0x400(%rsp)", "addq   $0x1,-0x400(%rsp)", "mov    %rax,-0x100(%rsp,%rcx,8)",
    "lea    -0x400(%rsp),%rax", "mov    %rax,foo(%rsp)", "mov    %rax,0xffffffffffffff00(%rsp)", "mov    %rax,-0x100(%esp)",
    "xchg   %rax,(%rdi)" ].all fun i => stackOf callW [i] == (none, false) &&
      (i.startsWith "xchg" || stackOf callW [i, "ret"] == (none, false))
-- a jump behind the last instruction
#guard stackOf callW ["je     202 <w+0x2>", "ret", "nop"] == (none, false)

open LeanNative.Driver.Par (threadStackOk) in
/-- The worker's text as given, below a readable start function. -/
def rawOk (worker : String) : Bool :=
  threadStackOk ("0000000000000100 <s>:\n     100:\tret\n\n0000000000000200 <w>:\n" ++ worker) ["s", "w"]

#guard rawOk "     200:\tret\n\nDisassembly of section .fini:\n"
-- a line that cannot be read refuses the function, also behind an empty line
#guard [ "     200:\tnop\n     201: sub    $0x400,%rsp\n     208:\tret\n", "     200:\tnop\n     2x1:\tsub    $0x400,%rsp\n     208:\tret\n",
    "     200:\tnop\n     201:\tsub:\t$0x400,%rsp\n     208:\tret\n", "     200:\tret\n\t...\n",
    "     200:\tret\n\n     201:\tsub    $0x400,%rsp\n" ].all (!rawOk ·)

/-! ## `markPar` -/

def okSrc (n : UInt64) : UInt64 := (List.range n.toNat).foldl (fun acc i => let x := UInt64.ofNat i; acc + x * x) 0
def seed1 (n : UInt64) : UInt64 := (List.range n.toNat).foldl (fun acc i => let x := UInt64.ofNat i; acc + x * x) 1
def subSrc (n : UInt64) : UInt64 := (List.range n.toNat).foldl (fun acc i => let x := UInt64.ofNat i; acc - x * x) 0
def shorter (n : UInt64) : UInt64 := (List.range (n.toNat - 1)).foldl (fun acc i => let x := UInt64.ofNat i; acc + x * x) 0
def cube (n : UInt64) : UInt64 := (List.range n.toNat).foldl (fun acc i => let x := UInt64.ofNat i; acc + x * x * x) 0
def cand : Decl := { name := "f", params := [{ id := 0, ty := i64 }], retTy := i64, body := .ret 0 }
def seen (d : Decl) (c : Lean.Name) : Lean.CoreM Bool := do
  let some (.defnInfo i) := (← Lean.getEnv).find? c | throwError "no definition"
  return (markPar d i.value).isSome

/-- info: true -/
#guard_msgs in #eval seen cand ``okSrc
/-- info: [false, false, false, false] -/
#guard_msgs in #eval [``seed1, ``subSrc, ``shorter, ``cube].mapM (seen cand)
/-- info: false -/
#guard_msgs in #eval seen { cand with retTy := .scalar .i32 } ``okSrc

end ThreadRules.Tests
