/-! # Stack of the worker thread, read from the finished executable

LLVM chooses the frames, so no check of the LLVM module can bound them. This reads the disassembly of the start
function and the worker. It accepts few forms and refuses the rest; a refusal means a sequential build.

Why the sum is a bound: an instruction that lowers `rsp` runs at most once per call if no jump from it or from
below it goes back to it or above it. So one call uses at most the sum of all of them. The functions stand in a
list, and each one may call or jump to later ones only: start function, worker, and for a kernel the code of the
chunk, which calls nothing. Assumed: `objdump` shows what the processor runs, and the
code writes no lower than the red zone allows. The check sees a breach of the red zone only where the address is
`rsp` plus a constant, not one through an index or another register. Signal handlers that run on the thread are not counted. -/
namespace LeanNative.Driver.Par

/-- One instruction: address, operation without prefixes, operands. -/
structure Asm where
  addr : Nat
  op : String
  args : String
  deriving Repr, BEq

def hex? (s : String) : Option Nat :=
  if s.isEmpty then none else s.toList.foldlM (init := 0) fun n c =>
    if c.isDigit then some (16 * n + (c.toNat - '0'.toNat))
    else if 'a' ≤ c && c ≤ 'f' then some (16 * n + (c.toNat - 'a'.toNat + 10)) else none

def asmPrefixes : List String := ["bnd", "notrack", "rep", "repz", "repnz", "lock", "data16", "cs", "ds", "es", "ss"]

/-- A line of `objdump -d --no-show-raw-insn`: `none` if it is no instruction. -/
def asmLine? (line : String) : Option Asm := do
  let [a, t] := line.splitOn ":\t" | none
  let addr ← hex? a.trimAscii.toString
  let t := ((t.splitOn "#").headD "")
  let ws := ((t.splitOn " ").filter (!·.isEmpty)).dropWhile asmPrefixes.contains
  return ⟨addr, ws.headD "", " ".intercalate (ws.drop 1)⟩

/-- What `objdump` prints between two functions. -/
def gapLine (l : String) : Bool :=
  l.isEmpty || l.startsWith "Disassembly of section " || (l.splitOn ":     file format ").length == 2

/-- The code of `s` in the output of `objdump`; it has to be there exactly once. The code ends at the first line
    printed between functions, and a line that cannot be read refuses all of it. -/
def asmOf (dump s : String) : Option (List Asm) := do
  let ls := dump.splitOn "\n"
  let head (l : String) := l.endsWith s!" <{s}>:"
  guard ((ls.filter head).length == 1)
  let body := ((ls.dropWhile (!head ·)).drop 1).takeWhile (!·.endsWith ">:")
  guard ((body.dropWhile (!gapLine ·)).all gapLine)
  (body.takeWhile (!gapLine ·)).mapM asmLine?

/-- The constant of `$0x…,%rsp`, as a signed number. -/
def rspConst? (args : String) : Option Int := do
  let [c, "%rsp"] := args.splitOn "," | none
  let n ← if c.startsWith "$0x" then hex? (c.drop 3).toString else none
  if n < 2 ^ 63 then some n else if n < 2 ^ 64 then some ((n : Int) - 2 ^ 64) else none

/-- The red zone: a function may write this far below `rsp` without lowering it. -/
def redZone : Nat := 128

/-- The stack pointer as an operand, and not as the base `(%rsp` of an address. -/
def namesRsp (args : String) : Bool :=
  ["%rsp", "%esp", "%sp", "%spl"].any fun r =>
    (args.splitOn r).length != (if r == "%rsp" then (args.splitOn "(%rsp").length else 1)

/-- Every address with the base `rsp` has a constant that is readable and not below the red zone. -/
def inRedZone (args : String) : Bool :=
  ((args.splitOn "(%rsp").dropLast).all fun before =>
    let c := (before.toList.reverse.takeWhile fun c => c.isAlphanum || c == '-').reverse
    match c with
    | [] => true
    | '0' :: 'x' :: n => (hex? (String.ofList n)).any (· < 2 ^ 31)
    | '-' :: '0' :: 'x' :: n => (hex? (String.ofList n)).any (· ≤ redZone)
    | _ => false

/-- By how much one instruction lowers `rsp`; `none` if this is not one of the accepted forms. -/
def lowers (i : Asm) : Option Nat :=
  if i.op == "sub" && (rspConst? i.args).isSome then (rspConst? i.args).map Int.toNat
  else if i.op == "add" && (rspConst? i.args).isSome then (rspConst? i.args).map fun c => (-c).toNat
  else if i.op == "mov" && i.args == "%rsp,%rbp" then some 0
  else if namesRsp i.args || !inRedZone i.args then none
  else if i.op == "push" then some 8
  else if i.op == "pop" then some 0
  else if ["push", "popf", "popa", "enter", "leave", "call", "lcall", "int", "sys", "iret", "lret", "xbegin", "ljmp",
      "(bad)", ".byte"].any (i.op.startsWith ·) || i.op.isEmpty then none
  else some 0

/-- What a call or jump goes to. -/
inductive Goal where
  | addr (a : Nat)
  | unknown

/-- `<address> <symbol…>`; anything else is an indirect or unreadable goal. -/
def goalOf (args : String) : Goal :=
  match args.splitOn " " with
  | [a, _] => match hex? a with | some n => .addr n | none => .unknown
  | _ => .unknown

/-- Bytes one call of this code uses, its own return address and the red zone left out, and the functions it calls
    or jumps to. `below`: entries of the functions it may go to, each with a bound for a call of it. -/
def ownStack (code : List Asm) (below : List (Nat × Nat)) : Option (Nat × List Nat) := do
  let last ← (code.filter fun i => !i.op.startsWith "nop" && i.op != "int3" && i != ⟨i.addr, "xchg", "%ax,%ax"⟩).getLast?
  guard (["ret", "jmp", "ud2"].contains last.op)
  let mut sum := 0
  let mut goes : List Nat := []
  let mut back : List (Nat × Nat) := []
  for i in code do
    if i.op == "call" || i.op.startsWith "j" || i.op.startsWith "loop" then
      let .addr a := goalOf i.args | none
      if i.op != "call" && code.any (·.addr == a) then
        guard (a ≤ last.addr)
        if a ≤ i.addr then back := (a, i.addr) :: back
      else goes := (← below.lookup a) :: goes
  for i in code do
    if i.op == "call" then continue
    let n ← lowers i
    if n != 0 && back.any fun (a, b) => a ≤ i.addr && i.addr ≤ b then none
    sum := sum + n
  return (sum, goes)

/-- For each function its entry and a bound for one call: return address, frame, and the deepest function below. -/
def depths : List (List Asm) → Option (List (Nat × Nat))
  | [] => some []
  | code :: rest => do
    let below ← depths rest
    let entry := (← code.head?).addr
    let (s, goes) ← ownStack code below
    return (entry, 8 + s + goes.foldl max 0) :: below

/-- A bound for a call of the first function, with one red zone. -/
def threadStack? (chain : List (List Asm)) : Option Nat := do
  let (_, n) :: _ ← depths chain | none
  return n + redZone

/-- The limit. glibc refuses to make a thread with less than 2048 bytes beyond guard and thread data, and has
    itself used more than this limit below the start function before it calls it (measured with 2.39: 1896). -/
def maxThreadStack : Nat := 1024

def threadStackOk (dump : String) (chain : List String) : Bool :=
  match chain.mapM (asmOf dump) with
  | some c => match threadStack? c with
    | some n => n ≤ maxThreadStack
    | none => false
  | none => false

/-- Clang writes a loop that clears a buffer as a call of `memset` from -O1 up. In a program that binds lazily the
    first such call runs the loader on the stack of the thread, about 3200 bytes. With this attribute the loop stays
    a loop, in the functions that run on a thread only: the sequential kernel beside them keeps its `memset`, which is
    about 10% of `walsh_hadamard` at 8 MiB. The lines are for `-forceattrs-csv-path` of LLVM. Nothing relies on
    them: a call that is still there is refused by `stackOk`. -/
def noMemset (fns : List String) : String :=
  String.join (fns.map fun f => s!"{f},no-builtin-memset=true\n")

/-- The flags of clang that read `noMemset` from this file. -/
def noMemsetFlags (csv : String) : Array String := #["-mllvm", s!"-forceattrs-csv-path={csv}"]

/-- The disassembly of these functions; `none` if `objdump` cannot be run or refuses the file. -/
def disassembly (exe : String) (fns : List String) : IO (Option String) := do
  try
    let mut all := ""
    for f in fns do
      let out ← IO.Process.output
        { cmd := "objdump", args := #["-d", "--no-show-raw-insn", s!"--disassemble={f}", exe] }
      if out.exitCode != 0 then return none
      all := all ++ out.stdout ++ "\n"
    return some all
  catch _ => return none

/-- The check of the driver. `chain`: the start function, then what runs below it. -/
def stackOk (exe : String) (chain : List String) : IO Bool := do
  let some dump ← disassembly exe chain | return false
  return threadStackOk dump chain

end LeanNative.Driver.Par
