import ArmLower.Compress

/-! Test cases for `harness.c`: compiled bytes, arguments and the value of `K.denote`.
`lake env lean --run test/Cases.lean FILE SEED PROGRAMS`; with `wrong` for PROGRAMS, three cases of wrong
code that the harness must report. -/

open ArmLower Programs LeanNative.Loop LeanNative.Backend.TargetIR

abbrev G := StateT StdGen IO

def below (n : Nat) : G Nat := do
  let (v, g) := randNat (← get) 0 (n - 1); set g; return v

def rand64 : G Nat := do return (← below (2 ^ 31)) + 2 ^ 31 * (← below (2 ^ 31)) + 2 ^ 62 * (← below 4)

/-- Small numbers, numbers near a power of two, any numbers. -/
def oddWord : G Nat := do
  match ← below 4 with
  | 0 => below 20
  | 1 => return (2 ^ (← below 65) + 2 ^ 64 - 2 + (← below 4)) % 2 ^ 64
  | _ => rand64

def randBytes (n : Nat) : G ByteArray := do
  let mut b := ByteArray.emptyWithCapacity n
  for _ in [0:n] do b := b.push (UInt8.ofNat (← below 256))
  return b

/-! ## The file -/

def putWord (b : ByteArray) (v : Nat) : ByteArray :=
  (List.range 8).foldl (fun b i => b.push (UInt8.ofNat (v / 256 ^ i))) b

def putBytes (b : ByteArray) (v : ByteArray) : ByteArray :=
  (List.range ((8 - v.size % 8) % 8)).foldl (fun b _ => b.push 0) (putWord b v.size ++ v)

structure Out' where
  file : ByteArray := .empty
  cases : Nat := 0
  refused : Nat := 0
  outside : Nat := 0
  size : Nat := 0

/-- Garbage in the open upper bits of a narrow word. -/
def putArg (b : ByteArray) : Arg → G ByteArray
  | .word w v => do return putWord (putWord b 0) ((v.toNat + 2 ^ w.bits * (← rand64)) % 2 ^ 64)
  | .bytes v => return putBytes (putWord b 1) v

def Out'.add (o : Out') (k : K) (code : List (BitVec 8)) (xs : List Arg) : G Out' := do
  if !k.inBounds xs then return { o with outside := o.outside + 1 }
  let mut b := putBytes o.file ⟨(code.map UInt8.ofBitVec).toArray⟩
  b := putWord b xs.length
  for x in xs do b ← putArg b x
  match k.denote xs with
  | .word _ v => b := putWord (putWord b 0) v.toNat
  | .buf v => b := putBytes (putWord b 1) v
  return { o with file := b, cases := o.cases + 1 }

/-! ## Random programs of the supported subset -/

def widths : List IntWidth := [.i8, .i16, .i32, .i64]

def randWidth : G IntWidth := do return widths.getD (← below 4) .i64

def binOps : List LeanNative.Loop.BinOp :=
  [.add, .sub, .mul, .udiv, .urem, .and_, .or_, .xor, .shl, .lshr, .ashr]
def cmpOps : List LeanNative.Loop.CmpOp := [.eq, .ne, .ult, .ule, .slt, .sle]

/-- Variables 0 to 3 of each width; 0 and 1 of width 64 are the sizes of the arrays. -/
partial def randExp (depth : Nat) (w : IntWidth) : G (Exp w) := do
  if depth = 0 then
    if (← below 3) = 0 then return .lit (BitVec.ofNat _ (← oddWord)) else return .var (← below 4)
  if h : w = .i64 then
    if (← below 12) = 0 then return h ▸ .popcount (← randExp (depth - 1) .i64)
  match ← below 10 with
  | 0 => randExp 0 w
  | 1 | 2 | 3 | 4 | 5 => return .bin (binOps.getD (← below 11) .add) (← randExp (depth - 1) w) (← randExp (depth - 1) w)
  | 6 | 7 => do
    let c ← randCond (depth - 1)
    return .sel c (← randExp (depth - 1) w) (← randExp (depth - 1) w)
  | _ => do
    let v ← randWidth
    return .conv ((← below 2) = 0) w (← randExp (depth - 1) v)
where
  randCond (depth : Nat) : G (Exp .i1) := do
    let v ← randWidth
    let c := Exp.cmp (cmpOps.getD (← below 6) .eq) (← randExp depth v) (← randExp depth v)
    if depth > 0 ∧ (← below 4) = 0 then return .bin .xor c (← randCond (depth - 1)) else return c

def randCond := randExp.randCond

/-- An offset below 57, so that a word fits into 64 bytes. -/
def randOff : G (Exp .i64) := do
  return .bin .urem (← randExp 1 .i64) (.lit 57)

/-- Vectors of 128 bits, or masks. -/
partial def randVExp (depth n : Nat) (w : IntWidth) : G (VExp n w) := do
  if depth = 0 then
    if (← below 3) > 0 then return .var (← below 2)
    if w = .i1 then return .splat (.lit (BitVec.ofNat _ (← below 2))) else return .splat (← randExp 1 w)
  let wide : IntWidth := if n = 4 then .i32 else .i64
  let again (w : IntWidth) := randVExp (depth - 1) n w
  match ← below 6 with
  | 0 => return .bin ([VBin.and_, .or_, .xor].getD (← below 3) .xor) (← again w) (← again w)
  | 1 =>
    if w = .i1 then return .bin .xor (← again w) (← again w)
    else return .bin (if (← below 2) = 0 then .add else .sub) (← again w) (← again w)
  | 2 =>
    let op := cmpOps.getD (← below 6) .eq
    if w = .i1 then return .sel op (← again wide) (← again wide) (.splat (.lit (BitVec.ofNat _ 1))) (.splat (.lit (BitVec.ofNat _ 0)))
    else return .sel op (← again wide) (← again wide) (← again w) (← again w)
  | 3 => return .sel .ne (← again .i1) (.splat (.lit 0#1)) (← again w) (← again w)
  | 4 =>
    let d ← below n
    if (← below 2) = 0 then return .shuffle ((List.range n).map fun i => (i + d) % n) (← again w) (.var 0)
    else return .shuffle ((List.range n).map (· + d)) (← again w) (← again w)
  | _ => return .compress (← again .i1) (← again w)

def randVec (into : Bool) : G Stmt := do
  let (n, w) := if (← below 2) = 0 then (4, IntWidth.i32) else (2, .i64)
  let off : Exp .i64 := .bin .urem (← randExp 1 .i64) (.lit 49)
  match ← below (if into then 6 else 5) with
  | 0 => return .vload n w (← below 2) (if into ∧ (← below 2) = 0 then .priv 0 else .inp 0) off
  | 1 => return .vset n .i1 (← below 2) (← randVExp 2 n .i1)
  | 2 => return .vset n w (← below 2) (← randVExp 2 n w)
  | 3 | 4 => return .lane n w (2 + (← below 2)) (← randVExp 1 n w) (← below n)
  | _ => return .vstore n w 0 off (← randVExp 1 n w)

/-- Loops at level `l` use counters 10 + l and 20 + l, which no other statement sets. -/
partial def randStmt (into : Bool) (l depth : Nat) : G Stmt := do
  if depth = 0 then
    if (← below 2) = 0 then return ← randVec into
    match ← below (if into then 4 else 3) with
    | 0 | 1 => do let w ← randWidth; return .set w (2 + (← below 2)) (← randExp 2 w)
    | 2 => do let w ← randWidth; return .load w (2 + (← below 2)) (if into ∧ (← below 2) = 0 then .priv 0 else .inp 0) (← randOff)
    | _ => do let w ← randWidth; return .store w 0 (← randOff) (← randExp 1 w)
  match ← below 6 with
  | 0 | 1 | 2 => return .seq (← randStmt into l (depth - 1)) (← randStmt into l (depth - 1))
  | 3 => return .ite (← randCond 1) (← randStmt into l (depth - 1)) (← randStmt into l (depth - 1))
  | 4 => do
    let b ← randStmt into (l + 1) (depth - 1)
    let b := if (← below 2) = 0 then Stmt.seq b (set 3 (v64 3 + v64 (10 + l))) else b
    return .for_ (10 + l) (c64 (← below 4)) (.bin .urem (← randExp 1 .i64) (c64 9)) (c64 (1 + (← below 3))) b
  | _ => do
    let b ← randStmt into (l + 1) (depth - 1)
    let c := v64 (20 + l)
    return .seq (set (20 + l) (c64 (← below 6)))
      (.while_ (c64 10) (.cmp .ne c (c64 0)) (.seq (set (20 + l) (c - c64 1)) b))

def randK : G K := do
  let into := (← below 2) = 0
  let body ← randStmt into 0 4
  let w ← randWidth
  let e ← randExp 2 w
  return { name := "random", params := [.bytes, .word .i64, .word (← randWidth)], body
           out := if into then .into (c64 64) else .word w e }

/-! ## All cases -/

def sizes : List Nat := [0, 1, 2, 15, 16, 17, 1003]

def main (args : List String) : IO Unit := do
  let [path, seed, programs] := args | throw (.userError "FILE SEED PROGRAMS")
  let go : G Out' := do
    let mut o : Out' := {}
    let need (k : K) : G (List (BitVec 8)) := match compile k with
      | some b => return b
      | none => throw (.userError s!"{k.name} does not compile")
    let c ← need sumK
    for n in sizes do o ← o.add sumK c [.bytes (← randBytes (8 * n))]
    let c ← need scaleK
    for n in sizes do o ← o.add scaleK c [.bytes (← randBytes (4 * n)), .word .i8 (BitVec.ofNat _ (← below 256))]
    let c ← need filterK
    for n in sizes do o ← o.add filterK c [.bytes (← randBytes (8 * n)), .word .i64 (BitVec.ofNat _ (← rand64))]
    let c ← need popK
    for n in sizes do o ← o.add popK c [.bytes (← randBytes (8 * n))]
    for (k32, k64) in [(compact32K, compact64K), (compress32K, compress64K)] do
      let c ← need k32; let d ← need k64
      for n in sizes do
        for limit in [0, 2 ^ 31, 2 ^ 32 - 1, 2 ^ 63, 2 ^ 64 - 1, ← rand64] do
          o ← o.add k32 c [.bytes (← randBytes (4 * n)), .word .i32 (BitVec.ofNat _ limit)]
          o ← o.add k64 d [.bytes (← randBytes (8 * n)), .word .i64 (BitVec.ofNat _ limit)]
          -- `n` bytes, with an incomplete word at the end
          o ← o.add k32 c [.bytes (← randBytes n), .word .i32 (BitVec.ofNat _ limit)]
          o ← o.add k64 d [.bytes (← randBytes n), .word .i64 (BitVec.ofNat _ limit)]
    let c ← need trialK; let d ← need divisorK
    for n in sizes ++ [360, 65536] do
      o ← o.add trialK c [.word .i64 (BitVec.ofNat _ n)]
      o ← o.add divisorK d [.word .i64 (BitVec.ofNat _ n)]
    let c ← need gcdK
    for _ in [0:50] do o ← o.add gcdK c [.word .i64 (BitVec.ofNat _ (← oddWord)), .word .i64 (BitVec.ofNat _ (← oddWord))]
    IO.println s!"named programs: {o.cases} cases, {o.outside} out of contract"
    for _ in [0:programs.toNat!] do
      let k ← randK
      match compile k with
      | none => o := { o with refused := o.refused + 1 }
      | some c =>
        o := { o with size := o.size + c.length }
        for _ in [0:4] do
          let w := match k.params with | [_, _, .word w] => w | _ => .i64
          o ← o.add k c [.bytes (← randBytes (64 + (← below 9))), .word .i64 (BitVec.ofNat _ (← oddWord)), .word w (BitVec.ofNat _ (← oddWord))]
    IO.println s!"random programs: {programs}, refused {o.refused}, {o.size} bytes of code"
    IO.println s!"all: {o.cases} cases, {o.outside} out of contract"
    return o
  let wrong : G Out' := do
    let xs := [Arg.bytes (← randBytes 128)]
    let o ← ({} : Out').add sumK (sumCode.set 34 2) xs          -- adds a wrong register
    let o ← o.add sumK (ofWords [0xd2800013#32] ++ sumCode) xs  -- clears x19
    o.add sumK (ofWords [0x3900001f#32] ++ sumCode) xs          -- clears a byte of the input
  let (o, _) ← (if programs = "wrong" then wrong else go).run (mkStdGen seed.toNat!)
  IO.FS.writeBinFile path o.file
