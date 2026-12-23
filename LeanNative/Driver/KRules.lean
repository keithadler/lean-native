import LeanNative.Roadmap.Loop.WalshK

namespace LeanNative.KRules
open Loop Backend.TargetIR
abbrev Q := Exp .i64
abbrev D := Exp .i32
def lit {w : IntWidth} (n : Nat) : Exp w := .lit (BitVec.ofNat _ n)
variable {w : IntWidth} {n : Nat}
instance : OfNat (Exp w) n := ⟨lit n⟩
instance : AndOp (Exp w) := ⟨.bin .and_⟩
instance : OrOp (Exp w) := ⟨.bin .or_⟩
instance : HXor (Exp w) (Exp w) (Exp w) := ⟨.bin .xor⟩
instance : ShiftLeft (Exp w) := ⟨.bin .shl⟩
instance : ShiftRight (Exp w) := ⟨.bin .lshr⟩
def block (ss : List Stmt) := ss.foldr Stmt.seq .skip
def q (i : Nat) : Q := .var i
def slot (r : Nat) : D := .conv false .i32 (q r >>> 1)

inductive ABI where | slots | scan | board | grid deriving BEq
/-- The wrapper ABI and the exact programs installed in the host module. -/
structure Plan where
  abi : ABI
  kernel : K
  checkInput : Option K := none

-- Parallel bit sums, expressed only with the word operations of Loop.K.
private def count (x : Q) : Stmt :=
  let t := q 6
  let mask : Q := lit 0x3333333333333333
  block [.set .i64 6 (x - ((x >>> 1) &&& lit 0x5555555555555555)),
    .set .i64 6 ((t &&& mask) + ((t >>> 2) &&& mask)),
    .set .i64 6 ((t + (t >>> 4)) &&& lit 0x0f0f0f0f0f0f0f0f),
    .set .i64 6 ((t * lit 0x0101010101010101) >>> 56)]

-- Each level saves the three masks and residual choices in a disjoint frame.
-- The body's free-bit loop has an exact trip count, not a worst-case fuel.
private def visit (stride leaf : Nat) : Nat → Stmt
  | 0 => .skip
  | depth+1 =>
    let left := q 1
    let up := q 2
    let down := q 3
    let free := q 4
    let bit := q 5
    let offset := fun j => (lit (32*depth+8*j) : Q)
    let save := block ((List.range 4).map fun j => .store .i64 1 (offset j) (q (j+1)))
    let restore := block ((List.range 4).map fun j => .load .i64 (j+1) (.priv 1) (offset j))
    let step := block [.set .i64 5 (free &&& (0-free)), .set .i64 4 (free &&& (free-1)), save,
      .set .i64 1 (left ^^^ bit), .set .i64 2 ((up ||| bit) <<< (lit stride : Q)),
      .set .i64 3 ((down ||| bit) >>> (lit stride : Q)), visit stride leaf depth, restore]
    block [.set .i64 4 (left &&& ((up ||| down) ^^^ (lit (2^64-1) : Q))),
      .ite (.cmp .eq (left &&& (left-1)) 0)
        (.set .i64 7 (q 7 + .sel (.cmp .ne free 0) (lit leaf) 0))
        (.seq (count free) (.for_ 8 0 (q 6) 1 step))]

def placements (stride leaf : Nat) : K :=
  let size := q 0
  let half := size >>> 1
  let bit : Q := (1 : Q) <<< q 9
  let mask : Q := ((1 : Q) <<< size) - 1
  { name := "e2_loop", params := [.word .i64], out := .word .i64 (q 7)
    body := .ite (.cmp .ult size 2) (.set .i64 7 (lit leaf)) <| .alloc 1 1024 <|
      .for_ 9 0 (half + (size &&& 1)) 1 <| block [
        .set .i64 10 (q 7), .set .i64 7 0, .set .i64 1 (mask ^^^ bit),
        .set .i64 2 (bit <<< (lit stride : Q)), .set .i64 3 (bit >>> (lit stride : Q)),
        visit stride leaf 31, .set .i64 7 (q 10 + q 7 * .sel (.cmp .ult (q 9) half) 2 1)] }

private def mx (a b : Q) : Q := .sel (.cmp .slt a b) b a
private def mn (a b : Q) : Q := .sel (.cmp .slt a b) a b

def ranges (f : D → D) (init : Nat) : K :=
  let size := q 0 >>> 3
  let cur := q 1
  let best := q 2
  let i := q 3
  let len := q 4
  let ids := List.range 8
  let total := fun j => q (10+j)
  let pref := fun j => q (20+j)
  let low := fun j => q (30+j)
  let peak := fun j => q (40+j)
  let val := fun j => (Exp.conv true .i64 (f (slot (50+j))))
  let seed := ids.flatMap fun j => [Stmt.set .i64 (20+j) (lit (2^63)), .set .i64 (40+j) (lit (2^63))]
  let advance := (List.range 4).flatMap fun t =>
    (ids.map fun j => Stmt.load .i64 (50+j) (.inp 0) (8*(i+lit j*len+lit t))) ++
    (ids.map fun j => Stmt.set .i64 (10+j) (total j + val j)) ++
    (ids.map fun j => Stmt.set .i64 (20+j) (mx (pref j) (total j))) ++
    (ids.map fun j => Stmt.set .i64 (40+j) (mx (peak j) (total j - low j))) ++
    (ids.map fun j => Stmt.set .i64 (30+j) (mn (low j) (total j)))
  let join := ids.flatMap fun j => [Stmt.set .i64 2 (mx best (mx (peak j) (cur+pref j))),
    .set .i64 1 (mx (total j-low j) (cur+total j))]
  { name := "e2_loop", params := [.bytes], out := .word .i64 best
    body := block [.set .i64 2 (lit init), .set .i64 4 ((size >>> 5) * 4),
      .ite (.cmp .ne len 0) (block (seed ++ [.for_ 3 0 len 4 (block advance)] ++ join)) .skip,
      .for_ 3 (8*len) size 1 (block [.load .i64 50 (.inp 0) (8*i),
        .set .i64 1 (mx cur 0 + val 0), .set .i64 2 (mx best cur)])] }

def binary : K :=
  { name := "e2_check", params := [.bytes]
    body := .for_ 1 0 (q 0) 1 <| block [.load .i8 2 (.inp 0) (q 1),
      .set .i8 3 ((Exp.var 3 : Exp .i8) ||| .var 2)]
    out := .word .i64 (.conv false .i64 (.var 3 : Exp .i8)) }

private def planes (inputs : List Q) (alive : Q) (a b : Nat) : Stmt × Q := Id.run do
  let mut code := []
  let mut column := inputs
  let mut id := 30
  let mut birth : Q := lit (2^64-1)
  let mut keep := alive
  for j in [0:4] do
    let mut next := []
    for _ in [0:8] do
      let x::y::rest := column | break
      let z := rest.headD 0
      code := code ++ [Stmt.set .i64 id (x ^^^ y ^^^ z), .set .i64 (id+1) ((x &&& y) ||| ((x ^^^ y) &&& z))]
      column := rest.drop 1 ++ [q id]
      next := next ++ [q (id+1)]
      id := id+2
    let v := column.headD 0
    let inv := v ^^^ (lit (2^64-1) : Q)
    birth := birth &&& (if a.testBit j then v else inv)
    keep := keep &&& (if b.testBit j then v else inv)
    column := next
  return (block code, birth ||| keep)

private def cell (src dst above row below x : Q) (a b : Nat) (single : Bool) : Stmt :=
  let rows := [above,row,below].zipIdx
  let loads := rows.flatMap fun (y,j) =>
    let pos := y+x
    let get := fun i z => Stmt.load .i64 (12+3*j+i) (.priv 1) (src+8*z)
    if single then [get 0 pos] else [get 0 pos,get 1 (pos-1),get 2 (pos+1)]
  let neighbors := rows.flatMap fun (_,j) =>
    let v := q (12+3*j)
    let left := (v <<< 1) ||| ((if single then v else q (13+3*j)) >>> 63)
    let right := (v >>> 1) ||| ((if single then v else q (14+3*j)) <<< 63)
    if j == 1 then [left,right] else [left,v,right]
  let (code,out) := planes neighbors (q 15) a b
  block (loads ++ [code, .store .i64 1 (dst+8*(row+x)) out])

-- 8*i + 7*(7-i) = 49+i. For expansion separate the two endpoint
-- bits from the middle six to prevent a carry from positions 7 and 49.
private def transpose : Q := lit 0x0002040810204081
private def pack (index pos : Q) : Stmt :=
  let terms := (List.range 8).map fun j => ((((q (21+j)*transpose) >>> 49) &&& 255) <<< (lit (8*j) : Q))
  let loads := (List.range 8).map fun j => Stmt.load .i64 (21+j) (.inp 1) (64*index+lit (8*j))
  block (loads ++ [.store .i64 1 (8*pos) (terms.foldl (· ||| ·) 0)])
private def unpack (src pos index : Q) : Stmt :=
  let stores := (List.range 8).map fun j =>
    let chunk := (q 21 >>> (lit (8*j) : Q)) &&& 255
    let middle : Q := ((chunk &&& 126) * transpose) &&& (lit 0x0001010101010100 : Q)
    Stmt.store .i64 0 (64*index+lit (8*j)) (middle ||| (chunk &&& (1 : Q)) ||| ((chunk &&& (128 : Q)) <<< (49 : Q)))
  block (.load .i64 21 (.priv 1) (src+8*pos) :: stores)

def grid (steps a b : Nat) : K :=
  let size := q 0
  let w := size >>> 6
  let pitch := w+2
  let one := Exp.cmp .eq w 1
  let bytes : Q := 8 * .sel one (size+2) (size*pitch)
  let src := q 2
  let dst := q 3
  let x := q 4
  let y := q 5
  let row := y*pitch+1
  let above := Exp.sel (.cmp .eq y 0) (size-1) (y-1) * pitch + 1
  let below := Exp.sel (.cmp .eq (y+1) size) 0 (y+1) * pitch + 1
  let halo := fun (p r len : Q) => block [
    .load .i64 8 (.priv 1) (p+8*(r+len-1)), .store .i64 1 (p+8*(r-1)) (q 8),
    .load .i64 8 (.priv 1) (p+8*r), .store .i64 1 (p+8*(r+len)) (q 8)]
  let swap := block [.set .i64 6 src, .set .i64 2 dst, .set .i64 3 (q 6)]
  let small := block [.for_ 4 0 size 1 (pack x (x+1)), halo 0 1 size,
    .for_ 7 0 (lit steps) 1 (block [.for_ 4 0 size 1 (cell src dst 0 1 2 x a b true), halo dst 1 size, swap]),
    .for_ 4 0 size 1 (unpack src (x+1) x)]
  let large := block [.for_ 5 0 size 1 (block [.for_ 4 0 w 1 (pack (y*w+x) (row+x)), halo 0 row w]),
    .for_ 7 0 (lit steps) 1 (block [.for_ 5 0 size 1 (block [
      .for_ 4 0 w 1 (cell src dst above row below x a b false), halo dst row w]), swap]),
    .for_ 5 0 size 1 (.for_ 4 0 w 1 (unpack src (row+x) (y*w+x)))]
  { name := "e2_loop", params := [.word .i64,.bytes], out := .buf (q 1)
    body := .alloc 1 (bytes*2) (.seq (.set .i64 3 bytes) (.ite one small large)) }

end LeanNative.KRules
