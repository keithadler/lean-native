import LeanNative.Roadmap.Loop.WalshK
import LeanNative.Roadmap.Loop.CompactTest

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

namespace WideWalsh
open Loop.Walsh

-- Each lane is an independent butterfly within the same group.
private def pass (four : Bool) : Stmt :=
  let addr := fun (i : Nat) => (q 12 + lit i * q 11 + q 13) <<< 2
  let v := fun i => (VExp.var i : VExp 16 .i32)
  let load := fun i => Stmt.vload 16 .i32 i (.priv 1) (addr i)
  let store := fun i e => Stmt.vstore 16 .i32 1 (addr i) e
  let body := if four then block [load 0,load 1,load 2,load 3,
      .vset 16 .i32 4 (.bin .add (v 0) (v 1)), .vset 16 .i32 5 (.bin .sub (v 0) (v 1)),
      .vset 16 .i32 6 (.bin .add (v 2) (v 3)), .vset 16 .i32 7 (.bin .sub (v 2) (v 3)),
      store 0 (.bin .add (v 4) (v 6)), store 1 (.bin .add (v 5) (v 7)),
      store 2 (.bin .sub (v 4) (v 6)), store 3 (.bin .sub (v 5) (v 7))]
    else block [load 0,load 1,store 0 (.bin .add (v 0) (v 1)),store 1 (.bin .sub (v 0) (v 1))]
  .for_ 12 0 (q 1) (q 11 <<< (if four then 2 else 1)) (.for_ 13 0 (q 11) 16 body)

def kernel (elt bias : D) : K :=
  -- The guard admits powers of two only. After the first two passes h is
  -- divisible by 16. Reserve one vector for the outer branch's phi seeds.
  let seeds := (List.range 8).map fun i => Stmt.vload 16 .i32 i (.priv 1) 0
  let narrow := Exp.cmp .ult (q 11) 16
  let stages := block [.set .i64 11 1,
    .ite fits4 (.seq pass4one (.set .i64 11 4)) .skip,
    .for_ 10 0 15 1 (.ite fits4 (.seq (.ite narrow pass4 (pass true)) (.set .i64 11 (q 11 <<< 2))) .skip),
    .ite (.cmp .ult (q 11) (q 1)) (.ite narrow pass2 (pass false)) .skip]
  { callerK elt bias with
    body := .alloc 1 ((q 0 >>> 1) + 64) (block (seeds ++ [.set .i64 1 (q 0 >>> 3), unpack elt,
      stages, repack bias])) }

end WideWalsh

inductive ABI where | slots | scan | board | grid | stream | product | crc deriving BEq
/-- The wrapper ABI and the exact programs installed in the host module. -/
structure Plan where
  abi : ABI
  kernel : K
  checkInput : Option K := none
  /-- More than 1 only if the theorem for threads holds for this function. -/
  workers : Nat := 1
  /-- The kernel is `compactK kernel.name test`, for a function the rules made from a filter with this test. -/
  filter : Option Loop.Compact.Pred := none

structure Stream where
  constants : List Nat
  schedule : List (List Nat)
  rotations : List Nat
  rounds : Nat
  start : Nat

/-- The 16 x 16 transposition of words, from the vectors 0 to 15 to the vectors 64 to 79: (target, mask, sources).
Two stages exchange words within each group of four lanes, two exchange whole groups. x86 has an instruction
with a fixed pattern for each of these masks, so no register holds an index vector. -/
def transposition : List (Nat × List Nat × Nat × Nat) :=
  let quads := fun (f : Nat → List Nat) => (List.range 4).flatMap fun g => (f (4*g))
  let lo := quads fun g => [g, g+16, g+1, g+17]
  let hi := quads fun g => [g+2, g+18, g+3, g+19]
  let lo2 := quads fun g => [g, g+1, g+16, g+17]
  let hi2 := quads fun g => [g+2, g+3, g+18, g+19]
  let even := quads fun g => (List.range 4).map (2*g + ·)
  let odd := quads fun g => (List.range 4).map (2*g + 4 + ·)
  ((List.range 4).flatMap fun p => let r := 4*p
    [(16+r, lo, r, r+1), (17+r, hi, r, r+1), (18+r, lo, r+2, r+3), (19+r, hi, r+2, r+3),
     (32+r, lo2, 16+r, 18+r), (33+r, hi2, 16+r, 18+r), (34+r, lo2, 17+r, 19+r), (35+r, hi2, 17+r, 19+r)]) ++
  (List.range 4).flatMap fun l => let r := 48+4*l
    [(r, even, 32+l, 36+l), (r+1, even, 40+l, 44+l), (r+2, odd, 32+l, 36+l), (r+3, odd, 40+l, 44+l),
     (64+l, even, r, r+1), (68+l, even, r+2, r+3), (72+l, odd, r, r+1), (76+l, odd, r+2, r+3)]

def streamParts (s : Stream) : Stmt × Stmt :=
  let ids := List.range 16
  let vec := fun i => (VExp.var i : VExp 16 .i32)
  let set := fun i e => Stmt.vset 16 .i32 i e
  let counter : D := .conv false .i32 (q 3 >>> 6)
  let laneId := fun j => (VExp.splat (lit j) : VExp 1 .i32)
  let two := fun j => (VExp.shuffle [0,1] (laneId j) (laneId (j+1)) : VExp 2 .i32)
  let four := fun j => (VExp.shuffle (List.range 4) (two j) (two (j+2)) : VExp 4 .i32)
  let eight := fun j => (VExp.shuffle (List.range 8) (four j) (four (j+4)) : VExp 8 .i32)
  let index := VExp.shuffle ids (eight 0) (eight 8) (n := 16)
  let init := fun i => if i == 12 then VExp.bin .add (.splat (counter + lit s.start)) index
    else .splat (.var (40+i))
  let prepare := ids.flatMap fun i =>
    if i < 4 then [Stmt.set .i32 (40+i) (lit (s.constants[i]?.getD 0))]
    else if i == 12 then [] else
    [Stmt.load .i64 6 (.inp (if i < 12 then 0 else 1)) (lit (8*(if i < 12 then i-4 else i-13))),
     .set .i32 (40+i) (slot 6)]
  let add := fun i j => set i (.bin .add (vec i) (vec j))
  let rotate := fun i j r =>
    let x := VExp.bin .xor (vec i) (vec j)
    set i (.bin .or_ (.bin .shl x (.splat (lit r))) (.bin .lshr x (.splat (lit (32-r)))))
  let mix := s.schedule.flatMap fun row => match row, s.rotations with
    | [a,b,c,d], [r,t,u,v] => [add a b, rotate d a r, add c d, rotate b c t,
      add a b, rotate d a u, add c d, rotate b c v]
    | _,_ => []
  let transpose := transposition.map fun (d, m, a, b) => Stmt.vset 16 .i32 d (.shuffle m (vec a) (vec b))
  let finish := block ((ids.map fun i => set i (.bin .add (vec i) (init i))) ++ transpose)
  (block prepare, block [block (ids.map fun i => set i (init i)),
    .for_ 5 0 (lit s.rounds) 1 (block mix), finish])

def saveFrame (depth : Nat) := block ((List.range 4).map fun j =>
  .store .i64 1 (lit ((4*depth+j)*8)) (q (j+1)))
def restoreFrame (depth : Nat) := block ((List.range 4).map fun j =>
  .load .i64 (j+1) (.priv 1) (lit ((4*depth+j)*8)))

def descend (stride depth : Nat) (child : Stmt) :=
  let bit := q 5
  block [.set .i64 5 (q 4 &&& (0-q 4)), .set .i64 4 (q 4 &&& (q 4-1)), saveFrame depth,
    .set .i64 1 (q 1 ^^^ bit), .set .i64 2 ((q 2 ||| bit) <<< (lit stride : Q)),
    .set .i64 3 ((q 3 ||| bit) >>> (lit stride : Q)), child, restoreFrame depth]

-- Each level saves the three masks and residual choices in a disjoint frame.
-- The body's free-bit loop has an exact trip count, not a worst-case fuel.
def visit (stride leaf : Nat) : Nat → Stmt
  | 0 => .skip
  | depth+1 =>
    let left := q 1
    let up := q 2
    let down := q 3
    let free := q 4
    let step := descend stride depth (visit stride leaf depth)
    block [.set .i64 4 (left &&& ((up ||| down) ^^^ (lit (2^64-1) : Q))),
      .ite (.cmp .eq (left &&& (left-1)) 0)
        (.set .i64 7 (q 7 + .sel (.cmp .ne free 0) (lit leaf) 0))
        (.for_ 8 0 (.popcount free) 1 step)]

def firstRow (stride leaf : Nat) : Stmt :=
  let size := q 0
  let half := size >>> 1
  let bit : Q := (1 : Q) <<< q 9
  let mask : Q := ((1 : Q) <<< size) - 1
  block [
        .set .i64 10 (q 7), .set .i64 7 0, .set .i64 1 (mask ^^^ bit),
        .set .i64 2 (bit <<< (lit stride : Q)), .set .i64 3 (bit >>> (lit stride : Q)),
        visit stride leaf 31, .set .i64 7 (q 10 + q 7 * .sel (.cmp .ult (q 9) half) 2 1)]

def placements (stride leaf : Nat) : K :=
  let size := q 0
  let half := size >>> 1
  { name := "e2_loop", params := [.word .i64], out := .word .i64 (q 7)
    body := .ite (.cmp .ult size 2) (.set .i64 7 (lit leaf)) <| .alloc 1 1024 <|
      .for_ 9 0 (half + (size &&& 1)) 1 (firstRow stride leaf) }

private def mx (a b : Q) : Q := .sel (.cmp .slt a b) b a
private def mn (a b : Q) : Q := .sel (.cmp .slt a b) a b

private def mappedRanges (f : D → D) (init : Nat) : K :=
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

abbrev V := VExp 8 .i64
private def v (j : Nat) : V := .var j
private def spl (x : Nat) : V := .splat (lit x)
private def put (j : Nat) (e : V) := Stmt.vset 8 .i64 j e

-- Four successive elements from each of eight contiguous segments. Combine
-- segments j and j+4, then transpose independently in each 256-bit half.
def rangeColumns : Stmt :=
  let load := (List.range 8).map fun j =>
    Stmt.vload 4 .i64 j (.inp 0) (8*(q 3 + lit j*q 4))
  let pair := (List.range 4).map fun j => put (10+j)
    (.shuffle (List.range 8) (.var (n := 4) j) (.var (4+j)))
  let inter := (List.range 4).map fun j =>
    let a := 10 + 2*(j/2)
    put (14+j) (.shuffle ([0,8,1,9,4,12,5,13].map (· + 2*(j%2))) (v a) (v (a+1)))
  let cols := (List.range 4).map fun j =>
    let a := 14+j/2
    put (18+j) (.shuffle ([0,1,8,9,4,5,12,13].map (· + 2*(j%2))) (v a) (v (a+2)))
  block (load ++ pair ++ inter ++ cols)

def rangeAdvance (j : Nat) : Stmt :=
  let x := VExp.bin .ashr (.bin .shl (v (18+j)) (spl 31)) (spl 32)
  -- Each segment has < 2^29 Int32s, so every sum has magnitude < 2^60.
  -- Differences with the -2^61 sentinel also fit. Keep selects vector-wide.
  let neg := fun (d : V) => VExp.bin .and_ d (.bin .ashr d (spl 63))
  let vmax := fun (a b : V) => VExp.bin .sub a (neg (.bin .sub a b))
  block [put 0 (.bin .add (v 0) x), put 1 (vmax (v 1) (v 0)),
    put 3 (vmax (v 3) (.bin .sub (v 0) (v 2))), put 2 (.bin .add (v 2) (neg (.bin .sub (v 0) (v 2))))]

def rangeJoin (j : Nat) : Stmt :=
  block [ .lane 8 .i64 10 (v 0) j, .lane 8 .i64 11 (v 1) j,
    .lane 8 .i64 12 (v 2) j, .lane 8 .i64 13 (v 3) j,
    .set .i64 2 (mx (q 2) (mx (q 13) (q 1+q 11))),
    .set .i64 1 (mx (q 10-q 12) (q 1+q 10)) ]

def ranges (f : D → D) (init : Nat) : K :=
  if !(match f (.var 0) with | .var 0 => true | _ => false) then mappedRanges f init else
  let size := q 0 >>> 3
  let step := block (rangeColumns :: (List.range 4).map rangeAdvance)
  { name := "e2_loop", params := [.bytes], out := .word .i64 (q 2)
    body := block [.set .i64 2 (lit init), .set .i64 4 ((size >>> 5)*4),
      .ite (.cmp .ne (q 4) 0) (block ([put 1 (spl (2^64-2^61)), put 3 (spl (2^64-2^61)),
        .for_ 3 0 (q 4) 4 step] ++ (List.range 8).map rangeJoin)) .skip,
      .for_ 3 (8*q 4) size 1 (block [.load .i64 50 (.inp 0) (8*q 3),
        .set .i64 1 (mx (q 1) 0 + .conv true .i64 (slot 50)), .set .i64 2 (mx (q 2) (q 1))])] }

def binary : K :=
  { name := "e2_check", params := [.bytes]
    body := .for_ 1 0 (q 0) 1 <| block [.load .i8 2 (.inp 0) (q 1),
      .set .i8 3 ((Exp.var 3 : Exp .i8) ||| .var 2)]
    out := .word .i64 (.conv false .i64 (.var 3 : Exp .i8)) }

def planes (inputs : List Q) (alive : Q) (a b : Nat) : Stmt × Q := Id.run do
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

def cell (src dst above row below x : Q) (a b : Nat) (single : Bool) : Stmt :=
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
def transpose : Q := lit 0x0002040810204081
def offsets : V :=
  let pair := fun i => (VExp.shuffle [0,1] (.splat (n := 1) (lit i)) (.splat (lit (i+8))) : VExp 2 .i64)
  let half := fun i => (VExp.shuffle (List.range 4) (pair i) (pair (i+16)) : VExp 4 .i64)
  .shuffle (List.range 8) (half 0) (half 32)

def pack (index pos : Q) : Stmt :=
  let swapped := fun j => VExp.shuffle ((List.range 8).map (· ^^^ j)) (v 81) (v 81) (n := 8)
  let bytes := VExp.bin .lshr (.bin .mul (v 80) (.splat transpose)) (spl 49)
  block [.vload 8 .i64 80 (.inp 1) (64*index), put 81 (.bin .shl (.bin .and_ bytes (spl 255)) offsets),
    put 81 (.bin .or_ (v 81) (swapped 4)), put 81 (.bin .or_ (v 81) (swapped 2)),
    .lane 8 .i64 21 (.bin .or_ (v 81) (swapped 1)) 0, .store .i64 1 (8*pos) (q 21)]
def unpack (src pos index : Q) : Stmt :=
  let middle := VExp.bin .and_ (.bin .mul (.bin .and_ (v 82) (spl 126)) (.splat transpose)) (spl 0x1010101010100)
  let ends := VExp.bin .or_ (.bin .and_ (v 82) (spl 1)) (.bin .shl (.bin .and_ (v 82) (spl 128)) (spl 49))
  block [.load .i64 21 (.priv 1) (src+8*pos),put 82 (.bin .lshr (.splat (q 21)) offsets),
    .vstore 8 .i64 0 (64*index) (.bin .or_ middle ends)]

def vectorCell (src dst above row below x : Q) (a b : Nat) (single : Bool) : Stmt := Id.run do
  let mut code := []
  let mut col := []
  for (y,j) in [above,row,below].zipIdx do
    let pos := y+x
    let get := fun i z => Stmt.vload 8 .i64 (3*j+i) (.priv 1) (src+8*z)
    code := code ++ (if single then [get 0 pos] else [get 0 pos,get 1 (pos-1),get 2 (pos+1)])
    let c := v (3*j)
    let l := if single then c else v (3*j+1)
    let r := if single then c else v (3*j+2)
    let left := VExp.bin .or_ (.bin .shl c (spl 1)) (.bin .lshr l (spl 63))
    let right := VExp.bin .or_ (.bin .lshr c (spl 1)) (.bin .shl r (spl 63))
    col := col ++ (if j == 1 then [left,right] else [left,c,right])
  let mut id := 10
  let mut birth := spl (2^64-1)
  let mut keep := v 3
  for j in [0:4] do
    let mut next := []
    for _ in [0:8] do
      let x::y::rest := col | break
      let z := rest.headD (spl 0)
      let xy := VExp.bin .xor x y
      code := code ++ [put id (.bin .xor xy z),put (id+1) (.bin .or_ (.bin .and_ x y) (.bin .and_ xy z))]
      col := rest.drop 1 ++ [v id]
      next := next ++ [v (id+1)]
      id := id+2
    let t := col.headD (spl 0)
    let inv := VExp.bin .xor t (spl (2^64-1))
    birth := .bin .and_ birth (if a.testBit j then t else inv)
    keep := .bin .and_ keep (if b.testBit j then t else inv)
    col := next
  return block (code ++ [.vstore 8 .i64 1 (dst+8*(row+x)) (.bin .or_ birth keep)])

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
    .for_ 7 0 (lit steps) 1 (block [.for_ 4 0 size 8 (vectorCell src dst 0 1 2 x a b true), halo dst 1 size, swap]),
    .for_ 4 0 size 1 (unpack src (x+1) x)]
  let large := block [.for_ 5 0 size 1 (block [.for_ 4 0 w 1 (pack (y*w+x) (row+x)), halo 0 row w]),
    .for_ 7 0 (lit steps) 1 (block [.for_ 5 0 size 1 (block [
      .for_ 4 0 ((w >>> 3)*8) 8 (vectorCell src dst above row below x a b false),
      .for_ 4 ((w >>> 3)*8) w 1 (cell src dst above row below x a b false), halo dst row w]), swap]),
    .for_ 5 0 size 1 (.for_ 4 0 w 1 (unpack src (row+x) (y*w+x)))]
  { name := "e2_loop", params := [.word .i64,.bytes], out := .into (q 1)
    body := .alloc 1 (bytes*2) (.seq (.set .i64 3 bytes) (.ite one small large)) }

end LeanNative.KRules
