import LeanNative.Driver.K

namespace LeanNative.K

private def group (levels : Nat) (h : Q) : S := Id.run do
  let count := 2^levels
  let base : Q := .var 1
  let i : Q := .var 2
  let addr := fun (j : Nat) => 4 * (i + .lit j * h)
  let v := fun j => (E.var j : E .d)
  let mut code := (List.range count).map fun j => S.bind j (.load (addr j) : E .d)
  for k in [0:levels] do
    for j in [0:count] do
      unless j.testBit k do
        let l := j+2^k
        code := code ++ [.bind count (v j), .bind j (v j + v l), .bind l (v count - v l)]
  for j in [0:count] do code := code ++ [.store (addr j) (v j)]
  return .loop 1 0 .size (.lit count * h) (.loop 2 base (base+h) 1 (seq code))

def spectrum (f : E .d → E .d) (bias : Nat) (peel := true) : Program :=
  let n : Q := .size
  let i : Q := .var 2
  let h : Q := .var 0
  let stages := seq [group 2 h, .bind 0 (h*4)]
  { guard := (.bin .lt 0 n) &&& (.bin .lt n (.lit (2^61))) &&& (.bin .eq (n &&& (n-1)) 0)
    scratch := 4*n
    body := seq [ .loop 2 0 n 1 (.store (4*i) (f (.slot i))), .bind 0 (1 : Q),
      if peel then .branch (.bin .lt 15 n) (seq [group 2 1, group 2 4, .bind 0 (16 : Q)]) .skip else .skip,
      .loop 3 0 31 1 (.branch (.bin .lt h ((n >>> 2)+1)) stages .skip),
      .branch (.bin .lt h n) (group 1 h) .skip ]
    result := .array 2 (.load (4*i) + .lit bias) }

private def mx (a b : Q) : Q := .sel (.bin .slt a b) b a

private def tiled (i len : Q) : S := Id.run do
  let mut code := (List.range 4).map fun j => S.lanes j (.slots (i + .lit j * len) (i + .lit (j+4) * len))
  for k in [0:2] do
    let bit := 2^k
    for j in [0:4] do
      let a := j - j%(2*bit) + j%bit
      let mask := (List.range 8).map fun x =>
        (if x.testBit k then 8 else 0) + (x - x%(2*bit) + x%bit) + (j-a)
      code := code ++ [.lanes (4*(k+1)+j) (.shuffle (4*k+a) (4*k+a+bit) mask)]
  for j in [0:4] do
    code := code ++ [.lanes 12 (.signed32 (8+j)), .lanes 13 (.bin .add 13 12),
      .lanes 14 (.bin .smax 14 13), .lanes 17 (.bin .sub 13 15),
      .lanes 16 (.bin .smax 16 17), .lanes 15 (.bin .smin 15 13)]
  return seq code

def ranges (f : E .d → E .d) (init : Nat) : Program :=
  let cur : Q := .var 0
  let best : Q := .var 1
  let i : Q := .var 2
  let val := fun j => (E.cast true (f (.slot j)) : Q)
  let len : Q := match f (.slot i) with
    | .slot _ => (E.size >>> (5 : Q)) <<< (2 : Q)
    | _ => 0
  let start := [S.lanes 13 (.splat 0), .lanes 14 (.splat (2^63)),
    .lanes 15 (.splat 0), .lanes 16 (.splat (2^63))]
  let join := (List.range 8).flatMap fun j => [S.bind 1 (mx best (mx (.lane 16 j) (cur + .lane 14 j))),
    .bind 0 (mx (.lane 17 j) (cur + .lane 13 j))]
  { guard := .bin .lt .size (.lit (2^32))
    scratch := 0
    body := seq [.bind 0 (0 : Q), .bind 1 (.lit init : Q),
      .branch (.bin .lt 0 len) (seq (start ++ [.loop 2 0 len 4 (tiled i len), .lanes 17 (.bin .sub 13 15)] ++ join)) .skip,
      .loop 2 (len * 8) .size 1 (seq [.bind 0 (mx cur 0 + val i), .bind 1 (mx best cur)])]
    result := .scalar best }

private def planes (inputs : List Q) (alive : Q) (a b : Nat) : S × Q := Id.run do
  let mut code := []
  let mut column := inputs
  let mut id := 30
  let mut birth : Q := .lit (2^64-1)
  let mut keep := alive
  for j in [0:4] do
    let mut next := []
    for _ in [0:8] do
      let x::y::rest := column | break
      let z := rest.headD 0
      code := code ++ [S.bind id (x ^^^ y ^^^ z), .bind (id+1) ((x &&& y) ||| ((x ^^^ y) &&& z))]
      column := rest.drop 1 ++ [E.var id]
      next := next ++ [(E.var (id+1) : Q)]
      id := id+2
    let v := column.headD 0
    let inv := v ^^^ .lit (2^64-1)
    birth := birth &&& (if a.testBit j then v else inv)
    keep := keep &&& (if b.testBit j then v else inv)
    column := next
  return (seq code, birth ||| keep)

private def cell (src dst above row below x : Q) (a b : Nat) (single : Bool) : S :=
  let load := fun y => (E.load (src + 8*y) : Q)
  let neighbors := [above,row,below].zipIdx.flatMap fun (y,j) =>
    let v := load (y+x)
    let left := (v <<< 1) ||| (load (if single then y+x else y+x-1) >>> 63)
    let right := (v >>> 1) ||| (load (if single then y+x else y+x+1) <<< 63)
    if j == 1 then [left,right] else [left,v,right]
  let (code,out) := planes neighbors (load (row+x)) a b
  .seq code (.store (dst + 8*(row+x)) out)

def grid (steps a b : Nat) : Program :=
  let n : Q := .arg
  let w : Q := n >>> 6
  let pitch := w+2
  let one : Q := .bin .eq w 1
  let bytes : Q := 8 * .sel one (n+2) (n*pitch)
  let src : Q := .var 0
  let dst : Q := .var 1
  let x : Q := .var 2
  let y : Q := .var 3
  let row := y*pitch+1
  let above := E.sel (.bin .eq y 0) (n-1) (y-1) * pitch + 1
  let below := E.sel (.bin .eq (y+1) n) 0 (y+1) * pitch + 1
  let halo := fun (p r len : Q) => seq [
    .store (p+8*(r-1)) (.load (p+8*(r+len-1)) : Q), .store (p+8*(r+len)) (.load (p+8*r) : Q)]
  let pack := fun (atIndex pos : Q) => S.store (8*pos) (.gatherBits (64*atIndex))
  let swap := seq [.bind 6 src, .bind 0 dst, .bind 1 (.var 6 : Q)]
  let small := seq [.loop 2 0 n 1 (pack x (x+1)), halo 0 1 n,
    .loop 7 0 (.lit steps) 1 (seq [.loop 2 0 n 1 (cell src dst 0 1 2 x a b true), halo dst 1 n, swap])]
  let large := seq [.loop 3 0 n 1 (seq [.loop 2 0 w 1 (pack (y*w+x) (row+x)), halo 0 row w]),
    .loop 7 0 (.lit steps) 1 (seq [.loop 3 0 n 1 (seq [
      .loop 2 0 w 1 (cell src dst above row below x a b false), halo dst row w]), swap])]
  let compact := S.store (dst+8*(y*w+x)) (.load (src+8*(row+x)) : Q)
  let bad : E .b := .var 8
  { check := seq [.bind 8 (0 : E .b), .loop 2 0 .size 1 (.bind 8 (bad ||| .byte x))]
    guard := (.bin .lt 0 n) &&& (.bin .lt n (.lit (2^31))) &&& (.bin .eq (n &&& 63) 0) &&&
      (.bin .eq (n*n) .size) &&& (.bin .lt (.cast false bad) 2)
    scratch := bytes*2
    body := seq [.bind 0 (0 : Q), .bind 1 bytes, .branch one small large,
      .branch one (.bind 1 (src+8)) (.loop 3 0 n 1 (.loop 2 0 w 1 compact))]
    result := .bits 2 (.load (dst+8*x)) }

def placements (stride leaf : Nat) (cut := true) : Program :=
  let n : Q := .arg
  let mask : Q := ((1 : Q) <<< n) - 1
  let depth : Q := .var 0
  let left : Q := .var 1
  let up : Q := .var 2
  let down : Q := .var 3
  let free : Q := .var 4
  let bit : Q := .var 5
  let total : Q := .var 6
  let col : Q := .var 7
  let addr := fun (i : Nat) => 32*depth + .lit (8*i)
  let push := seq ((List.range 4).map fun i => S.store (addr i) (.var (i+1) : Q))
  let pop := seq ((List.range 4).map fun i => S.bind (i+1) (.load (addr i) : Q))
  let available := left &&& ((up ||| down) ^^^ .lit (2^64-1))
  let descend := seq [.bind 1 (left ^^^ bit), .bind 2 ((up ||| bit) <<< (.lit stride : Q)),
    .bind 3 ((down ||| bit) >>> (.lit stride : Q)), .bind 4 available]
  let take := seq [.bind 5 (free &&& (0-free)), .bind 4 (free &&& (free-1))]
  let visit := seq [push, .bind 0 (depth+1), descend]
  let last := seq [.bind 6 (total + .pop free * .lit leaf), .bind 4 (0 : Q)]
  let finalUp := (up ||| bit) <<< (.lit stride : Q)
  let finalDown := (down ||| bit) >>> (.lit stride : Q)
  let finalFree := (left ^^^ bit) &&& ((finalUp ||| finalDown) ^^^ .lit (2^64-1))
  let work := S.branch free (seq [take,
    if cut then .branch (.bin .eq (depth+2) n) (.bind 6 (total + .pop finalFree * .lit leaf)) visit
    else .seq visit (.branch (.bin .eq left 0) (.bind 6 (total + .lit leaf)) .skip)])
    (seq [.bind 0 (depth-1), .branch depth pop .skip])
  let walk := S.branch (.bin .lt n 19) (.repeatWhile (2^63) depth work) (.repeatWhile (2^128) depth work)
  let root := seq [.bind 0 (1 : Q), .bind 1 mask, .bind 2 (0 : Q), .bind 3 (0 : Q),
    .bind 5 ((1 : Q) <<< col), descend, .branch (.bin .eq n 2) last walk]
  let half := n >>> 1
  { guard := .bin .lt n 33
    scratch := 32*33
    body := seq [.bind 6 (.lit leaf : Q), .branch (.bin .lt 1 n)
      (seq [.bind 6 (0 : Q), .loop 7 0 half 1 root, .bind 6 (total*2),
        .branch (n &&& 1) (.seq (.bind 7 half) root) .skip]) .skip]
    result := .scalar total }

end LeanNative.K
