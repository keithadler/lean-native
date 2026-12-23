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

end LeanNative.K
