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

end LeanNative.K
