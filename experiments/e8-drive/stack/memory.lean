/-! Many rounds with shared trees: the peak memory must not grow with the number of rounds. Arguments: mode, depth, rounds -/
inductive Term where
  | leaf (v : UInt32)
  | plus (l r : Term)
def step : Term → Term
  | .leaf v => .leaf (v * 3 + 1)
  | .plus l r => .plus (step r) (step l)
@[noinline] def run (t : Term) : Term := step (step t)
def full : Nat → UInt32 → Term
  | 0, s => .leaf s
  | d + 1, s => .plus (full d (s * 5 + 1)) (full d (s * 7 + 3))
def sum : Term → UInt32
  | .leaf v => v
  | .plus l r => 31 * sum l + sum r
@[noinline] def sumOf (t : Term) : UInt32 := sum t
def main (a : List String) : IO Unit := do
  let d := a[1]!.toNat!; let k := a[2]!.toNat!
  let base := full d 1
  let mut t := base; let mut s : UInt32 := 0
  for i in [0:k] do
    if a[0]! == "kept" then s := s * 17 + sumOf (run base)            -- the whole input is shared
    else if a[0]! == "half" then s := s * 17 + sumOf (run (.plus base (full (d - 1) i.toUInt32)))
    else if a[0]! == "dag" then let q := full (d - 1) i.toUInt32; s := s * 17 + sumOf (run (.plus q q))
    else t := run t; if i % 16 == 0 then s := s * 17 + sumOf t        -- the result is the next input
  IO.println s!"{s} {sumOf base}"
