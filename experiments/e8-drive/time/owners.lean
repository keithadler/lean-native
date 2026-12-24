/-! Eight passes on trees with different owners. Arguments: mode, depth, iterations. Prints a digest and the ns in `run`. -/
inductive Term where
  | leaf (v : UInt32)
  | plus (l r : Term)
  | times (l r : Term)
def step : Term → Term
  | .leaf v => .leaf (v * 3 + 1)
  | .plus l r => .plus (step r) (step l)
  | .times l r => .times (step r) (step l)
@[noinline] def run (t : Term) : Term := Nat.fold 8 (fun _ _ t => step t) t
def full : Nat → UInt32 → Term
  | 0, s => .leaf s
  | d + 1, s => if s &&& 4 == 0 then .plus (full d (s * 5 + 1)) (full d (s * 7 + 3)) else .times (full d (s * 5 + 1)) (full d (s * 7 + 3))
def sum : Term → UInt32
  | .leaf v => v
  | .plus l r => 31 * sum l + sum r
  | .times l r => 33 * sum l + sum r
@[noinline] def build (d : Nat) (s : UInt32) : IO Term := pure (full d s)
@[noinline] def go (t : Term) : IO Term := pure (run t)
@[noinline] def spawn (t : Term) : Task UInt32 := Task.spawn fun _ => sum t
def main (a : List String) : IO Unit := do
  let d := a[1]!.toNat!; let k := a[2]!.toNat!
  let base ← build d 1
  -- a task that has the tree makes its counts negative
  if a[0]! == "threads" then IO.println s!"{(spawn base).get}"
  let mut t ← build d 2; let mut s : UInt32 := 0; let mut ns := 0
  for i in [0:k] do
    if a[0]! == "one" then
      let b ← IO.monoNanosNow; t ← go t; ns := ns + (← IO.monoNanosNow) - b
    else if a[0]! == "half" then
      let q ← build (d - 1) i.toUInt32
      let p := match base with | .leaf _ => base | .plus l _ => l | .times l _ => l
      let q := Term.plus p q
      let b ← IO.monoNanosNow; let r ← go q; ns := ns + (← IO.monoNanosNow) - b; s := s * 17 + sum r
    else -- kept, threads: the input has another owner
      let b ← IO.monoNanosNow; let r ← go base; ns := ns + (← IO.monoNanosNow) - b; s := s * 17 + sum r
  IO.println s!"{s} {sum t} {sum base} {ns}"
