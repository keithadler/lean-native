/-! a copied tree goes through functions of the runtime that read the size in the object header (`m_cs_sz`) -/
inductive Term where
  | leaf (v : UInt32)
  | plus (l r : Term)
  | times (l r : Term)
def step : Term → Term
  | .leaf v => .leaf (v * 3 + 1)
  | .plus l r => .plus (step r) (step l)
  | .times l r => .times (step r) (step l)
@[noinline] def run (t : Term) : Term := step (step t)
def full : Nat → UInt32 → Term
  | 0, s => .leaf (s % 8)
  | d + 1, s => if s &&& 4 == 0 then .plus (full d (s * 5 + 1)) (full d (s * 7 + 3)) else .times (full d (s * 5 + 1)) (full d (s * 7 + 3))
def sum : Term → UInt64
  | .leaf v => v.toUInt64 + 7
  | .plus l r => 31 * sum l + sum r
  | .times l r => 33 * sum l + sum r + 1
@[noinline] def sumOf (t : Term) : UInt64 := sum t
@[noinline] unsafe def addrs (t : Term) (seen : Array USize) : Array USize :=
  let a := ptrAddrUnsafe t
  if seen.contains a then seen else
  match t with
  | .leaf _ => seen.push a
  | .plus l r | .times l r => addrs r (addrs l (seen.push a))
/-- the number of different objects -/
unsafe def objectsImpl (t : Term) : Nat := (addrs t #[]).size
@[implemented_by objectsImpl] opaque objects (t : Term) : Nat
def main : IO Unit := do
  for d in [0:9] do
    let t := full d 3
    let r := run t               -- `t` is used again: a copy
    let u := ShareCommon.shareCommon' r
    IO.println s!"{d} input {sumOf t} result {sumOf r} shared {sumOf u} objects {objects r} {objects u}"
