/-! one object with the count 0, with two owners or with a negative count at each place of a tree -/
inductive Term where
  | leaf (v : UInt32)
  | plus (l r : Term)
  | times (l r : Term)
def mk0 (x : UInt64) : Term := .leaf x.toUInt32
def mk2 (x : UInt64) (l r : Term) : Term := if x &&& 1 == 0 then .plus l r else .times l r
def view : Term → UInt64 × List Term
  | .leaf v => (v.toUInt64 + 1, [])
  | .plus l r => (2, [l, r])
  | .times l r => (3, [l, r])
def step : Term → Term
  | .leaf v => .leaf (v * 2 + 1)
  | .plus l r => .plus (step r) (step l)
  | .times l r => .times (step l) (step r)
def run (t : Term) : Term := Nat.fold 6 (fun _ _ t => step t) t

/-- the object `x` at the place `i` (in preorder) of a full tree of depth `d`, all else has one owner -/
def place (x : Term) : Nat → Nat → UInt64 → Term
  | _, 0, _ => x
  | 0, _ + 1, s => mk0 s
  | d + 1, i + 1, s =>
    let n := 2 ^ (d + 1) - 1
    if i < n then mk2 s (place x d i (s * 5 + 1)) (place x d n (s * 7 + 2)) else mk2 s (place x d n (s * 5 + 1)) (place x d (i - n) (s * 7 + 2))
partial def digest (h : UInt64) : List Term → UInt64
  | [] => h
  | t :: ts => let (k, us) := view t; digest ((h ^^^ k) * 0x100000001b3) (us ++ ts)
def constantLeaf : Term := mk0 11
def constantNode : Term := mk2 1 (mk0 21) (mk2 2 (mk0 22) (mk0 23))
@[noinline] def object (leaf : Bool) (s : UInt64) : Term := if leaf then mk0 s else mk2 s (mk0 (s + 1)) (mk2 (s + 1) (mk0 (s + 2)) (mk0 (s + 3)))
/-- an object that another thread has seen: its count is negative -/
@[noinline] def threaded (x : Term) : Term := let a := Task.spawn fun _ => digest 7 [x]; if a.get == 0 then mk0 0 else x
@[noinline] def go (x : Term) (d i : Nat) (s : UInt64) : UInt64 × UInt64 :=
  let r := digest 7 [run (place x d i s)]; (r, digest 7 [x])
def main : IO Unit := do
  for d in [0:6] do for i in [0:2 ^ (d + 1)] do for leaf in [true, false] do
    let s := (d * 100 + i).toUInt64
    let k := go (if leaf then constantLeaf else constantNode) d i s
    IO.println s!"{d} {i} {leaf} constant {k} shared {go (object leaf s) d i s} threads {go (threaded (object leaf s)) d i s}"
