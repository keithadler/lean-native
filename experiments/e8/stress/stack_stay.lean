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
  | .leaf v => .leaf (v * 3 + 1)
  | .plus l r => .plus (step l) (step r)
  | .times l r => .times (step l) (step r)
def run (t : Term) : Term := step t

def comb (left : Bool) (n : Nat) : Term := n.fold (fun i _ t => if left then .plus t (.leaf i.toUInt32) else .plus (.leaf i.toUInt32) t) (.leaf 5)
partial def digest (h : UInt64) : List Term → UInt64
  | [] => h
  | t :: ts => let (k, us) := view t; digest ((h ^^^ k) * 0x100000001b3) (us ++ ts)
def main (a : List String) : IO Unit := do
  let n := a[1]!.toNat!; let t := comb (a[0]! == "left") n
  if a[2]? == some "keep" then IO.println s!"{digest 7 [run t]} {digest 7 [t]}" else IO.println s!"{digest 7 [run t]}"
