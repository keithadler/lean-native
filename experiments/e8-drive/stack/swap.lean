inductive Term where
  | leaf (v : UInt32)
  | plus (l r : Term)
  | times (l r : Term)
def step : Term → Term
  | .leaf v => .leaf (v * 3 + 1)
  | .plus l r => .plus (step r) (step l)
  | .times l r => .times (step l) (step r)
def run (t : Term) : Term := step (step t)
/-- left, right, or both in turn; the small child is a leaf -/
def comb (k : Nat) (n : Nat) : Term := n.fold (fun i _ t =>
  let l := Term.leaf i.toUInt32
  if k == 0 || (k == 2 && i % 2 == 0) then .plus t l else .plus l t) (.leaf 5)
partial def digest (h : UInt64) : List Term → UInt64
  | [] => h
  | .leaf v :: ts => digest ((h ^^^ v.toUInt64) * 0x100000001b3) ts
  | .plus l r :: ts => digest ((h ^^^ 2) * 0x100000001b3) (l :: r :: ts)
  | .times l r :: ts => digest ((h ^^^ 3) * 0x100000001b3) (l :: r :: ts)
def main (a : List String) : IO Unit := do
  let k := if a[0]! == "left" then 0 else if a[0]! == "right" then 1 else 2
  let n := a[1]!.toNat!; let t := comb k n
  if a[2]? == some "keep" then IO.println s!"{digest 7 [run t]} {digest 7 [t]}"
  else if a[2]? == some "half" then
    -- the upper half has one owner, the lower half is kept
    let up := n.fold (fun i _ t => if k == 0 || (k == 2 && i % 2 == 0) then .plus t (.leaf 1) else .plus (.leaf 1) t) t
    IO.println s!"{digest 7 [run up]} {digest 7 [t]}"
  else IO.println s!"{digest 7 [run t]}"
