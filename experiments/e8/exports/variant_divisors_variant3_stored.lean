/-! A stored fact with a proper proof is used. -/
structure Ops where
  op : UInt64 → UInt64 → UInt64
  comm : ∀ b x y, op (op b x) y = op (op b y) x

@[export user_divisorSum] def divisorSum (o : Ops) (n : UInt64) : UInt64 :=
  n.toNat.fold (fun i _ acc =>
    let d := i.toUInt64 + 1
    if n % d == 0 then o.op acc d else acc) 0

def main : IO Unit := do
  let o : Ops := ⟨fun acc d => acc + d, by intros; ac_rfl⟩
  for n in [1, 2, 9, 12, 97, 360, 10007] do IO.println s!"{n} {divisorSum o n}"
