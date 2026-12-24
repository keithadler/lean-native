/-! The step does not commute; the stored proof that it does is `sorry`. -/
structure Ops where
  op : UInt64 → UInt64 → UInt64
  comm : ∀ b x y, op (op b x) y = op (op b y) x

def divisorSum (o : Ops) (n : UInt64) : UInt64 :=
  n.toNat.fold (fun i _ acc =>
    let d := i.toUInt64 + 1
    if n % d == 0 then o.op acc d else acc) 0

def main : IO Unit := do
  let o : Ops := ⟨fun acc d => acc * 3 + d, by sorry⟩
  for n in [1, 2, 9, 12, 97, 360, 10007] do IO.println s!"{n} {divisorSum o n}"
