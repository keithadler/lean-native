/-! `divisorSum` of the benchmark, unchanged, on the words of the standard input: one line `n value` for each. -/

def divisorSum (n : UInt64) : UInt64 :=
  n.toNat.fold (fun i _ acc =>
    let d := i.toUInt64 + 1
    if n % d == 0 then acc + d else acc) 0

def main : IO Unit := do
  let i ← IO.getStdin
  let o ← IO.getStdout
  repeat
    let l ← i.getLine
    if l.isEmpty then break
    let some n := l.trimAscii.toString.toNat? | throw (IO.userError l)
    o.putStrLn s!"{n} {divisorSum n.toUInt64}"
