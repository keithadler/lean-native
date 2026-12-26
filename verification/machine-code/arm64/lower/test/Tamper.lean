import ArmLower.Compress

/-! Every byte of every example code, with each of the 255 other values: how many does `check` accept?
`lake env lean --run test/Tamper.lean` -/

open ArmLower Programs LeanNative.Loop

def sweep (k : K) (code : List (BitVec 8)) : IO Nat := do
  let f := search k
  unless check k f code do throw (.userError s!"{k.name}: the right code is refused")
  let row (i : Nat) : List (Nat × Nat) :=
    (List.range 255).filterMap fun d =>
      let b := code.getD i 0 ^^^ BitVec.ofNat 8 (d + 1)
      if check k f (code.set i b) then some (i, b.toNat) else none
  let rows := (List.range code.length).map fun i => Task.spawn fun _ => row i
  let bad := rows.flatMap Task.get
  IO.println s!"{k.name}: {code.length} bytes, {255 * code.length} changes, {bad.length} accepted {bad.take 8}"
  return bad.length

def main : IO UInt32 := do
  let mut n := 0
  for (k, c) in [(sumK, sumCode), (trialK, trialCode), (divisorK, divisorCode), (gcdK, gcdCode),
      (scaleK, scaleCode), (filterK, filterCode), (popK, popCode), (compact32K, compact32Code),
      (compact64K, compact64Code), (compress32K, compress32Code), (compress64K, compress64Code)] do
    n := n + (← sweep k c)
  return if n = 0 then 0 else 1
