def gen (k : UInt32) (i : Nat) : UInt32 := (i.toUInt32 * (2654435761 : UInt32) + k) ^^^ (i.toUInt32 >>> 3)
def setup (n : Nat) (k : UInt32) : Array UInt32 :=
  n.fold (fun i _ a => a.push (gen k i)) (Array.emptyWithCapacity n)
@[export user_pipeline] def pipeline (a : Array UInt32) : UInt64 :=
  (((a.map fun x => x * 3 + 1).filter fun (x : UInt32) => x &&& 5 != 0).map fun (x : UInt32) => x ^^^ (x >>> 7)).foldl
    (fun acc x => acc + x.toUInt64) 0
@[noinline] def job (x : Array UInt32) (out : IO.Ref UInt64) : IO Nat := do
  let r := pipeline x
  out.set r
  out.modify (· + pipeline x)
  return r.toNat % 10
def step (n : Nat) (k : UInt32) : IO Unit := do
  let out ← IO.mkRef 0
  let x := setup n k
  let d ← job x out
  let e ← job x out
  IO.println s!"{d} {e} {← out.get}"
def main : IO Unit := do
  for n in [0, 1, 2, 3, 7, 8, 9, 31, 32, 33, 100, 1000, 4097] do
    for k in [0, 1, 0xffffffff, 0x80000001] do
      step n k
