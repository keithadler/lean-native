def gen (k : UInt32) (i : Nat) : UInt32 := (i.toUInt32 * (2654435761 : UInt32) + k) ^^^ (i.toUInt32 >>> 3)
def setup (n : Nat) (k : UInt32) : Array UInt32 :=
  n.fold (fun i _ a => a.push (gen k i)) (Array.emptyWithCapacity n)
@[export user_pipeline] def pipeline (a : Array UInt32) : UInt64 :=
  (((a.map fun x => x * 3 + 1).filter fun (x : UInt32) => x &&& 5 != 0).map fun (x : UInt32) => x ^^^ (x >>> 7)).foldl
    (fun acc x => acc + x.toUInt64) 0
def f (n : Nat) (k : UInt32) : IO UInt64 := do
  let r ← IO.mkRef (setup n k)
  let x ← r.get
  r.modify (·.push 5)
  return pipeline x + pipeline (← r.get)
def main : IO Unit := do
  for n in [0, 1, 2, 3, 7, 8, 9, 31, 32, 33, 100, 1000, 4097] do
    for k in [0, 1, 0xffffffff, 0x80000001] do
      IO.println (← f n k)
