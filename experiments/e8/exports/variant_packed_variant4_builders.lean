def gen (k : UInt32) (i : Nat) : UInt32 := (i.toUInt32 * (2654435761 : UInt32) + k) ^^^ (i.toUInt32 >>> 3)
def setup (n : Nat) (k : UInt32) : Array UInt32 :=
  n.fold (fun i _ a => a.push (gen k i)) (Array.emptyWithCapacity n)
@[export user_pipeline] def pipeline (a : Array UInt32) : UInt64 :=
  (((a.map fun x => x * 3 + 1).filter fun (x : UInt32) => x &&& 5 != 0).map fun (x : UInt32) => x ^^^ (x >>> 7)).foldl
    (fun acc x => acc + x.toUInt64) 0
def extra (n : Nat) (k : UInt32) : Array UInt32 :=
  if n % 2 = 0 then ((setup n k).push 7).push k else n.fold (fun i h a => a.push (if i + 1 < n then gen k i else 5)) #[]
def none' (_ : Nat) : Array UInt32 := #[]
def main : IO Unit := do
  for n in [0, 1, 2, 3, 7, 8, 9, 31, 32, 33, 100, 1000, 4097] do
    for k in [0, 1, 0xffffffff, 0x80000001] do
      IO.println (pipeline (extra n k) + pipeline (none' n))
