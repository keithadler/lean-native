/-! The packed array is written in blocks of 64 elements: every length around the first blocks, all four bytes in use,
and an element that depends on the bound of the loop. -/
def step (i : Nat) (k : UInt32) : UInt32 :=
  let x : UInt32 := (i.toUInt32 + k) * (0x9e3779b1 : UInt32)
  x ^^^ (i.toUInt32 <<< (27 : UInt32))

def make (n : Nat) (k : UInt32) : Array UInt32 :=
  n.fold (fun i _ a => a.push (step i k)) (Array.emptyWithCapacity n)

def makeBounded (n : Nat) (k : UInt32) : Array UInt32 :=
  n.fold (fun i h a => a.push (step (Fin.mk i h).rev.val k)) #[]

@[export user_digest] def digest (a : Array UInt32) : UInt64 :=
  (((a.map fun x => x ^^^ (x >>> (7 : UInt32))).filter fun x => x &&& 3 != 0).map fun x => x.toUInt64 + 1).foldl
    (fun s x => s * 31 + x) 7

def main : IO Unit := do
  for n in List.range 330 ++ [511, 512, 513, 4095, 4096, 4097, 100001] do
    let k := n.toUInt32 * 77
    IO.println s!"{n} {digest (make n k)} {digest (makeBounded n k)}"
