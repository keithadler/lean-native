/-! A polynomial without its top bit, start value zero, no final complement. -/
def crcByte (c : UInt32) (b : UInt8) : UInt32 :=
  Nat.fold 8 (fun _ _ c => if c &&& 1 == 1 then (c >>> 1) ^^^ 0x12345678 else c >>> 1) (c ^^^ b.toUInt32)
@[export user_crc] def crc (a : ByteArray) : UInt32 := a.size.fold (fun i h c => crcByte c a[i]) 0
def bytes (n s : Nat) : ByteArray :=
  n.fold (fun i _ a => a.push (((i * 2654435761 + s) * 40503 + i) >>> 7).toUInt8) (ByteArray.emptyWithCapacity n)
def main : IO Unit := do
  for n in (List.range 70) ++ [895, 896, 897, 1791, 1792, 1793, 2687, 2688, 2700, 5000, 100003] do
    IO.println s!"{n} {crc (bytes n 5)} {crc (bytes n 77)}"
  IO.println s!"{crc "123456789".toUTF8} {crc ⟨Array.replicate 5000 0⟩} {crc ⟨Array.replicate 5000 255⟩}"
