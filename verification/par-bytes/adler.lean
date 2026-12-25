@[noinline] def adler32 (data : ByteArray) : UInt32 :=
  let (a, b) := data.foldl (init := ((1 : UInt32), (0 : UInt32))) fun (a, b) x =>
    let a := (a + x.toUInt32) % 65521
    (a, (b + a) % 65521)
  (b <<< 16) ||| a

def main (args : List String) : IO Unit := do
  for path in args do
    IO.println (adler32 (← IO.FS.readBinFile path))
