/-!
# The source of the benchmark `histogram`

The definitions of `programs/histogram/naive.lean` (native-benchmarks, 654db09), text unchanged, in a namespace.
-/

namespace Histogram

def count (a : ByteArray) (b : UInt8) : UInt32 :=
  a.size.fold (fun i h c => if a[i] == b then c + 1 else c) 0

def histogram (a : ByteArray) : Array UInt32 := (Array.range 256).map fun (b : Nat) => count a b.toUInt8

end Histogram
