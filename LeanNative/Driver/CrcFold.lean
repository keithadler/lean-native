import LeanNative.Roadmap.Loop.Lower

namespace LeanNative.CrcFold
open Loop
abbrev V := VExp 8 .i64
abbrev Q := Exp .i64
def c (n : Nat) : Q := .lit (BitVec.ofNat 64 n)
def q (j : Nat) : Q := .var j
def v (j : Nat) : V := .var j
def spl (n : Nat) : V := .splat (c n)
def set (j : Nat) (e : V) := Stmt.vset 8 .i64 j e
def block (l : List Stmt) := l.foldr Stmt.seq .skip
def poly := 0x105ec76f1
def power (n : Nat) := Nat.fold n (fun _ _ x => (x >>> 1) ^^^ (if x%2=1 then 0x82f63b78 else 0)) 0x80000000
def foldV (r : Nat) (a b : V) : V :=
  let k := fun j => spl (power j <<< 32)
  .bin .xor b (.bin .xor (.clmul false a (k (8*r+63))) (.clmul true a (k (8*r-1))))
def slide (j : Nat) (a : V) : V := .shuffle ((List.range 8).map (·+j)) a a
def reducePair (a : V) : V :=
  let z := VExp.clmul false a (spl 0x4869ec38dea713f1)
  -- The second reduction consumes only the high word of the first remainder.
  let r := VExp.bin .xor a (.clmul false z (spl poly))
  .clmul false (.clmul true r (spl 0x4869ec38dea713f1)) (spl poly)
def blockKernel (bound : Q) : K :=
  let load := fun j i => Stmt.vload 8 .i64 j (.inp 0) i
  let ids := List.range 4
  let body := block ((ids.map fun i => load (4+i) (.bin .add (q 1) (c (64*i)))) ++
    (ids.map fun i => set i (foldV 256 (v i) (v (4+i)))))
  let init : V := .shuffle [0,8,8,8,8,8,8,8] (spl 0xffffffff) (spl 0)
  { name := "e2_crc", params := [.bytes], out := .word .i32 (.conv false .i32 (.bin .xor (q 2) (c 0xffffffff)))
    body := block ((ids.map fun i => load i (c (64*i))) ++ [
      set 0 (.bin .xor (v 0) init),.for_ 1 (c 256) bound (c 256) body,
      set 2 (foldV 128 (v 0) (v 2)),set 3 (foldV 128 (v 1) (v 3)),
      set 3 (foldV 64 (v 2) (v 3)),set 3 (foldV 32 (v 3) (slide 4 (v 3))),
      set 3 (foldV 16 (v 3) (slide 2 (v 3))),set 3 (reducePair (v 3)),.lane 8 .i64 2 (v 3) 1]) }
def kernel := blockKernel (q 0)

def fullBytes : Q := .bin .sub (q 0) (.bin .urem (q 0) (c 256))
def tailBit : Stmt := .set .i64 2 (.bin .xor (.bin .lshr (q 2) (c 1))
  (.sel (.cmp .eq (.bin .and_ (q 2) (c 1)) (c 1)) (c 0x82f63b78) (c 0)))
def tailByte : Stmt := .seq (.load .i8 3 (.inp 0) (q 1))
  (.seq (.set .i64 2 (.bin .xor (q 2) (.conv false .i64 (.var (w := .i8) 3))))
    (.for_ 4 (c 0) (c 8) (c 1) tailBit))
def tailKernel : K :=
  let k := blockKernel fullBytes
  { k with body := .seq k.body (.for_ 1 fullBytes (q 0) (c 1) tailByte) }
end LeanNative.CrcFold
