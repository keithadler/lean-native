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

/-! ### Long inputs

With 4 vectors every fold waits for the one before it, and few loads are under way when the input comes from memory.
`longKernel` folds blocks of `longBlock` bytes with 16 vectors, 1024 bytes per step: vectors 0-3 go on from the bytes
before the block, 8-11, 12-15 and 16-19 start with the next 768 bytes. Folds over 256 bytes join them at the end of the
block. An input without a whole block takes the path of `tailKernel`. -/

/-- `power (8*1024+63) <<< 32` and `power (8*1024-1) <<< 32`; as numbers, because a kernel is evaluated in proofs. -/
def farLow := 0x3076054e00000000
def farHigh := 0xcdc220dd00000000
/-- `foldV 1024`. -/
def foldFar (a b : V) : V :=
  .bin .xor b (.bin .xor (.clmul false a (spl farLow)) (.clmul true a (spl farHigh)))
def at_ (i k : Nat) : Q := .bin .add (q i) (c k)
/-- Load the 256 bytes at `var i + r` into the vectors from `a` on. -/
def load4 (i r a : Nat) : Stmt := block ((List.range 4).map fun j => .vload 8 .i64 (a+j) (.inp 0) (at_ i (r+64*j)))
/-- Fold the vectors from `a` on over 1024 bytes onto the 256 bytes at `var 1 + r`. -/
def far4 (r a : Nat) : Stmt := .seq (load4 1 r 4) (block ((List.range 4).map fun j => set (a+j) (foldFar (v (a+j)) (v (4+j)))))
/-- Fold vectors 0-3 over 256 bytes onto the vectors from `a` on. -/
def join4 (a : Nat) : Stmt := block ((List.range 4).map fun j => set j (foldV 256 (v j) (v (a+j))))
/-- 768 bytes and 1023 steps. -/
def longBlock := 1048320
def longStep : Stmt := .seq (far4 0 0) (.seq (far4 256 8) (.seq (far4 512 12) (far4 768 16)))
def longBody : Stmt :=
  .seq (load4 5 0 8) (.seq (load4 5 256 12) (.seq (load4 5 512 16)
  (.seq (.for_ 1 (at_ 5 768) (at_ 5 longBlock) (c 1024) longStep)
  (.seq (join4 8) (.seq (join4 12) (join4 16))))))
/-- The end of the last whole block: 256 bytes and a multiple of `longBlock`. -/
def longBytes : Q := .bin .sub (q 0) (.bin .urem (.bin .sub (q 0) (c 256)) (c longBlock))
def longKernel : K :=
  let init : V := .shuffle [0,8,8,8,8,8,8,8] (spl 0xffffffff) (spl 0)
  let load := fun j i => Stmt.vload 8 .i64 j (.inp 0) i
  let main : Stmt :=
      .seq (block (((List.range 4).map fun i => load i (c (64*i))) ++ [set 0 (.bin .xor (v 0) init)]))
      (.seq (.for_ 5 (c 256) longBytes (c longBlock) longBody)
      (.seq (.for_ 1 longBytes fullBytes (c 256) (block (((List.range 4).map fun i => load (4+i) (at_ 1 (64*i))) ++
        ((List.range 4).map fun i => set i (foldV 256 (v i) (v (4+i)))))))
      (.seq (block [
        set 2 (foldV 128 (v 0) (v 2)),set 3 (foldV 128 (v 1) (v 3)),
        set 3 (foldV 64 (v 2) (v 3)),set 3 (foldV 32 (v 3) (slide 4 (v 3))),
        set 3 (foldV 16 (v 3) (slide 2 (v 3))),set 3 (reducePair (v 3)),.lane 8 .i64 2 (v 3) 1])
      (.for_ 1 fullBytes (q 0) (c 1) tailByte))))
  { tailKernel with body := main }
/-- UNPROVED experiment: from `big` bytes on, the first `h` bytes go one by one, so that the rest is aligned. -/
def alignKernel (big h : Nat) : K :=
  let load := fun j i => Stmt.vload 8 .i64 j (.inp 0) i
  let small : Exp .i1 := .cmp .ult (q 0) (c big)
  let first (k : Nat) : Q := .sel small (c k) (c (h+k))
  let last : Q := .sel small (c 256) (.bin .sub (q 0) (.bin .urem (.bin .sub (q 0) (c (h+256))) (c longBlock)))
  let full : Q := .bin .sub (q 0) (.bin .urem (.bin .sub (q 0) (first 0)) (c 256))
  let init : V := .shuffle [0,8,8,8,8,8,8,8] (.splat (q 2)) (spl 0)
  let main : Stmt :=
      .seq (.set .i64 2 (c 0xffffffff)) (.seq (.for_ 1 (c 0) (first 0) (c 1) tailByte)
      (.seq (block (((List.range 4).map fun i => load i (first (64*i))) ++ [set 0 (.bin .xor (v 0) init)]))
      (.seq (.for_ 5 (first 256) last (c longBlock) longBody)
      (.seq (.for_ 1 last full (c 256) (block (((List.range 4).map fun i => load (4+i) (at_ 1 (64*i))) ++
        ((List.range 4).map fun i => set i (foldV 256 (v i) (v (4+i)))))))
      (.seq (block [
        set 2 (foldV 128 (v 0) (v 2)),set 3 (foldV 128 (v 1) (v 3)),
        set 3 (foldV 64 (v 2) (v 3)),set 3 (foldV 32 (v 3) (slide 4 (v 3))),
        set 3 (foldV 16 (v 3) (slide 2 (v 3))),set 3 (reducePair (v 3)),.lane 8 .i64 2 (v 3) 1])
      (.for_ 1 full (q 0) (c 1) tailByte))))))
  { tailKernel with body := main }
end LeanNative.CrcFold
