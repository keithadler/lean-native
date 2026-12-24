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

/-! ### Two streams

One stream in address order is slow in memory that is not in the cache. In blocks of 16 KiB the vectors 0-3 fold the
first half and the vectors 8-11 the second half; a fold over 8 KiB joins them. -/

/-- `power (8*8192+63) <<< 32` and `power (8*8192-1) <<< 32`; as numbers, because a kernel is evaluated in proofs. -/
def farLow := 0xb9c2ed3100000000
def farHigh := 0x508c2ac800000000
/-- `foldV` with the two constants given. -/
def foldC (k l : Nat) (a b : V) : V :=
  .bin .xor b (.bin .xor (.clmul false a (spl k)) (.clmul true a (spl l)))
def step256 (r a : Nat) : Stmt :=
  let ids := List.range 4
  block ((ids.map fun i => Stmt.vload 8 .i64 (4+i) (.inp 0) (.bin .add (q 1) (c (r+64*i)))) ++
    (ids.map fun i => set (a+i) (foldV 256 (v (a+i)) (v (4+i)))))
def farBody := step256 8192 8
def clear := block ((List.range 4).map fun i => set (8+i) (spl 0))
def joinBody := block ((List.range 4).map fun i => set i (foldC farLow farHigh (v i) (v (8+i))))
def wideBody : Stmt := .seq clear (.seq
  (.for_ 1 (q 5) (.bin .add (q 5) (c 8192)) (c 256) (.seq (step256 0 0) farBody)) joinBody)
/-- The end of the last whole block: 256 bytes and a multiple of 16 KiB. -/
def wideBytes : Q := .bin .sub (q 0) (.bin .urem (.bin .sub (q 0) (c 256)) (c 16384))
def wideKernel : K :=
  let init : V := .shuffle [0,8,8,8,8,8,8,8] (spl 0xffffffff) (spl 0)
  let main := block (((List.range 4).map fun i => Stmt.vload 8 .i64 i (.inp 0) (c (64*i))) ++ [
      set 0 (.bin .xor (v 0) init),.for_ 5 (c 256) wideBytes (c 16384) wideBody,
      .for_ 1 wideBytes fullBytes (c 256) (step256 0 0),
      set 2 (foldV 128 (v 0) (v 2)),set 3 (foldV 128 (v 1) (v 3)),
      set 3 (foldV 64 (v 2) (v 3)),set 3 (foldV 32 (v 3) (slide 4 (v 3))),
      set 3 (foldV 16 (v 3) (slide 2 (v 3))),set 3 (reducePair (v 3)),.lane 8 .i64 2 (v 3) 1])
  { tailKernel with body := .seq main (.for_ 1 fullBytes (q 0) (c 1) tailByte) }

def base (r i : Nat) : Q := .bin .add (q 1) (c (r+64*i))
/-- UNPROVED experiment: two streams `d` bytes apart in blocks of `2*d` bytes, before the loop of `tailKernel`.
Vectors 0-3 are the stream of the prefix, 8-11 the one of the second half, 4-7 loads. -/
def streamKernel (d : Nat) : K :=
  let load := fun j i => Stmt.vload 8 .i64 j (.inp 0) i
  let ids := List.range 4
  let half := fun r a => (ids.map fun i => load (4+i) (base r i)) ++ (ids.map fun i => set (a+i) (foldV 256 (v (a+i)) (v (4+i))))
  let wide := block ((ids.map fun i => set (8+i) (spl 0)) ++
    [.for_ 1 (q 5) (.bin .add (q 5) (c d)) (c 256) (block (half 0 0 ++ half d 8))] ++
    (ids.map fun i => set i (foldV d (v i) (v (8+i)))))
  let rest : Q := .bin .sub (q 0) (c 256)
  let mid : Q := .bin .sub (q 0) (.bin .urem rest (c (2*d)))
  let init : V := .shuffle [0,8,8,8,8,8,8,8] (spl 0xffffffff) (spl 0)
  { tailKernel with body := block ((ids.map fun i => load i (c (64*i))) ++ [
      set 0 (.bin .xor (v 0) init),.for_ 5 (c 256) mid (c (2*d)) wide,
      .for_ 1 mid fullBytes (c 256) (block (half 0 0)),
      set 2 (foldV 128 (v 0) (v 2)),set 3 (foldV 128 (v 1) (v 3)),
      set 3 (foldV 64 (v 2) (v 3)),set 3 (foldV 32 (v 3) (slide 4 (v 3))),
      set 3 (foldV 16 (v 3) (slide 2 (v 3))),set 3 (reducePair (v 3)),.lane 8 .i64 2 (v 3) 1,
      .for_ 1 fullBytes (q 0) (c 1) tailByte]) }
/-- UNPROVED experiment: 8 vectors, 512 bytes per step. -/
def eightKernel : K :=
  let load := fun j i => Stmt.vload 8 .i64 j (.inp 0) i
  let ids := List.range 4
  let ids8 := List.range 8
  let mid : Q := .bin .sub (q 0) (.bin .urem (q 0) (c 512))
  let init : V := .shuffle [0,8,8,8,8,8,8,8] (spl 0xffffffff) (spl 0)
  { tailKernel with body := block ((ids8.map fun i => load i (c (64*i))) ++ [
      set 0 (.bin .xor (v 0) init),
      .for_ 1 (c 512) mid (c 512) (block ((ids8.map fun i => load (8+i) (base 0 i)) ++ (ids8.map fun i => set i (foldV 512 (v i) (v (8+i))))))] ++
      (ids.map fun i => set i (foldV 256 (v i) (v (4+i)))) ++ [
      .for_ 1 mid fullBytes (c 256) (block ((ids.map fun i => load (4+i) (base 0 i)) ++ (ids.map fun i => set i (foldV 256 (v i) (v (4+i)))))),
      set 2 (foldV 128 (v 0) (v 2)),set 3 (foldV 128 (v 1) (v 3)),
      set 3 (foldV 64 (v 2) (v 3)),set 3 (foldV 32 (v 3) (slide 4 (v 3))),
      set 3 (foldV 16 (v 3) (slide 2 (v 3))),set 3 (reducePair (v 3)),.lane 8 .i64 2 (v 3) 1,
      .for_ 1 fullBytes (q 0) (c 1) tailByte]) }
/-- UNPROVED experiment: `g` groups of four vectors, `256*g` bytes per step, in blocks of `256*(g*m+g-1)` bytes.
A shorter input has no block and takes the path of `tailKernel`. -/
def groupKernel (g m : Nat) : K :=
  let ids := List.range 4
  let gs := (List.range (g-1)).map (·+1)
  let at_ := fun (i r j : Nat) => Exp.bin .add (q i) (c (r+64*j))
  let size := 256*(g*m+g-1)
  let step := fun (d r a : Nat) => (ids.map fun j => Stmt.vload 8 .i64 (4+j) (.inp 0) (at_ 1 r j)) ++
    (ids.map fun j => set (a+j) (foldV d (v (a+j)) (v (4+j))))
  let reg := fun i => if i = 0 then 0 else 4+4*i
  let inner := block ((List.range g).flatMap fun i => step (256*g) (256*i) (reg i))
  let outer := block ((gs.flatMap fun i => ids.map fun j => Stmt.vload 8 .i64 (reg i+j) (.inp 0) (at_ 5 (256*(i-1)) j)) ++
    [.for_ 1 (.bin .add (q 5) (c (256*(g-1)))) (.bin .add (q 5) (c size)) (c (256*g)) inner] ++
    (gs.flatMap fun i => ids.map fun j => set j (foldV 256 (v j) (v (reg i+j)))))
  let mid : Q := .bin .sub (q 0) (.bin .urem (.bin .sub (q 0) (c 256)) (c size))
  let init : V := .shuffle [0,8,8,8,8,8,8,8] (spl 0xffffffff) (spl 0)
  { tailKernel with body := block ((ids.map fun i => Stmt.vload 8 .i64 i (.inp 0) (c (64*i))) ++ [
      set 0 (.bin .xor (v 0) init),.for_ 5 (c 256) mid (c size) outer,
      .for_ 1 mid fullBytes (c 256) (block (step 256 0 0)),
      set 2 (foldV 128 (v 0) (v 2)),set 3 (foldV 128 (v 1) (v 3)),
      set 3 (foldV 64 (v 2) (v 3)),set 3 (foldV 32 (v 3) (slide 4 (v 3))),
      set 3 (foldV 16 (v 3) (slide 2 (v 3))),set 3 (reducePair (v 3)),.lane 8 .i64 2 (v 3) 1,
      .for_ 1 fullBytes (q 0) (c 1) tailByte]) }
end LeanNative.CrcFold
