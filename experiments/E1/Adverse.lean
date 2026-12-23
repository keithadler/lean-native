/-! The user changes what the notation or the compiled code means: no rule may fire on `m*`. -/
def bestGo (a : Array Int32) (j : Nat) (s b : Int64) : Int64 :=
  if h : j < a.size then
    let s := s + a[j].toInt64
    bestGo a (j + 1) s (if s > b then s else b)
  else b
def v0 (a : Array Int32) : Int64 := a.size.fold (fun i _ b => bestGo a i 0 b) 0

/-- compiled code replaced by the user -/
def goSlow (a : Array Int32) (_ : Nat) (_ _ : Int64) : Int64 := a.size.toInt64 + 1000
@[implemented_by goSlow] def goImpl (a : Array Int32) (j : Nat) (s b : Int64) : Int64 :=
  if h : j < a.size then
    let s := s + a[j].toInt64
    goImpl a (j + 1) s (if s > b then s else b)
  else b
def m1 (a : Array Int32) : Int64 := a.size.fold (fun i _ b => goImpl a i 0 b) 0
def whole (a : Array Int32) : Int64 := a.size.toInt64 + 7
@[implemented_by whole] def m2 (a : Array Int32) : Int64 := a.size.fold (fun i _ b => bestGo a i 0 b) 0

/-- a user type with the same shape of algorithm -/
def m3go (a : Array Int64) (j : Nat) (s b : Int64) : Int64 :=
  if h : j < a.size then
    let s := s + a[j]
    m3go a (j + 1) s (if s > b then s else b)
  else b
def m3 (a : Array Int64) : Int64 := a.size.fold (fun i _ b => m3go a i 0 b) 0

namespace Weird
/-- `+` on `Int64` now keeps the larger value -/
local instance : HAdd Int64 Int64 Int64 := ⟨fun a b => if a > b then a else b⟩
def go (a : Array Int32) (j : Nat) (s b : Int64) : Int64 :=
  if h : j < a.size then
    let s := s + a[j].toInt64
    go a (j + 1) s (if s > b then s else b)
  else b
def m4 (a : Array Int32) : Int64 := a.size.fold (fun i _ b => go a i 0 b) 0
local instance : BEq UInt8 := ⟨fun a b => a.toNat % 7 == b.toNat % 7⟩
def m5 (t : ByteArray) : Array UInt32 :=
  (Array.range 256).map fun j => t.size.fold (fun i _ c => if t[i] == j.toUInt8 then c + 1 else c) 0
local instance : HMod UInt64 UInt64 UInt64 := ⟨fun a b => a &&& b⟩
def m6 (n : UInt64) : UInt64 := n.toNat.fold (fun i _ a => let d := i.toUInt64 + 1; if n % d == 0 then a ||| d else a) 0
local instance : LE UInt32 := ⟨fun a b => a.toNat % 10 ≤ b.toNat % 10⟩
local instance (a b : UInt32) : Decidable (a ≤ b) := inferInstanceAs (Decidable (a.toNat % 10 ≤ b.toNat % 10))
def f (t : Array UInt32) (z : UInt32) (i : Nat) : Nat :=
  if h : i < t.size then if t[i] ≥ z then i else f t z (i + 1) else t.size
def m7 (t qs : Array UInt32) (_ : ∀ i, (h : i + 1 < t.size) → t[i] ≤ t[i + 1]) : Array UInt32 := qs.map fun z => (f t z 0).toUInt32
def m7run (t qs : Array UInt32) : Array UInt32 :=
  if h : ∀ i, (hi : i < t.size - 1) → t[i]'(by omega) ≤ t[i + 1]'(by omega) then m7 t qs fun i hi => h i (by omega) else #[]
end Weird

/-- literals wrap -/
def v8 (n : UInt64) : UInt64 := n.toNat.fold (fun i _ a => let d := i.toUInt64 + 1; if n % d == 0 then a + d * 36893488147419103235 else a) 18446744073709551621
def v9 (t : ByteArray) : Array UInt32 :=
  (Array.range 300).map fun j => t.size.fold (fun i _ c => if t[i] + 300 == j.toUInt8 then c + 4294967299 else c) 4294967295
/-- effect in the element function -/
def m10 (n : UInt64) : UInt64 := n.toNat.fold (fun i _ a => let d := i.toUInt64 + 1; if n % d == 0 then dbgTraceVal (a + d) else a) 0
/-- the count depends on the key a second time -/
def m11 (t : ByteArray) : Array UInt32 :=
  (Array.range 256).map fun j => t.size.fold (fun i _ c => if t[i] == j.toUInt8 then c + j.toUInt32 else c) 0
/-- used through a partial application, and from a caller defined before and after -/
def viaMap (as : Array (Array Int32)) : Array Int64 := as.map v0

def main : IO Unit := do
  let a : Array Int32 := #[3, -5, 7, 1, -2, 9, -30, 4]
  IO.println s!"{v0 a} {m1 a} {m2 a} {m3 (a.map (·.toInt64))} {Weird.m4 a}"
  let t : ByteArray := ⟨(Array.range 1000).map fun i => (i * i).toUInt8⟩
  IO.println s!"{Weird.m5 t} {v9 t} {m11 t}"
  IO.println s!"{(List.range 200).map fun n => (Weird.m6 n.toUInt64, v8 n.toUInt64)}"
  let ks : Array UInt32 := #[10, 21, 5, 17, 9, 19]
  IO.println s!"{Weird.m7run ks #[0, 1, 5, 6, 8, 9, 29]}"
  IO.println s!"{m10 12} {viaMap #[a, #[], #[1], a.reverse]}"
