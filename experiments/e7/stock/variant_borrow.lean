/-! Callers of the rewritten function that only read, consume, share, branch on, return or close over the argument. -/
def pipeline (a : Array UInt32) : UInt64 :=
  (((a.map fun x => x * 3 + 1).filter fun (x : UInt32) => x &&& 5 != 0).map fun (x : UInt32) => x ^^^ (x >>> 7)).foldl
    (fun acc x => acc + x.toUInt64) 0

@[noinline] def only (a : Array UInt32) : UInt64 := pipeline a
@[noinline] def twice (a : Array UInt32) : UInt64 := only a + pipeline a
@[noinline] def branch (a : Array UInt32) (b : Bool) : UInt64 := if b then only a + 1 else 7
@[noinline] def after (a : Array UInt32) : Array UInt32 := let s := only a; a.push s.toUInt32
@[noinline] def before (a : Array UInt32) : UInt64 := only (a.push 5) + only a
@[noinline] def pair (a b : Array UInt32) : UInt64 := only a * 31 + only b
@[export e7_exported] def exported (a : Array UInt32) : UInt64 := only a
@[noinline] def apply (f : Array UInt32 → UInt64) (a : Array UInt32) : UInt64 := f a + f (a.push 1)
@[noinline] def closed (a : Array UInt32) : Unit → UInt64 := fun _ => only a
@[noinline] def field (p : Array UInt32 × Nat) : UInt64 := only p.1 + p.2.toUInt64
def rounds : Nat → Array UInt32 → UInt64 → UInt64
  | 0, a, s => s + only a
  | n + 1, a, s => rounds n (a.push s.toUInt32) (s + only a)
@[noinline] def guarded (a : Array UInt32) : Except String UInt64 :=
  if a.size > 3 then .ok (only a) else .error "short"

def main (args : List String) : IO Unit := do
  let n := args.length + 1000
  let a := (Array.range n).map (·.toUInt32)
  IO.println s!"{only a} {twice a} {branch a true} {branch a false} {(after a).size} {before a}"
  IO.println s!"{pair a a} {pair a #[1]} {exported a} {apply only a} {apply pipeline a} {closed a ()} {field (a, 3)}"
  IO.println s!"{rounds 200 a 1} {(guarded a).toOption} {(guarded #[1]).toOption} {a.size}"
  let big := #[(0xFFFFFFFF : UInt32), 0x80000000, 0]
  IO.println s!"{only big} {twice big} {big}"
  let l := [a, big, a.push 9, #[]].map only
  IO.println s!"{l} {a.foldl (· + ·) 0}"
