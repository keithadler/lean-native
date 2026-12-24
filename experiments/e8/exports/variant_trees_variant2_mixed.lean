/-! different maps composed and nested, one with a parameter, one with a helper for the leaves -/
inductive Term where
  | leaf (v : BitVec 13) (n : Nat)
  | plus (l r : Term)
  | times (l r : Term)
def mk0 (x : UInt64) : Term := .leaf (BitVec.ofNat 13 x.toNat) (x.toNat % 1000)
def mk2 (x : UInt64) (l r : Term) : Term := if x &&& 1 == 0 then .plus l r else .times l r
def view : Term → UInt64 × List Term
  | .leaf v n => (v.toNat.toUInt64 * 77 + n.toUInt64, [])
  | .plus l r => (2, [l, r])
  | .times l r => (3, [l, r])
def bump (v : BitVec 13) : BitVec 13 := let w := v * 5#13; w - 3#13
@[export user_one] def one : Term → Term
  | .leaf v n => .leaf (bump v) (2 * n + 1)
  | .plus l r => .plus (one r) (one l)
  | .times l r => .times (one l) (one r)
def two (k : Nat) : Term → Term
  | .leaf v n => .leaf (-v) (n + k * 10)
  | .plus l r => .plus (two k l) (two k r)
  | .times l r => .times (two k r) (two k l)
def run (t : Term) : Term :=
  let s := two 4 (one (two 3 t))
  Nat.fold 3 (fun _ _ x => one (Nat.fold 2 (fun _ _ x => two 1 x) x)) s

def rng (x : UInt64) : UInt64 :=
  let x := x ^^^ (x <<< 13); let x := x ^^^ (x >>> 7); x ^^^ (x <<< 17)
def full : Nat → UInt64 → Term
  | 0, s => mk0 s
  | d + 1, s => mk2 (s >>> 11) (full d (rng (s + 1))) (full d (rng (s + 2)))
/-- sharing: the two children are often the same object -/
def shared : Nat → UInt64 → Term
  | 0, s => mk0 s
  | d + 1, s => let t := shared d (rng s); if s &&& 2 == 0 then mk2 (s >>> 11) t t else mk2 (s >>> 11) (mk0 s) t
def comb (left : Bool) (n : Nat) : Term :=
  n.fold (fun i _ t => let s := rng (i.toUInt64 + 77); if left then mk2 (s >>> 9) t (mk0 s) else mk2 (s >>> 9) (mk0 s) t) (mk0 5)
/-- with an explicit stack: works for any shape -/
partial def digest (h : UInt64) : List Term → UInt64
  | [] => h
  | t :: ts => let (k, us) := view t; digest ((h ^^^ k) * 0x100000001b3) (us ++ ts)
@[noinline] def fresh (t : Unit → Term) : UInt64 := digest 7 [run (t ())]
@[noinline] def kept (t : Term) : UInt64 × UInt64 × UInt64 × UInt64 :=
  let a := digest 7 [t]; let r := run t; let b := digest 7 [t]; (a, b, digest 7 [r], digest 7 [run r])
/-- a part of the input is kept, the rest is not -/
@[noinline] def partly (d : Nat) (s : UInt64) : UInt64 × UInt64 × UInt64 :=
  let p := full d s; let q := full d (rng s); let t := mk2 s (mk2 3 p q) (mk2 4 (mk0 9) p)
  let r := run t; (digest 7 [p], digest 7 [r], digest 7 [p, r])
def main : IO Unit := do
  for d in [0:21] do
    if d ≤ 16 then for s in [1:4] do IO.println s!"full {d} {fresh fun _ => full d (rng (s * 977 + d).toUInt64)}"
    else IO.println s!"full {d} {fresh fun _ => full d (rng (977 + d).toUInt64)}"
  for d in [0:13] do for s in [1:6] do IO.println s!"kept {d} {kept (full d (rng (s * 31 + d).toUInt64))}"
  for d in [0:11] do for s in [1:6] do IO.println s!"partly {d} {partly d (rng (s * 37 + d).toUInt64)}"
  for d in [0:17] do for s in [1:6] do
    IO.println s!"shared {d} {fresh fun _ => shared d (rng (s * 41 + d).toUInt64)}"
    IO.println s!"shared kept {d} {kept (shared d (rng (s * 43 + d).toUInt64))}"
  for n in [0, 1, 2, 3, 10, 1000, 30000] do
    for l in [true, false] do
      IO.println s!"comb {l} {n} {fresh fun _ => comb l n}"
      IO.println s!"comb kept {l} {n} {kept (comb l n)}"
