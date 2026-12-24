/-! symbols of the program meet the names of the walk -/
inductive Term where
  | leaf (v : UInt32)
  | plus (l r : Term)
  | times (l r : Term)
def mk0 (x : UInt64) : Term := .leaf x.toUInt32
def mk2 (x : UInt64) (l r : Term) : Term := if x &&& 1 == 0 then .plus l r else .times l r
def view : Term → UInt64 × List Term
  | .leaf v => (v.toUInt64 + 1, [])
  | .plus l r => (2, [l, r])
  | .times l r => (3, [l, r])
def step : Term → Term
  | .leaf v => .leaf (v * 3 + 1)
  | .plus l r => .plus (step r) (step l)
  | .times l r => .times (step l) (step r)
def run (t : Term) : Term := Nat.fold 6 (fun _ _ t => step t) t
@[export tree_walk_l_run] def other (x : UInt32) : UInt32 := x + 1
@[export tree_check_l_run] def other2 (x : UInt32) : UInt32 := x + 2
@[export e2_fallback_l_run] def other3 (x : UInt32) : UInt32 := x + 3
@[export tree_copy_l_run] def other4 (x : UInt32) : UInt32 := x + 4
@[export tree_share_l_run] def other5 (x : UInt32) : UInt32 := x + 5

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
/-- a constant of the program: its objects have the count 0 -/
def constant : Term := mk2 3 (mk2 4 (mk0 1) (mk0 2)) (mk0 0xffffffff)
@[noinline] def fresh (t : Unit → Term) : UInt64 := digest 7 [run (t ())]
@[noinline] def kept (t : Term) : UInt64 × UInt64 × UInt64 × UInt64 :=
  let a := digest 7 [t]; let r := run t; let b := digest 7 [t]; (a, b, digest 7 [r], digest 7 [run r])
/-- a part of the input is kept, the rest is not -/
@[noinline] def partly (d : Nat) (s : UInt64) : UInt64 × UInt64 × UInt64 :=
  let p := full d s; let q := full d (rng s); let t := mk2 s (mk2 3 p q) (mk2 4 (mk0 9) p)
  let r := run t; (digest 7 [p], digest 7 [r], digest 7 [p, r])
/-- a tree that another thread has seen: the counts are negative -/
def threads (d : Nat) (s : UInt64) : UInt64 × UInt64 × UInt64 :=
  let t := full d s; let a := Task.spawn fun _ => digest 7 [run t]; let b := Task.spawn fun _ => digest 7 [run t]
  (a.get, b.get, digest 7 [t])
def main : IO Unit := do
  for d in [0:21] do
    if d ≤ 16 then for s in [1:4] do IO.println s!"full {d} {fresh fun _ => full d (rng (s * 977 + d).toUInt64)}"
    else IO.println s!"full {d} {fresh fun _ => full d (rng (977 + d).toUInt64)}"
  for i in [0:3] do IO.println s!"constant {i} {kept constant} {fresh fun _ => mk2 i.toUInt64 constant constant} {fresh fun _ => constant}"
  for d in [0:13] do for s in [1:6] do IO.println s!"kept {d} {kept (full d (rng (s * 31 + d).toUInt64))}"
  for d in [0:11] do for s in [1:6] do IO.println s!"partly {d} {partly d (rng (s * 37 + d).toUInt64)}"
  for d in [0:11] do for s in [1:6] do IO.println s!"threads {d} {threads d (rng (s * 53 + d).toUInt64)}"
  for d in [0:17] do for s in [1:6] do
    IO.println s!"shared {d} {fresh fun _ => shared d (rng (s * 41 + d).toUInt64)}"
    IO.println s!"shared kept {d} {kept (shared d (rng (s * 43 + d).toUInt64))}"
  for n in [0, 1, 2, 3, 10, 1000, 30000] do
    for l in [true, false] do
      IO.println s!"comb {l} {n} {fresh fun _ => comb l n}"
      IO.println s!"comb kept {l} {n} {kept (comb l n)}"
