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

instance : Inhabited Term := ⟨.leaf 0⟩
def rng (x : UInt64) : UInt64 :=
  let x := x ^^^ (x <<< 13); let x := x ^^^ (x >>> 7); x ^^^ (x <<< 17)
def full : Nat → UInt64 → Term
  | 0, s => mk0 s
  | d + 1, s => mk2 (s >>> 11) (full d (rng (s + 1))) (full d (rng (s + 2)))
partial def digest (h : UInt64) : List Term → UInt64
  | [] => h
  | t :: ts => let (k, us) := view t; digest ((h ^^^ k) * 0x100000001b3) (us ++ ts)
/-- closed: made once at start and never freed -/
def constant : Term := .plus (.times (.leaf 1) (.leaf 2)) (.plus (.leaf 3) (.times (.leaf 4) (.leaf 5)))
@[noinline] def d1 (t : Term) : UInt64 := digest 7 [t]
/-- a random graph: nodes point to random earlier nodes; some earlier nodes stay alive in the array -/
def graph (n : Nat) (s : UInt64) : Array Term := Id.run do
  let mut a := #[mk0 s, constant]; let mut s := s
  for _ in [0:n] do
    s := rng (s + 1); let i := (s >>> 20).toNat % a.size; s := rng (s + 1); let j := (s >>> 20).toNat % a.size
    a := if s &&& 0x300 == 0 then a.push (mk0 s) else a.push (mk2 (s >>> 3) a[i]! a[j]!)
  return a
def main : IO Unit := do
  IO.println s!"constant {d1 (run constant)} {d1 constant} {d1 (run (.plus constant (.times (.leaf 9) constant)))} {d1 constant}"
  for d in [0:15] do
    let t := full d (rng (d + 5).toUInt64)
    let a := Task.spawn fun _ => run t
    let b := Task.spawn fun _ => run (.plus t (full 3 1))
    let c := run t
    IO.println s!"tasks {d} {d1 a.get} {d1 b.get} {d1 c} {d1 t} {d1 (run a.get)}"
  let mut h : UInt64 := 0
  for i in [0:3000] do
    let a := graph (i % 24) (rng (i + 1).toUInt64)
    let keep := a[a.size / 2]!; let top := a.back!
    let before := d1 keep
    let r := if i % 2 == 0 then (let x := a.map run; x.foldl (fun h t => h * 31 + d1 t) 0) else d1 (run top)
    if d1 keep != before then IO.println s!"KEPT VALUE CHANGED {i}"
    h := h * 1000003 + r
    if i % 100 == 0 then IO.println s!"graph {i} {h}"
  -- memory must not grow
  for i in [0:300000] do h := h * 31 + d1 (run (.plus (full 3 i.toUInt64) constant))
  IO.println s!"rounds {h}"
