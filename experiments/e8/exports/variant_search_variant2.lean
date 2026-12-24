def mix (x : UInt64) : UInt64 :=
  let z := x + 0x9e3779b97f4a7c15
  let z := (z ^^^ (z >>> 30)) * 0xbf58476d1ce4e5b9
  let z := (z ^^^ (z >>> 27)) * 0x94d049bb133111eb
  z ^^^ (z >>> 31)

def sizes : List Nat := List.range 70 ++ [95, 96, 97, 127, 128, 129, 191, 192, 193, 255, 256, 257, 300, 511, 512, 513, 1000, 1023, 1024, 1025] ++
  (List.range 12).map (fun i => (mix (i.toUInt64 + 77) % 1500).toNat)
def rnd (seed i m : UInt64) : UInt64 := mix (seed * 1000003 + i) % m

def sortedFrom (a : Array UInt64) (i : Nat) (done : ∀ j, j < i → (h : j + 1 < a.size) → a[j] ≥ a[j + 1]) :
    Option (PLift (∀ j, (h : j + 1 < a.size) → a[j] ≥ a[j + 1])) :=
  if h : i + 1 < a.size then
    if hle : a[i] ≥ a[i + 1] then
      sortedFrom a (i + 1) fun j hj hs => by
        rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | rfl
        · exact done j hlt hs
        · exact hle
    else none
  else some ⟨fun j hs => done j (by omega) hs⟩

structure Input where
  keys : Array UInt64
  queries : Array UInt64
  sorted : ∀ i, (h : i + 1 < keys.size) → keys[i] ≥ keys[i + 1]

/-- descending 64-bit keys, a predicate with arithmetic, Bool test -/
def hit (d : Array UInt64) (v : UInt64) (k : Nat) : Nat :=
  if h : k < d.size then
    if d[k] / 16 ≤ v then k else hit d v (k + 1)
  else d.size

@[export user_solve] def solve (x : Input) : Array Bool := x.queries.map fun q => hit x.keys q 0 % 2 == 0

def main : IO Unit := do
  for n in sizes do
    for q in [0, 1, 2, 11, 12, 13, 24, 25, 40] do
      for kind in [0, 1, 2, 3] do
        let m : UInt64 := [4294967296, 7, 1, 2 * n.toUInt64 + 1][kind]!
        let keys := (((Array.range n).map fun i => (rnd 1 i.toUInt64 m)).qsort (· < ·)).reverse
        let queries := (Array.range q).map fun i => if i % 5 == 0 then keys.getD (i * 7 % (n + 1)) 3 else if i == 1 then 0 else if i == 2 then 4294967295 else (rnd 2 i.toUInt64 (m + 2))
        match sortedFrom keys 0 (fun _ h => absurd h (Nat.not_lt_zero _)) with
          | none => IO.println "not sorted"
          | some ⟨h⟩ => IO.println s!"{n} {q} {kind} {id (solve ⟨keys, queries, h⟩)}"
