/-! Generated from Variants.lean by the script in REPORT.md: large and extreme inputs. -/
def mix (x : UInt64) : UInt64 :=
  let z := x + 0x9e3779b97f4a7c15
  let z := (z ^^^ (z >>> 30)) * 0xbf58476d1ce4e5b9
  let z := (z ^^^ (z >>> 27)) * 0x94d049bb133111eb
  z ^^^ (z >>> 31)

/-! ## segments -/
def v1go (xs : Array Int32) (k : Nat) (acc hi : Int64) : Int64 :=
  if h : k < xs.size then
    let t := acc + (3 * xs[k].toInt64 - 7)
    v1go xs (k + 1) t (max hi t)
  else hi
def v1gain (xs : Array Int32) : Int64 := xs.size.fold (fun s _ m => v1go xs s (-5) m) 12
def v2go (lo tot : Int64) (p : Nat) (w : Array Int32) : Int64 :=
  if h : p < w.size then
    let u := w[p].toInt64 + tot
    v2go (if u < lo then u else lo) u (p + 1) w
  else lo
def v2loss (w : Array Int32) : Int64 := w.size.fold (fun p _ m => v2go m 0 p w) 0
def v3go (a : Array Int32) (j : Nat) (s b : Int64) : Int64 :=
  if h : j < a.size then
    let s := s + max (a[j].toInt64) (-100)
    v3go a (j + 1) s (if b < s then s else b)
  else b
termination_by a.size - j
def v3clip (a : Array Int32) : Int64 := a.size.fold (fun i _ b => v3go a i 0 b) 0

def v4go (a : Array Int32) (j : Nat) (s b : Int64) : Int64 :=
  if h : j < a.size then
    let s := s + (if a[j].toInt64 > 0 then a[j].toInt64 else 0)
    v4go a (j + 1) s (if s > b then s else b)
  else b
termination_by a.size - j
def m1go (a : Array Int32) (j : Nat) (s b : Int64) : Int64 :=
  if h : j < a.size then
    let s := s - a[j].toInt64
    m1go a (j + 1) s (if s > b then s else b)
  else b
/-- changed operator: `s - x` -/
def m1sub (a : Array Int32) : Int64 := a.size.fold (fun i _ b => m1go a i 0 b) 0
def m2go (a : Array Int32) (j : Nat) (s b : Int64) : Int64 :=
  if h : j < a.size then
    let s := s + a[j].toInt64
    m2go a (j + 2) s (if s > b then s else b)
  else b
/-- other step -/
def m2step (a : Array Int32) : Int64 := a.size.fold (fun i _ b => m2go a i 0 b) 0
def m3go (a : Array Int32) (j : Nat) (s b : Int64) : Int64 :=
  if h : j < a.size then
    let s := s + a[j].toInt64
    m3go a (j + 1) s (if s > b then s else b)
  else b + 1
/-- extra effect at the end of each start -/
def m3extra (a : Array Int32) : Int64 := a.size.fold (fun i _ b => m3go a i 0 b) 0
def m4go (a : Array Int32) (j : Nat) (s b : Int64) : Int64 :=
  if h : j < a.size then
    let s := s + a[j].toInt64
    m4go a (j + 1) s (if s > b then s else b)
  else b
/-- other outer bound -/
def m4bound (a : Array Int32) : Int64 := (a.size - 1).fold (fun i _ b => m4go a i 0 b) 0
/-- start above the initial best: the empty segment would matter -/
def m5start (a : Array Int32) : Int64 := a.size.fold (fun i _ b => m4go a i 9 b) 3
def m6go (a : Array Int32) (j : Nat) (s b : Int64) : Int64 :=
  if h : j < a.size then
    let s := s + a[j].toInt64
    m6go a (j + 1) s (if s > b then b else s)
  else b
/-- `min` seeded and combined: fires as `min`, so it is a variant, not a miss -/
def v5min (a : Array Int32) : Int64 := a.size.fold (fun i _ b => m6go a i 4 b) 3
def m7go (a : Array Int32) (j : Nat) (s b : Int64) : Int64 :=
  if h : j < a.size then
    let s := s + a[j].toInt64 * a[j].toInt64
    m7go a (j + 1) s (if s > b then s else b)
  else b
/-- element function may exceed 2^32: sums could wrap -/
def m7square (a : Array Int32) : Int64 := a.size.fold (fun i _ b => m7go a i 0 b) 0

def v4pos (a : Array Int32) : Int64 := a.size.fold (fun i _ b => v4go a i 0 b) 0

/-! ## divisors -/
def v1tau (m : UInt64) : UInt64 := m.toNat.fold (fun k _ c => if m % (k.toUInt64 + 1) = 0 then c + 1 else c) 0
def v2cube (m : UInt64) : UInt64 :=
  m.toNat.fold (fun k _ c => let q := k.toUInt64 + 1; if m % q == 0 then (q * q * q + 5) ^^^ c else c) 77
def v3prod (m : UInt64) : UInt64 :=
  m.toNat.fold (fun k _ c => let q := k.toUInt64 + 1; if m % q == 0 then c * (q ||| 1) else c) 3
def m1rem (n : UInt64) : UInt64 := n.toNat.fold (fun i _ a => let d := i.toUInt64 + 1; if n % d == 1 then a + d else a) 0
def m2below (n : UInt64) : UInt64 := (n.toNat - 1).fold (fun i _ a => let d := i.toUInt64 + 1; if n % d == 0 then a + d else a) 0
def m3sub (n : UInt64) : UInt64 := n.toNat.fold (fun i _ a => let d := i.toUInt64 + 1; if n % d == 0 then a - d else a) 0
def m4else (n : UInt64) : UInt64 := n.toNat.fold (fun i _ a => let d := i.toUInt64 + 1; if n % d == 0 then a + d else a + 1) 0
def m5horner (n : UInt64) : UInt64 := n.toNat.fold (fun i _ a => let d := i.toUInt64 + 1; if n % d == 0 then a * 31 + d else a) 0
def m6from2 (n : UInt64) : UInt64 := n.toNat.fold (fun i _ a => let d := i.toUInt64 + 2; if n % d == 0 then a + d else a) 0
def m7index (n : UInt64) : UInt64 := n.toNat.fold (fun i _ a => let d := i.toUInt64 + 1; if n % d == 0 then a + i.toUInt64 else a) 0

/-! ## counts -/
def v1c (t : ByteArray) (k : UInt8) : UInt32 := t.size.fold (fun i _ c => if t[i] &&& 15 = k then c + 3 else c) 2
def v1low (t : ByteArray) : Array UInt32 := (Array.range 16).map fun j => v1c t j.toUInt8
def v2dna (t : ByteArray) : Array UInt32 :=
  (Array.range 700).map fun j => t.size.fold (fun i _ c => if j.toUInt8 == t[i] * 3 + 1 then 1 + c else c) 0
def m1c (t : ByteArray) (k : UInt8) : UInt32 := t.size.fold (fun i _ c => if t[i] ≤ k then c + 1 else c) 0
def m1cum (t : ByteArray) : Array UInt32 := (Array.range 256).map fun j => m1c t j.toUInt8
def m2c (t : ByteArray) (k : UInt8) : UInt32 := t.size.fold (fun i _ c => if t[i] == k then c * 2 + 1 else c) 0
def m2op (t : ByteArray) : Array UInt32 := (Array.range 256).map fun j => m2c t j.toUInt8
def m3c (t : ByteArray) (k : UInt8) : UInt32 := (t.size / 2).fold (fun i _ c => if t[i] == k then c + 1 else c) 0
def m3half (t : ByteArray) : Array UInt32 := (Array.range 256).map fun j => m3c t j.toUInt8
def m4c (t : ByteArray) (k : UInt8) : UInt32 := t.size.fold (fun i _ c => if t[i] == k then c + i.toUInt32 else c) 0
def m4pos (t : ByteArray) : Array UInt32 := (Array.range 256).map fun j => m4c t j.toUInt8
def m5key (t : ByteArray) : Array UInt32 := (Array.range 256).map fun j => m3c t (j + 1).toUInt8

/-! ## first index -/
structure Table where
  probe : Array UInt32
  ks : Array UInt32
  ok : ∀ i, (h : i + 1 < ks.size) → ks[i] ≤ ks[i + 1]
def v1f (i : Nat) (z : UInt32) (t : Array UInt32) : Nat :=
  if h : i < t.size then if t[i] > z then i else v1f (i + 1) z t else t.size
def v1upper (x : Table) : Array UInt32 := x.probe.map fun z => (v1f 0 z x.ks).toUInt32
def v2f (t : Array UInt32) (z : UInt32) (i : Nat) : Nat :=
  if h : i < t.size then if z ≤ t[i] then i else v2f t z (i + 1) else t.size
def v2bare (t : Array UInt32) (qs : Array UInt32) (_ : ∀ i, (h : i + 1 < t.size) → t[i] ≤ t[i + 1]) : Array UInt32 :=
  qs.map fun z => (v2f t z 0).toUInt32
/-- no sortedness proof -/
def m1unsorted (t qs : Array UInt32) : Array UInt32 := qs.map fun z => (v2f t z 0).toUInt32
def m2f (t : Array UInt32) (z : UInt32) (i : Nat) : Nat :=
  if h : i < t.size then if t[i] = z then i else m2f t z (i + 1) else t.size
def m2eq (x : Table) : Array UInt32 := x.probe.map fun z => (m2f x.ks z 0).toUInt32
def m3f (t : Array UInt32) (z : UInt32) (i : Nat) : Nat :=
  if h : i < t.size then if t[i] ≤ z then i else m3f t z (i + 1) else t.size
def m3le (x : Table) : Array UInt32 := x.probe.map fun z => (m3f x.ks z 0).toUInt32
/-- the proof is about the other array -/
def m4other (x : Table) : Array UInt32 := x.ks.map fun z => (v2f x.probe z 0).toUInt32
def m5from1 (x : Table) : Array UInt32 := x.probe.map fun z => (v2f x.ks z 1).toUInt32
def m6f (t : Array UInt32) (z : UInt32) (i : Nat) : Nat :=
  if h : i < t.size then if t[i] ≥ z then i else m6f t z (i + 1) else 0
def m6default (x : Table) : Array UInt32 := x.probe.map fun z => (m6f x.ks z 0).toUInt32
structure Down where
  ks : Array UInt32
  ok : ∀ i, (h : i + 1 < ks.size) → ks[i] ≥ ks[i + 1]
def m7down (x : Down) (qs : Array UInt32) : Array UInt32 := qs.map fun z => (v2f x.ks z 0).toUInt32

/-! ## inputs -/
def ints (n : Nat) (seed kind : UInt64) : Array Int32 :=
  n.fold (fun i _ a =>
    let r := mix (seed <<< 32 ^^^ i.toUInt64)
    a.push <| match kind with
      | 0 => (r % 2001).toUInt32.toInt32 - 1000
      | 1 => r.toUInt32.toInt32
      | 2 => 2147483647
      | 3 => -2147483648
      | 4 => (r % 524289).toUInt32.toInt32 - 262144
      | 5 => if r % 97 == 0 then r.toUInt32.toInt32 else (r % 9).toUInt32.toInt32 - 4
      | 6 => 262143
      | 7 => -262144
      | 8 => -((r % 100).toUInt32.toInt32) - 1
      | _ => if i % 2 == 0 then 131071 else -131072) (Array.emptyWithCapacity n)
def words (n : Nat) (seed kind : UInt64) : Array UInt32 :=
  n.fold (fun i _ a =>
    let r := mix (seed <<< 32 ^^^ i.toUInt64)
    a.push <| match kind with
      | 0 => (r % 50).toUInt32
      | 1 => r.toUInt32
      | 2 => 0xffffffff
      | 3 => 0
      | _ => if r % 3 == 0 then 0xffffffff else if r % 3 == 1 then ((0x7fffffff : UInt64) + (r >>> 40) % 3).toUInt32 else 0) (Array.emptyWithCapacity n)
def blob (n : Nat) (seed kind : UInt64) : ByteArray :=
  n.fold (fun i _ a => a.push (match kind with | 0 => (mix (seed ^^^ i.toUInt64)).toUInt8 | 1 => 255 | _ => (mix (seed ^^^ i.toUInt64)).toUInt8 % 3)) (ByteArray.emptyWithCapacity n)
def isUp (a : Array UInt32) (i : Nat) : Option (PLift (∀ j, i ≤ j → (h : j + 1 < a.size) → a[j] ≤ a[j + 1])) :=
  if h : i + 1 < a.size then
    if h1 : a[i] ≤ a[i + 1] then
      match isUp a (i + 1) with
      | some ⟨p⟩ => some ⟨fun j hj hs => if e : j = i then by subst e; exact h1 else p j (by omega) hs⟩
      | none => none
    else none
  else some ⟨fun j hj hs => absurd hs (by omega)⟩
termination_by a.size - i
def dig (h v : UInt64) : UInt64 := (h ^^^ v) * 0x100000001b3
def digA (a : Array UInt32) : UInt64 := a.foldl (fun h x => dig h x.toUInt64) (dig 0xcbf29ce484222325 a.size.toUInt64)


def factored : List (UInt64 × UInt64) := -- (n, number of divisors), from known factorisations
  [(9223372036854775808, 64), (18446744073709551615, 128), (18446744030759878681, 3), (9007199254740992, 54),
   (9007199254740991, 8), (9007199254740993, 8), (9007198136237881, 8), (4611686014132420609, 3), (4503599627370496, 53), (897612484786617600, 103680)]
def main (args : List String) : IO UInt32 := do
  let what := args.headD ""
  if what == "seg" then
    for n in [2047, 2048, 2049, 4097, 32769, 65535, 65663, 65664, 65665, 65800, 131327, 131328, 131329, 525311, 525313, 1000003] do
      for k in [0:10] do
        let a := ints n n.toUInt64 k.toUInt64
        IO.println s!"{n} {k} {[v1gain a, v2loss a, v3clip a, v4pos a, v5min a]}"
  if what == "naive" then
    for (n, k) in [(65665, 6), (65665, 4), (65700, 5)] do
      let a := ints n 1 k
      IO.println s!"{n} {k} {[v2loss a, v4pos a]}"
  if what == "div" then
    for d in [0:300] do
      let n : UInt64 := ((1 : UInt64) <<< 53) - 150 + d.toUInt64
      if d % 60 == 0 || d == 150 || d == 149 then IO.println s!"{n} {[v1tau n, v2cube n, v3prod n]}"
    for i in [0:400] do
      let n := mix i.toUInt64 >>> (12 + 12 + i.toUInt64 % 20)
      IO.println s!"{n} {[v1tau n, v2cube n, v3prod n]}"
    for i in [0:200] do -- squares and near squares
      let r := mix i.toUInt64 >>> 44
      for n in [r * r, r * r - 1, r * (r + 1)] do IO.println s!"{n} {[v1tau n, v2cube n]}"
  if what == "tau" then
    for (n, t) in factored do IO.println s!"{n} {v1tau n} expected {t} {if v1tau n == t then "ok" else "WRONG"}"
  if what == "tab" then
    for n in [65535, 65536, 1000001] do
      for k in [0:3] do let t := blob n 9 k.toUInt64; IO.println s!"{n} {k} {[v1low t, v2dna t].map digA}"
    for n in [65536, 65537, 65535, 300000, 1048576] do
      for k in [0:5] do
        let ks := ((words n 77 k.toUInt64).toList.mergeSort (· ≤ ·)).toArray
        let probe := (words 5000 78 1).map (· % 0xffffffff) ++ ks.extract 0 500 ++ (words 100 5 4)
        let some ⟨p⟩ := isUp ks 0 | return 3
        let x : Table := { probe, ks, ok := fun i h => p i (Nat.zero_le _) h }
        IO.println s!"{n} {k} {[v1upper x, v2bare ks probe x.ok].map digA}"
  return 0
