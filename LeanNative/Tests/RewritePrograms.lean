/-!
# Programs for the automatic algorithm rewrites

Plain naive Lean. `RewriteTests` checks which ones are rewritten, and `scripts/check_rewrites.py`
compares the optimized binary of this file with the ordinary one. Each group has programs a rule
must accept and lookalikes it must refuse because the fast algorithm would give another answer.
-/

namespace RewritePrograms

def mix (x : UInt64) : UInt64 :=
  let x := (x ^^^ (x >>> 30)) * 0xbf58476d1ce4e5b9
  let x := (x ^^^ (x >>> 27)) * 0x94d049bb133111eb
  x ^^^ (x >>> 31)

def gen {α : Type} (n : Nat) (f : UInt64 → α) : Array α := n.fold (fun i _ a => a.push (f (mix (i + 1).toUInt64))) #[]

/-! ## Folds over divisors -/

def divisorCount (n : UInt64) : Nat :=
  n.toNat.fold (fun i _ c => if n % UInt64.ofNat (i + 1) = 0 then c + 1 else c) 0

def divisorCubesXor (n : UInt64) : UInt64 × UInt64 :=
  n.toNat.fold (fun i _ p => if n % (1 + i.toUInt64) != 0 then p else (p.1 ^^^ (i.toUInt64 * i.toUInt64), p.2 + 1)) (7, 0)

/-- Refuse: the result depends on the order of the divisors. -/
def divisorDigits (n : UInt64) : UInt64 :=
  n.toNat.fold (fun i _ acc => if n % (i.toUInt64 + 1) == 0 then acc * 3 + (i.toUInt64 + 1) else acc) 0

/-- Refuse: counts numbers that are not divisors. -/
def residueOne (n : UInt64) : UInt64 :=
  n.toNat.fold (fun i _ acc => if n % (i.toUInt64 + 1) == 1 then acc + 1 else acc) 0

/-! ## Counter-mode keystreams -/

def rotl (x r : UInt32) : UInt32 := (x <<< r) ||| (x >>> (32 - r))

def salsaQuarter (s : Vector UInt32 16) (a b c d : Fin 16) : Vector UInt32 16 :=
  let s := s.set b (s[b] ^^^ rotl (s[a] + s[d]) 7)
  let s := s.set c (s[c] ^^^ rotl (s[b] + s[a]) 9)
  let s := s.set d (s[d] ^^^ rotl (s[c] + s[b]) 13)
  s.set a (s[a] ^^^ rotl (s[d] + s[c]) 18)

def salsaRound (s : Vector UInt32 16) : Vector UInt32 16 :=
  let s := salsaQuarter (salsaQuarter (salsaQuarter (salsaQuarter s 0 4 8 12) 5 9 13 1) 10 14 2 6) 15 3 7 11
  salsaQuarter (salsaQuarter (salsaQuarter (salsaQuarter s 0 1 2 3) 5 6 7 4) 10 11 8 9) 15 12 13 14

def salsaBlock (k : Vector UInt32 8) (n0 n1 ctr : UInt32) : Vector UInt32 16 :=
  let s : Vector UInt32 16 := #v[0x61707865, k[0], k[1], k[2], k[3], 0x3320646e, n0, n1, ctr, 0, 0x79622d32, k[4], k[5], k[6], k[7], 0x6b206574]
  (Nat.fold 4 (fun _ _ t => salsaRound t) s).zipWith (fun x y => x + y) s

def salsa8 (k : Vector UInt32 8) (n0 n1 : UInt32) (msg : ByteArray) : ByteArray :=
  (msg.size / 64).fold (fun b _ out =>
    let ks := salsaBlock k n0 n1 b.toUInt32
    Nat.fold 64 (fun i h out => out.push (msg.get! (64 * b + i) ^^^ (ks[i / 4] >>> (8 * (i % 4)).toUInt32).toUInt8)) out)
    (ByteArray.emptyWithCapacity msg.size)

/-- Two words per block; the rounds mix in the key. -/
def pad8 (k0 k1 : UInt32) (msg : ByteArray) : ByteArray :=
  (msg.size / 8).fold (fun b _ out =>
    let s := Nat.fold 6 (fun _ _ (s : Vector UInt32 2) =>
      let x := (rotl s[0] 24 + s[1]) ^^^ k0
      #v[x, rotl s[1] 3 ^^^ x * k1]) #v[b.toUInt32, k1 - b.toUInt32]
    Nat.fold 8 (fun i h out => out.push (msg.get! (8 * b + i) ^^^ (s[i / 4] >>> (8 * (i % 4)).toUInt32).toUInt8)) out)
    ByteArray.empty

/-- Refuse: each block uses bytes of the previous output, so blocks are not independent. -/
def chained (k0 k1 : UInt32) (msg : ByteArray) : ByteArray :=
  (msg.size / 8).fold (fun b _ out =>
    let s := Nat.fold 6 (fun _ _ (s : Vector UInt32 2) =>
      let x := (rotl s[0] 24 + s[1]) ^^^ k0
      #v[x, rotl s[1] 3 ^^^ x]) #v[b.toUInt32, k1 + (out.get! (8 * b - 1)).toUInt32]
    Nat.fold 8 (fun i h out => out.push (msg.get! (8 * b + i) ^^^ (s[i / 4] >>> (8 * (i % 4)).toUInt32).toUInt8)) out)
    ByteArray.empty

/-! ## Maximum subarray -/

def go16 (best : Int64) (xs : Array Int16) (tot : Int64) (k : Nat) : Int64 :=
  if k < xs.size then
    let t := xs[k]!.toInt64 + tot
    go16 (max t best) xs t (k + 1)
  else best

def peak (xs : Array Int16) (floor : Int64) : Int64 := xs.size.fold (fun k _ m => go16 m xs 0 k) floor

def go8 (a : Array Int8) (j : Nat) (s best : Int64) : Int64 :=
  if h : j < a.size then go8 a (j + 1) (s + a[j].toInt64) (if best ≤ s + a[j].toInt64 then s + a[j].toInt64 else best)
  else best

def bestRun (a : Array Int8) : Int64 := a.size.fold (fun i _ best => go8 a i 0 best) (-1000)

def go32 (a : Array Int32) (s : Int64) (j : Nat) (best : Int64) : Int64 :=
  if h : j < a.size then
    let s := s + a[j].toInt64
    go32 a s (j + 1) (if s < best then best else s)
  else best

def best32 (a : Array Int32) : Int64 := a.size.fold (fun i _ best => go32 a 0 i best) 0

/-- Mostly small values, with full-range ones here and there. -/
def mixed (n : Nat) : Array Int32 := gen n fun x => if x % 5000 == 0 then x.toUInt32.toInt32 else (x % 2001).toUInt32.toInt32 - 1000

/-- Refuse: sums of `Int64` can wrap around, and then one pass gives another answer. -/
def go64 (a : Array Int64) (j : Nat) (s best : Int64) : Int64 :=
  if h : j < a.size then go64 a (j + 1) (s + a[j]) (if s + a[j] > best then s + a[j] else best) else best

def wrapping (a : Array Int64) : Int64 := a.size.fold (fun i _ best => go64 a i 0 best) 0

/-- Refuse: compares the sum before adding the element. -/
def goLate (a : Array Int32) (j : Nat) (s best : Int64) : Int64 :=
  if h : j < a.size then goLate a (j + 1) (s + a[j].toInt64) (if s > best then s else best) else best

def late (a : Array Int32) : Int64 := a.size.fold (fun i _ best => goLate a i 0 best) (-5)

/-! ## Matrix products -/

/-- `A Bᵀ` for `A : r × m` and `B : c × m`. -/
def gram (r c m : Nat) (a b : Array UInt32) : Array UInt32 :=
  r.fold (fun i _ out => c.fold (fun j _ out =>
    out.push (m.fold (fun k _ s => b[m * j + k]! * a[k + m * i]! + s) 0)) out) #[]

/-- `Aᵀ B` for `A : m × r` and `B : m × c`. -/
def cross (r c m : Nat) (xs ys : Array UInt32) : Array UInt32 :=
  r.fold (fun i _ out => c.fold (fun j _ out =>
    let s := m.fold (fun k _ s => let p := xs[k * r + i]! * ys[c * k + j]!; s + p) 0
    out.push s) out) (Array.emptyWithCapacity 10)

/-- Refuse: `Float` addition is not associative. -/
def floats (n : Nat) (a b : Array Float) : Array Float :=
  n.fold (fun i _ out => n.fold (fun j _ out =>
    out.push (n.fold (fun k _ acc => acc + a[i * n + k]! * b[k * n + j]!) 0)) out) #[]

/-- Refuse: an alternating sum. -/
def alternating (n : Nat) (a b : Array UInt32) : Array UInt32 :=
  n.fold (fun i _ out => n.fold (fun j _ out =>
    out.push (n.fold (fun k _ acc => a[i * n + k]! * b[k * n + j]! - acc) 0)) out) #[]

/-! ## Inputs and results -/

def bytes (n : Nat) : ByteArray := ⟨gen n (·.toUInt8)⟩
def hash {α : Type} (f : α → UInt64) (a : Array α) : UInt64 := a.foldl (fun h x => mix (h ^^^ f x) + 1) a.size.toUInt64

def run (n : Nat) : List UInt64 :=
  let w := n.toUInt64
  let msg := bytes n
  let k := Vector.ofFn fun i : Fin 8 => (mix i.val.toUInt64).toUInt32
  let hb := fun (b : ByteArray) => hash UInt8.toUInt64 b.data
  let small := n % 40
  let words := gen (small * (small + 3)) (·.toUInt32)
  let long := gen n (·.toUInt32)
  -- `msg` stays alive to the end: the kernels must not overwrite a shared input
  [(divisorCount (if n == 8191 then 279841000 else w)).toUInt64,  -- once with more than one block of candidates
    (divisorCubesXor w).1, divisorDigits w, residueOne w,
   hb (salsa8 k 1 2 msg), hb (salsa8 k 3 4 (bytes (n + 64))), hb (pad8 5 77 msg), hb (chained 5 77 msg),
   (peak (gen n fun x => x.toInt64.toInt16) (-40)).toUInt64, (bestRun (gen n fun x => x.toInt64.toInt8)).toUInt64,
   (bestRun (gen n fun x => -(x % 9).toInt64.toInt8 - 1)).toUInt64,
   (best32 (gen n fun x => x.toUInt32.toInt32)).toUInt64, (best32 (mixed n)).toUInt64,
   (wrapping (gen n (·.toInt64))).toUInt64, (late (gen n fun x => x.toInt64.toInt32)).toUInt64,
   hash (·.toUInt64) (gram small (small + 3) small words (words.map (· + 1))),
   hash (·.toUInt64) (cross small small (small + 3) words (words.map (· * 3))),
   hash (·.toUInt64) (cross 3 3 (n / 3) long long), hash (·.toUInt64) (gram 2 2 (n / 2) long long),
   -- out of bounds once: must take the original loop (every bad access prints a message)
   hash (·.toUInt64) (if n == 2 then gram 2 5 9 words words else #[]),
   hash (·.toUInt64) (alternating small words words),
   hash Float.toBits (floats small (words.map (1 / ·.toFloat)) (words.map (·.toFloat))), hb msg]

/-- `scripts/check_rewrites.py` makes this the `main` of the program it builds. -/
def entry (args : List String) : IO Unit := do
  if let ["divisors", n] := args then return ← IO.println (divisorCount n.toNat!.toUInt64)
  if let ["best32", n] := args then return ← IO.println (best32 (mixed n.toNat!))
  for n in args.filterMap String.toNat? do IO.println s!"{n} {run n}"

end RewritePrograms
