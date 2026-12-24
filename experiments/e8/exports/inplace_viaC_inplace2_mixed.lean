/-! constants, fields that stay (Nat, String), two data fields that need each other, moved children, the last one a constant -/
inductive Sh where
  | none
  | dot (a b : UInt64) (n : Nat) (c : UInt8)
  | tri (x : Sh) (s : String) (w : UInt16) (y z : Sh) (o : Bool)
  | end
  | one (f : Float) (k : UInt32) (x : Sh)
def mk0 (x : UInt64) : Sh := match (x % 5).toNat with | 0 => .none | 1 => .end | _ => .dot x (x * 3) x.toNat x.toUInt8
def mk2 (x : UInt64) (l r : Sh) : Sh := match (x % 3).toNat with
  | 0 => .tri l (toString (x % 100)) x.toUInt16 (mk0 (x >>> 5)) r (x &&& 8 == 0)
  | 1 => .tri l "k" x.toUInt16 r (mk0 (x >>> 6)) true
  | _ => .tri (.one 1.5 x.toUInt32 l) "j" 3 (.one 2.5 x.toUInt32 .end) r false
def view : Sh → UInt64 × List Sh
  | .none => (1, []) | .end => (2, [])
  | .dot a b n c => (a * 31 + b * 7 + n.toUInt64 * 3 + c.toUInt64, [])
  | .tri x s w y z o => (w.toUInt64 + 5 + s.hash + o.toUInt64, [x, y, z])
  | .one f k x => (f.toUInt64 + k.toUInt64 * 9, [x])
@[export user_step] def step : Sh → Sh
  | .none => .none
  | .dot a b n c => .dot (b + c.toUInt64) (a * b) n (c + a.toUInt8)
  | .tri x s w y z o => .tri (step z) s (w * w) (step x) (step y) (!o)
  | .end => .end
  | .one f k x => .one f (if k < 1000 then k + 1 else k / 3) (step x)
def run (t : Sh) : Sh := step (step t)

def rng (x : UInt64) : UInt64 :=
  let x := x ^^^ (x <<< 13); let x := x ^^^ (x >>> 7); x ^^^ (x <<< 17)
def full : Nat → UInt64 → Sh
  | 0, s => mk0 s
  | d + 1, s => mk2 (s >>> 11) (full d (rng (s + 1))) (full d (rng (s + 2)))
/-- sharing: the two children are often the same object -/
def shared : Nat → UInt64 → Sh
  | 0, s => mk0 s
  | d + 1, s => let t := shared d (rng s); if s &&& 2 == 0 then mk2 (s >>> 11) t t else mk2 (s >>> 11) (mk0 s) t
def comb (left : Bool) (n : Nat) : Sh :=
  n.fold (fun i _ t => let s := rng (i.toUInt64 + 77); if left then mk2 (s >>> 9) t (mk0 s) else mk2 (s >>> 9) (mk0 s) t) (mk0 5)
/-- with an explicit stack: works for any shape -/
partial def digest (h : UInt64) : List Sh → UInt64
  | [] => h
  | t :: ts => let (k, us) := view t; digest ((h ^^^ k) * 0x100000001b3) (us ++ ts)
@[noinline] def fresh (t : Unit → Sh) : UInt64 := digest 7 [run (t ())]
@[noinline] def kept (t : Sh) : UInt64 × UInt64 × UInt64 × UInt64 :=
  let a := digest 7 [t]; let r := run t; let b := digest 7 [t]; (a, b, digest 7 [r], digest 7 [run r])
/-- a part of the input is kept, the rest is not -/
@[noinline] def partly (d : Nat) (s : UInt64) : UInt64 × UInt64 × UInt64 :=
  let p := full d s; let q := full d (rng s); let t := mk2 s (mk2 3 p q) (mk2 4 (mk0 9) p)
  let r := run t; (digest 7 [p], digest 7 [r], digest 7 [p, r])
instance : Inhabited Sh := ⟨mk0 0⟩
@[extern "user_step"] opaque viaC (t : Sh) : Sh
@[noinline] def keptC (t : Sh) : UInt64 × UInt64 × UInt64 := let r := viaC t; (digest 7 [t], digest 7 [r], digest 7 [step r, t])
def main : IO Unit := do
  for d in [0:13] do for s in [1:6] do
    IO.println s!"viaC {digest 7 [viaC (full d (rng (s * 31 + d).toUInt64))]} {keptC (shared d (rng (s * 37 + d).toUInt64))}"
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
