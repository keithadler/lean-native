import LeanNative.Transform.Replace.Kernel

/-! # Folds over bytes whose step is affine modulo a constant

`S` is the syntax of the step function as the source writes it: words of 8, 32 or 64 bits that wrap.
`Fold` holds the matched parts of a definition

    fun data => finish (data.foldl (fun s x => (step₀ s x, step₁ s x, ..)) seed)

`Fold.ok` derives and checks the joining law. `S.row` proves by computation that component `i` of the
step is `Σⱼ Aᵢⱼ sⱼ + cᵢ(x)` modulo `m`: that is all that the join needs, `c` may be any function of the
byte. With `N = A - 1` and `N * N = 0` the matrix of `L` steps is `1 + L N`, so for a chunk of `L` bytes
with result `r` from the zero state, the state after it is

    s'ᵢ = (sᵢ + rᵢ + L * Σⱼ Nᵢⱼ sⱼ) % m

The state of up to three components is packed in one word. The theorems are in `Proofs/Par/Fold`. -/

namespace ThreadRules
open LeanNative.Replace (Exp Ty)

inductive W where | w8 | w32 | w64
  deriving DecidableEq, Repr
def W.bits : W → Nat | .w8 => 8 | .w32 => 32 | .w64 => 64
/-- The number of values of a word. -/
def W.card (w : W) : Nat := 2 ^ w.bits

inductive WOp where | add | sub | mul | div | mod | and | or | xor | shl | shr
  deriving DecidableEq, Repr

/-- `comp i`: component `i` of the state; `byte`: the element; `bin`: an operation of `UInt8/32/64`. -/
inductive S where
  | comp (i : Nat)
  | byte
  | lit (w : W) (n : Nat)
  | bin (w : W) (op : WOp) (a b : S)
  | cast (w : W) (a : S)
  deriving Repr

/-- The operations of `UInt8`, `UInt32` and `UInt64` on the numbers below `2 ^ w`. -/
def WOp.val (w : W) : WOp → Nat → Nat → Nat
  | .add, a, b => (a + b) % w.card
  | .sub, a, b => (w.card - b + a) % w.card
  | .mul, a, b => (a * b) % w.card
  | .div, a, b => a / b
  | .mod, a, b => a % b
  | .and, a, b => a &&& b
  | .or, a, b => a ||| b
  | .xor, a, b => a ^^^ b
  | .shl, a, b => (a <<< (b % w.bits)) % w.card
  | .shr, a, b => a >>> (b % w.bits)

/-- Meaning, given the components and the byte. -/
def S.val (s : List Nat) (x : Nat) : S → Nat
  | .comp i => s.getD i 0
  | .byte => x
  | .lit w n => n % w.card
  | .bin w op a b => op.val w (a.val s x) (b.val s x)
  | .cast w a => a.val s x % w.card

def S.width (ws : List W) : S → W
  | .comp i => ws.getD i .w8
  | .byte => .w8
  | .lit w _ | .bin w _ _ _ | .cast w _ => w

/-- Operands have the width of the operation, literals are written reduced, components exist, a shift
    is by a literal below the width, and a conversion changes the width. -/
def S.typed (ws : List W) (byteOk : Bool) : S → Bool
  | .comp i => decide (i < ws.length)
  | .byte => byteOk
  | .lit w n => decide (n < w.card)
  | .bin w op a b => a.width ws == w && b.width ws == w && a.typed ws byteOk && b.typed ws byteOk &&
      (match op, b with
        | .shl, .lit _ n | .shr, .lit _ n => decide (n < w.bits)
        | .shl, _ | .shr, _ => false
        | _, _ => true)
  | .cast w a => a.width ws != w && a.typed ws byteOk

/-- All ones, at least as large as `n`. -/
def ones (n : Nat) : Nat := if n = 0 then 0 else 2 ^ (n.log2 + 1) - 1

/-- An upper bound of `val`, if every component is at most `top`. -/
def S.bound (top : Nat) : S → Nat
  | .comp _ => top
  | .byte => 255
  | .lit _ n => n
  | .cast w a => min (a.bound top) (w.card - 1)
  | .bin w op a b =>
    let x := a.bound top
    let y := b.bound top
    match op with
    | .add => min (x + y) (w.card - 1)
    | .sub => w.card - 1
    | .mul => min (x * y) (w.card - 1)
    | .div => x
    | .mod => match b with | .lit _ (n + 1) => min x n | _ => x
    | .and => min x y
    | .or | .xor => ones (max x y)
    | .shl => match b with | .lit _ n => min (x * 2 ^ n) (w.card - 1) | _ => w.card - 1
    | .shr => x

/-- The number before the operation wraps is at most this. -/
def S.raw (top : Nat) (op : WOp) (a b : S) : Nat :=
  match op, b with
  | .add, b => a.bound top + b.bound top
  | .mul, b => a.bound top * b.bound top
  | .shl, .lit _ n => a.bound top * 2 ^ n
  | _, _ => 0

/-- `e % 2 ^ w` in 64-bit arithmetic; `raw` bounds the value of `e` where that is not 0 by itself. -/
def wrapE (w : W) (raw : Nat) (e : Exp) : Exp :=
  if raw < w.card ∨ w = .w64 then e else .bin .mod e (.lit w.card)

/-- The value as a 64-bit word expression. `cs` are the components, `x` the byte. -/
def S.exp (top : Nat) (cs : Nat → Exp) (x : Exp) : S → Exp
  | .comp i => cs i
  | .byte => x
  | .lit _ n => .lit n
  | .cast w a => wrapE w (a.bound top) (a.exp top cs x)
  | .bin w op a b =>
    let u := a.exp top cs x
    let v := b.exp top cs x
    match op with
    | .add => wrapE w (S.raw top .add a b) (.bin .add u v)
    | .sub => if w = .w64 then .bin .sub u v else .bin .mod (.bin .add (.bin .sub (.lit w.card) v) u) (.lit w.card)
    | .mul => wrapE w (S.raw top .mul a b) (.bin .mul u v)
    | .div => .bin .div u v
    | .mod => .bin .mod u v
    | .and => .bin .and u v
    | .or => .bin .or u v
    | .xor => .bin .xor u v
    | .shl => match b with
      | .lit _ n => wrapE w (S.raw top .shl a b) (.bin .mul u (.lit (2 ^ n)))
      | _ => .lit 0
    | .shr => match b with
      | .lit _ n => .bin .div u (.lit (2 ^ n))
      | _ => .lit 0

/-- No component occurs. -/
def S.free : S → Bool
  | .comp _ => false
  | .byte | .lit .. => true
  | .bin _ _ a b => a.free && b.free
  | .cast _ a => a.free

/-- `some A`: the value is `Σⱼ Aⱼ sⱼ + c(x)` modulo `m`, for some `c`. An operation that may wrap is taken
    only if `m` divides the number of words, so that wrapping does not change the value modulo `m`. -/
def S.row (d m top : Nat) : S → Option (List Nat)
  | .comp i => some ((List.range d).map fun j => if j = i then 1 % m else 0)
  | .byte | .lit .. => some (List.replicate d 0)
  | .cast w a =>
    if a.free then some (List.replicate d 0)
    else if a.bound top < w.card ∨ w.card % m = 0 then a.row d m top else none
  | .bin w op a b =>
    if a.free && b.free then some (List.replicate d 0) else
    let fits := decide (S.raw top op a b < w.card) || w.card % m == 0
    match op, a, b with
    | .add, a, b => if fits then do return List.zipWith (fun x y => (x + y) % m) (← a.row d m top) (← b.row d m top) else none
    | .mul, a, .lit _ n => if fits then do return (← a.row d m top).map fun x => x * n % m else none
    | .mul, .lit _ n, b => if fits then do return (← b.row d m top).map fun x => n * x % m else none
    | .shl, a, .lit _ n => if fits then do return (← a.row d m top).map fun x => x * 2 ^ n % m else none
    | .mod, a, .lit _ n => if n ≠ 0 ∧ n % m = 0 then a.row d m top else none
    | _, _, _ => none

/-- The matched parts of a definition. -/
structure Fold where
  widths : List W
  steps : List S
  seeds : List Nat
  m : Nat
  finish : S
  deriving Repr

namespace Fold

def dim (F : Fold) : Nat := F.steps.length
def top (F : Fold) : Nat := F.m - 1

/-- Bits of one component in the packed word. -/
def radix (F : Fold) : Nat := 64 / F.dim

/-- The rows of `A`. -/
def rows (F : Fold) : Option (List (List Nat)) := F.steps.mapM (S.row F.dim F.m F.top)

def entry (A : List (List Nat)) (i j : Nat) : Nat := (A.getD i []).getD j 0

/-- `N = A - 1`, reduced. -/
def nil (F : Fold) : List (List Nat) :=
  let A := F.rows.getD []
  (List.range F.dim).map fun i => (List.range F.dim).map fun j =>
    if i = j then (entry A i j + (F.m - 1)) % F.m else entry A i j

/-- `N * N = 0` modulo `m`. -/
def square0 (F : Fold) : Bool :=
  let N := F.nil
  (List.range F.dim).all fun i => (List.range F.dim).all fun j =>
    ((List.range F.dim).map fun k => entry N i k * entry N k j).sum % F.m == 0

/-- The rule: one to three components below `m`, a derived matrix with `N * N = 0`. -/
def shapeOk (F : Fold) : Bool :=
  decide (1 ≤ F.dim) && decide (F.dim ≤ 3) && F.widths.length == F.dim && F.seeds.length == F.dim &&
  decide (2 ≤ F.m) && decide (F.m ≤ 2 ^ 32) && decide (F.m ≤ 2 ^ F.radix) &&
  F.seeds.all (fun s => decide (s < F.m)) && F.widths.all (fun w => decide (F.m ≤ w.card)) &&
  (F.steps.zip F.widths).all (fun (e, w) => e.width F.widths == w && e.typed F.widths true) &&
  F.finish.typed F.widths false

/-- Every component of the next state is below `m`. -/
def reduced (F : Fold) : Bool := F.steps.all fun e => decide (e.bound F.top < F.m)

def ok (F : Fold) : Bool := F.shapeOk && F.reduced && F.rows.isSome && F.square0

/-! ## The packed word -/

/-- Component `i` of the packed word `s`. -/
def unpack (F : Fold) (s : Exp) (i : Nat) : Exp :=
  let hi := if i = 0 then s else .bin .div s (.lit (2 ^ (F.radix * i)))
  if i + 1 = F.dim then hi else .bin .mod hi (.lit (2 ^ F.radix))

def pack (F : Fold) : List Exp → Exp
  | [] => .lit 0
  | [e] => e
  | e :: es => .bin .add e (.bin .mul (F.pack es) (.lit (2 ^ F.radix)))

def packN (F : Fold) : List Nat → Nat
  | [] => 0
  | [a] => a
  | a :: as => a + F.packN as * 2 ^ F.radix

def seed (F : Fold) : Nat := F.packN F.seeds

/-- `Σⱼ rowⱼ sⱼ`, each product reduced; `none` for a row of zeros. -/
def rowE (F : Fold) (s : Exp) (row : List Nat) : Option Exp :=
  (row.zipIdx.filterMap fun (n, j) =>
    if n = 0 then none
    else if n = 1 then some (F.unpack s j)
    else some (.bin .mod (.bin .mul (.lit n) (F.unpack s j)) (.lit F.m))).foldr
      (fun e r => some (match r with | none => e | some r => .bin .add e r)) none

/-- One turn of the loop, in the derived form: component `i` is `(Σⱼ Aᵢⱼ sⱼ + cᵢ(x)) % m`, where `cᵢ(x)` is the
    source's step at the zero state. It equals the source's step by the theorem on `S.row` that the join needs too,
    and no component waits for another one of the same turn. Parameter 1 is the byte array. -/
def step (F : Fold) : Exp :=
  let A := F.rows.getD []
  F.pack <| F.steps.zipIdx.map fun (e, i) =>
    let c := e.exp F.top (fun _ => .lit 0) (.read 1 .idx)
    .bin .mod (match F.rowE .acc (A.getD i []) with | none => c | some r => .bin .add r c) (.lit F.m)

/-- The join: `s` before the chunk, `r` the result of the chunk from the zero state, `L` its length. -/
def join (F : Fold) (s r L : Exp) : Exp :=
  F.pack <| (List.range F.dim).map fun i =>
    let sum := .bin .add (F.unpack s i) (F.unpack r i)
    let all := match F.rowE s (F.nil.getD i []) with
      | none => sum
      | some e => .bin .add sum (.bin .mul (.bin .mod L (.lit F.m)) (.bin .mod e (.lit F.m)))
    .bin .mod all (.lit F.m)

/-- The result of the definition from the packed state `s`. -/
def result (F : Fold) (s : Exp) : Exp := F.finish.exp F.top (F.unpack s) (.lit 0)

end Fold
end ThreadRules
