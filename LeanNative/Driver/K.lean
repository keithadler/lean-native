import LeanNative.Backend.LLVMAst.Syntax

namespace LeanNative.K

inductive W where | b | h | d | q deriving DecidableEq, Inhabited
def W.bits : W → Nat | .b => 8 | .h => 16 | .d => 32 | .q => 64
inductive Op where | add | sub | mul | band | bor | xor | shl | shr | eq | lt | slt
inductive E : W → Type where
  | lit {w} (n : Nat) : E w
  | var {w} (i : Nat) : E w
  | size : E .q
  | arg : E .q
  | pop (x : E .q) : E .q
  | lane (r j : Nat) : E .q
  | slot (i : E .q) : E .d
  | byte (i : E .q) : E .b
  | gatherBits (i : E .q) : E .q
  | load {w} (i : E .q) : E w
  | cast {u w} (signed : Bool) (x : E u) : E w
  | bin {w} (op : Op) (x y : E w) : E w
  | sel {w} (c : E .q) (x y : E w) : E w

abbrev Q := E .q
section
variable {w : W} {n : Nat}
instance : OfNat (E w) n := ⟨.lit n⟩
instance : Add (E w) := ⟨.bin .add⟩
instance : Sub (E w) := ⟨.bin .sub⟩
instance : Mul (E w) := ⟨.bin .mul⟩
instance : AndOp (E w) := ⟨.bin .band⟩
instance : OrOp (E w) := ⟨.bin .bor⟩
instance : HXor (E w) (E w) (E w) := ⟨.bin .xor⟩
instance : ShiftLeft (E w) := ⟨.bin .shl⟩
instance : ShiftRight (E w) := ⟨.bin .shr⟩
end

inductive VOp where | add | sub | smin | smax
inductive V where
  | splat (n : Nat)
  | slots (a b : Q)
  | shuffle (a b : Nat) (mask : List Nat)
  | signed32 (r : Nat)
  | bin (op : VOp) (a b : Nat)

inductive S where
  | skip
  | lanes (r : Nat) (x : V)
  | bind {w} (i : Nat) (x : E w)
  | store {w} (i : Q) (x : E w)
  | seq (a b : S)
  | branch (c : Q) (a b : S)
  | loop (i : Nat) (lo hi step : Q) (body : S)
  | repeatWhile (limit : Nat) (cond : Q) (body : S)

def seq (ss : List S) := ss.foldr S.seq .skip
inductive Result where
  | scalar (x : Q)
  | array (index : Nat) (x : E .d)
  | bytes (index : Nat) (x : E .b)
  | bits (index : Nat) (x : Q)

structure Program where
  check : S := .skip
  guard : Q
  scratch : Q
  body : S
  result : Result

structure Input where
  slots : Array UInt32 := #[]
  bytes : ByteArray := ByteArray.empty
  arg : Nat := 0
def Input.size (a : Input) := a.slots.size + a.bytes.size
inductive Value where
  | scalar (x : UInt64)
  | array (a : Array UInt32)
  | bytes (a : ByteArray)

structure State where
  vectors : List (Nat × Array Nat) := []
  regs : List ((W × Nat) × Nat) := []
  mem : ByteArray := ByteArray.empty

private def put (s : State) (w : W) (i x : Nat) :=
  { s with regs := ((w,i),x) :: s.regs.filter (·.1 != (w,i)) }
private def signed (w : W) (n : Nat) : Int :=
  if n.testBit (w.bits-1) then (n : Int) - 2^w.bits else n

def eval (a : Input) (s : State) {w : W} : E w → Nat
  | .lit n => n % 2^w.bits
  | .var i => (s.regs.lookup (w,i)).getD 0
  | .size => a.size
  | .arg => a.arg
  | .pop x => (List.range 64).countP (eval a s x).testBit
  | .lane r j => ((s.vectors.lookup r).getD #[])[j]?.getD 0
  | .slot i => (a.slots[eval a s i]?.getD 0).toNat
  | .byte i => (a.bytes[eval a s i]?.getD 0).toNat
  | .gatherBits i => (List.range 64).foldl (fun x j =>
      x ||| (((a.bytes[eval a s i+j]?.getD 0).toNat &&& 1) <<< j)) 0
  | .load i => (List.range (w.bits/8)).foldl (fun x j =>
      x + ((s.mem[eval a s i+j]?.getD 0).toNat <<< (8*j))) 0
  | @E.cast u _ sign x =>
    let v := eval a s x
    if sign then ((signed u v) % (2^w.bits : Int)).toNat else v % 2^w.bits
  | .sel c x y => if eval a s c != 0 then eval a s x else eval a s y
  | .bin op x y =>
    let l := eval a s x
    let r := eval a s y
    let m := 2^w.bits
    match op with
    | .add => (l+r)%m | .sub => (l+m-r)%m | .mul => (l*r)%m
    | .band => l &&& r | .bor => l ||| r | .xor => l ^^^ r
    | .shl => (l <<< (r%w.bits))%m | .shr => l >>> (r%w.bits)
    | .eq => if l == r then 1 else 0
    | .lt => if l < r then 1 else 0
    | .slt => if signed w l < signed w r then 1 else 0

def vector (a : Input) (s : State) (x : V) : Array Nat := Array.ofFn fun i : Fin 8 =>
  let j := i.val
  let v := fun r l => eval a s (.lane r l)
  match x with
  | .splat n => n % 2^64
  | .slots p q => eval a s (.slot ((if j < 4 then p else q) + .lit (j%4)))
  | .shuffle l r mask =>
    let b := mask[j]?.getD 0
    v (if b < 8 then l else r) (b%8)
  | .signed32 r => ((signed .d (v r j % 2^32)) % (2^64 : Int)).toNat
  | .bin op l r =>
    let u := v l j
    let t := v r j
    match op with
    | .add => (u+t)%2^64 | .sub => (u+2^64-t)%2^64
    | .smin => if signed .q u < signed .q t then u else t
    | .smax => if signed .q u < signed .q t then t else u

private def repeatN (f : State → State) (p : State → Bool) (s : State) : Nat → State
  | 0 => s
  | n+1 => if p s then repeatN f p (f s) n else s

def exec (a : Input) (s : State) : S → State
  | .skip => s
  | .lanes r x => { s with vectors := (r,vector a s x) :: s.vectors.filter (·.1 != r) }
  | @S.bind w i x => put s w i (eval a s x)
  | @S.store w i x =>
    let p := eval a s i
    let v := eval a s x
    { s with mem := (List.range (w.bits/8)).foldl (fun m j =>
        if h : p+j < m.size then m.set (p+j) (v >>> (8*j)).toUInt8 h else m) s.mem }
  | .seq x y => exec a (exec a s x) y
  | .branch c x y => if eval a s c != 0 then exec a s x else exec a s y
  | .repeatWhile n cond body => repeatN (fun t => exec a t body) (fun t => eval a t cond != 0) s n
  | .loop i lo hi step body =>
    let l := eval a s lo
    let d := eval a s step
    let count := (eval a s hi - l + d - 1) / d
    count.fold (fun j _ t => exec a (put t .q i (l+j*d)) body) s

def denote (k : Program) (a : Input) : Option Value := do
  guard (eval a (exec a {} k.check) k.guard != 0)
  let s := exec a { mem := ByteArray.mk (Array.replicate (eval a {} k.scratch) 0) } k.body
  match k.result with
  | .scalar x => return .scalar (eval a s x).toUInt64
  | .array i x => return .array (Array.ofFn fun j : Fin a.size => (eval a (put s .q i j) x).toUInt32)
  | .bytes i x => return .bytes ⟨Array.ofFn fun j : Fin a.size => (eval a (put s .q i j) x).toUInt8⟩
  | .bits i x => return .bytes ⟨Array.ofFn fun j : Fin a.size =>
      ((eval a (put s .q i (j.val / 64)) x >>> (j.val % 64)) &&& 1).toUInt8⟩

end LeanNative.K
