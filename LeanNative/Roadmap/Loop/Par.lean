import LeanNative.Roadmap.Loop.Lang

/-!
# A parallel form over `K`

`Par` is a loop `for i < count` whose rounds are independent, in one of two shapes:

* `slices s`: round `i` writes only the `s` bytes from `i * s` on of the caller's buffer;
* `reduce unit one join`: round `i` yields the words `one`, and the result is their fold by `join`.

`Par.seq` is the ordinary sequential kernel. `Par.chunk` is the same loop from `lo` to `hi` with its
own small buffer, so all chunks are calls of one checked `K`. `Par.parDenote W` puts the results of
`W` chunks together. Nothing here mentions threads.
-/

namespace LeanNative.Loop

open LeanNative.Backend.TargetIR

inductive Kind where
  /-- Round `i` owns bytes `i * stride` to `(i + 1) * stride` of buffer 0, the caller's. -/
  | slices (stride : Nat)
  /-- `one` is evaluated after the round. In `join`, variables `acc + j` hold the left words and
  `acc + r + j` the right words, for `r = unit.length` and `acc = params.length + 3`. -/
  | reduce (unit : List (BitVec 64)) (one join : List (Exp .i64))
  deriving Repr

/-- With `p` parameters: variable `p + 2` is the index `i` in `elem`; `p`, `p + 1` and, for a
reduction, the `3 * r` variables from `p + 3` on belong to the form. -/
structure Par where
  name : String
  params : List PTy
  count : Exp .i64
  elem : Stmt
  kind : Kind
  deriving Repr

def lit64 (n : Nat) : Exp .i64 := .lit (BitVec.ofNat 64 n)

/-- `a, a+1, ... := es`, in this order. -/
def setAll : Nat → List (Exp .i64) → Stmt
  | _, [] => .skip
  | a, e :: es => .seq (.set .i64 a e) (setAll (a + 1) es)

/-- The variables `a, a+1, ...`. -/
def varsFrom (a r : Nat) : List (Exp .i64) := (List.range' a r).map .var

/-- `r` words from variables `a` on, to the bytes from `off` on of buffer 0. -/
def storeAll (a off : Nat) : Nat → Stmt
  | 0 => .skip
  | r + 1 => .seq (.store .i64 0 (lit64 off) (.var a)) (storeAll (a + 1) (off + 8) r)

/-- `r` words of input 0 from byte `base + off` on, to variables `a` on. -/
def loadAll (a : Nat) (base : Exp .i64) (off : Nat) : Nat → Stmt
  | 0 => .skip
  | r + 1 => .seq (.load .i64 a (.inp 0) (.bin .add base (lit64 off)))
      (loadAll (a + 1) base (off + 8) r)

/-- Change the offsets of all accesses to buffer 0 by `f`. -/
def Stmt.shift (f : Exp .i64 → Exp .i64) : Stmt → Stmt
  | .seq a b => .seq (a.shift f) (b.shift f)
  | .ite c a b => .ite c (a.shift f) (b.shift f)
  | .for_ x lo hi step body => .for_ x lo hi step (body.shift f)
  | .alloc b size body => .alloc b size (body.shift f)
  | .while_ n c body => .while_ n c (body.shift f)
  | .load w x src off => .load w x src (if src = .priv 0 then f off else off)
  | .store w b off e => .store w b (if b = 0 then f off else off) e
  | .vload n w x src off => .vload n w x src (if src = .priv 0 then f off else off)
  | .vstore n w b off e => .vstore n w b (if b = 0 then f off else off) e
  | s => s

/-- Accesses to buffer 0 at offsets smaller by `d`. -/
def Stmt.rebase (d : Exp .i64) (s : Stmt) : Stmt := s.shift fun off => .bin .sub off d

namespace Par

def lo (P : Par) : Nat := P.params.length
def hi (P : Par) : Nat := P.params.length + 1
def idx (P : Par) : Nat := P.params.length + 2
def acc (P : Par) : Nat := P.params.length + 3

/-- Words of a summary. -/
def width (P : Par) : Nat := match P.kind with | .slices _ => 0 | .reduce u _ _ => u.length

/-- `acc := join acc right`, through temporaries. -/
def joinS (P : Par) (join : List (Exp .i64)) : Stmt :=
  .seq (setAll (P.acc + 2 * P.width) join) (setAll P.acc (varsFrom (P.acc + 2 * P.width) P.width))

/-- One round of a reduction. -/
def foldS (P : Par) (one join : List (Exp .i64)) : Stmt :=
  .seq P.elem (.seq (setAll (P.acc + P.width) one) (P.joinS join))

/-- The reduction from `a` to `b`, its words written to buffer 0. -/
def redS (P : Par) (unit : List (BitVec 64)) (round : Stmt) (a b : Exp .i64) : Stmt :=
  .seq (setAll P.acc (unit.map .lit)) (.seq (.for_ P.idx a b (lit64 1) round)
    (storeAll P.acc 0 P.width))

/-- The sequential kernel. -/
def seq (P : Par) : K :=
  match P.kind with
  | .slices s => ⟨P.name ++ "__seq", P.params, .for_ P.idx (lit64 0) P.count (lit64 1) P.elem,
      .into (.bin .mul P.count (lit64 s))⟩
  | .reduce u one join => ⟨P.name ++ "__seq", P.params, P.redS u (P.foldS one join) (lit64 0) P.count,
      .into (lit64 (8 * P.width))⟩

/-- The body of every chunk: the rounds from `lo` to `hi`, two more parameters. -/
def chunk (P : Par) : K :=
  let ps := P.params ++ [.word .i64, .word .i64]
  match P.kind with
  | .slices s => ⟨P.name ++ "__chunk", ps, .for_ P.idx (.var P.lo) (.var P.hi) (lit64 1)
      (P.elem.rebase (.bin .mul (.var P.lo) (lit64 s))),
      .into (.bin .mul (.bin .sub (.var P.hi) (.var P.lo)) (lit64 s))⟩
  | .reduce u one join => ⟨P.name ++ "__chunk", ps,
      P.redS u (P.foldS one join) (.var P.lo) (.var P.hi), .into (lit64 (8 * P.width))⟩

/-- The fold of `W` summaries that lie one after the other in one borrowed array. -/
def combine (P : Par) (W : Nat) : K :=
  match P.kind with
  | .slices _ => ⟨P.name ++ "__combine", [.bytes], .skip, .into (lit64 0)⟩
  | .reduce u _ join => ⟨P.name ++ "__combine", [.bytes],
      P.redS u (.seq (loadAll (P.acc + P.width) (.bin .mul (.var P.idx) (lit64 (8 * P.width))) 0 P.width)
        (P.joinS join)) (lit64 0) (lit64 W), .into (lit64 (8 * P.width))⟩

/-- The number of rounds. -/
def rounds (P : Par) (xs : List Arg) : Nat := (P.count.eval (initVars 0 P.params xs []).1).toNat

end Par

/-- Chunk `k` of `W` starts here: `n / W` rounds each, and one more for the first `n % W`. -/
def cut (n W k : Nat) : Nat := k * (n / W) + min k (n % W)

def Res.bytes : Res → ByteArray
  | .buf b => b
  | .word _ _ => ByteArray.empty

/-- Byte arrays one after the other. -/
def joinBytes : List ByteArray → ByteArray
  | [] => ByteArray.empty
  | b :: bs => b ++ joinBytes bs

namespace Par

def chunkArgs (xs : List Arg) (a b : Nat) : List Arg :=
  xs ++ [.word .i64 (BitVec.ofNat 64 a), .word .i64 (BitVec.ofNat 64 b)]

/-- The bytes that chunk `k` of `W` leaves in its slice. -/
def part (P : Par) (xs : List Arg) (W k : Nat) : ByteArray :=
  (P.chunk.denote (chunkArgs xs (cut (P.rounds xs) W k) (cut (P.rounds xs) W (k + 1)))).bytes

/-- **The parallel meaning**: `W` chunks, each by itself, and their results put together. -/
def parDenote (P : Par) (W : Nat) (xs : List Arg) : Res :=
  let parts := joinBytes ((List.range W).map (P.part xs W))
  match P.kind with
  | .slices _ => .buf parts
  | .reduce _ _ _ => (P.combine W).denote [.bytes parts]

end Par

/-! ## The static check

`Stmt.flow` walks a round once. It keeps the variables `D` that surely hold a value of this round or
a parameter, and refuses a read of any other variable: such a value could come from an earlier
round, which another chunk may run. Buffer 0 may only be touched inside the slice of the round. -/

def Exp.within (D : List Var) : {w : IntWidth} → Exp w → Bool
  | _, .lit _ => true
  | w, .var i => D.contains (.int w, i)
  | _, .bin _ a b | _, .cmp _ a b => a.within D && b.within D
  | _, .sel c a b => c.within D && a.within D && b.within D
  | _, .conv _ _ a | _, .popcount a => a.within D

def VExp.within (D : List Var) : {n : Nat} → {w : IntWidth} → VExp n w → Bool
  | _, _, .splat e => e.within D
  | n, w, .var i => D.contains (.vec n w, i)
  | _, _, .bin _ a b => a.within D && b.within D
  | _, _, .sel _ a b t e => a.within D && b.within D && t.within D && e.within D
  | _, _, .shuffle _ a b | _, _, .clmul _ a b | _, _, .compress a b => a.within D && b.within D

/-- An upper bound of an expression, from bounds `U` of some `i64` variables. -/
def Exp.ub (U : List (Nat × Nat)) : {w : IntWidth} → Exp w → Nat
  | w, e =>
    let top := 2 ^ w.bits - 1
    match w, e with
    | _, .lit v => v.toNat
    | .i64, .var i => min ((U.lookup i).getD top) top
    | _, .bin .add a b => let s := a.ub U + b.ub U; if s ≤ top then s else top
    | _, .bin .mul a b => let s := a.ub U * b.ub U; if s ≤ top then s else top
    | _, .bin .shl a (.lit k) => let s := a.ub U * 2 ^ (k.toNat % w.bits); if s ≤ top then s else top
    | _, .bin .and_ a b => min (a.ub U) (b.ub U)
    | _, .bin .urem a (.lit m) => if m.toNat = 0 then a.ub U else min (a.ub U) (m.toNat - 1)
    | _, .bin .udiv a _ | _, .bin .lshr a _ => a.ub U
    | _, .sel _ a b => max (a.ub U) (b.ub U)
    | _, .conv false _ a => min (a.ub U) top
    | _, _ => top

/-- `e` with `off = x * s + e`, if `off` has a summand `x * s`, also written as a shift. -/
def slot (x s : Nat) : {w : IntWidth} → Exp w → Option (Exp w)
  | w, .var i => if w = .i64 ∧ i = x ∧ s = 1 then some (.lit 0) else none
  | w, .bin .mul (.var i) (.lit v) =>
    if w = .i64 ∧ i = x ∧ v.toNat = s then some (.lit 0) else none
  | w, .bin .shl (.var i) (.lit v) =>
    if w = .i64 ∧ i = x ∧ v.toNat < 64 ∧ 2 ^ v.toNat = s then some (.lit 0) else none
  | _, .bin .add a b =>
    match slot x s a with
    | some e => some (.bin .add e b)
    | none => (slot x s b).map (.bin .add a)
  | _, _ => none

/-- The `n` bytes at `off` lie in the slice of round `x`. -/
def inSlot (x s : Nat) (U : List (Nat × Nat)) (off : Exp .i64) (n : Nat) : Bool :=
  match slot x s off with
  | some e => decide (e.ub U + n ≤ s)
  | none => false

/-- What is known at a point of a round. -/
structure Known where
  /-- may be read -/
  D : List Var
  /-- private buffers in scope -/
  B : List Nat := []
  /-- may not be changed: parameters, the index, counters of loops around, variables of the form -/
  F : List Var
  /-- upper bounds of loop counters -/
  U : List (Nat × Nat) := []

def Known.buf (x s : Nat) (g : Known) (b : Nat) (off : Exp .i64) (n : Nat) : Bool :=
  if b = 0 then inSlot x s g.U off n else g.B.contains b

def Known.src (x s : Nat) (g : Known) (src : Src) (off : Exp .i64) (n : Nat) : Bool :=
  match src with | .inp _ => true | .priv b => g.buf x s b off n

def Known.set (g : Known) (v : Var) : Option (List Var) :=
  if g.F.contains v then none else some (v :: g.D)

/-- What is known in the body of a loop with counter `y ≤ k`. -/
def Known.count (g : Known) (y k : Nat) : Known :=
  { g with D := (.i64, y) :: g.D, F := (.i64, y) :: g.F, U := (y, k) :: g.U }

/-- The greatest value of a counter that stays below `hi`. -/
def top : Exp .i64 → Nat
  | .lit h => h.toNat - 1
  | _ => 2 ^ 64

/-- The variables that may be read after the statement, or `none` if it is refused. `x` is the index
and `s` the bytes of a slice. -/
def Stmt.flow (x s : Nat) : Stmt → Known → Option (List Var)
  | .skip, g => some g.D
  | .seq a b, g => (a.flow x s g).bind fun D => b.flow x s { g with D }
  | .set w y e, g => if e.within g.D then g.set (.int w, y) else none
  | .load w y src off, g =>
    if off.within g.D && g.src x s src off w.byteSize then g.set (.int w, y) else none
  | .store w b off e, g =>
    if off.within g.D && e.within g.D && g.buf x s b off w.byteSize then some g.D else none
  | .ite c a b, g =>
    if c.within g.D then (a.flow x s g).bind fun D => (b.flow x s g).map fun D' => D.filter D'.contains
    else none
  | .for_ y lo hi step body, g =>
    if lo.within g.D && hi.within g.D && step.within g.D && !g.F.contains (.i64, y) then
      (body.flow x s (g.count y (top hi))).map fun _ => g.D
    else none
  | .alloc b size body, g =>
    if size.within g.D && b != 0 then body.flow x s { g with B := b :: g.B } else none
  | .while_ fuel c body, g =>
    if fuel.within g.D && c.within g.D then (body.flow x s g).map fun _ => g.D else none
  | .vset n w y e, g => if e.within g.D then g.set (.vec n w, y) else none
  | .vload n w y src off, g =>
    if off.within g.D && g.src x s src off (n * w.byteSize) then g.set (.vec n w, y) else none
  | .vstore n w b off e, g =>
    if off.within g.D && e.within g.D && g.buf x s b off (n * w.byteSize) then some g.D else none
  | .lane _ w y e _, g => if e.within g.D then g.set (.int w, y) else none
  | .prefetch (.inp _) off _, g => if off.within g.D then some g.D else none
  | .prefetch (.priv _) .., _ => none

/-- The variables that hold the parameters from position `j` on. -/
def shared : Nat → List PTy → List Var
  | _, [] => []
  | j, .word w :: ps => (.int w, j) :: shared (j + 1) ps
  | j, .bytes :: ps => (.i64, j) :: shared (j + 1) ps

def i64s (a r : Nat) : List Var := (List.range' a r).map fun i => (.i64, i)

namespace Par

/-- What is known at the start of a round. -/
def known (P : Par) : Known where
  D := (.i64, P.idx) :: shared 0 P.params
  F := i64s P.lo (3 + 3 * P.width) ++ shared 0 P.params

/-- The slices are disjoint and a round reads only the parameters, itself and its own slice. -/
def indep (P : Par) : Bool :=
  P.count.within (shared 0 P.params) &&
  match P.kind with
  | .slices s => (P.elem.flow P.idx s P.known).isSome
  | .reduce u one join =>
    (match P.elem.flow P.idx 0 P.known with
      | some D => one.all (·.within D)
      | none => false) &&
    one.length == u.length && join.length == u.length && decide (0 < u.length ∧ u.length < 2 ^ 20) &&
    join.all (·.within (i64s P.acc (2 * P.width)))

end Par

end LeanNative.Loop
