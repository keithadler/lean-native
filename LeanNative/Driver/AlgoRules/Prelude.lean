/-!
Reference definitions of the algorithm rules, as Lean source. The rule stage elaborates this text in
the environment of the user's program right after its imports, before any instance or macro of the user.
Every generated function is an instance of one of these definitions.
-/
namespace LeanNative.Driver.AlgoRules

def preludeSource : String := r#"
namespace LNE1
theorem usize_lt {α : Type} {a : Array α} {i : USize} (h : i < a.usize) : i.toNat < a.size := by
  have h := USize.lt_iff_toNat_lt.mp h
  have : a.usize.toNat = a.size % 2 ^ System.Platform.numBits := by simp [Array.usize]
  have := Nat.mod_le a.size (2 ^ System.Platform.numBits)
  omega
theorem usize_succ {n i : USize} (h : i < n) : (i + 1).toNat = i.toNat + 1 := by
  have h := USize.lt_iff_toNat_lt.mp h
  have := n.toNat_lt_two_pow_numBits
  rw [USize.toNat_add, USize.toNat_one, Nat.mod_eq_of_lt (by omega)]
theorem usize_dec {n i : USize} (h : i < n) : n.toNat - (i + 1).toNat < n.toNat - i.toNat := by
  rw [usize_succ h]; have := USize.lt_iff_toNat_lt.mp h; omega
/-- Best running sum over all segments, by the best sum ending at each position (fewer than 2^32 elements). -/
@[specialize] def segMaxGo {α : Type} (e : α → Int64) (c : Int64) (a : Array α) (i : USize) (s b : Int64) : Int64 :=
  if h : i < a.usize then
    let s := (if c > s then c else s) + e (a.uget i (usize_lt h))
    segMaxGo e c a (i + 1) s (if s > b then s else b)
  else b
termination_by a.usize.toNat - i.toNat
decreasing_by exact usize_dec h
@[specialize] def segMax {α : Type} (e : α → Int64) (c b0 : Int64) (a : Array α) : Int64 := segMaxGo e c a 0 c b0
@[specialize] def segMinGo {α : Type} (e : α → Int64) (c : Int64) (a : Array α) (i : USize) (s b : Int64) : Int64 :=
  if h : i < a.usize then
    let s := (if c < s then c else s) + e (a.uget i (usize_lt h))
    segMinGo e c a (i + 1) s (if s < b then s else b)
  else b
termination_by a.usize.toNat - i.toNat
decreasing_by exact usize_dec h
@[specialize] def segMin {α : Type} (e : α → Int64) (c b0 : Int64) (a : Array α) : Int64 := segMinGo e c a 0 c b0
/-- Divisors of `n` in pairs `(d, n/d)`, `d * d ≤ n`. -/
@[specialize] def divPairsGo (op : UInt64 → UInt64 → UInt64) (g : UInt64 → UInt64) (n : Nat) : Nat → Nat → UInt64 → UInt64
  | 0, _, acc => acc
  | fuel + 1, d, acc =>
    if d * d ≤ n then
      divPairsGo op g n fuel (d + 1)
        (if n % d = 0 then
          (if n / d = d then op acc (g d.toUInt64) else op (op acc (g d.toUInt64)) (g (n / d).toUInt64))
        else acc)
    else acc
@[specialize] def divPairs (op : UInt64 → UInt64 → UInt64) (g : UInt64 → UInt64) (init n : UInt64) : UInt64 :=
  divPairsGo op g n.toNat n.toNat 1 init
theorem usize_ltB {a : ByteArray} {i : USize} (h : i < a.usize) : i.toNat < a.size := by
  have h := USize.lt_iff_toNat_lt.mp h
  have : a.usize.toNat = a.size % 2 ^ System.Platform.numBits := by simp [ByteArray.usize]
  have := Nat.mod_le a.size (2 ^ System.Platform.numBits)
  omega
@[specialize] def tableGo (key : UInt8 → UInt8) (w : UInt8 → UInt32) (a : ByteArray) (i : USize) (t : Array UInt32) : Array UInt32 :=
  if h : i < a.usize then
    let x := a.uget i (usize_ltB h)
    let k := (key x).toUSize
    tableGo key w a (i + 1) (if hk : k.toNat < t.size then t.uset k (t.uget k hk + w x) hk else t)
  else t
termination_by a.usize.toNat - i.toNat
decreasing_by exact usize_dec h
/-- One table over all keys, filled in one pass, then read at `conv b` (fewer than 2^32 elements). -/
@[specialize] def tableMap (key : UInt8 → UInt8) (w : UInt8 → UInt32) (z : UInt32) (conv : Nat → UInt8) (k : Nat) (a : ByteArray) : Array UInt32 :=
  let t := tableGo key w a 0 (Array.replicate 256 z)
  (Array.range k).map fun b => t.getD (conv b).toNat z
theorem usize_half (len : USize) : (len >>> 1).toNat = len.toNat / 2 := by
  rw [USize.toNat_shiftRight]
  have : (1 : USize).toNat % System.Platform.numBits = 1 := by
    rw [USize.toNat_one]; exact Nat.mod_eq_of_lt (by have := System.Platform.le_numBits; omega)
  rw [this, Nat.shiftRight_eq_div_pow]
theorem usize_rest {len : USize} (h : ¬ len = 0) : (len - (len >>> 1) - 1).toNat = len.toNat - len.toNat / 2 - 1 := by
  have h0 : len.toNat ≠ 0 := fun e => h (USize.toNat_inj.mp (by simpa using e))
  have h1 := usize_half len
  have h2 : (len - (len >>> 1)).toNat = len.toNat - len.toNat / 2 := by
    rw [USize.toNat_sub_of_le _ _ (USize.le_iff_toNat_le.mpr (by omega)), h1]
  rw [USize.toNat_sub_of_le _ _ (USize.le_iff_toNat_le.mpr (by rw [USize.toNat_one]; omega)), h2, USize.toNat_one]
/-- First index in `[lo, lo + len]` that passes `t`, by halving (fewer than 2^32 elements). -/
@[specialize] def bisectGo (keys : Array UInt32) (t : UInt32 → Bool) (lo len : USize) : USize :=
  if h0 : len = 0 then lo else
    let half := len >>> 1
    if h : lo + half < keys.usize then
      if t (keys.uget (lo + half) (usize_lt h)) then bisectGo keys t lo half
      else bisectGo keys t (lo + half + 1) (len - half - 1)
    else lo
termination_by len.toNat
decreasing_by
  all_goals
    have h1 := usize_half len
    have h2 := usize_rest h0
    have h3 : len.toNat ≠ 0 := fun e => h0 (USize.toNat_inj.mp (by simpa using e))
    omega
@[specialize] def bisect (keys : Array UInt32) (t : UInt32 → Bool) : USize := bisectGo keys t 0 keys.usize
@[specialize] def bisectMap (t : UInt32 → UInt32 → Bool) (keys queries : Array UInt32) : Array UInt32 :=
  queries.map fun q => (bisect keys (t q)).toUInt32
def geQ (q x : UInt32) : Bool := decide (x ≥ q)
def gtQ (q x : UInt32) : Bool := decide (x > q)
def Sorted (keys : Array UInt32) : Prop := ∀ i, (h : i + 1 < keys.size) → keys[i] ≤ keys[i + 1]
def SortedLt (keys : Array UInt32) : Prop := ∀ i, (h : i + 1 < keys.size) → keys[i] < keys[i + 1]
def SortedPair (keys : Array UInt32) : Prop :=
  ∀ i j, (hi : i < keys.size) → (hj : j < keys.size) → i < j → keys[i] ≤ keys[j]
/-- One pass for a summary `mul` that distributes over `op`: `t` summarises all segments that may still grow. -/
@[specialize] def segAnyGo {α S : Type} (op mul : S → S → S) (e : α → S) (c : S) (a : Array α) (i : USize) (t b : S) : S :=
  if h : i < a.usize then
    let s := mul t (e (a.uget i (usize_lt h)))
    segAnyGo op mul e c a (i + 1) (op s c) (op b s)
  else b
termination_by a.usize.toNat - i.toNat
decreasing_by exact usize_dec h
@[specialize] def segAny {α S : Type} (op mul : S → S → S) (e : α → S) (c b0 : S) (a : Array α) : S := segAnyGo op mul e c a 0 c b0
@[inline] def mx {T : Type} [LE T] [DecidableLE T] (a b : T) : T := if a ≤ b then b else a
@[inline] def mn {T : Type} [LE T] [DecidableLE T] (a b : T) : T := if a ≤ b then a else b
@[reducible, inline] def add_UInt64 (a b : UInt64) : UInt64 := a + b
@[reducible, inline] def mul_UInt64 (a b : UInt64) : UInt64 := a * b
@[reducible, inline] def and_UInt64 (a b : UInt64) : UInt64 := a &&& b
@[reducible, inline] def or_UInt64 (a b : UInt64) : UInt64 := a ||| b
@[reducible, inline] def xor_UInt64 (a b : UInt64) : UInt64 := a ^^^ b
@[reducible, inline] def max_UInt64 (a b : UInt64) : UInt64 := mx a b
@[reducible, inline] def min_UInt64 (a b : UInt64) : UInt64 := mn a b
@[reducible, inline] def add_UInt32 (a b : UInt32) : UInt32 := a + b
@[reducible, inline] def mul_UInt32 (a b : UInt32) : UInt32 := a * b
@[reducible, inline] def and_UInt32 (a b : UInt32) : UInt32 := a &&& b
@[reducible, inline] def or_UInt32 (a b : UInt32) : UInt32 := a ||| b
@[reducible, inline] def xor_UInt32 (a b : UInt32) : UInt32 := a ^^^ b
@[reducible, inline] def max_UInt32 (a b : UInt32) : UInt32 := mx a b
@[reducible, inline] def min_UInt32 (a b : UInt32) : UInt32 := mn a b
@[reducible, inline] def add_Int64 (a b : Int64) : Int64 := a + b
@[reducible, inline] def mul_Int64 (a b : Int64) : Int64 := a * b
@[reducible, inline] def and_Int64 (a b : Int64) : Int64 := a &&& b
@[reducible, inline] def or_Int64 (a b : Int64) : Int64 := a ||| b
@[reducible, inline] def xor_Int64 (a b : Int64) : Int64 := a ^^^ b
@[reducible, inline] def max_Int64 (a b : Int64) : Int64 := mx a b
@[reducible, inline] def min_Int64 (a b : Int64) : Int64 := mn a b
@[reducible, inline] def add_Int32 (a b : Int32) : Int32 := a + b
@[reducible, inline] def mul_Int32 (a b : Int32) : Int32 := a * b
@[reducible, inline] def and_Int32 (a b : Int32) : Int32 := a &&& b
@[reducible, inline] def or_Int32 (a b : Int32) : Int32 := a ||| b
@[reducible, inline] def xor_Int32 (a b : Int32) : Int32 := a ^^^ b
@[reducible, inline] def max_Int32 (a b : Int32) : Int32 := mx a b
@[reducible, inline] def min_Int32 (a b : Int32) : Int32 := mn a b
end LNE1
"#

end LeanNative.Driver.AlgoRules
