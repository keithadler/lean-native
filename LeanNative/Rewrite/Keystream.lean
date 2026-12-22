import LeanNative.Rewrite.Word

/-!
# Counter-mode keystreams

Block `b` of the output is block `b` of the message xored with words computed from `b` and a few
fixed words. Blocks are independent, so many of them can be computed at once, one per SIMD lane.
-/

namespace LeanNative.Rewrite
open Word

/-- Words of one block: `init`, then `rounds` times `body`, then `fin`. All see the block number and
the fixed words; `body` and `fin` see the state before them. -/
structure Keystream where
  init : Prog
  rounds : Nat
  body : Prog
  fin : Prog
  deriving Repr, Inhabited

namespace Keystream

def words (K : Keystream) (args : List UInt32) (b : Nat) : List UInt32 :=
  let x := b.toUInt32 :: args
  K.fin.eval (K.rounds.fold (fun _ _ s => K.body.eval (s ++ x)) (K.init.eval x) ++ x)

/-- Byte `t` of a word, little-endian. -/
def byteOf (w : UInt32) (t : Nat) : UInt8 := (w >>> (8 * t).toUInt32).toUInt8

/-- Bytes per block. -/
def size (K : Keystream) : Nat := 4 * K.fin.outs.length

/-- Reference meaning of the generated code. -/
def xorBytes (K : Keystream) (args : List UInt32) (msg : ByteArray) : ByteArray :=
  (msg.size / K.size).fold (fun b _ out =>
    K.size.fold (fun i _ out =>
      out.push (msg.get! (K.size * b + i) ^^^ byteOf ((K.words args b).getD (i / 4) 0) (i % 4))) out)
    (ByteArray.emptyWithCapacity msg.size)

/-- `L` consecutive blocks from block `b`, one per lane, as the generated code computes them. -/
def wordsLanes (K : Keystream) (L : Nat) (args : List UInt32) (b : Nat) : List (Lanes L) :=
  let x : List (Lanes L) := (fun l => (b + l.val).toUInt32) :: args.map fun a _ => a
  K.fin.evalLanes (K.rounds.fold (fun _ _ s => K.body.evalLanes (s ++ x)) (K.init.evalLanes x) ++ x)

/-- The SIMD schedule computes exactly the scalar blocks. -/
theorem wordsLanes_eq (K : Keystream) (L : Nat) (args : List UInt32) (b : Nat) (l : Fin L) :
    (K.wordsLanes L args b).map (· l) = K.words args (b + l.val) := by
  let x : List (Lanes L) := (fun l => (b + l.val).toUInt32) :: args.map fun a _ => a
  have hx : x.map (· l) = (b + l.val).toUInt32 :: args := by
    simp [x, Function.comp_def]
  have hr : ∀ (n : Nat) (s : List (Lanes L)), (n.fold (fun _ _ s => K.body.evalLanes (s ++ x)) s).map (· l)
      = n.fold (fun _ _ s => K.body.eval (s ++ (b + l.val).toUInt32 :: args)) (s.map (· l)) := by
    intro n s
    induction n with
    | zero => rfl
    | succ n ih => rw [Nat.fold_succ, Nat.fold_succ, Prog.evalLanes_eq, List.map_append, ih, hx]
  show (K.fin.evalLanes (_ ++ x)).map (· l) = K.fin.eval (_ ++ _)
  rw [Prog.evalLanes_eq, List.map_append, hr, Prog.evalLanes_eq, hx]

end Keystream

/-! ## The rewrite -/

/-- The vector with entries `f 0, f 1, …`, in a form that evaluates to a literal list. -/
def vecOf {α : Type} (w : Nat) (f : Fin w → α) : Vector α w :=
  ⟨⟨(List.finRange w).map f⟩, by simp⟩

theorem vec_cases {α : Type} {w : Nat} {P : Vector α w → Prop} (h : ∀ f, P (vecOf w f)) (s : Vector α w) : P s := by
  have : s = vecOf w (fun i => s[i]) := by
    apply Vector.ext
    intro i hi
    simp [vecOf]
  rw [this]; exact h _

/-- `[f (n - 1), …, f 0]`. Equality of two such lists is one obligation for all indices. -/
def tab {α : Type} : (n : Nat) → ((i : Nat) → i < n → α) → List α
  | 0, _ => []
  | n + 1, f => f n (Nat.lt_succ_self n) :: tab n fun i h => f i (Nat.lt_succ_of_lt h)

theorem tab_ext {α : Type} : ∀ {n : Nat} {f g : (i : Nat) → i < n → α}, tab n f = tab n g → ∀ i h, f i h = g i h
  | 0, _, _, _, _, h => absurd h (Nat.not_lt_zero _)
  | n + 1, f, g, e, i, h => by
    rw [tab, tab, List.cons.injEq] at e
    by_cases hi : i = n
    · subst hi; exact e.1
    · exact tab_ext e.2 i (by omega)

theorem keystream_rewrite {w : Nat} (K : Keystream) (args : List UInt32) (msg : ByteArray)
    (s0 : Nat → Vector UInt32 w) (step : Nat → Vector UInt32 w → Vector UInt32 w)
    (byte : (b i : Nat) → i < K.size → Vector UInt32 w → UInt8)
    (h0 : ∀ b, (s0 b).toList = K.init.eval (b.toUInt32 :: args))
    (h1 : ∀ b s, (step b s).toList = K.body.eval (s.toList ++ b.toUInt32 :: args))
    (h2 : ∀ b s, tab K.size (fun i h => byte b i h s) = tab K.size fun i _ => msg.get! (K.size * b + i) ^^^
      Keystream.byteOf ((K.fin.eval (s.toList ++ b.toUInt32 :: args)).getD (i / 4) 0) (i % 4)) :
    (msg.size / K.size).fold (fun b _ out => K.size.fold (fun i h out =>
      out.push (byte b i h (K.rounds.fold (fun _ _ s => step b s) (s0 b)))) out)
      (ByteArray.emptyWithCapacity msg.size) = K.xorBytes args msg := by
  have hr : ∀ (n b : Nat), (n.fold (fun _ _ s => step b s) (s0 b)).toList
      = n.fold (fun _ _ s => K.body.eval (s ++ b.toUInt32 :: args)) (K.init.eval (b.toUInt32 :: args)) := by
    intro n b
    induction n with
    | zero => exact h0 b
    | succ n ih => rw [Nat.fold_succ, Nat.fold_succ, h1, ih]
  unfold Keystream.xorBytes
  congr 1
  funext b _ out
  congr 1
  funext i h out
  rw [tab_ext (h2 b _) i h, hr, Keystream.words]

end LeanNative.Rewrite
