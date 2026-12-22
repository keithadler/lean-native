/-!
# Matrix products and other two-index contractions

`contract` is the triple loop `out[i, j] = Σ k, a[i * ra + k * ca] * b[k * rb + j * cb]` over
`UInt32`. Strides cover row- and column-major operands. Every entry depends only on the inputs, and
`entry_split` lets the sum be cut into blocks of `k`, which is what the generated SIMD, threaded and
CUDA code does.
-/

namespace LeanNative.Rewrite.Contract

/-- Sizes and strides. -/
structure Shape where
  I : Nat
  J : Nat
  K : Nat
  ra : Nat
  ca : Nat
  rb : Nat
  cb : Nat

/-- Sum of the products for `k0 ≤ k < k0 + K`. -/
def entry (s : Shape) (a b : Array UInt32) (i j k0 K : Nat) : UInt32 :=
  K.fold (fun k _ acc => acc + a[i * s.ra + (k0 + k) * s.ca]! * b[(k0 + k) * s.rb + j * s.cb]!) 0

theorem entry_split (s : Shape) (a b : Array UInt32) (i j k0 m n : Nat) :
    entry s a b i j k0 (m + n) = entry s a b i j k0 m + entry s a b i j (k0 + m) n := by
  induction n with
  | zero => simp [entry]
  | succ n ih =>
    rw [← Nat.add_assoc, entry, Nat.fold_succ]
    show entry s a b i j k0 (m + n) + _ = _
    rw [ih, entry, entry, entry, Nat.fold_succ, UInt32.add_assoc]
    simp only [Nat.add_assoc]

/-- All indices are in bounds and all sizes fit 31 bits. -/
def Shape.fits (s : Shape) (sa sb : Nat) : Bool :=
  (s.I - 1) * s.ra + (s.K - 1) * s.ca < sa && (s.K - 1) * s.rb + (s.J - 1) * s.cb < sb &&
  s.I * s.J < 2 ^ 31 && s.I < 2 ^ 31 && s.J < 2 ^ 31 && s.K < 2 ^ 31 &&
  s.ra < 2 ^ 31 && s.ca < 2 ^ 31 && s.rb < 2 ^ 31 && s.cb < 2 ^ 31 && sa < 2 ^ 31 && sb < 2 ^ 31

/-- Reference meaning of the generated code. -/
def contract (I J K ra ca rb cb : Nat) (a b : Array UInt32)
    (_ : (Shape.mk I J K ra ca rb cb).fits a.size b.size = true) : Array UInt32 :=
  I.fold (fun i _ out => J.fold (fun j _ out => out.push (entry ⟨I, J, K, ra, ca, rb, cb⟩ a b i j 0 K)) out) #[]

theorem contract_rewrite (I J K ra ca rb cb : Nat) (a b init : Array UInt32) (hi : init = #[])
    (f : Nat → Nat → Nat → UInt32 → UInt32)
    (hstep : ∀ i j k acc, f i j k acc = acc + a[i * ra + k * ca]! * b[k * rb + j * cb]!) :
    I.fold (fun i _ out => J.fold (fun j _ out => out.push (K.fold (fun k _ acc => f i j k acc) 0)) out) init
      = if h : (Shape.mk I J K ra ca rb cb).fits a.size b.size = true then contract I J K ra ca rb cb a b h
        else I.fold (fun i _ out => J.fold (fun j _ out => out.push (K.fold (fun k _ acc => f i j k acc) 0)) out) init := by
  split
  · subst hi
    simp only [contract, entry, hstep, Nat.zero_add]
  · rfl

end LeanNative.Rewrite.Contract

namespace LeanNative.Rewrite

/-- The loop body adds one product, up to the order of factors and of index terms. -/
macro "contract_step" : tactic => `(tactic| (
  intro i j k acc
  try dsimp only
  simp only [Nat.mul_one]
  first | done | rfl | ac_rfl))

end LeanNative.Rewrite
