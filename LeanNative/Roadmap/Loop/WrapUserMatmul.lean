import LeanNative.Roadmap.Loop.WrapMatmulNat

/-!
# `matmul` in the user's file

As in `WrapUser.lean`: the driver proves for each build that the function `f` of the user is the function
`matmul` of this library, and applies `user_matmul`. The result speaks about `f` and about every module that
passes `matmulPlaced`; the driver evaluates this check on the module that it prints.
-/

namespace LeanNative.Loop.E3

open LeanNative.Backend.TargetIR LeanNative.Backend.LLVMAst LeanNative.Loop
open LeanNative.LoopABI (Ptr Object)
open LeanNative.Loop.Walsh (slots)

/-- `matmul` with reads that fail where `a[i]!` panics (and prints a message): the same text with `a[i]?`, and
a failed read makes the whole result `none`. -/
def matmulReads (n : Nat) (a b : Array UInt32) : Option (Array UInt32) :=
  n.fold (fun i _ out => out.bind fun out =>
    n.fold (fun j _ out => out.bind fun out =>
      (n.fold (fun k _ acc => acc.bind fun acc =>
        a[i * n + k]?.bind fun x => b[k * n + j]?.bind fun y => some (acc + x * y)) (some 0)).map out.push) (some out))
    (some (Array.emptyWithCapacity (n * n)))

theorem fold_some {α : Type} {n : Nat} {f : (i : Nat) → i < n → α → Option α} {g : (i : Nat) → i < n → α → α}
    (h : ∀ i hi x, f i hi x = some (g i hi x)) (x : α) :
    n.fold (fun i hi (o : Option α) => o.bind (f i hi)) (some x) = some (n.fold g x) := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    rw [Nat.fold_succ, Nat.fold_succ, ih (fun i hi x => h i (by omega) x)]
    exact h n _ _

theorem read_some {a : Array UInt32} {i : Nat} (h : i < a.size) : a[i]? = some a[i]! := by
  rw [getElem!_pos a i h]; exact Array.getElem?_eq_getElem h

/-- **No read is out of range where the kernel runs**, so the function would not have panicked. -/
theorem matmul_quiet {n : Nat} {a b : Array UInt32} (h : Square n a b) : matmulReads n a b = some (matmul n a b) := by
  have at_ : ∀ {i k}, i < n → k < n → i * n + k < n * n := fun {i k} hi hk => by
    have := Nat.mul_le_mul_right n (show i + 1 ≤ n by omega)
    rw [Nat.succ_mul] at this; omega
  refine fold_some (fun i hi out => fold_some (fun j hj out => ?_) out) _
  rw [fold_some (g := fun k _ acc => acc + a[i * n + k]! * b[k * n + j]!) (fun k hk acc => by
    rw [read_some (h.2.1 ▸ at_ hi hk), read_some (h.2.2 ▸ at_ hk hj)]; rfl)]
  rfl

/-- **The function called `name` computes `f : Nat → Array UInt32 → Array UInt32 → Array UInt32`.** In every
module that passes the check:
* for a number `n < 2 ^ 63` (a tagged pointer) and array objects `pa`, `pb` with the values `a`, `b`: if
  `Square n a b`, the call returns a new object with the value `f n a b` and all other live blocks stay as
  they are; if not, the call is the call of the function that Lean compiled, which the module contains under
  the name `old`;
* for a number that is an object (an even pointer) the call is the call of `old`, whatever the arguments.

And where the kernel runs, `f` would not have panicked. -/
def ComputesProduct (f : Nat → Array UInt32 → Array UInt32 → Array UInt32) (name : String) : Prop :=
  (∀ n a b, Square n a b → matmulReads n a b = some (f n a b)) ∧
  ∀ (word back old : String) (M : LLVMModule), matmulPlaced name word back old M = true →
  (∀ {A : Allocator} (R : Runtime A) (st : ExecState), WF st.mem → ∀ n, n < 2 ^ 63 →
    ∀ (pa pb : Ptr) (a b : Array UInt32), Object st.mem pa 8 a.size (slots a) → Object st.mem pb 8 b.size (slots b) →
    ∀ (rest : List Ptr), R.refs.Refs st.mem rest →
    (n < 2 ^ 20 → A.Room (matmulNeed n + allocCost (24 + n * n * 8)) st.mem) →
    (Square n a b → ∃ q m', New st.mem m' q 8 246 0 (f n a b).size (slots (f n a b)) ∧
      Kept st.mem m' [] rest ∧ R.refs.Refs m' rest ∧ WF m' ∧
      ∃ F, ∀ k, F ≤ k → ∀ dst, runCallWith M k st (some dst) .ccc ptrTy name
          [.ptr (tagged n), .ptr pa, .ptr pb] A.oracle =
        .inr (bindReg { st with mem := m' } dst (.ptr q))) ∧
    (¬ Square n a b → ∀ k dst,
      runCallWith M (k + 4) st (some dst) .ccc ptrTy name [.ptr (tagged n), .ptr pa, .ptr pb] A.oracle =
        runCallWith M (k + 1) st (some dst) .ccc ptrTy old [.ptr (tagged n), .ptr pa, .ptr pb] A.oracle)) ∧
  (∀ (O : Oracle) (st : ExecState) (p pa pb : Ptr), p &&& 1#64 ≠ 1#64 → ∀ k dst,
    runCallWith M (k + 2) st (some dst) .ccc ptrTy name [.ptr p, .ptr pa, .ptr pb] O =
      runCallWith M (k + 1) st (some dst) .ccc ptrTy old [.ptr p, .ptr pa, .ptr pb] O)

theorem user_matmul {f : Nat → Array UInt32 → Array UInt32 → Array UInt32} (h : f = matmul) (name : String) :
    ComputesProduct f name := by
  subst h
  refine ⟨fun n a b h => matmul_quiet h, fun word back old M hp => ?_⟩
  have hM := matmulPlaced_in hp
  exact ⟨fun R st hm n hn pa pb a b oa ob rest href hr => matmul_call R hM st hm hn oa ob href hr,
    fun O st p pa pb hp k dst => matmul_call_big hM st hp pa pb k dst⟩

end LeanNative.Loop.E3
