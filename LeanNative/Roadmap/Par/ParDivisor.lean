import LeanNative.Roadmap.Par.ParCheck
/-! # P1: a second unchanged program, `divisor_sum` of the benchmark

For the sum of squares clang finds a formula, so threads cannot help. This loop stays a loop.
Campaign file, not product code yet. -/
namespace ThreadRules
open LeanNative.IR LeanNative.IR.LNIR0 LeanNative.Semantics
open LeanNative.Replace (K Exp)

/-- The benchmark program as written. -/
def divisorSum (n : UInt64) : UInt64 :=
  n.toNat.fold (fun i _ acc => let d := i.toUInt64 + 1; if n % d == 0 then acc + d else acc) 0

/-- What one index adds: `d` if it divides `n`, else 0. -/
def divE : Exp :=
  let d : Exp := .bin .add .idx (.lit 1)
  .ite .eq (.bin .mod (.param 0) d) (.lit 0) d (.lit 0)

theorem divisorSum_eq : divisorSum = (seqK divE).denote := by
  funext n
  show Nat.fold n.toNat _ 0 = Nat.fold n.toNat _ 0
  congr 1
  funext i _ acc
  show (if n % (i.toUInt64 + 1) == 0 then acc + (i.toUInt64 + 1) else acc) =
    acc + (if (n % (i.toUInt64 + 1) == 0) = true then i.toUInt64 + 1 else 0)
  cases n % (i.toUInt64 + 1) == 0 <;> simp

theorem divisorSum_parallel {m m' : Module} {f W minN} (h : installPar m f divE W minN = some m')
    {env : VarEnv} {jps heap x n dst rest Q} (hc : Calm heap) (hx : env.lookup? x = some (LeanNative.Replace.word n))
    (hr : ∀ h', Calm h' → h'.cells.Perm heap.cells →
      OmniEval (progOf m') (env.bind dst (LeanNative.Replace.word (divisorSum n))) jps h' rest Q) :
    OmniEval (progOf m') env jps heap (.call dst i64 f [x] rest) Q :=
  (installPar_ok h).1 _ _ _ _ _ _ _ _ hc hx (by rw [divisorSum_eq] at hr; exact hr)

#eval [1, 2, 4, 8, 16].map fun W => (installPar (beforeE divE) "f" divE W 65536).isSome
#eval [1, 2, 6, 12, 28, 1000].map fun n => ((seqK divE).value [n], divisorSum n)
#print axioms divisorSum_parallel
end ThreadRules
