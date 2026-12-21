import LeanNative.Admission.Contract
import LeanNative.Roadmap.IR06Adler32

namespace LeanNative.Admission

/-- `(b + a + t) % m = (b + (a + t) % m) % m` for `m = 65521`.
The contract fold uses the left shape; `IR06.step` uses the right. -/
private theorem client_b_mod (a b t : Nat) :
    (b + a + t) % 65521 = (b + (a + t) % 65521) % 65521 := by
  rw [Nat.add_assoc]
  have h : (b + (a + t) % 65521) % 65521
      = (b % 65521 + ((a + t) % 65521) % 65521) % 65521 := Nat.add_mod b ((a + t) % 65521) 65521
  rw [Nat.mod_mod] at h
  rw [← Nat.add_mod] at h
  exact h.symm

/-- The contract fold reduces `b` in one modulus. `IR06.step` reduces the new `a` first. -/
private theorem clientStep_eq_ir06 (a b : Nat) (x : UInt8) :
    ((a + x.toNat) % 65521, (b + a + x.toNat) % 65521) = IR06.step (a, b) x := by
  unfold IR06.step IR06.MOD
  exact Prod.ext rfl (client_b_mod a b x.toNat)

private theorem foldl_client_eq_step (bs : List UInt8) (a b : Nat) :
    bs.foldl (fun (a, b) x => ((a + x.toNat) % 65521, (b + a + x.toNat) % 65521)) (a, b)
      = bs.foldl IR06.step (a, b) := by
  induction bs generalizing a b with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.foldl]
    rw [← clientStep_eq_ir06 a b x]
    exact ih ((a + x.toNat) % 65521) ((b + a + x.toNat) % 65521)

/-- The contract client agrees with IR-06's sequential reference.
Both sides pack with `UInt32.ofNat`, so agreement of the folds is enough. -/
theorem adler32Client_eq_ir06_adler32Ref (bs : List UInt8) :
    adler32Client bs = (IR06.adler32Ref bs).toUInt64 := by
  unfold adler32Client IR06.adler32Ref
  rw [foldl_client_eq_step]

/-- The contract client agrees with IR-06's summarized chunk, via `finalize_summarize_eq_ref`. -/
theorem adler32Client_eq_ir06_summarize (bs : List UInt8) :
    adler32Client bs = (IR06.finalize (IR06.summarize bs)).toUInt64 := by
  rw [IR06.finalize_summarize_eq_ref, adler32Client_eq_ir06_adler32Ref]

/-- The contract client agrees with IR-06's chunked composition for any split. -/
theorem adler32Client_eq_ir06_join (xs ys : List UInt8) :
    adler32Client (xs ++ ys) =
      (IR06.finalize (IR06.join (IR06.summarize xs) (IR06.summarize ys))).toUInt64 := by
  rw [IR06.finalize_join_eq_ref, adler32Client_eq_ir06_adler32Ref]

end LeanNative.Admission
