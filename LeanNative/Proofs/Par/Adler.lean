import LeanNative.Proofs.Par.LL.Check
import LeanNative.Proofs.Par.Fold.Source

/-! # Adler-32 as an example

The general theorems at one definition. Production does not use this file and has no data about Adler-32. -/

namespace ThreadRules
open LeanNative.IR LeanNative.IR.LNIR0 LeanNative.Semantics
open LeanNative.Replace (word)

/-- The program as written (`verification/par-bytes/adler.lean`). -/
def adler32 (data : ByteArray) : UInt32 :=
  let (a, b) := data.foldl (init := ((1 : UInt32), (0 : UInt32))) fun (a, b) x =>
    let a := (a + x.toUInt32) % 65521
    (a, (b + a) % 65521)
  (b <<< 16) ||| a

/-- What `foldTerm?` reads from it (`Tests/ParCheckTests`). -/
def adlerF : Fold :=
  let a : S := .bin .w32 .mod (.bin .w32 .add (.comp 0) (.cast .w32 .byte)) (.lit .w32 65521)
  { widths := [.w32, .w32], steps := [a, .bin .w32 .mod (.bin .w32 .add (.comp 1) a) (.lit .w32 65521)], seeds := [1, 0],
    m := 65521, finish := .bin .w32 .or (.bin .w32 .shl (.comp 1) (.lit .w32 16)) (.comp 0) }

/-- The accepted law: `b` after a chunk takes `L` times the `a` before it. -/
theorem adler_law (L r0 r1 a b : Nat) :
    adlerF.joinV [a, b] [r0, r1] L = [(a + r0) % 65521, (b + r1 + L * a) % 65521] := by
  have h : adlerF.nil = [[0, 0], [1, 0]] := by decide +kernel
  simp [Fold.joinV, Fold.N, h, sg, show adlerF.dim = 2 from rfl, show adlerF.m = 65521 from rfl, List.range_succ]

theorem adler_eq (d : ByteArray) :
    (adler32 d).toNat = adlerF.finish.val ((d.data.toList.map (·.toNat)).foldl adlerF.stepV adlerF.seeds) 0 := by
  have run : ∀ (l : List UInt8) (a b : UInt32),
      (l.map (·.toNat)).foldl adlerF.stepV [a.toNat, b.toNat] =
        (fun p : UInt32 × UInt32 => [p.1.toNat, p.2.toNat]) (l.foldl (fun (a, b) x =>
          let a := (a + x.toUInt32) % 65521; (a, (b + a) % 65521)) (a, b)) := by
    intro l; induction l with
    | nil => intro a b; rfl
    | cons x l ih =>
      intro a b
      rw [List.map_cons, List.foldl_cons, List.foldl_cons, ← ih]
      congr 1
      simp [Fold.stepV, adlerF, S.val, WOp.val, W.card, W.bits]
  have := run d.data.toList 1 0
  rw [show adlerF.seeds = [UInt32.toNat 1, UInt32.toNat 0] from rfl, this]
  unfold adler32
  rw [foldl_list]
  simp [adlerF, S.val, WOp.val, W.card, W.bits]

/-- In an accepted module every call of the function returns `adler32` of the array, for every number of workers. -/
theorem adler_parallel {A : Arrays} {m m' : Module} {f W minN} (hi : installPar m f (.fold adlerF) W minN = some m')
    {env : VarEnv} {jps heap x a d dst rest Q} (hc : Calm heap) (hx : env.lookup? x = some (.ptr a))
    (hl : heap.isLive a = true) (hd : A.data a = some d) (hs : d.size < 2 ^ 64)
    (hr : ∀ h', Calm h' → h'.cells.Perm heap.cells →
      OmniEval (progOf A m') (env.bind dst (.word .i32 ((adler32 d).toUInt64.toBitVec))) jps h' rest Q) :
    OmniEval (progOf A m') env jps heap (.call dst i32 f [x] rest) Q := by
  have hp : (Plan.fold adlerF).ok = true := by decide +kernel
  have v := fold_value hp hs
  rw [← adler_eq] at v
  refine (installPar_ok hi).1 A _ _ _ _ _ _ _ _ _ _ _ hc (.fold _ hl hd hs) hx fun h' c p => ?_
  have : (Plan.fold adlerF).value (UInt64.ofNat d.size) [.bytes d] = .word .i32 ((adler32 d).toUInt64.toBitVec) := by
    show Val.word .i32 (ScalarTy.i32.clamp (UInt64.toBitVec _)) = _
    have e := UInt64.toNat_inj.mp (v.trans (UInt32.toNat_toUInt64 _).symm)
    rw [e]
    congr 1
    refine BitVec.eq_of_toNat_eq ?_
    refine (BitVec.toNat_and ..).trans ((Nat.and_two_pow_sub_one_eq_mod _ 32).trans ?_)
    exact Nat.mod_eq_of_lt (by have := (adler32 d).toNat_lt; simpa using this)
  rw [this]; exact hr h' c p

open LL LeanNative.Backend.TargetIR LeanNative.Backend.LLVMAst in
/-- The same for the finished LLVM module that `threadsOk` accepted, under the premises `Runtime` and `Threads`. -/
theorem adler_module {m : Module} {ll : LLVMModule} {f : String} {W minN : Nat}
    (h : threadsOk m ll f (.fold adlerF) W minN = true) {O : Oracle} (R : Runtime O)
    {gl : List (GlobalSym × BitVec 64)} {a : BitVec 64} (ha : gl.lookup (startName f) = some a)
    (T : Threads O R.Room rtNames ll gl (startName f) a)
    {μ : ByteMem} {a' : Nat} {d : ByteArray} (hd : Arr μ a' d) (hm : LL.Heap μ) (hr : R.Room ((2 + T.cost) * W) μ) :
    ∃ μ', μ'.allocs = μ.allocs ∧ LL.Keeps (fun _ => True) μ μ' ∧
      Gives ll O gl (.int .i32) f [.ptr (BitVec.ofNat 64 a')] μ (.bits .i32 (adler32 d).toBitVec) μ' := by
  have t := threads_ok_fold h R ha T hd hm hr
  rw [← adler_eq] at t
  have e : BitVec.ofNat 32 (adler32 d).toNat = (adler32 d).toBitVec := BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (adler32 d).toNat_lt)
  exact e ▸ t

end ThreadRules
