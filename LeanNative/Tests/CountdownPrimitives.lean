import LeanNative.Proofs.Countdown.Reconstruct
import LeanNative.Tests.CountdownSlots
import LeanNative.Tests.CountdownSourceProof
import LeanNative.Proofs.Countdown.Certificate

/-! A finite oracle witness for a shared first heap value. The private byte
at 8 stores its owner count. The byte at 32 belongs to the client. This is
a consistency witness for the assumptions, not the C runtime layout. -/
namespace LeanNative.Countdown.Primitives.Tests

open LeanNative.Backend.TargetIR LeanNative.Backend.LLVMAst
open LeanNative.Countdown.Ownership

private def limit : Nat := 2^63
private def zero : Store := fun _ => none
private def one := put zero 8 (some ⟨limit, 0⟩)
private def two := put one 8 (some ⟨limit, 1⟩)
private def mem (n : Nat) : ByteMem :=
  { cells := [(8, .init (BitVec.ofNat 8 n)), (32, .init 71)] }

private inductive Rep : Store → ByteMem → Prop where
  | empty : Rep zero (mem 0)
  | alias : Rep one (mem 1)
  | owned : Rep two (mem 2)

private def oracle : Oracle
  | "lean_native_rt_box", [.bits .i64 i], s => some ⟨some (.ptr (2*(show BitVec 64 from i)+1)), s⟩
  | "lean_native_rt_nat_dec_eq", [.ptr 8, .ptr 1], s => some ⟨some (.bits .i8 0), s⟩
  | "lean_native_rt_nat_sub", [.ptr 8, .ptr 3], s => some ⟨some (.ptr 0xffffffffffffffff), s⟩
  | "lean_native_rt_dec", [.ptr 8], s =>
    if s = mem 2 then some ⟨none, mem 1⟩ else some ⟨none, mem 0⟩
  | "lean_native_rt_uint64_of_nat", [.ptr p], s =>
    some ⟨some (.bits .i64 (if p = 8#64 then BitVec.ofNat 64 limit else p >>> 1)), s⟩
  | _, _, _ => none

private theorem validZero : Valid zero := by
  intro p c found
  cases found

private theorem aliasOwn : Own zero 8 limit one :=
  .heap (by unfold liveAddress; decide) (by unfold limit; decide) rfl

private theorem sharedOwn : Own one 8 limit two :=
  .heap (by unfold liveAddress; decide) (by unfold limit; decide) rfl

private theorem shape {h s p c} (r : Rep h s) (found : h p = some c) :
    p = 8#64 ∧ c.value = limit := by
  cases r <;> by_cases e : p = 8#64 <;>
    simp [two, one, put, zero, e] at found
  all_goals subst c; exact ⟨e, rfl⟩

private theorem heapShape {h s p n} (r : Rep h s) (own : Own one p n h)
    (big : 2^63 ≤ n) : p = 8#64 ∧ n = limit := by
  cases own with
  | immediate small => exact False.elim (Nat.not_lt_of_ge big small)
  | @heap p n k _ _ _ =>
    exact shape (p := p) (c := ⟨n,k⟩) r (by simp [put])

private theorem unpack (n : Nat) (small : n < 2^63) :
    BitVec.ofNat 64 (2*n+1) ≠ 8#64 ∧
    BitVec.ofNat 64 (2*n+1) >>> 1 = BitVec.ofNat 64 n := by
      have bound : 2*n+1 < 2^64 := by omega
      have ne : BitVec.ofNat 64 (2*n+1) ≠ 8#64 := by
        intro eq
        have h := congrArg BitVec.toNat eq
        simp [Nat.mod_eq_of_lt bound] at h
        omega
      have shift : BitVec.ofNat 64 (2*n+1) >>> 1 = BitVec.ofNat 64 n := by
        apply BitVec.eq_of_toNat_eq
        simp [Nat.mod_eq_of_lt bound, Nat.mod_eq_of_lt (show n < 2^64 by omega), Nat.shiftRight_eq_div_pow]
        omega
      exact ⟨ne, shift⟩

private def witness : Model one oracle where
  represents := Rep
  client := fun s => s.readAt 32 = some (.init 71)
  frameValid := own_valid validZero aliasOwn
  valid := by
    intro h s r
    have v := own_valid validZero aliasOwn
    cases r
    · exact ⟨validZero, rfl⟩
    · exact ⟨v, rfl⟩
    · exact ⟨own_valid v sharedOwn, rfl⟩
  unique := by
    intro h j s a b
    cases a <;> cases b <;> rfl
  box := by intros; rfl
  eqZero := by
    intro h s p n r own big
    obtain ⟨rfl, _⟩ := heapShape r own big
    rfl
  subOne := by
    intro h s p m r own big
    obtain ⟨rfl, eq⟩ := heapShape r own big
    have small : m < 2^63 := Nat.lt_of_succ_le (Nat.le_of_eq eq)
    have hm : m = 2^63-1 := by rw [← Nat.add_sub_cancel m 1, eq]; rfl
    subst m
    exact ⟨_, h, s, .immediate small, r, rfl⟩
  release := by
    intro h s p c r found
    obtain ⟨rfl, _⟩ := shape r found
    cases r with
    | empty => cases found
    | alias =>
      have eq : drop one 8#64 = zero := by
        funext a
        by_cases e : a = 8#64 <;> simp [drop, one, put, zero, e]
      rw [eq]
      exact ⟨_, .empty, rfl⟩
    | owned =>
      have eq : drop two 8#64 = one := by
        funext a
        by_cases e : a = 8#64 <;> simp [drop, two, one, put, zero, e]
      rw [eq]
      exact ⟨_, .alias, rfl⟩
  lowWord := by
    intro h s p n r own
    cases own with
    | @immediate n small =>
      obtain ⟨ne, shift⟩ := unpack n small
      let result := fun v : BitVec 64 => some (ExtResult.mk (some (.bits .i64 v)) s)
      refine congrArg result (show
        (if BitVec.ofNat 64 (2*n+1) = 8#64 then BitVec.ofNat 64 limit
         else BitVec.ofNat 64 (2*n+1) >>> 1) = BitVec.ofNat 64 n from ?_)
      split
      · contradiction
      · exact shift
    | @heap p n k _ _ _ =>
      obtain ⟨rfl, rfl⟩ := shape (p := p) (c := ⟨n,k⟩) r (by simp [put])
      rfl

/-- The primitive laws hold jointly for an actual shared input and its
immediate predecessor. The representation distinguishes the two owner counts. -/
theorem shared_witness :
    ∃ (frame : Store) (o : Oracle) (model : Model frame o) (h : Store) (s t : ByteMem),
      frame 8 = some ⟨2^63, 0⟩ ∧ h 8 = some ⟨2^63, 1⟩ ∧
      model.represents h s ∧ Own frame 8 (2^63) h ∧
      o "lean_native_rt_dec" [.ptr 8] s = some ⟨none, t⟩ ∧
      model.represents frame t ∧ Own frame 0xffffffffffffffff#64 (2^63-1) frame ∧
      s.readAt 32 = some (.init 71) ∧ t.readAt 32 = some (.init 71) := by
  exact ⟨one, oracle, witness, two, mem 2, mem 1, rfl, rfl, Rep.owned, sharedOwn,
    rfl, Rep.alias, .immediate (n := 2^63-1) (by decide), rfl, rfl⟩

-- A missing subtraction response falls outside the success laws.
theorem failed_subtraction :
    runCallWith (default : LLVMModule) 1 { mem := mem 2 } (some "pred") .ccc (.ptr 0)
        "lean_native_rt_nat_sub" [.ptr 8, .ptr 3] (fun _ _ _ => none) =
      .inl (.ub "unmodeled external call") := by decide +kernel

private def runtime : LLVMModule := { (default : LLVMModule) with externs := Runtime.required }
private def source : LeanNative.IR.LNIR0.Module := { moduleName := "test", decls := [] }

private theorem abi : Runtime.check source runtime = true := by decide +kernel

/-- Apply the generic primitive theorem to the concrete shared input. -/
theorem first_heap_calls :
    ∃ q next mid final s,
      runCallWith runtime 1 (bindReg {mem := mem 2} "u" (.ptr 3)) (some "q") .ccc (.ptr 0)
          "lean_native_rt_nat_sub" [.ptr 8, .ptr 3] oracle =
        .inr (bindReg (bindReg {mem := mid} "u" (.ptr 3)) "q" (.ptr q)) ∧
      Fresh two q (2^63-1) next ∧ Rep next mid ∧ final = drop next 8 ∧
      Rep final s ∧ Own one q (2^63-1) final ∧ Valid final ∧ s.readAt 32 = some (.init 71) := by
  obtain ⟨q, next, mid, final, s, _, sub, _, _, post⟩ :=
    step_calls witness abi 0 {mem := mem 2} ⟨"z", "eq", "u", "q", "word"⟩
      (m := 2^63-1) (h := two) Rep.owned sharedOwn (by decide)
  exact ⟨q, next, mid, final, s, sub, post⟩

-- Use the same module and oracle family. An allocator refusing just the
-- subtraction gives a different result from running out of evaluator fuel.
private def noSpace : Oracle := fun sym args s =>
  if sym == "lean_native_rt_nat_sub" then none else oracle sym args s

theorem allocation_refusal :
    let call := fun fuel => runCallWith runtime fuel { mem := mem 2 } (some "pred") .ccc (.ptr 0)
      "lean_native_rt_nat_sub" [.ptr 8, .ptr 3] noSpace
    call 0 = .inl .outOfFuel ∧ call 1 = .inl (.ub "unmodeled external call") := by
  decide +kernel

private def names : Names := ⟨"z", "eq", "u", "q", "word"⟩
private def initial : ExecState :=
  { mem := mem 2, regs := [("p", .ptr 8), ("seed", .bits .i64 17)] }

/-- Direct execution checks both instruction lists. The intermediate comparison
and branches are outside these tests. -/
theorem preambles :
    let run := execInstrsBy (handler runtime 1 oracle) initial
    run (zeroCalls "p" names) =
      .inr (bindReg (bindReg initial "z" (.ptr 1)) "eq" (.bits .i8 0)) ∧
    run (subCalls "p" names) =
      .inr (bindReg (bindReg (bindReg {initial with mem := mem 1} "u" (.ptr 3))
        "q" (.ptr 0xffffffffffffffff)) "word" (.bits .i64 0x7fffffffffffffff)) := by
  decide +kernel

theorem bad_operands :
    let run := execInstrsBy (handler runtime 1 oracle) initial
    let body := subCalls "p" names
    let reversed := LLVMInstr.call (some "q") (.ptr 0) "lean_native_rt_nat_sub"
      [(.ptr 0, .reg "u"), (.ptr 0, .reg "p")] .ccc none []
    let wrong := LLVMInstr.call none .void "lean_native_rt_dec" [(.ptr 0, .reg "q")] .ccc none []
    run (body.set 1 reversed) = .inl (.ub "unmodeled external call") ∧
    run (body.set 2 wrong) = .inl (.ub "unmodeled external call") := by
  decide +kernel

-- Stop after conversion, before the arithmetic and recursive call.
private def probe (flipEntry flipSecond : Bool) (fuel : Nat) : CalleeRes :=
  let entry := slowEntry "p" names "t"
  let second := nonzero names "z"
  let start := if flipEntry then
      {entry with term := .condBr (.reg "t") "b1" "b0"} else entry
  let next := if flipSecond then
      {second with term := .condBr (.reg "z") "b3" "b2"} else second
  let fn : LLVMFn := { (default : LLVMFn) with blocks :=
    [start, {label := "b0", term := .ret (some (.int .i64, .reg "seed"))}, next,
      {label := "b2", body := subCalls "p" names, term := .ret (some (.int .i64, .reg "word"))},
      {label := "b3", term := .unreachable}] }
  execBlockBy (handler runtime 1 oracle) fn fuel initial start

theorem branch_controls :
    probe false false 3 = .returned (some (.bits .i64 0x7fffffffffffffff)) (mem 1) ∧
    probe false false 2 = .outOfFuel ∧
    probe true false 3 = .returned (some (.bits .i64 17)) (mem 2) ∧
    probe false true 3 = .ub "unreachable" := by decide +kernel

open Continuation

private def plan : Plan :=
  { ptr := { name := "p", ty := .ptr 0 }, seed := { name := "seed", ty := .int .i64 }
    r := names, t := "t", z := "test", dst := "answer"
    chunks := [⟨.add, "sum", .reg "seed", .reg "word"⟩], result := .reg "sum" }

private def slow : LLVMFn :=
  { name := "count", retTy := .int .i64, params := [plan.ptr, plan.seed]
    blocks := [slowEntry "p" names "t",
      {label := "b0", body := [.call none .void "lean_native_rt_dec" [(.ptr 0, .reg "p")]],
       term := .ret (some (.int .i64, .reg "seed"))},
      nonzero names "test",
      {label := "b2", body := subCalls "p" names ++ plan.tail "count", term := plan.ret},
      {label := "b3", term := .unreachable}] }

private def addStep : WordExpr := .add .acc .pred
private def selected := Dispatch.dispatchFn slow "p" "seed" addStep
private def program : LLVMModule := { runtime with fns := [selected] }

private theorem matched : Bound plan slow selected program addStep := by
  constructor
  · have ok : (CountdownSlow.validate slow addStep).toOption = some () := by decide +kernel
    revert ok
    cases CountdownSlow.validate slow addStep <;> simp [Except.toOption]
  all_goals first | rfl | decide +kernel

/-- Cross the shared heap to immediate boundary without normalizing the long fold. -/
theorem shared_return (a : BitVec 64) :
    ∃ out, Rep one out ∧
      runCallWith program (2*limit+4) initial (some "ret") .ccc (.int .i64) "count"
        [.ptr 8, .bits .i64 a] oracle =
        .inr (bindReg {initial with mem := out} "ret"
          (.bits .i64 (Fold.countdown addStep limit a))) :=
  run_owned witness (src := source) (by decide +kernel) matched initial "ret" a 0
    (h := two) Rep.owned sharedOwn

private def original : LLVMModule :=
  { runtime with
    fns := [slow]
    triple := "x86_64-unknown-linux-gnu"
    dataLayout := "e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128" }

private def linked : LLVMModule := { original with fns := [selected] }

private theorem certified : certify source original linked "count" true addStep plan = true := by
  decide +kernel

theorem rejected :
    certify source original linked "count" true addStep {plan with dst := "stale"} = false ∧
    certify source original linked "count" true addStep {plan with result := .reg "seed"} = false ∧
    certify source original linked "count" true .acc plan = false ∧
    certify source original linked "count" false addStep plan = false ∧
    certify source original {linked with externs := []} "count" true addStep plan = false ∧
    certify source original original "count" true addStep plan = false ∧
    certify source original linked "other" true addStep plan = false := by decide +kernel

theorem shared_certified (a : UInt64) :
    ∃ out, Rep one out ∧
      runCallWith linked (2*limit+4) initial (some "ret") .ccc (.int .i64) "count"
        [.ptr 8, .bits .i64 a.toBitVec] oracle =
        .inr (bindReg {initial with mem := out} "ret"
          (.bits .i64 (srcFold (Bridge.wordStep addStep) limit a).toBitVec)) :=
  certified_call certified (f := srcFold (Bridge.wordStep addStep)) (fun _ _ => rfl)
    witness initial "ret" a 0 (h := two) Rep.owned sharedOwn

theorem no_call_fuel :
    runCallWith linked 0 initial (some "ret") .ccc (.int .i64) "count"
      [.ptr 8, .bits .i64 17] oracle = .inl .outOfFuel := by rfl

/-- A typed fixture for the same expression as the separately checked Lean
source theorem. This does not claim that lowering produced this fixture. -/
private def shifted : Plan :=
  { plan with
    chunks := [⟨.add, "sum", .reg "seed", .reg "word"⟩,
      ⟨.shl "m", "first", .reg "sum", .lit 3⟩,
      ⟨.shl "n", "second", .reg "first", .lit 2⟩,
      ⟨.xor, "last", .reg "seed", .reg "second"⟩]
    result := .reg "last" }

private def input : LLVMModule :=
  let b : LLVMBlock :=
    {label := "b2", body := subCalls "p" names ++ shifted.tail "count", term := shifted.ret}
  { original with fns := [{slow with blocks := slow.blocks.set 3 b}] }

private def output : LLVMModule :=
  (CountdownSplice.splice input "count" true SourceProof.Tests.candidate).1

private theorem shifted_ok :
    certify source input output "count" true SourceProof.Tests.candidate shifted = true := by
  decide +kernel

theorem shared_source (a : UInt64) :
    ∃ out, Rep one out ∧
      runCallWith output (2*limit+4) initial (some "ret") .ccc (.int .i64) "count"
        [.ptr 8, .bits .i64 a.toBitVec] oracle =
        .inr (bindReg {initial with mem := out} "ret"
          (.bits .i64 (SourceProof.Tests.countdown limit a).toBitVec)) :=
  certified_call shifted_ok SourceProof.Tests.verified witness initial "ret" a 0
    (h := two) Rep.owned sharedOwn

theorem unique_source (a : UInt64) :
    Slots.Runs output "count" SourceProof.Tests.countdown (2^63+1) a ∧
    Slots.Runs output "count" SourceProof.Tests.countdown (2^64+2) a :=
  ⟨Slots.arbitrary shifted_ok SourceProof.Tests.verified _ (by decide) a,
   Slots.arbitrary shifted_ok SourceProof.Tests.verified _ (by decide) a⟩

/-- Only the LNIR0 declaration environment changes. The accepted module
pair, claimed expression, plan and target stay fixed. -/
theorem source_collision :
    certify source original linked "count" true addStep plan = true ∧
    certify {source with externSigs := [("lean_native_rt_dec", [.obj], .unit)]}
      original linked "count" true addStep plan = false ∧
    certify {source with constReads := [("lean_native_rt_box", "void", "x")]}
      original linked "count" true addStep plan = false := by
  exact ⟨certified, by decide +kernel⟩

theorem bad_module :
    certify source {original with triple := "unsupported"} {linked with triple := "unsupported"}
      "count" true addStep plan = false ∧
    certify source {original with fns := [slow, slow]} {linked with fns := [selected, selected]}
      "count" true addStep plan = false ∧
    certify source original {linked with fns := [selected, slow]} "count" true addStep plan = false ∧
    certify source original linked "count" true addStep
      {plan with
        chunks := List.replicate (CountdownSlow.maxInstrs+1)
          ⟨.add, "sum", .reg "seed", .reg "word"⟩} = false := by decide +kernel

theorem short_call :
    runCallWith linked 1 initial (some "ret") .ccc (.int .i64) "count"
      [.ptr 8, .bits .i64 17] oracle = .inl .outOfFuel := by decide +kernel

theorem extracted :
    ∃ w, reconstruct source input output "count" true SourceProof.Tests.candidate = some w ∧
      certify source input output "count" true SourceProof.Tests.candidate w = true := by
  have found : (reconstruct source input output "count" true SourceProof.Tests.candidate).isSome =
      true := by decide +kernel
  obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp found
  exact ⟨w, hw, reconstruct_sound hw⟩

theorem stale :
    (reconstruct source input linked "count" true SourceProof.Tests.candidate).isSome = false ∧
    (reconstruct source original output "count" true SourceProof.Tests.candidate).isSome = false ∧
    (reconstruct source input output "count" true addStep).isSome = false := by decide +kernel

end LeanNative.Countdown.Primitives.Tests
#print axioms LeanNative.Countdown.Primitives.Tests.shared_witness
