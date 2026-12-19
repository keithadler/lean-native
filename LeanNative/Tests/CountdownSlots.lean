import LeanNative.Proofs.Countdown.Certificate

/-!
A consistency model with two reusable addresses and an empty reference
frame. The natural-number fields of ByteMem encode abstract payloads.
This is not a representation theorem for a C allocator.
-/
namespace LeanNative.Countdown.Primitives.Slots

open LeanNative.Backend.TargetIR LeanNative.Backend.LLVMAst
open LeanNative.Countdown.Ownership

private def empty : Store := fun _ => none
private def slot (p : Ptr) : Prop := p = 8 ∨ p = 16
private def other (p : Ptr) : Ptr := if p = 8 then 16 else 8

private def fits (h : Store) : Prop :=
  ∀ p c, h p = some c → slot p ∧ c.extra = 0 ∧ 2^63 ≤ c.value

private def pack : Option Cell → Nat
  | none => 0
  | some c => c.value + 1

private def unpack : Nat → Option Cell
  | 0 => none
  | n+1 => some ⟨n, 0⟩

private def encode (h : Store) : ByteMem :=
  { nextAlloc := pack (h 8), cells := [(32, .init 71), (pack (h 16), .init 0)] }

private def decode (m : ByteMem) : Store := fun p =>
  if p = 8 then unpack m.nextAlloc
  else if p = 16 then unpack (m.cells[1]?.map Prod.fst |>.getD 0)
  else none

private theorem inverse {h : Store} (ok : fits h) : decode (encode h) = h := by
  have inv (p : Ptr) : unpack (pack (h p)) = h p := by
    cases e : h p with
    | none => rfl
    | some c =>
      have z := (ok p c e).2.1
      simp [pack, unpack, ← z]
  funext p
  by_cases a : p = 8
  · subst p; exact inv 8
  by_cases b : p = 16
  · subst p; exact inv 16
  simp only [decode, a, b, ↓reduceIte]
  cases e : h p with
  | none => rfl
  | some c => exact False.elim ((ok p c e).1.elim a b)

private def Rep (h : Store) (m : ByteMem) : Prop := fits h ∧ m = encode h

private theorem read {h m} (r : Rep h m) : decode m = h := r.2.symm ▸ inverse r.1

private theorem address {p} (s : slot p) : liveAddress p := by
  rcases s with rfl | rfl <;> unfold liveAddress <;> decide

private theorem inserted {h : Store} {p n} (ok : fits h) (s : slot p) (b : 2^63 ≤ n) :
    fits (put h p (some ⟨n, 0⟩)) := by
  intro q c found
  by_cases e : q = p
  · subst q; simp [put] at found; subst c; exact ⟨s, rfl, b⟩
  exact ok q c (by simpa [put, e] using found)

private def sub (p : Ptr) (m : ByteMem) : Option ExtResult := do
  let c ← decode m p
  let n := c.value - 1
  if n < 2^63 then return ⟨some (.ptr (BitVec.ofNat 64 (2*n+1))), m⟩
  let q := other p
  return ⟨some (.ptr q), encode (put (decode m) q (some ⟨n, 0⟩))⟩

private def oracle : Oracle
  | "lean_native_rt_box", [.bits .i64 i], m => some ⟨some (.ptr (2*(show BitVec 64 from i)+1)), m⟩
  | "lean_native_rt_nat_dec_eq", [.ptr _, .ptr 1], m => some ⟨some (.bits .i8 0), m⟩
  | "lean_native_rt_nat_sub", [.ptr p, .ptr 3], m => sub p m
  | "lean_native_rt_dec", [.ptr p], m => some ⟨none, encode (drop (decode m) p)⟩
  | "lean_native_rt_uint64_of_nat", [.ptr p], m =>
    let v := if p.getLsbD 0 then p >>> 1 else BitVec.ofNat 64 (((decode m p).map Cell.value).getD 0)
    some ⟨some (.bits .i64 v), m⟩
  | _, _, _ => none

private def model : Model empty oracle where
  represents := Rep
  client m := m.readAt 32 = some (.init 71)
  frameValid := by intro p c h; contradiction
  valid := by
    intro h m r
    constructor
    · intro p c found
      have s := r.1 p c found
      exact ⟨address s.1, s.2.2⟩
    · rw [r.2]; rfl
  unique := by intro h h' m r r'; exact (read r).symm.trans (read r')
  box := by intros; rfl
  eqZero := by intros; rfl
  subOne := by
    intro h mem p m r own big
    cases own with
    | immediate small => omega
    | @heap p _ k addr large cell =>
      have s := (r.1 p ⟨m+1,k⟩ (by simp [put])).1
      change ∃ q next mem', Fresh _ q m next ∧ Rep next mem' ∧ sub p mem = _
      by_cases small : m < 2^63
      · refine ⟨_, _, _, .immediate small, r, ?_⟩
        simp [sub, read r, put, small]
      · have so : slot (other p) := by
          rcases s with rfl | rfl <;> simp [other, slot]
        have ne : other p ≠ p := by
          rcases s with rfl | rfl <;> decide
        have b := Nat.le_of_not_lt small
        refine ⟨other p, _, _, .heap (address so) b (by simp [put, ne, empty]),
          ⟨inserted r.1 so b, rfl⟩, ?_⟩
        simp [sub, read r, put, small]
  release := by
    intro h m p c r found
    refine ⟨encode (drop h p), ⟨?_, rfl⟩, ?_⟩
    · have z := (r.1 p c found).2.1
      intro q d hd
      cases c with | mk n k =>
        change k = 0 at z
        subst k
        simp only [drop, found] at hd
        by_cases e : q = p
        · simp [put, e] at hd
        exact r.1 q d (by simpa [put, e] using hd)
    · change some (ExtResult.mk none (encode (drop (decode m) p))) = _
      rw [read r]
  lowWord := by
    intro h mem p n r own
    change some (ExtResult.mk (some (.bits .i64
      (if p.getLsbD 0 then p >>> 1 else BitVec.ofNat 64 (((decode mem p).map Cell.value).getD 0)))) mem) = _
    cases own with
    | immediate small =>
      have odd : (BitVec.ofNat 64 (2*n+1)).getLsbD 0 = true := by
        rw [BitVec.getLsbD_ofNat]; simp [Nat.testBit_zero]
      have shift : BitVec.ofNat 64 (2*n+1) >>> 1 = BitVec.ofNat 64 n := by
        apply BitVec.eq_of_toNat_eq
        simp [Nat.mod_eq_of_lt (show 2*n+1 < 2^64 by omega),
          Nat.mod_eq_of_lt (show n < 2^64 by omega), Nat.shiftRight_eq_div_pow]
        omega
      simp [odd, shift]
    | heap addr _ _ => rw [addr.2]; simp [read r, put]

open Continuation

def Runs (out : LLVMModule) (sym : GlobalSym) (f : Nat → UInt64 → UInt64)
    (n : Nat) (a : UInt64) : Prop :=
    let caller : ExecState := {mem := encode (put empty 8 (some ⟨n, 0⟩))}
    runCallWith out (2*n+4) caller (some "ret") .ccc (.int .i64) sym
      [.ptr 8, .bits .i64 a.toBitVec] oracle =
      .inr (bindReg {caller with mem := encode empty} "ret" (.bits .i64 (f n a).toBitVec))

/-- Two slots suffice for any finite input in this abstract model. Only
the converted word is truncated. The caller regains exactly the empty encoding. -/
theorem arbitrary {src : LeanNative.IR.LNIR0.Module} {orig out : LLVMModule}
    {sym : GlobalSym} {eligible : Bool} {step : WordExpr} {w : Plan}
    {f : Nat → UInt64 → UInt64} (ok : certify src orig out sym eligible step w = true)
    (source : ∀ n a, f n a = srcFold (Bridge.wordStep step) n a)
    (n : Nat) (big : 2^63 ≤ n) (a : UInt64) :
    Runs out sym f n a := by
  unfold Runs
  intro caller
  have fit : fits empty := by intro p c h; contradiction
  have r : Rep (put empty 8 (some ⟨n, 0⟩)) caller.mem :=
    ⟨inserted fit (.inl rfl) big, rfl⟩
  have own : Own empty 8 n (put empty 8 (some ⟨n, 0⟩)) :=
    .heap (address (.inl rfl)) big rfl
  obtain ⟨mem, final, run⟩ :=
    certified_call ok source model caller "ret" a 0 (h := _) r own
  change Rep empty mem at final
  rw [final.2] at run
  exact run

theorem transitions :
    let h := put empty 8 (some ⟨2^64+2, 0⟩)
    let pair := put h 16 (some ⟨2^64+1, 0⟩)
    let next := drop pair 8
    oracle "lean_native_rt_nat_sub" [.ptr 8, .ptr 3] (encode h) =
      some ⟨some (.ptr 16), encode pair⟩ ∧
    oracle "lean_native_rt_dec" [.ptr 8] (encode pair) = some ⟨none, encode next⟩ ∧
    oracle "lean_native_rt_uint64_of_nat" [.ptr 16] (encode next) =
      some ⟨some (.bits .i64 1), encode next⟩ ∧
    decode (encode next) 16 = some ⟨2^64+1, 0⟩ ∧
    oracle "lean_native_rt_nat_sub" [.ptr 16, .ptr 3] (encode next) =
      some ⟨some (.ptr 8), encode (put next 8 (some ⟨2^64, 0⟩))⟩ := by decide +kernel

end LeanNative.Countdown.Primitives.Slots
