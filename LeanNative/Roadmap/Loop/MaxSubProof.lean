import LeanNative.Roadmap.Loop.Reason
import LeanNative.Roadmap.Loop.MaxSubK
import LeanNative.Roadmap.Loop.MaxSubMath
import LeanNative.Roadmap.Loop.Witness

/-! # `maxsubK` computes the naive maximum, with the wrap-around of `Int64` -/

namespace LeanNative.Loop.MaxSub

open LeanNative.Backend.TargetIR LeanNative.Backend.LLVMAst LeanNative.Loop.Demo
open _root_.MaxSub (val val_eq onePass maxSubarray onePass_eq onePass_sharp)

/-! ## The payload -/

/-- The payload of `a`: slot `i` is the boxed 32-bit pattern of `a[i]`. -/
def slots32 (a : Array Int32) : ByteArray :=
  packW .i64 a.size fun i => box32 (val a i).toBitVec

@[simp] theorem size_slots32 (a : Array Int32) : (slots32 a).size = a.size * 8 := size_packW _ _ _

theorem rd_slots32 (a : Array Int32) {i : Nat} (h : i < a.size) :
    rd .i64 (slots32 a) i = box32 (val a i).toBitVec := rd_packW (by decide) _ h

/-- The payload determines the array. -/
theorem slots32_inj {a b : Array Int32} (h : slots32 a = slots32 b) : a = b := by
  have hs : a.size = b.size := by
    have := congrArg ByteArray.size h
    rw [size_slots32, size_slots32] at this; omega
  apply Array.ext hs
  intro i h1 h2
  have := box32_inj ((rd_slots32 a h1).symm.trans
    ((congrArg (rd .i64 · i) h).trans (rd_slots32 b h2)))
  have := Int32.toBitVec_inj.mp this
  rwa [val_eq h1, val_eq h2] at this

/-! ## One round -/

theorem truth_ofBool (b : Bool) : truth (BitVec.ofBool b) = b := by cases b <;> rfl

theorem smax_eq (x y : Int64) : (if truth (BitVec.ofBool (x.toBitVec.slt y.toBitVec)) then y.toBitVec
    else x.toBitVec) = (if x < y then y else x).toBitVec := by
  rw [truth_ofBool]
  by_cases h : x < y
  · rw [ite_eq_left h, ite_eq_left (Int64.lt_iff_toBitVec_slt.1 h)]
  · rw [ite_eq_right h, ite_eq_right fun h' => h (Int64.lt_iff_toBitVec_slt.2 h')]

def unbox : Exp .i64 := .conv true .i64 (.conv false .i32 (.bin .lshr (v64 9) (c64 1)))
def scan2 : Stmt := block [set 4 (smax (c64 0) (v64 4 + v64 5)), set 3 (smax (v64 3) (v64 4))]

theorem unbox_eval (env : Env) {v : Int32} (h : env.get (.i64, 9) = box32 v.toBitVec) :
    unbox.eval env = v.toInt64.toBitVec := by
  have e : ∀ x : Exp .i64, (Exp.conv true .i64 (.conv false .i32 x)).eval env =
    ((x.eval env).setWidth 32).signExtend 64 := fun _ => rfl
  have e' : (Exp.bin .lshr (v64 9) (c64 1)).eval env =
    (show BitVec 64 from env.get (.i64, 9)) >>> 1 := rfl
  rw [unbox, e, e', h, Int32.toBitVec_toInt64]
  exact congrArg (BitVec.signExtend 64) (unbox_box _)

theorem scan2_exec (inp : Nat → ByteArray) (t : St) {x s b : Int64}
    (h5 : t.vars.get (.i64, 5) = x.toBitVec) (h4 : t.vars.get (.i64, 4) = s.toBitVec)
    (h3 : t.vars.get (.i64, 3) = b.toBitVec) :
    let s' := if 0 < s + x then s + x else 0
    (scan2.exec inp t).ok = t.ok ∧ (scan2.exec inp t).vars.get (.i64, 4) = s'.toBitVec ∧
      (scan2.exec inp t).vars.get (.i64, 3) = (if b < s' then s' else b).toBitVec := by
  obtain ⟨h1, h2, _⟩ := exec_straight inp scan2 (by decide) t
  intro s'
  refine ⟨h2, ?_⟩
  rw [h1]
  generalize t.vars.get = r at h5 h4 h3 ⊢
  let f : BitVec 64 → BitVec 64 → BitVec 64 := fun a b =>
    if truth (BitVec.ofBool (a.slt b)) then b else a
  have e4 : scan2.regs r (.i64, 4) = f 0#64 (r (.i64, 4) + r (.i64, 5)) := rfl
  have e3 : scan2.regs r (.i64, 3) = f (r (.i64, 3)) (f 0#64 (r (.i64, 4) + r (.i64, 5))) := rfl
  have hu : f 0#64 (r (.i64, 4) + r (.i64, 5)) = s'.toBitVec := by
    rw [h4, h5]
    exact (congrArg (f 0#64) Int64.toBitVec_add.symm).trans (smax_eq 0 (s + x))
  refine ⟨e4.trans hu, e3.trans ?_⟩
  rw [hu, h3]
  exact smax_eq b s'

theorem scan_exec (inp : Nat → ByteArray) (t : St) {v : Int32} {s b : Int64}
    (h9 : t.vars.get (.i64, 9) = box32 v.toBitVec) (h4 : t.vars.get (.i64, 4) = s.toBitVec)
    (h3 : t.vars.get (.i64, 3) = b.toBitVec) :
    let s' := if 0 < s + v.toInt64 then s + v.toInt64 else 0
    (scan.exec inp t).ok = t.ok ∧ (scan.exec inp t).vars.get (.i64, 4) = s'.toBitVec ∧
      (scan.exec inp t).vars.get (.i64, 3) = (if b < s' then s' else b).toBitVec := by
  have e : scan.exec inp t = scan2.exec inp (t.setVar (.i64, 5) (unbox.eval t.vars)) := rfl
  rw [e]
  exact scan2_exec inp (t.setVar (.i64, 5) (unbox.eval t.vars))
    ((setVar_same t (.i64, 5) _).trans (unbox_eval _ h9))
    ((setVar_ne t _ (by simp)).trans h4) ((setVar_ne t _ (by simp)).trans h3)

/-! ## The pass -/

theorem loop_ok {inp : Nat → ByteArray} {s : St} {a : Array Int32} (hN : a.size < 2 ^ 60)
    (hin : inp 0 = slots32 a) (ok : s.ok = true) (h1 : (s.vars.get (.i64, 1)).toNat = a.size)
    (h3 : s.vars.get (.i64, 3) = 0#64) (h4 : s.vars.get (.i64, 4) = 0#64) :
    let t := (Stmt.for_ 2 (c64 0) (v64 1) (c64 1) step).exec inp s
    t.ok = true ∧ t.vars.get (.i64, 3) = (onePass a).toBitVec := by
  have key := for_rule (inp := inp) (x := 2) (lo := c64 0) (step := c64 1) (body := step) (s := s)
    (fun k t => t.vars.get (.i64, 4) = (_root_.MaxSub.scan a k).1.toBitVec ∧
      t.vars.get (.i64, 3) = (_root_.MaxSub.scan a k).2.toBitVec)
    (.lit 0 (by omega)) (.var h1) (.lit 1 (by omega)) (by omega) (by omega) ok
    (fun k t b h => ⟨(setVar_ne t b (by simp)).trans h.1, (setVar_ne t b (by simp)).trans h.2⟩)
    ⟨h4, h3⟩ ?_
  · rw [trip_one] at key; exact ⟨key.1, key.2.2⟩
  · intro k t hk ⟨P4, P3⟩ ht _ h2
    rw [Nat.zero_add, Nat.mul_one] at hk h2
    have hz : (inp 0).size = a.size * 8 := by rw [hin, size_slots32]
    let t1 := t.setVar (.i64, 9) (rd .i64 (inp 0) k)
    have ld : (Stmt.load .i64 9 (.inp 0) (.bin .shl (v64 2) (c64 3))).exec inp t = t1 :=
      exec_load (w := .i64) (i := k) ((EvN.var h2).shl (k := 3) (by omega) (by omega))
        (show k * 8 + 8 ≤ (inp 0).size by omega)
    have ex : step.exec inp t = scan.exec inp t1 := congrArg (scan.exec inp) ld
    obtain ⟨r1, r2, r3⟩ := scan_exec inp t1 (v := val a k) (s := (_root_.MaxSub.scan a k).1)
      (b := (_root_.MaxSub.scan a k).2)
      ((setVar_same t (.i64, 9) _).trans (by rw [hin, rd_slots32 a hk]))
      ((setVar_ne t _ (by simp)).trans P4) ((setVar_ne t _ (by simp)).trans P3)
    rw [ex]
    exact ⟨r1.trans ht, r2, r3⟩

/-! ## The program -/

theorem run_eq (xs : List Arg) : maxsubK.run xs =
    (Stmt.for_ 2 (c64 0) (v64 1) (c64 1) step).exec (inputBuf xs)
      ((set 1 (.bin .lshr (v64 0) (c64 3))).exec (inputBuf xs) (maxsubK.start xs)) := rfl

theorem denote_eq (xs : List Arg) :
    maxsubK.denote xs = .word .i64 ((maxsubK.run xs).vars.get (.i64, 3)) := rfl

theorem inBounds_eq (k : K) (xs : List Arg) : k.inBounds xs = (k.run xs).ok := rfl

theorem used_eq (xs : List Arg) : maxsubK.used xs = (maxsubK.start xs).used :=
  exec_used (inputBuf xs) maxsubK.body (by decide) (maxsubK.start xs)

theorem start_ok (b : ByteArray) (hb : b.size < 2 ^ 63) : (maxsubK.start [.bytes b]).ok = true ∧
    ((maxsubK.start [.bytes b]).vars.get (.i64, 0)).toNat = b.size ∧
    (maxsubK.start [.bytes b]).vars.get (.i64, 3) = 0#64 ∧
    (maxsubK.start [.bytes b]).vars.get (.i64, 4) = 0#64 ∧
    (maxsubK.start [.bytes b]).used = 0 := by
  have v0 : (BitVec.ofNat 64 b.size).toNat = b.size := by
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  exact ⟨rfl, v0, rfl, rfl, rfl⟩

/-- For every array whose payload fits a pointer, `maxsubK` is the one-pass scan in `Int64`. -/
theorem maxsub_onePass (a : Array Int32) (hN : a.size < 2 ^ 60) :
    maxsubK.inBounds [.bytes (slots32 a)] = true ∧
      maxsubK.denote [.bytes (slots32 a)] = .word .i64 (onePass a).toBitVec := by
  obtain ⟨ok, h0, h3, h4, _⟩ := start_ok (slots32 a) (by rw [size_slots32]; omega)
  rw [inBounds_eq, denote_eq, run_eq]
  have hin : inputBuf [.bytes (slots32 a)] 0 = slots32 a := rfl
  generalize maxsubK.start [.bytes (slots32 a)] = s at *
  generalize inputBuf [.bytes (slots32 a)] = inp at *
  let s1 := s.setVar (.i64, 1) ((Exp.bin .lshr (v64 0) (c64 3)).eval s.vars)
  have e : (set 1 (.bin .lshr (v64 0) (c64 3))).exec inp s = s1 := rfl
  have h1 : (s1.vars.get (.i64, 1)).toNat = a.size :=
    (congrArg _ (setVar_same s (.i64, 1) _)).trans
      (((EvN.var h0).lshr (k := 3) (by omega)).trans (by rw [size_slots32]; omega))
  obtain ⟨r1, r2⟩ := loop_ok (inp := inp) (s := s1) hN hin ok h1
    ((setVar_ne s _ (by simp)).trans h3) ((setVar_ne s _ (by simp)).trans h4)
  rw [e]
  exact ⟨r1, congrArg (Res.word .i64) r2⟩

/-- **Task 2.** For every array of at most `2 ^ 32` elements, `maxsubK` returns the answer of the
unchanged naive program. -/
theorem maxsub_denote (a : Array Int32) (hN : a.size ≤ 2 ^ 32) :
    maxsubK.inBounds [.bytes (slots32 a)] = true ∧
      maxsubK.denote [.bytes (slots32 a)] = .word .i64 (maxSubarray a).toBitVec := by
  rw [← onePass_eq a hN]; exact maxsub_onePass a (by omega)

/-- The bound is the widest one: with `2 ^ 32 + 1` elements the naive program can wrap around to a
positive sum that no one-pass scan sees. -/
theorem maxsub_sharp : ∃ a : Array Int32, a.size = 2 ^ 32 + 1 ∧
    maxsubK.inBounds [.bytes (slots32 a)] = true ∧
      maxsubK.denote [.bytes (slots32 a)] ≠ .word .i64 (maxSubarray a).toBitVec := by
  obtain ⟨a, hs, h⟩ := onePass_sharp
  obtain ⟨h1, h2⟩ := maxsub_onePass a (by omega)
  refine ⟨a, hs, h1, fun e => h (Int64.toBitVec_inj.1 ?_)⟩
  rw [h2] at e
  injection e

theorem maxsubK_check : maxsubK.check = true := by decide

/-- **The machine version.** In every module that contains `lower maxsubK`, from every well-formed
state where the payload of `a` lies at `p`, the call returns the naive answer for all large fuels.
The live blocks are the same as before and keep their bytes. -/
theorem maxsub_machine (A : Allocator) (M : LLVMModule) (hM : Hosts M maxsubK) (st : ExecState)
    (hm : WF st.mem) (a : Array Int32) (hN : a.size ≤ 2 ^ 32) (p : BitVec 64)
    (hb : Borrowed st.mem p (slots32 a)) (hr : A.Room 0 st.mem) :
    ∃ F m', (Keeps (fun _ => True) st.mem m' ∧ m'.allocs = st.mem.allocs) ∧ ∀ f, F ≤ f → ∀ dst,
      runCallWith M f st (some dst) .ccc (.int .i64) "k1_max_subarray"
          [.ptr p, .bits .i64 (BitVec.ofNat 64 (slots32 a).size)] A.oracle =
        .inr (bindReg { st with mem := m' } dst (.bits .i64 (maxSubarray a).toBitVec)) := by
  have h := maxsub_denote a hN
  have hu : maxsubK.used [.bytes (slots32 a)] = 0 := by
    rw [used_eq]; exact (start_ok _ (by rw [size_slots32]; omega)).2.2.2.2
  obtain ⟨F, v, m', h1, run⟩ := lower_correct A maxsubK M maxsubK_check hM st hm
    (.bytes (slots32 a) p hb .nil) h.1 (hu ▸ hr)
  rw [h.2] at h1
  obtain ⟨k0, rfl, k1⟩ := h1
  exact ⟨F, m', ⟨k0, k1⟩, run⟩

/-! ## The premises hold on a concrete input -/

def five : Array Int32 := #[3, -4, 5, -1, 2]

/-- A read-only block at 4096 with the payload of `five`. -/
def fiveMem : ByteMem :=
  { cells := (List.range 40).map fun i => (4096 + i, .init (getB (slots32 five) i).toBitVec)
    allocs := [⟨4096, 40, 8, false⟩]
    nextAlloc := 4136 }

theorem fiveMem_wf : WF fiveMem :=
  ⟨fun k h => by
    obtain rfl := List.mem_singleton.mp h
    exact ⟨by decide, by decide, by decide⟩, List.pairwise_singleton _ _⟩

theorem fiveMem_borrowed : Borrowed fiveMem 4096 (slots32 five) :=
  ⟨by decide +kernel, fun _ => ⟨_, List.mem_singleton.mpr rfl, by decide, by decide +kernel⟩,
    show ∀ i, i < 40 → fiveMem.readByte (4096 + i) = .init (getB (slots32 five) i).toBitVec by
      decide +kernel⟩

/-- Every premise of `maxsub_machine` is discharged; the answer is `5 - 1 + 2 = 6`. -/
theorem maxsub_machine_five : ∃ (F : Nat) (m' : ByteMem), ∀ f, F ≤ f → ∀ dst,
    runCallWith (lowerModule maxsubK) f { mem := fiveMem } (some dst) .ccc (.int .i64)
        "k1_max_subarray" [.ptr 4096, .bits .i64 40] bump.oracle =
      .inr (bindReg { mem := m' } dst (.bits .i64 6#64)) := by
  have hv : (maxSubarray five).toBitVec = 6#64 := by
    rw [← onePass_eq five (by decide)]; decide +kernel
  obtain ⟨F, m', _, run⟩ := maxsub_machine bump (lowerModule maxsubK)
    (lowerModule_hosts maxsubK_check) { mem := fiveMem } fiveMem_wf five (by decide) 4096
    fiveMem_borrowed
    ⟨fun k h => by obtain rfl := List.mem_singleton.mp h; decide, by decide⟩
  exact ⟨F, m', hv ▸ run⟩

#print axioms slots32_inj
#print axioms maxsub_onePass
#print axioms maxsub_denote
#print axioms maxsub_sharp
#print axioms maxsub_machine
#print axioms maxsub_machine_five

end LeanNative.Loop.MaxSub
