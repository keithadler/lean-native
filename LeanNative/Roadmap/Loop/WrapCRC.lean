import LeanNative.Roadmap.Loop.WrapWalsh
import LeanNative.Driver.CrcTail

namespace LeanNative.Loop
open Backend.TargetIR Backend.LLVMAst
open LoopABI (Ptr Object)
open CrcFold (tailKernel crcSource)

def crcGuard (b : ByteArray) := b.size < 2^63 ∧ 256 ≤ b.size

theorem crc_wraps (name old : String) (o : Bool) : (crcDesc name old o).Wraps tailKernel :=
  ⟨rfl,rfl,by decide +kernel,_,rfl⟩

theorem crc_hit (name old : String) (o : Bool) {b : ByteArray} (h : b.size < 2^64) :
    (crcDesc name old o).hit [.bytes b] = true ↔ crcGuard b := by
  let e := (crcDesc name old o).env [.bytes b]
  have he : e.get (.i64,0) = BitVec.ofNat 64 b.size := Env.get_set_same ..
  have ht : (crcDesc name old o).hit [.bytes b] =
      (decide (b.size < 2^63) && decide (256 ≤ b.size)) := by
    refine (truth_andE _ _ _).trans ?_
    refine congr (congrArg and ((truth_andE _ _ _).trans ?_)) ((truth_ofBool _).trans ?_)
    · rw [small_eval h he]; exact Bool.and_true _
    · change BitVec.ule (256#64) (e.get (.i64,0)) = _
      rw [he]; change decide (256 ≤ (BitVec.ofNat 64 b.size).toNat) = _
      rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt h]
  simp [ht,crcGuard]

def ComputesCRC (f : ByteArray → UInt32) (name : String) : Prop :=
  ∀ {A : Allocator} (R : Runtime A) (old : String) (owned : Bool) (M : LLVMModule),
    (crcDesc name old owned).placed tailKernel M = true →
  ∀ (st : ExecState), WF st.mem → ∀ (p : Ptr) (b : ByteArray), Object st.mem p 1 b.size b →
  ∀ (rest : List Ptr), R.refs.Refs st.mem ((if owned then [p] else []) ++ rest) → A.Room 0 st.mem →
    (crcGuard b → ∃ m', Kept st.mem m' (if owned then [p] else []) rest ∧ R.refs.Refs m' rest ∧ WF m' ∧
      ∃ F, ∀ n, F ≤ n → ∀ dst, runCallWith M n st (some dst) .ccc (.int .i32) name [.ptr p] A.oracle =
        .inr (bindReg { st with mem := m' } dst (.bits .i32 (f b).toBitVec))) ∧
    (¬ crcGuard b → ∀ n dst,
      runCallWith M (n + 2) st (some dst) .ccc (.int .i32) name [.ptr p] A.oracle =
        runCallWith M (n + 1) st (some dst) .ccc (.int .i32) old [.ptr p] A.oracle)

theorem user_crc {f : ByteArray → UInt32} (h : f = crcSource) (name : String) : ComputesCRC f name := by
  intro A R old owned M hf st hm p b ho rest href hr
  have rep : ObjRep st.mem (crcDesc name old owned).params [.bytes b] [.ptr p] := .bytes owned b p ho .nil
  have hit := crc_hit name old owned (rep.lt hm b (List.mem_singleton.mpr rfl))
  have own : ownedPtrs (crcDesc name old owned).params [.ptr p] = if owned then [p] else [] := by cases owned <;> rfl
  subst f
  have ok (g : crcGuard b) := CrcFold.crcTail_correct b g.2 g.1
  obtain ⟨hl,hk⟩ := Desc.placed_links hf
  obtain ⟨fast,slow⟩ := wrap_correct R hl (crc_wraps name old owned) hk st hm rep (need := 0)
    (fun e => ⟨(ok (hit.mp e)).2.1,Nat.le_of_eq (ok (hit.mp e)).2.2,trivial⟩) (rest := rest)
    (by rw [own]; exact href) (fun _ => hr)
  constructor
  · intro g
    obtain ⟨v,m',gv,post⟩ := fast (hit.mpr g)
    obtain ⟨x,eq,rfl⟩ : ∃ x, tailKernel.denote [.bytes b] = .word .i32 x ∧ v = .bits .i32 x := gv
    obtain rfl : (crcSource b).toBitVec = x := by have := (ok g).1.symm.trans eq; injection this
    rw [own] at post; exact ⟨m',post⟩
  · intro g; exact slow (Bool.eq_false_iff.mpr (mt hit.mp g))

#print axioms user_crc
end LeanNative.Loop
