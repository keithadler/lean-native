import LeanNative.Proofs.Par.LL.Main
import LeanNative.Proofs.Par.LL.Schedule

/-!
# The assumptions can be met

For every module, every size of memory, all refused threads and any interleaving of the others there is an oracle
that satisfies `Runtime` and `Threads`. So `threads_ok` is not empty.
-/

set_option autoImplicit false

namespace ThreadRules.LL

open LeanNative.Backend.TargetIR LeanNative.Backend.LLVMAst

/-! ## Memory -/

def top (l : List AllocBlock) : Nat := l.foldr (fun k t => max (k.base + k.size) t) 0

theorem le_top {l : List AllocBlock} {k : AllocBlock} (h : k ∈ l) : k.base + k.size ≤ top l := by
  induction l with
  | nil => cases h
  | cons x r ih =>
    rcases List.mem_cons.mp h with rfl | h
    · exact Nat.le_max_left _ _
    · exact Nat.le_trans (ih h) (Nat.le_max_right _ _)

theorem top_filter (p : AllocBlock → Bool) (l : List AllocBlock) : top (l.filter p) ≤ top l := by
  induction l with
  | nil => exact Nat.le_refl _
  | cons x r ih =>
    have h1 : top (x :: r) = max (x.base + x.size) (top r) := rfl
    rw [List.filter_cons]
    split
    · have h2 : top (x :: r.filter p) = max (x.base + x.size) (top (r.filter p)) := rfl
      omega
    · omega

/-- The first aligned address above all blocks; not 0. The new block may touch the one below it. -/
def newBase (m : ByteMem) : Nat := max 8 ((top m.allocs + 7) / 8 * 8)

-- the new block starts where the older one ends
#guard newBase { allocs := [⟨8, 24, 8, true⟩] } == 8 + 24

/-! ## The oracle -/

/-- The runtime: it allocates above everything. -/
def rt : Oracle := fun s args m =>
  if s = "lean_native_rt_alloc_ctor" then match args with
    | [_, _, .bits .i32 sz] =>
      some ⟨some (.ptr (BitVec.ofNat 64 (newBase m))), { m with allocs := { base := newBase m, size := 8 + sz.toNat, align := 8, writable := true } :: m.allocs }⟩
    | _ => none
  else if s = "lean_native_rt_ctor_set_uint64" then match args with
    | [.ptr p, .bits .i32 n, .bits .i64 v] => some ⟨none, put m (p.toNat + (8 + n.toNat)) v⟩
    | _ => none
  else if s = "lean_native_rt_ctor_get_uint64" then match args with
    | [.ptr p, .bits .i32 n] => some ⟨some (word m (p.toNat + (8 + n.toNat))), m⟩
    | _ => none
  else if s = "lean_native_rt_dec" then match args with
    | [.ptr p] => some ⟨none, { m with allocs := m.allocs.filter fun k => k.base != p.toNat }⟩
    | _ => none
  else none

section
variable (M : LLVMModule) (gl : List (GlobalSym × BitVec 64)) (g : GlobalSym) (e : BitVec 64)
  (refuse : BitVec 64 → ByteMem → Bool) (mix : BitVec 64 → ByteMem → Nat → MemByte → MemByte)

/-- The runtime with threads. -/
noncomputable abbrev orc : Oracle := Schedule.sched rt M gl g e refuse mix

theorem room_same {r : Nat} {m m' : ByteMem} (h : m'.allocs = m.allocs) (h' : top m.allocs + 48 * r ≤ 2 ^ 64) :
    top m'.allocs + 48 * r ≤ 2 ^ 64 := by rw [h]; exact h'

noncomputable def runtime : Runtime (orc M gl g e refuse mix) where
  Room r m := top m.allocs + 48 * r ≤ 2 ^ 64
  Own _ _ := True
  own_keep _ _ _ _ := trivial
  alloc := by
    intro m r sz hm hr hz
    have hsz : sz.toNat = 16 ∨ sz.toNat = 24 ∨ sz.toNat = 32 := by rcases hz with rfl | rfl | rfl <;> simp
    let k : AllocBlock := { base := newBase m, size := 8 + sz.toNat, align := 8, writable := true }
    have hb : top m.allocs ≤ newBase m ∧ 0 < newBase m ∧ newBase m ≤ top m.allocs + 8 := by unfold newBase; omega
    have hs : k.size = 8 + sz.toNat := rfl
    have hkb : k.base = newBase m := rfl
    refine ⟨k, { m with allocs := k :: m.allocs }, ?_, ⟨by omega, by omega, by omega⟩, rfl, by rw [hkb]; unfold newBase; omega, by omega,
      fun k' hk' => ?_, rfl, fun _ _ _ _ _ => rfl, trivial, ?_⟩
    · simp only [orc, Schedule.sched, rt, String.reduceEq, ite_false, ite_true]; rfl
    · have := le_top hk'
      unfold Disj; omega
    · show max (k.base + k.size) (top m.allocs) + 48 * r ≤ 2 ^ 64
      omega
  set := by
    intro m k r n v hm hk _ h1 h2 hr
    have hs := (hm.sane k hk)
    have hlt := hs.2.2
    refine ⟨put m (k.base + (8 + n.toNat)) v, ?_, put_word _ _ _, ⟨put_allocs _ _ _, fun k' _ a _ hX => put_other m (by omega) v hX⟩,
      room_same (put_allocs _ _ _) hr⟩
    simp only [orc, Schedule.sched, rt, String.reduceEq, ite_false, ite_true, base_toNat hs]; rfl
  get := by
    intro m k n hm hk _ h1 h2
    simp only [orc, Schedule.sched, rt, String.reduceEq, ite_false, ite_true, base_toNat (hm.sane k hk)]; rfl
  dec := by
    intro m k r hm hk _ hr
    refine ⟨{ m with allocs := m.allocs.filter fun k' => k'.base != k.base }, ?_, rfl, fun _ _ _ _ _ => rfl, ?_⟩
    · simp only [orc, Schedule.sched, rt, String.reduceEq, ite_false, ite_true, base_toNat (hm.sane k hk)]
    · have := top_filter (fun k' => k'.base != k.base) m.allocs
      show top (m.allocs.filter _) + _ ≤ _
      omega

noncomputable def threads : Threads (orc M gl g e refuse mix) (runtime M gl g e refuse mix).Room rtNames M gl g e :=
  Schedule.threads fun hr h _ => room_same h hr

end

open LeanNative.IR.LNIR0 LeanNative.Replace in
/-- `threads_ok` with its assumptions discharged by the oracle above: whichever threads are refused
and however the others interleave, from every memory with `96 * W` bytes left above its last block. -/
theorem threads_ok_orc {m : Module} {ll : LLVMModule} {f : String} {p : Plan} {W minN : Nat}
    (h : threadsOk m ll f p W minN = true) (hn : Names ll f) (refuse : BitVec 64 → ByteMem → Bool)
    (mix : BitVec 64 → ByteMem → Nat → MemByte → MemByte) {gl : List (GlobalSym × BitVec 64)} {a : BitVec 64} (ha : gl.lookup (startName f) = some a)
    {μ : ByteMem} {v : LLVMVal} {n : BitVec 64} {ex : List LVal} {xs : List (BitVec 64)} {q l : Nat} (G : Given μ p v n ex xs q l)
    (hm : Heap μ) (hr : top μ.allocs + 48 * (2 * W) ≤ 2 ^ 64) :
    ∃ μ', μ'.allocs = μ.allocs ∧ Keeps (fun _ => True) μ μ' ∧
      Gives ll (orc ll gl (startName f) a refuse mix) gl (retT p) f [v] μ (outV p (UInt64.ofBitVec (seqVal p n ex))) μ' :=
  threads_ok h hn (runtime ll gl (startName f) a refuse mix) ha (threads ll gl (startName f) a refuse mix) G hm hr

end ThreadRules.LL
