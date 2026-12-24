import LeanNative.Proofs.Par.LL.Main

/-!
# The assumptions can be met

For every module, every pattern of refused starts and every size of memory there is an oracle that
satisfies `Runtime` and `Threads`: it runs an accepted thread at once, by the code of its start
function, and hands over the result at the join. So `threads_ok` is not empty.
-/

set_option linter.unusedSimpArgs false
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

/-- The first aligned address that is not adjacent to a block. -/
def newBase (m : ByteMem) : Nat := (top m.allocs / 8 + 2) * 8

def put (m : ByteMem) (p : Nat) (v : BitVec 64) : ByteMem := storeTypedVal m (BitVec.ofNat 64 p) (.int .i64) (.bits .i64 v)

theorem put_allocs (m : ByteMem) (p : Nat) (v : BitVec 64) : (put m p v).allocs = m.allocs := (writeBytes_allocs _ _ _).1

theorem put_word (m : ByteMem) (p : Nat) (v : BitVec 64) : word (put m p v) p = .bits .i64 v := by
  have hlen : (serializeTypedVal (.int .i64) (.bits .i64 v)).length = 8 := rfl
  have hr := ByteMem.readBytesAt_writeBytesAt_same m (BitVec.ofNat 64 p).toNat (serializeTypedVal (.int .i64) (.bits .i64 v))
  rw [hlen] at hr
  have hs : serializeTypedVal (.int .i64) (.bits .i64 v) = ByteMem.initBytes (ByteMem.bvToLEBytes 8 v) := rfl
  have hb : IntWidth.i64.byteSize = 8 := rfl
  have hv : ByteMem.bvFromLEBytes IntWidth.i64.bits (ByteMem.bvToLEBytes 8 v) = v :=
    ByteMem.bvFromLEBytes_bvToLEBytes 8 v (by decide)
  unfold word loadVal put storeTypedVal
  rw [show (LLVMType.int IntWidth.i64).byteSize = 8 from rfl, hr]
  rw [hs] at hlen ⊢
  rw [deserializeVal, deserializeValAux, hb, List.take_of_length_le (by omega), ByteMem.bytesToBv?_initBytes, hv]

theorem put_other (m : ByteMem) {p : Nat} (hp : p < 2 ^ 64) (v : BitVec 64) {a : Nat} (h : ¬ Word8 p a) :
    (put m p v).readByte a = m.readByte a := by
  have hlen : (serializeTypedVal (.int .i64) (.bits .i64 v)).length = 8 := rfl
  refine readByte_writeBytes_outside _ _ _ _ ?_
  rw [hlen, ofNat_toNat hp]
  unfold Word8 at h; omega

/-! ## The oracle -/

section
variable (M : LLVMModule) (gl : List (GlobalSym × BitVec 64)) (g : GlobalSym)

/-- The start function, called with `a`, returns `x.1` and leaves `x.2`, whatever the oracle. -/
def StartRuns (m : ByteMem) (a : BitVec 64) (x : BitVec 64 × ByteMem) : Prop :=
  ∀ O : Oracle, Gives M O gl (.ptr 0) g [.ptr a] m (.ptr x.1) x.2

theorem runs_eq {m : ByteMem} {a : BitVec 64} {x y : BitVec 64 × ByteMem} (h : StartRuns M gl g m a x) (h' : StartRuns M gl g m a y) : x = y := by
  obtain ⟨F, h⟩ := h (fun _ _ _ => none) { mem := m, globals := gl } (some "r") rfl rfl
  obtain ⟨F', h'⟩ := h' (fun _ _ _ => none) { mem := m, globals := gl } (some "r") rfl rfl
  have e := (h (max F F') (by omega)).symm.trans (h' (max F F') (by omega))
  simp only [back, bindReg, Sum.inr.injEq, ExecState.mk.injEq, List.cons.injEq, Prod.mk.injEq, LLVMVal.ptr.injEq, true_and, and_true] at e
  exact Prod.ext (by simp [e]) (by simp [e])

open Classical in
/-- Allocate above everything; run an accepted thread at once and use its result as its id. -/
noncomputable def orc (refuse : ByteMem → BitVec 64 → Bool) : Oracle := fun s args m =>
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
  else if s = "pthread_create" then match args with
    | [.ptr t, _, _, .ptr a] =>
      if refuse m a then some ⟨some (.bits .i32 1), m⟩
      else if h : ∃ x, StartRuns M gl g m a x then some ⟨some (.bits .i32 0), put h.choose.2 t.toNat h.choose.1⟩ else none
    | _ => none
  else if s = "pthread_join" then match args with
    | [.bits .i64 id, .ptr q] => some ⟨some (.bits .i32 0), put m q.toNat id⟩
    | _ => none
  else none

variable (refuse : ByteMem → BitVec 64 → Bool)

theorem room_same {r : Nat} {m m' : ByteMem} (h : m'.allocs = m.allocs) (h' : top m.allocs + 48 * r ≤ 2 ^ 64) :
    top m'.allocs + 48 * r ≤ 2 ^ 64 := by rw [h]; exact h'

noncomputable def runtime : Runtime (orc M gl g refuse) where
  Room r m := top m.allocs + 48 * r ≤ 2 ^ 64
  Own _ _ := True
  own_keep _ _ _ _ := trivial
  alloc := by
    intro m r sz hm hr hz
    have hsz : sz.toNat = 16 ∨ sz.toNat = 24 := by rcases hz with rfl | rfl <;> simp
    let k : AllocBlock := { base := newBase m, size := 8 + sz.toNat, align := 8, writable := true }
    have hb : top m.allocs + 8 < newBase m ∧ newBase m ≤ top m.allocs + 16 := by unfold newBase; omega
    have hs : k.size = 8 + sz.toNat := rfl
    have hkb : k.base = newBase m := rfl
    refine ⟨k, { m with allocs := k :: m.allocs }, ?_, ⟨by omega, by omega, by omega⟩, rfl, by rw [hkb]; unfold newBase; omega, by omega,
      fun k' hk' => ?_, rfl, fun _ _ _ _ _ => rfl, trivial, ?_⟩
    · simp only [orc, ite_true]; rfl
    · have := le_top hk'
      unfold Apart; omega
    · show max (k.base + k.size) (top m.allocs) + 48 * r ≤ 2 ^ 64
      omega
  set := by
    intro m k r n v hm hk _ h1 h2 hr
    have hs := (hm.sane k hk)
    have hlt := hs.2.2
    refine ⟨put m (k.base + (8 + n.toNat)) v, ?_, put_word _ _ _, ⟨put_allocs _ _ _, fun k' _ a _ hX => put_other m (by omega) v hX⟩,
      room_same (put_allocs _ _ _) hr⟩
    simp only [orc, String.reduceEq, ite_false, ite_true, base_toNat hs]; rfl
  get := by
    intro m k n hm hk _ h1 h2
    simp only [orc, String.reduceEq, ite_false, ite_true, base_toNat (hm.sane k hk)]; rfl
  dec := by
    intro m k r hm hk _ hr
    refine ⟨{ m with allocs := m.allocs.filter fun k' => k'.base != k.base }, ?_, rfl, fun _ _ _ _ _ => rfl, ?_⟩
    · simp only [orc, String.reduceEq, ite_false, ite_true, base_toNat (hm.sane k hk)]
    · have := top_filter (fun k' => k'.base != k.base) m.allocs
      show top (m.allocs.filter _) + _ ≤ _
      omega

theorem Cell.lt {m : ByteMem} (hm : WF m) {p : Nat} (h : Cell m p) : p < 2 ^ 64 := by have := hm.lt h; omega

noncomputable def threads (e : BitVec 64) : Threads (orc M gl g refuse) (runtime M gl g refuse).Room M gl g e where
  Live m L := ∀ x ∈ L, x.1 = x.2.ret ∧ ∀ a, x.2.own a → m.readByte a = x.2.fin a ∧ ∃ k ∈ m.allocs, In a k
  none _ _ hx := nomatch hx
  keep := by
    intro m m' L h _ hs hb x hx
    refine ⟨(h x hx).1, fun a ha => ?_⟩
    obtain ⟨h1, k, hk, h2⟩ := (h x hx).2 a ha
    exact ⟨(hb x hx a (.inr ha)).trans h1, k, hs x hx k hk ⟨a, h2, .inr ha⟩, h2⟩
  create := by
    intro m L J t hm hL hJ hI hA hc hw
    have ht := Cell.lt hm hc
    obtain ⟨m1, hs, hg⟩ := hJ m hm (fun _ hk _ => hk) (fun _ _ => rfl)
    by_cases hr : refuse m J.arg = true
    · refine ⟨1, m, ?_, fun _ h => h, ⟨rfl, fun _ _ _ _ _ => rfl⟩, .inl ⟨by decide, hL⟩⟩
      simp only [orc, String.reduceEq, ite_false, ite_true, hr]; rfl
    · have hx : ∃ x, StartRuns M gl g m J.arg x := ⟨(J.ret, m1), hg⟩
      have hc : hx.choose = (J.ret, m1) := runs_eq M gl g hx.choose_spec hg
      have ha : (put m1 t J.ret).allocs = m.allocs := (put_allocs _ _ _).trans hs.allocs
      refine ⟨0, put m1 t J.ret, ?_, fun r h => room_same ha h, ⟨ha, fun k hk a hin hX => ?_⟩, .inr ⟨rfl, J.ret, put_word _ _ _, ?_⟩⟩
      · simp only [orc, String.reduceEq, ite_false, ite_true, hr, dite_true, hx, hc, ofNat_toNat ht]; rfl
      · exact (put_other m1 ht _ fun h => hX (.inl h)).trans (hs.other k hk a hin fun h => hX (.inr (.inl h)))
      · intro x hx
        rcases List.mem_append.mp hx with hx | hx
        · refine ⟨(hL x hx).1, fun a ho => ?_⟩
          obtain ⟨h1, k, hk, h2⟩ := (hL x hx).2 a ho
          refine ⟨?_, k, ha ▸ hk, h2⟩
          rw [put_other m1 ht _ fun h => (hw a h).2 x hx (.inr ho), hs.other k hk a h2 fun h => (hA x hx a).1 h (.inr ho)]
          exact h1
        · obtain rfl := List.mem_singleton.mp hx
          refine ⟨rfl, fun a ho => ?_⟩
          obtain ⟨k, hk, h2, _⟩ := hI.own a ho
          exact ⟨(put_other m1 ht _ fun h => (hw a h).1 (.inr ho)).trans (hs.own a ho), k, ha ▸ hk, h2⟩
  join := by
    intro m L L' J id q hm hL hc hw
    have hq := Cell.lt hm hc
    have hJ := hL _ (List.mem_append.mpr (.inr (List.mem_cons_self ..)))
    have sub : ∀ x ∈ L ++ L', x ∈ L ++ (id, J) :: L' := fun x hx => by
      rcases List.mem_append.mp hx with hx | hx
      · exact List.mem_append.mpr (.inl hx)
      · exact List.mem_append.mpr (.inr (List.mem_cons_of_mem _ hx))
    obtain rfl : id = J.ret := hJ.1
    refine ⟨put m q J.ret, ?_, fun r h => room_same (put_allocs _ _ _) h, fun x hx => ⟨(hL x (sub x hx)).1, fun a ho => ?_⟩, fun a ho => ?_, put_word _ _ _,
      ⟨put_allocs _ _ _, fun k hk a hin hX => put_other m hq _ fun h => hX (.inl h)⟩⟩
    · simp only [orc, String.reduceEq, ite_false, ite_true, ofNat_toNat hq]
    · obtain ⟨h1, h2⟩ := (hL x (sub x hx)).2 a ho
      exact ⟨(put_other m hq _ fun h => hw a h x (sub x hx) (.inr ho)).trans h1, (put_allocs m q _).symm ▸ h2⟩
    · exact (put_other m hq _ fun h => hw a h _ (List.mem_append.mpr (.inr (List.mem_cons_self ..))) (.inr ho)).trans (hJ.2 a ho).1

end

open LeanNative.IR.LNIR0 LeanNative.Replace in
/-- `threads_ok` with its assumptions discharged by the oracle above: for every pattern of refused
starts, from every memory with `96 * W` bytes left above its last block. -/
theorem threads_ok_orc {m : Module} {ll : LLVMModule} {f : String} {e : Exp} {W minN : Nat}
    (h : threadsOk m ll f e W minN = true) (hn : Names ll f) (refuse : ByteMem → BitVec 64 → Bool)
    {gl : List (GlobalSym × BitVec 64)} {a : BitVec 64} (ha : gl.lookup (startName f) = some a)
    (n : BitVec 64) {μ : ByteMem} (hm : WF μ) (hr : top μ.allocs + 48 * (2 * W) ≤ 2 ^ 64) :
    ∃ μ', μ'.allocs = μ.allocs ∧ Keeps (fun _ => True) μ μ' ∧
      Gives ll (orc ll gl (startName f) refuse) gl w64 f [.bits .i64 n] μ (.bits .i64 (value e n)) μ' :=
  threads_ok h hn (runtime ll gl (startName f) refuse) ha (threads ll gl (startName f) refuse a) n hm hr

end ThreadRules.LL

#print axioms ThreadRules.LL.threads_ok_orc
