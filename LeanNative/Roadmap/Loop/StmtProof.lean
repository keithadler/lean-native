import LeanNative.Roadmap.Loop.Static
import LeanNative.Roadmap.Loop.Mem

/-! # Correctness of `lowerS` -/

set_option linter.unusedSimpArgs false

namespace LeanNative.Loop

open LeanNative.Backend.TargetIR LeanNative.Backend.LLVMAst

/-- Where a buffer lies: `size` bytes from `base` on, inside the block `blk`. -/
structure Area where
  blk : AllocBlock
  base : Nat
  size : Nat

def Area.Has (k : Area) (a : Nat) : Prop := k.base ≤ a ∧ a < k.base + k.size

/-- All of a block. -/
abbrev whole (k : AllocBlock) : Area := ⟨k, k.base, k.size⟩

/-- What stays fixed while a statement runs: the inputs and where every buffer lies. -/
structure Geo where
  A : Allocator
  inp : Nat → ByteArray
  /-- total room of the run -/
  R : Nat
  /-- memory at the start of the innermost buffer scope -/
  m0 : ByteMem
  /-- area of each private buffer in scope -/
  lay : Nat → Option Area
  /-- block and pointer of each borrowed input -/
  ik : Nat → AllocBlock
  ip : Nat → BitVec 64
  /-- `some q`: the content of the buffers at the start was unknown to the machine, and the run is told
  as if it had been `q`. Memory agrees with a buffer except where the buffer still has the byte of `q`.
  Only statements that never read a private buffer are translated in this mode. -/
  soft : Option ByteArray

/-- Neither a load from a private buffer nor an allocation. -/
def Src.isInp : Src → Bool
  | .inp _ => true
  | .priv _ => false

def Stmt.inputsOnly : Stmt → Bool
  | .load _ _ src _ | .vload _ _ _ src _ | .prefetch src _ _ => src.isInp
  | .seq a b | .ite _ a b => a.inputsOnly && b.inputsOnly
  | .for_ _ _ _ _ body | .while_ _ _ body => body.inputsOnly
  | .alloc _ _ _ => false
  | _ => true

structure Geo.OK (G : Geo) : Prop where
  wf : WF G.m0
  mem : ∀ {b k}, G.lay b = some k → k.blk ∈ G.m0.allocs ∧ k.blk.writable = true ∧
    k.blk.base ≤ k.base ∧ k.base + k.size ≤ k.blk.base + k.blk.size
  inj : ∀ {b b' k k'}, G.lay b = some k → G.lay b' = some k' → k.blk = k'.blk → b = b'
  inp : ∀ {j}, (G.inp j).size ≠ 0 → G.ik j ∈ G.m0.allocs ∧ (∀ b k, G.lay b = some k → k.blk ≠ G.ik j) ∧
    (G.ik j).base ≤ (G.ip j).toNat ∧
    (G.ip j).toNat + (G.inp j).size ≤ (G.ik j).base + (G.ik j).size ∧
    Holds G.m0 (G.ip j).toNat (G.inp j) ∧ (G.inp j).size < 2 ^ 63

/-- Memory agrees with the private buffers, and all else in the blocks is as at the start. -/
structure MInv (G : Geo) (m : ByteMem) (s : St) : Prop where
  allocs : m.allocs = G.m0.allocs
  priv : ∀ {b k}, G.lay b = some k → (s.bufs.get b).size ≤ k.size ∧
    (s.bufs.get b).size < 2 ^ 63 ∧ HoldsS G.soft m k.base (s.bufs.get b)
  none : ∀ {b}, G.lay b = none → (s.bufs.get b).size = 0
  kept : ∀ k ∈ G.m0.allocs, ∀ a, In a k → (∀ b r, G.lay b = some r → ¬ r.Has a) →
    m.readByte a = G.m0.readByte a
  room : G.A.Room (G.R - s.used) m

/-- The machine state `st` represents the state `s`. -/
structure SRel (G : Geo) (pm : Nat → Operand) (vm : VMap) (n : Nat) (st : ExecState) (s : St) :
    Prop where
  vb : VBound n vm
  vr : VRel vm s.vars st
  pb : ∀ {b k}, G.lay b = some k →
    Op n (pm b) ∧ evalOperand st (pm b) = .ptr (BitVec.ofNat 64 k.base)
  ib : ∀ {j}, (G.inp j).size ≠ 0 → 2 * j < n ∧ evalOperand st (reg (2 * j)) = .ptr (G.ip j)
  mi : MInv G st.mem s

theorem setVar_same (s : St) (v : Var) (b : v.1.Val) : (s.setVar v b).vars.get v = b :=
  Env.get_set_same _ _ _

theorem setVar_ne (s : St) {v u : Var} (b : v.1.Val) (h : u ≠ v) :
    (s.setVar v b).vars.get u = s.vars.get u := Env.get_set_ne _ _ h

variable {G : Geo} {pm : Nat → Operand} {vm : VMap} {n : Nat} {st : ExecState} {s : St}

theorem Geo.OK.eq_blk (hG : G.OK) {b : Nat} {r : Area} (hb : G.lay b = some r) {a : Nat}
    (hr : r.Has a) {k : AllocBlock} (hk : k ∈ G.m0.allocs) (ha : In a k) : r.blk = k := by
  obtain ⟨h1, _, h2, h3⟩ := hG.mem hb
  obtain ⟨h4, h5⟩ := hr
  exact hG.wf.eq_of_in h1 hk (a := a) ⟨by omega, by omega⟩ ha

/-- Different buffers have no common address. -/
theorem Geo.OK.apart (hG : G.OK) {b b' : Nat} {r r' : Area} (hb : G.lay b = some r)
    (hb' : G.lay b' = some r') (hne : b ≠ b') {a : Nat} (h : r.Has a) : ¬ r'.Has a := fun h' => by
  obtain ⟨h1, _, h2, h3⟩ := hG.mem hb
  exact hne (hG.inj hb hb' (hG.eq_blk hb' h' h1 ⟨by unfold Area.Has at h; omega,
    by unfold Area.Has at h; omega⟩).symm)

theorem base_area {k : Area} {m : ByteMem} (hw : WF m) (h1 : k.blk ∈ m.allocs)
    (_ : k.blk.base ≤ k.base) (h3 : k.base + k.size ≤ k.blk.base + k.blk.size) (h4 : 0 < k.size) :
    (BitVec.ofNat 64 k.base).toNat = k.base := by
  have := (hw.sane _ h1).2.2
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]

theorem MInv.wf {m : ByteMem} (h : MInv G m s) (hG : G.OK) : WF m :=
  ⟨fun k hk => hG.wf.sane k (h.allocs ▸ hk), h.allocs ▸ hG.wf.apart⟩

theorem MInv.bufs {m : ByteMem} {s' : St} (h : MInv G m s) (hb : s'.bufs = s.bufs)
    (hu : s'.used = s.used) : MInv G m s' := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  exact ⟨h1, hb ▸ h2, hb ▸ h3, h4, hu ▸ h5⟩

theorem SRel.regs {n' : Nat} {st' : ExecState} (h : SRel G pm vm n st s) (hf : Frame n st st')
    (hm : st'.mem = st.mem) (hn : n ≤ n') : SRel G pm vm n' st' s where
  vb := h.vb.mono hn
  vr := h.vr.frame h.vb hf
  pb hb := ⟨(h.pb hb).1.mono hn, ((h.pb hb).1.eval hf).trans (h.pb hb).2⟩
  ib hj := ⟨Nat.lt_of_lt_of_le (h.ib hj).1 hn,
    ((Op.reg _ (h.ib hj).1).eval hf).trans (h.ib hj).2⟩
  mi := hm ▸ h.mi

/-- New operands for the variables; the buffers are the same. -/
theorem SRel.vars {vm' : VMap} {s' : St} (h : SRel G pm vm n st s) (hb : s'.bufs = s.bufs)
    (hu : s'.used = s.used) (vb : VBound n vm') (vr : VRel vm' s'.vars st) :
    SRel G pm vm' n st s' :=
  ⟨vb, vr, h.pb, h.ib, h.mi.bufs hb hu⟩

theorem SRel.need (h : SRel G pm vm n st s) (p : Bool) : SRel G pm vm n st (s.need p) :=
  h.vars rfl rfl h.vb h.vr

theorem SRel.setVar (h : SRel G pm vm n st s) (v : Var) {b : v.1.Val} {o : Operand}
    (ho : OpT n v.1 o) (he : evalOperand st o = v.1.toVal b) :
    SRel G pm (vm.set v o) n st (s.setVar v b) := by
  refine h.vars rfl rfl (h.vb.set v ho) fun u => ?_
  simp only [VMap.set, St.setVar]
  split
  · rename_i e; subst e; rw [Env.get_set_same]; exact he
  · rename_i e; rw [Env.get_set_ne _ _ e]; exact h.vr u

/-- A second assignment to `v` hides the first one. -/
theorem SRel.resetVar {v : Var} {a b : v.1.Val} (h : SRel G pm vm n st (s.setVar v a))
    {o : Operand} (ho : OpT n v.1 o) (he : evalOperand st o = v.1.toVal b) :
    SRel G pm (vm.set v o) n st (s.setVar v b) := by
  refine h.vars rfl rfl (h.vb.set v ho) fun u => ?_
  simp only [VMap.set, St.setVar]
  split
  · rename_i e; subst e; rw [Env.get_set_same]; exact he
  · rename_i e
    have := h.vr u
    simp only [St.setVar, Env.get_set_ne _ _ e] at this
    rw [Env.get_set_ne _ _ e]; exact this

/-- The phis of a block, entered with the operands `f` for the variables. -/
theorem SRel.commit {f : VMap} {m : Nat} {st' : ExecState} {vs : List Var}
    (h : SRel G pm f n st s) (hf : Frame n st st') (hm : st'.mem = st.mem) (hn : n ≤ m)
    (hvm : VBound m vm) (hs : ∀ v, v ∉ vs → vm v = f v) :
    SRel G pm (vm.setRegs m vs) (m + vs.length)
      (commitPhis st' (binds (fun v => evalOperand st (f v)) m vs)) s := by
  have hc := commit_frame (fun v => evalOperand st (f v)) vs m st'
  have h' := h.regs (n' := m + vs.length) (hf.trans hc hn) ((commit_mem _ _).trans hm) (by omega)
  refine h'.vars rfl rfl (setRegs_bound hvm vs (Nat.le_refl _)) fun v => ?_
  by_cases hv : v ∈ vs
  · rw [commit_setRegs _ _ hv]; exact h.vr v
  · rw [setRegs_notin hv, hs v hv]; exact h'.vr v

/-! ## Buffers -/

/-- The buffer that a load reads lies in one block. -/
theorem SRel.src (h : SRel G pm vm n st s) (hG : G.OK) (src : Src)
    (hq : G.soft = none ∨ src.isInp = true)
    (hs : 0 < (src.get G.inp s).size) :
    ∃ k ∈ st.mem.allocs, ∃ p : BitVec 64, Op n (srcPtr pm src) ∧
      evalOperand st (srcPtr pm src) = .ptr p ∧ k.base ≤ p.toNat ∧
      p.toNat + (src.get G.inp s).size ≤ k.base + k.size ∧
      (src.get G.inp s).size < 2 ^ 63 ∧ Holds st.mem p.toNat (src.get G.inp s) := by
  cases src with
  | inp j =>
    have hj : (G.inp j).size ≠ 0 := by simp only [Src.get] at hs; omega
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hG.inp hj
    refine ⟨_, h.mi.allocs ▸ h1, _, .reg _ (h.ib hj).1, (h.ib hj).2, h3, h4, h6, fun i hi => ?_⟩
    have hin : In ((G.ip j).toNat + i) (G.ik j) := ⟨by omega, by simp only [Src.get] at hi; omega⟩
    rw [h.mi.kept _ h1 _ hin fun b r hb hr => h2 b r hb (hG.eq_blk hb hr h1 hin)]
    exact h5 i hi
  | priv b =>
    simp only [Src.get] at hs ⊢
    cases hk : G.lay b with
    | none => rw [h.mi.none hk] at hs; omega
    | some k =>
      obtain ⟨hm, _, h4, h5⟩ := hG.mem hk
      obtain ⟨h1, h2, h3⟩ := h.mi.priv hk
      have he := base_area hG.wf hm h4 h5 (by omega)
      refine ⟨k.blk, h.mi.allocs ▸ hm, _, (h.pb hk).1, (h.pb hk).2, ?_⟩
      rw [he]
      exact ⟨h4, by omega, h2, h3.hard (hq.resolve_right (by simp [Src.isInp]))⟩

theorem add_toNat {a o : BitVec 64} {k : AllocBlock} (hs : Sane k)
    (h : a.toNat + o.toNat < k.base + k.size) :
    (BitVec.ofNat 64 (a.toNat + o.toNat)).toNat = a.toNat + o.toNat := by
  have := hs.2.2
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]

/-- A store into private buffer `b`. -/
theorem MInv.write {m : ByteMem} (h : MInv G m s) (hG : G.OK) {b : Nat} {k : Area}
    (hk : G.lay b = some k) {o w : Nat} (hs : o + w ≤ (s.bufs.get b).size) (hw : 0 < w) (v : Nat) :
    MInv G (m.writeBytesAt (k.base + o) (ByteMem.initBytes (ByteMem.natToLEBytes w v)))
      { s with bufs := s.bufs.modify b fun a => writeLE a o w v } := by
  obtain ⟨h1, h2, h3⟩ := h.priv hk
  have hb : b < s.bufs.size := lt_of_get_size (by omega)
  have hlen : (ByteMem.initBytes (ByteMem.natToLEBytes w v)).length = w := by
    rw [ByteMem.initBytes_length, ByteMem.natToLEBytes_length]
  have ha := writeBytes_allocs m (k.base + o) (ByteMem.initBytes (ByteMem.natToLEBytes w v))
  have out : ∀ a, ¬ k.Has a → (m.writeBytesAt (k.base + o)
      (ByteMem.initBytes (ByteMem.natToLEBytes w v))).readByte a = m.readByte a := by
    intro a hin
    refine readByte_writeBytes_outside _ _ _ _ ?_
    rw [hlen]
    apply Decidable.byContradiction
    intro hc
    exact hin ⟨by omega, by omega⟩
  refine ⟨ha.1.trans h.allocs, fun {b' k'} hk' => ?_, fun {b'} hn => ?_, fun k' hk' a hin hl => ?_,
    G.A.room_cells h.room ha.1 ha.2⟩
  · simp only [get_modify _ _ _ _ hb]
    split
    · rename_i e; subst e
      obtain rfl : k' = k := Option.some.inj (hk'.symm.trans hk)
      rw [size_writeLE]
      exact ⟨h1, h2, h3.write hs v⟩
    · rename_i e
      obtain ⟨h4, h5, h6⟩ := h.priv hk'
      exact ⟨h4, h5, h6.frame fun i hi => out _ (hG.apart hk' hk e ⟨by omega, by omega⟩)⟩
  · simp only [get_modify _ _ _ _ hb]
    split
    · rename_i e; subst e; rw [hn] at hk; cases hk
    · exact h.none hn
  · rw [out a (hl b k hk)]
    exact h.kept k' hk' a hin hl

/-! ## Loops -/

theorem trip_ge {i h d : Nat} (hi : h ≤ i) : trip i h d = 0 := by
  unfold trip; split
  · rfl
  · exact Nat.div_eq_of_lt (by omega)

theorem trip_lt {i h d : Nat} (hd : d ≠ 0) (hi : i < h) : trip i h d = trip (i + d) h d + 1 := by
  simp only [trip, hd, ite_false]
  rw [show h - i + d - 1 = (h - i - 1) + d from by omega, Nat.add_div_right _ (by omega)]
  congr 1
  by_cases hc : i + d ≤ h
  · congr 1; omega
  · rw [Nat.div_eq_of_lt (by omega), Nat.div_eq_of_lt (by omega)]

/-! ## Statements -/

variable {fn : LLVMFn} {T : Terminator}

/-- The code `c`, started in `st`, reaches a state that represents `s'` and goes on with `r`. -/
def Goes (fn : LLVMFn) (T : Terminator) (G : Geo) (pm : Nat → Operand) (n : Nat) (st : ExecState)
    (cur : Nat) (c : SCode) (s' : St) (r : List Item) : Prop :=
  ∃ st', SRel G pm c.vm c.n st' s' ∧ Frame n st st' ∧
    ∀ res, Runs G.A.oracle fn T r st' c.cur res → Runs G.A.oracle fn T (c.items ++ r) st cur res

/-- Straight-line code. -/
theorem Goes.instrs {cur l : Nat} {is : List LLVMInstr} {vm' : VMap} {n' : Nat} {s' : St}
    {r : List Item} {st' : ExecState} (hr : ∀ rc, execInstrsBy rc st is = .inr st')
    (hs : SRel G pm vm' n' st' s') (hf : Frame n st st') :
    Goes fn T G pm n st cur ⟨is.map .ins, vm', n', l, cur⟩ s' r :=
  ⟨st', hs, hf, fun _ h => h.instrs hr⟩

theorem step_incr (rc : RunCall) (st : ExecState) (m : Nat) {a b : Operand} {i d : BitVec 64}
    (ha : evalOperand st a = .bits .i64 i) (hb : evalOperand st b = .bits .i64 d)
    (h : i.toNat + d.toNat < 2 ^ 64) :
    stepInstrBy rc st (.add (rn m) .nuw .i64 a b) =
      .inr (bindReg st (rn m) (.bits .i64 (BitVec.ofNat 64 (i.toNat + d.toNat)))) := by
  have ho : addOverflowNUW .i64 i d = false := by
    simp only [addOverflowNUW, decide_eq_false_iff_not]; exact Nat.not_le.mpr h
  have he : BitVec.ofNat 64 (i.toNat + d.toNat) = i + d := by
    apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]
  simp only [stepInstrBy, binResult, ha, hb, flagsOverflow, ↓reduceDIte, ho, Bool.false_eq_true,
    ite_false, he]
  rfl

/-- The body statement `body` is translated correctly, in every surrounding. -/
def Correct (body : Stmt) : Prop :=
  ∀ {G : Geo} {pm : Nat → Operand} {vm : VMap} {n l cur : Nat} {st : ExecState} {s : St}
    {fn : LLVMFn} {T : Terminator} {r : List Item}, G.OK → (G.soft = none ∨ body.inputsOnly = true) → SRel G pm vm n st s → cur < l →
    (body.exec G.inp s).ok = true → (body.exec G.inp s).used ≤ G.R →
    Here fn T ((lowerS body pm vm n l cur).items ++ r) →
    Goes fn T G pm n st cur (lowerS body pm vm n l cur) (body.exec G.inp s) r

theorem ult_ofNat {i : Nat} {h : BitVec 64} (hi : i < 2 ^ 64) :
    CmpOp.eval (n := IntWidth.i64.bits) .ult (BitVec.ofNat 64 i) h = decide (i < h.toNat) := by
  have : (BitVec.ofNat 64 i).toNat = i := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hi]
  simp only [CmpOp.eval, BitVec.ult]
  exact congrArg (fun j => decide (j < h.toNat)) this

/-- The loop of `lowerS`, entered at the test, for the rounds that are left.
`iv` is the counter, `vs` the variables carried around, `vm` the operands before the loop. -/
theorem loop_ok {body : Stmt} (ih : Correct body) (hG : G.OK) (hq : G.soft = none ∨ body.inputsOnly = true) {x l l0 iv : Nat}
    {ch cd : Operand} {vs : List Var} {r : List Item} {st0 : ExecState}
    {h d : BitVec 64} {old : BitVec 64} {phis : List PhiNode} {cl : Operand}
    (hvs : vs = (body.assigned.filter (· ≠ (.i64, x))).eraseDups) (hl0 : l0 < l)
    (hvm : VBound iv vm) (hpb : ∀ {b k}, G.lay b = some k → Op iv (pm b))
    (hib : ∀ {j}, (G.inp j).size ≠ 0 → 2 * j < iv) (oh : Op iv ch) (od : Op iv cd)
    (eh : evalOperand st0 ch = .bits .i64 h) (ed : evalOperand st0 cd = .bits .i64 d)
    (hd : d.toNat ≠ 0) (hhd : h.toNat + d.toNat ≤ 2 ^ 64)
    {t : Nat} (ht : t = iv + 1 + vs.length) {vmH : VMap} (hvmH : vmH = vm.setRegs (iv + 1) vs)
    {cb : SCode}
    (hcb : cb = lowerS body pm (vmH.set (.i64, x) (reg iv)) (t + 1) (l + 3) (l + 1))
    (hphis : phis = ⟨rn iv, .int .i64, [(cl, bn l0), (reg cb.n, bn cb.cur)]⟩ ::
      mkPhis vm cb.vm (bn l0) (bn cb.cur) (iv + 1) vs)
    {hdr : List Item}
    (hhdr : hdr = .ins (.icmp (rn t) .ult (.int .i64) (reg iv) ch) ::
      .blk (.condBr (reg t) (bn (l + 1)) (bn (l + 2))) (bn (l + 1)) [] ::
      (cb.items ++ (.ins (.add (rn cb.n) .nuw .i64 (reg iv) cd) ::
        .blk (.br (bn l)) (bn (l + 2)) [] :: r)))
    (here : Here fn T (.blk (.br (bn l)) (bn l) phis :: hdr)) :
    ∀ (N i : Nat) (st : ExecState) (s : St), N = trip i h.toNat d.toNat → i < 2 ^ 64 →
      SRel G pm vmH t st (s.setVar (.i64, x) old) →
      evalOperand st (reg iv) = .bits .i64 (BitVec.ofNat 64 i) → Frame iv st0 st →
      (loop (fun i t => body.exec G.inp (t.setVar (.i64, x) (BitVec.ofNat 64 i))) d.toNat N i
        s).ok = true →
      (loop (fun i t => body.exec G.inp (t.setVar (.i64, x) (BitVec.ofNat 64 i))) d.toNat N i
        s).used ≤ G.R →
      ∃ st', SRel G pm vmH t st' ((loop (fun i t => body.exec G.inp
          (t.setVar (.i64, x) (BitVec.ofNat 64 i))) d.toNat N i s).setVar (.i64, x) old) ∧
        Frame iv st0 st' ∧
        ∀ res, Runs G.A.oracle fn T r st' (l + 2) res → Runs G.A.oracle fn T hdr st l res := by
  have hH : Target fn T l phis hdr := here.head
  have here1 : Here fn T hdr := here.tail
  rw [hhdr] at here1
  have hB := here1.tail.head
  have hE := here1.tail.tail.right.tail.head
  have hbody := here1.tail.tail
  have hbv : VBound t vmH := by
    rw [ht, hvmH]; exact setRegs_bound hvm vs (Nat.le_succ _)
  have stat := lowerS_static body (pm := pm) (l + 3) (l + 1)
    ((hbv.mono (Nat.le_succ t)).set (.i64, x) (.reg _ iv (by omega)))
  rw [← hcb] at stat
  intro N
  induction N with
  | zero =>
    intro i st s hN hi hs hiv hf _ _
    have hc : ¬ i < h.toNat := fun hlt => by rw [trip_lt hd hlt] at hN; omega
    let st1 := bindReg st (rn t) (.bits .i1 (BitVec.ofBool (decide (i < h.toNat))))
    have f1 : Frame t st st1 := .bind _ _ (Nat.le_refl _)
    refine ⟨jump st1 l [], ?_, ?_, fun res hr => ?_⟩
    · exact hs.regs (st' := jump st1 l []) f1 rfl (Nat.le_refl _)
    · exact (hf.trans f1 (by omega) : Frame iv st0 st1)
    · rw [hhdr]
      refine .ins (st' := st1) (fun rc _ => ?_) ?_
      · have h5 := step_icmp rc st (rn t) .ult .i64 hiv ((oh.eval hf).trans eh)
        rw [ult_ofNat hi] at h5; exact h5
      · refine .condBr (t := BitVec.ofBool (decide (i < h.toNat))) (ph := []) (r := r)
          (eval_reg_bind _ _ _) ?_ ?_
        · simpa only [truth_ofBool, decide_eq_false hc, Bool.false_eq_true, ite_false] using hE
        · simpa only [truth_ofBool, decide_eq_false hc, Bool.false_eq_true, ite_false] using hr
  | succ N IH =>
    intro i st s hN hi hs hiv hf hok hus
    have hc : i < h.toNat := by
      apply Decidable.byContradiction; intro hn
      rw [trip_ge (by omega)] at hN; omega
    rw [trip_lt hd hc] at hN
    let st1 := bindReg st (rn t) (.bits .i1 (BitVec.ofBool (decide (i < h.toNat))))
    have f1 : Frame t st st1 := .bind _ _ (Nat.le_refl _)
    let st2 := jump st1 l []
    have f2 : Frame t st st2 := f1
    have hiv2 : evalOperand st2 (reg iv) = .bits .i64 (BitVec.ofNat 64 i) :=
      ((Op.reg (n := t) iv (by omega)).eval f2).trans hiv
    have hs2 := (hs.regs (st' := st2) (n' := t + 1) f2 rfl (Nat.le_succ _)).resetVar
      (v := (.i64, x)) (b := BitVec.ofNat 64 i) (.reg _ iv (by omega)) hiv2
    let s3 := body.exec G.inp (s.setVar (.i64, x) (BitVec.ofNat 64 i))
    have hlater := loop_later (f := fun i t => body.exec G.inp
      (t.setVar (.i64, x) (BitVec.ofNat 64 i)))
      (fun i t => Later.trans (t := t.setVar _ _) ⟨id, Nat.le_refl _⟩ (exec_later G.inp body _))
      d.toNat N (i + d.toNat) s3
    obtain ⟨st3, hs3, f3, run3⟩ := ih hG hq hs2 (by omega : l + 1 < l + 3) (hlater.1 hok)
      (Nat.le_trans hlater.2 hus) (by rw [← hcb]; exact hbody)
    rw [← hcb] at hs3 run3
    have ft : Frame iv st0 st3 := (hf.trans f2 (by omega)).trans f3 (by omega)
    have hiv3 : evalOperand st3 (reg iv) = .bits .i64 (BitVec.ofNat 64 i) :=
      ((Op.reg (n := t + 1) iv (by omega)).eval f3).trans hiv2
    have hsum : i + d.toNat < 2 ^ 64 := by omega
    let st4 := bindReg st3 (rn cb.n) (.bits .i64 (BitVec.ofNat 64 (i + d.toNat)))
    have f4 : Frame cb.n st3 st4 := .bind _ _ (Nat.le_refl _)
    have hle : t + 1 ≤ cb.n := stat.hn
    let g : Var → LLVMVal := fun v => evalOperand st4 (cb.vm v)
    let st5 := bindReg { st4 with prevBlock := some (bn cb.cur) } (rn iv)
      (.bits .i64 (BitVec.ofNat 64 (i + d.toNat)))
    have hcur : l0 ≠ cb.cur := by have := stat.hcur; omega
    have hj : jump st4 cb.cur phis = commitPhis st5 (binds g (iv + 1) vs) := by
      have h1 : evalPhis { st4 with prevBlock := some (bn cb.cur) } (some (bn cb.cur)) phis =
          (rn iv, .bits .i64 (BitVec.ofNat 64 (i + d.toNat))) :: binds g (iv + 1) vs := by
        rw [hphis]
        have h2 := evalPhis_mk { st4 with prevBlock := some (bn cb.cur) } (cur := cb.cur) vs (iv + 1)
          hvm stat.vb (.inr ⟨rfl, hcur⟩)
        simp only [Ne.symm hcur, ite_false] at h2
        show (_, _) :: evalPhis _ _ _ = _
        rw [h2]
        have h3 : (bn l0 == bn cb.cur) = false := beq_eq_false_iff_ne.mpr fun e => hcur (bn_inj e)
        have h4 : evalOperand st4 (reg cb.n) = _ := eval_reg_bind st3 cb.n _
        simp only [resolvePhi, List.find?, h3, BEq.rfl]
        rw [(Op.reg cb.n (Nat.lt_succ_self _)).typed]
        have h5 : evalOperand { st4 with prevBlock := some (bn cb.cur) } (reg cb.n) =
            evalOperand st4 (reg cb.n) := rfl
        have h6 : (fun v => evalOperand { st4 with prevBlock := some (bn cb.cur) } (cb.vm v)) = g :=
          funext fun v => (stat.vb v).eval (st := st4) fun _ _ => rfl
        rw [h5, h6, h4]
      simp only [jump, h1]
      rfl
    have f5 : Frame iv st3 st5 := (f4.mono (by omega : iv ≤ cb.n)).trans
      (Frame.bind _ _ (Nat.le_refl _)) (Nat.le_refl _)
    have fc := commit_frame g vs (iv + 1) st5
    have oldx : evalOperand st5 (vm (.i64, x)) = .bits .i64 old := by
      have h1 := hs.vr (.i64, x)
      have h2 : vmH (.i64, x) = vm (.i64, x) := by
        rw [hvmH]; exact setRegs_notin (by rw [hvs, List.mem_eraseDups, List.mem_filter]; simp) _
      rw [h2] at h1
      rw [(hvm _).eval f5, (hvm _).eval (f3.mono (by omega)), (hvm _).eval (f2.mono (by omega))]
      exact h1.trans (congrArg (LLVMVal.bits .i64) (setVar_same s (.i64, x) old))
    have f6 : Frame iv st3 (commitPhis st5 (binds g (iv + 1) vs)) := f5.trans fc (Nat.le_succ _)
    have hs5 : SRel G pm vmH t (commitPhis st5 (binds g (iv + 1) vs)) (s3.setVar (.i64, x) old) := by
      refine ⟨hbv, fun v => ?_, fun hb => ?_, fun hj => ?_, ?_⟩
      · by_cases hv : v ∈ vs
        · have hx : v ≠ (.i64, x) := by
            rw [hvs, List.mem_eraseDups, List.mem_filter] at hv
            exact of_decide_eq_true hv.2
          rw [hvmH, commit_setRegs _ _ hv]
          exact (((stat.vb v).eval f4).trans (hs3.vr v)).trans
            (congrArg _ (setVar_ne s3 _ hx).symm)
        · have e1 : vmH v = vm v := by rw [hvmH]; exact setRegs_notin hv _
          rw [e1]
          by_cases hx : v = (.i64, x)
          · subst hx
            rw [(hvm _).eval (fc.mono (Nat.le_succ _)), oldx]
            exact (congrArg (LLVMVal.bits .i64) (setVar_same s3 (.i64, x) old)).symm
          · have hna : v ∉ body.assigned := fun h => hv (by
              rw [hvs, List.mem_eraseDups, List.mem_filter]; exact ⟨h, decide_eq_true hx⟩)
            have e2 : cb.vm v = vm v := by
              rw [stat.same v hna, VMap.set, ite_eq_right hx, e1]
            rw [(hvm v).eval f6, ← e2]
            exact (hs3.vr v).trans (congrArg _ (setVar_ne s3 _ hx).symm)
      · exact ⟨(hpb hb).mono (by omega), ((hpb hb).eval f6).trans (hs3.pb hb).2⟩
      · exact ⟨Nat.lt_of_lt_of_le (hib hj) (by omega),
          ((Op.reg _ (hib hj)).eval f6).trans (hs3.ib hj).2⟩
      · rw [commit_mem]; exact hs3.mi.bufs rfl rfl
    have hiv5 : evalOperand (jump st4 cb.cur phis) (reg iv) =
        .bits .i64 (BitVec.ofNat 64 (i + d.toNat)) := by
      rw [hj, (Op.reg (n := iv + 1) iv (Nat.lt_succ_self _)).eval fc]
      exact eval_reg_bind _ _ _
    have hf5 : Frame iv st0 (jump st4 cb.cur phis) := by
      rw [hj]; exact ft.trans f6 (Nat.le_refl _)
    obtain ⟨st', h1, h2, h3⟩ := IH (i + d.toNat) (jump st4 cb.cur phis) s3 (by omega) hsum
      (hj ▸ hs5) hiv5 hf5 hok hus
    refine ⟨st', h1, h2, fun res hr => ?_⟩
    have h4 := h3 res hr
    rw [hhdr]
    refine .ins (st' := st1) (fun rc _ => ?_) ?_
    · have h5 := step_icmp rc st (rn t) .ult .i64 hiv ((oh.eval hf).trans eh)
      rw [ult_ofNat hi] at h5; exact h5
    · refine .condBr (t := BitVec.ofBool (decide (i < h.toNat))) (ph := [])
        (eval_reg_bind _ _ _) (r := cb.items ++ (.ins (.add (rn cb.n) .nuw .i64 (reg iv) cd) ::
        .blk (.br (bn l)) (bn (l + 2)) [] :: r)) ?_ ?_
      · simpa only [truth_ofBool, decide_eq_true hc, ite_true] using hB
      simp only [truth_ofBool, decide_eq_true hc, ite_true]
      refine run3 res (.ins (st' := st4) (fun rc _ => ?_) (.br hH h4))
      have hi' : (BitVec.ofNat 64 i).toNat = i := by
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hi]
      have h5 := step_incr rc st3 cb.n hiv3 ((od.eval ft).trans ed) (by rw [hi']; exact hsum)
      rw [hi'] at h5; exact h5

end LeanNative.Loop
