import LeanNative.Driver.LifeBandK
import LeanNative.Roadmap.Loop.Static
import LeanNative.Roadmap.Loop.Into

/-!
# A private buffer inside the slice of a round

A round on a thread may not allocate, but it may use its own slice of the output as it likes. `housed` turns the accesses
to buffer 1 (`2 ^ 18` bytes) into accesses to the bytes from `roomAt` on of slice `q 4` (`2 ^ 19` bytes) of buffer 0.
`housed_exec`: if the program with the private buffer keeps to it, the other one does the same, and changes nothing else.
-/

namespace LeanNative.Life
open Loop KRules Backend.TargetIR

def sliceBytes : Nat := 2^19
def roomBytes : Nat := 2^18
/-- The first byte of the room in the slice. -/
def roomAt : Nat := 2^18-56
def sliceQ : Q := .bin .mul (q 4) (.lit (BitVec.ofNat 64 sliceBytes))
def inRoom (o : Q) : Q := .bin .add sliceQ (.bin .add (.lit (BitVec.ofNat 64 roomAt))
  (.bin .and_ o (.lit (BitVec.ofNat 64 (roomBytes-8)))))

def housed : Stmt → Stmt
  | .seq a b => .seq (housed a) (housed b)
  | .ite c a b => .ite c (housed a) (housed b)
  | .for_ x lo hi s b => .for_ x lo hi s (housed b)
  | .load w x (.priv _) o => .load w x (.priv 0) (inRoom o)
  | .store w _ o e => .store w 0 (inRoom o) e
  | .vload n w x (.priv _) o => .vload n w x (.priv 0) (inRoom o)
  | .vstore n w _ o e => .vstore n w 0 (inRoom o) e
  | s => s

/-- Surely a multiple of 8. -/
def by8 : {w : IntWidth} → Exp w → Bool
  | _, .lit v => v.toNat % 8 == 0
  | _, .bin .add a b => by8 a && by8 b
  | _, .bin .mul a b => by8 a || by8 b
  | _, _ => false

/-- Only buffer 1 is used, at multiples of 8, and variable 4 stays. -/
def fitsRoom : Stmt → Bool
  | .skip => true
  | .seq a b | .ite _ a b => fitsRoom a && fitsRoom b
  | .for_ x _ _ _ b => x != 4 && fitsRoom b
  | .set _ x _ => x != 4
  | .vset .. => true
  | .lane _ _ x _ _ => x != 4
  | .load _ x (.inp _) _ => x != 4
  | .load w x (.priv b) o => x != 4 && b == 1 && by8 o && decide (0 < w.byteSize)
  | .vload _ _ _ (.inp _) _ => true
  | .vload n w _ (.priv b) o => b == 1 && by8 o && decide (0 < n*w.byteSize)
  | .store w b o _ => b == 1 && by8 o && decide (0 < w.byteSize)
  | .vstore n w b o _ => b == 1 && by8 o && decide (0 < n*w.byteSize)
  | _ => false

theorem by8_eval (env : Env) {w : IntWidth} (e : Exp w) (hw : 8 ∣ 2^w.bits) (h : by8 e = true) :
    8 ∣ (e.eval env).toNat := by
  induction e with
  | lit v => simp only [by8,beq_iff_eq] at h; exact Nat.dvd_of_mod_eq_zero h
  | bin op a b iha ihb =>
    cases op <;> simp only [by8,Bool.and_eq_true,Bool.or_eq_true,Bool.false_eq_true] at h
    · change 8 ∣ (a.eval env+b.eval env).toNat
      rw [BitVec.toNat_add]
      exact (Nat.dvd_mod_iff hw).mpr (Nat.dvd_add (iha hw h.1) (ihb hw h.2))
    · change 8 ∣ (a.eval env*b.eval env).toNat
      rw [BitVec.toNat_mul]
      refine (Nat.dvd_mod_iff hw).mpr ?_
      rcases h with h | h
      · exact Nat.dvd_mul_right_of_dvd (iha hw h) _
      · exact Nat.dvd_mul_left_of_dvd (ihb hw h) _
  | _ => simp [by8] at h

theorem low_bits {o : Nat} (h : 8 ∣ o) (l : o < roomBytes) : o &&& (roomBytes-8) = o := by
  obtain ⟨k,rfl⟩ := h
  have e : roomBytes-8 = (2^15-1) <<< 3 := by decide
  rw [e,Nat.mul_comm,show k*8 = k <<< 3 by rw [Nat.shiftLeft_eq],← Nat.shiftLeft_and_distrib,Nat.and_two_pow_sub_one_eq_mod,
    Nat.mod_eq_of_lt (by unfold roomBytes at l;omega)]

/-! ## Bytes -/

/-- The bytes from `a` on of `d` are `b`; all others are those of `c`. -/
structure Room (a : Nat) (c b d : ByteArray) : Prop where
  size : b.size = roomBytes
  size' : d.size = c.size
  fits : a+roomBytes ≤ c.size
  inside : ∀ i, i < roomBytes → getB d (a+i) = getB b i
  outside : ∀ i, i < a ∨ a+roomBytes ≤ i → getB d i = getB c i
variable {a : Nat} {b c d : ByteArray}

theorem Room.read (h : Room a c b d) {n o : Nat} (l : o+n ≤ roomBytes) : readLE d (a+o) n = readLE b o n := by
  induction n generalizing o with
  | zero => rfl
  | succ n ih => rw [readLE,readLE,h.inside o (by omega),Nat.add_assoc a o 1,ih (by omega)]

theorem Room.set (h : Room a c b d) {o : Nat} (l : o < roomBytes) (v : UInt8) : Room a c (setB b o v) (setB d (a+o) v) := by
  have f := h.fits
  have lb : o < b.size := by rw [h.size];exact l
  have ld : a+o < d.size := by rw [h.size'];omega
  refine ⟨by rw [size_setB,h.size],by rw [size_setB,h.size'],f,?_,?_⟩
  · intro i hi; rw [getB_setB _ _ _ _ ld,getB_setB _ _ _ _ lb,h.inside i hi]
    by_cases e : i=o
    · rw [ite_eq_left (by omega),ite_eq_left e]
    · rw [ite_eq_right (by omega),ite_eq_right e]
  · intro i hi; rw [getB_setB _ _ _ _ ld,ite_eq_right (by omega),h.outside i hi]

theorem Room.write (h : Room a c b d) {n o : Nat} (l : o+n ≤ roomBytes) (v : Nat) :
    Room a c (writeLE b o n v) (writeLE d (a+o) n v) := by
  induction n generalizing o v b d with
  | zero => exact h
  | succ n ih => rw [writeLE,writeLE,Nat.add_assoc a o 1]; exact ih (h.set (by omega) _) (by omega) _

theorem Room.words (h : Room a c b d) {n o : Nat} (vs : List Nat) (l : o+vs.length*n ≤ roomBytes) :
    Room a c (writeWords b o n vs) (writeWords d (a+o) n vs) := by
  induction vs generalizing o b d with
  | nil => exact h
  | cons v vs ih =>
    rw [List.length_cons,Nat.succ_mul] at l
    rw [writeWords,writeWords,Nat.add_assoc a o n]; exact ih (h.write (by omega) _) (by omega)

/-! ## States -/

/-- `s` has a private buffer, `t` has it in slice `k` of the output, which was `c`. -/
structure Emb (k : Nat) (c : ByteArray) (s t : St) : Prop where
  vars : t.vars = s.vars
  ok : t.ok = true
  idx : s.vars.get (.i64,4) = BitVec.ofNat 64 k
  slice : (k+1)*sliceBytes < 2^63
  room : Room (k*sliceBytes+roomAt) c (s.bufs.get 1) (t.bufs.get 0)
variable {k : Nat} {s t : St}

set_option maxRecDepth 8192 in
theorem slice_mul {x : BitVec 64} (h : x = BitVec.ofNat 64 k) (sl : (k+1)*sliceBytes < 2^63) :
    (x*BitVec.ofNat 64 sliceBytes).toNat = k*sliceBytes := by
  rw [h]; clear h x
  have e : sliceBytes = 524288 := rfl
  rw [e] at sl ⊢
  rw [BitVec.toNat_mul,BitVec.toNat_ofNat,BitVec.toNat_ofNat]
  omega
set_option maxRecDepth 8192 in
theorem room_add {z y : BitVec 64} (h : z.toNat = k*sliceBytes) (sl : (k+1)*sliceBytes < 2^63) (l : y.toNat < roomBytes)
    (d : 8 ∣ y.toNat) :
    (z+(BitVec.ofNat 64 roomAt+(y &&& BitVec.ofNat 64 (roomBytes-8)))).toNat = k*sliceBytes+roomAt+y.toNat := by
  have e : (y &&& BitVec.ofNat 64 (roomBytes-8)).toNat = y.toNat := by
    rw [BitVec.toNat_and,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by decide)]
    exact low_bits d l
  rw [BitVec.toNat_add,BitVec.toNat_add,h,e,BitVec.toNat_ofNat]
  unfold sliceBytes roomBytes roomAt at *
  omega

theorem inRoom_eval (h : Emb k c s t) {o : Q} (o8 : by8 o = true) (l : (o.eval s.vars).toNat < roomBytes) :
    ((inRoom o).eval t.vars).toNat = k*sliceBytes+roomAt+(o.eval s.vars).toNat := by
  rw [h.vars]
  exact room_add (slice_mul h.idx h.slice) h.slice l (by8_eval _ o (by decide) o8)

theorem Emb.set (h : Emb k c s t) (v : Var) (x : v.1.Val) (e : v ≠ (.i64,4)) : Emb k c (s.setVar v x) (t.setVar v x) :=
  ⟨by change t.vars.set v x = s.vars.set v x; rw [h.vars],h.ok,(Env.get_set_ne _ _ (Ne.symm e)).trans h.idx,h.slice,h.room⟩
theorem Emb.need (h : Emb k c s t) {p r : Bool} (e : r = true) : Emb k c (s.need p) (t.need r) :=
  ⟨h.vars,by change (t.ok && r) = true; rw [h.ok,e]; rfl,h.idx,h.slice,h.room⟩

theorem loop_ok {f : Nat → St → St} (hf : ∀ i s, (f i s).ok = true → s.ok = true) (d : Nat) :
    ∀ n i s, (loop f d n i s).ok = true → s.ok = true
  | 0, _, _, h => h
  | n+1, i, s, h => hf i s (loop_ok hf d n _ _ h)

theorem Emb.loop {f g : Nat → St → St} (hf : ∀ i s, (f i s).ok = true → s.ok = true)
    (step : ∀ i s t, Emb k c s t → (f i s).ok = true → Emb k c (f i s) (g i t)) (d : Nat) :
    ∀ n i s t, Emb k c s t → (loop f d n i s).ok = true → Emb k c (Loop.loop f d n i s) (Loop.loop g d n i t)
  | 0, _, _, _, h, _ => h
  | n+1, i, s, t, h, o => Emb.loop hf step d n _ _ _ (step i s t h (loop_ok hf d n _ _ o)) o

theorem and_ok {x y : Bool} (h : (x && y) = true) : x = true ∧ y = true := by simpa using h

theorem Emb.src (h : Emb k c s t) {o : Q} {n : Nat} (o8 : by8 o = true) (hn : 0 < n)
    (l : (o.eval s.vars).toNat+n ≤ (s.bufs.get 1).size) :
    ((inRoom o).eval t.vars).toNat = k*sliceBytes+roomAt+(o.eval s.vars).toNat ∧
    k*sliceBytes+roomAt+(o.eval s.vars).toNat+n ≤ (t.bufs.get 0).size := by
  have f := h.room.fits
  rw [h.room.size] at l
  exact ⟨inRoom_eval h o8 (by omega),by rw [h.room.size'];omega⟩

theorem Emb.change (h : Emb k c s t) {f g : ByteArray → ByteArray} (r : Room (k*sliceBytes+roomAt) c (f (s.bufs.get 1)) (g (t.bufs.get 0))) :
    Emb k c {s with bufs := s.bufs.modify 1 f} {t with bufs := t.bufs.modify 0 g} := by
  have z1 : 0 < (s.bufs.get 1).size := by rw [h.room.size];decide
  have z0 : 0 < (t.bufs.get 0).size := by have := h.room.fits; rw [h.room.size']; unfold roomBytes at this;omega
  refine ⟨h.vars,h.ok,h.idx,h.slice,?_⟩
  change Room _ c (Bufs.get (s.bufs.modify 1 f) 1) (Bufs.get (t.bufs.modify 0 g) 0)
  rw [get_modify _ _ _ _ (lt_of_get_size z1),get_modify _ _ _ _ (lt_of_get_size z0),ite_eq_left rfl,ite_eq_left rfl]
  exact r

set_option maxHeartbeats 1000000 in
theorem housed_exec (inp : Nat → ByteArray) (p : Stmt) (fit : fitsRoom p = true) (h : Emb k c s t)
    (ok : (p.exec inp s).ok = true) : Emb k c (p.exec inp s) ((housed p).exec inp t) := by
  induction p generalizing s t with
  | skip => exact h
  | seq a b iha ihb =>
    have fit := and_ok fit
    exact ihb fit.2 (iha fit.1 h ((exec_later inp b _).1 ok)) ok
  | ite x a b iha ihb =>
    have fit := and_ok fit
    simp only [housed,Stmt.exec] at ok ⊢
    rw [h.vars]; split
    · next e => rw [ite_eq_left e] at ok; exact iha fit.1 h ok
    · next e => rw [ite_eq_right e] at ok; exact ihb fit.2 h ok
  | for_ x lo hi st body ih =>
    have fit := and_ok fit
    have x4 : ((.i64,x) : Var) ≠ (.i64,4) := by have := fit.1; simp at this; simp [this]
    simp only [housed,Stmt.exec] at ok ⊢
    rw [h.vars]
    refine Emb.set ?_ _ _ x4
    have mono : ∀ i (s : St), (body.exec inp (s.setVar (.i64,x) (BitVec.ofNat 64 i))).ok = true → s.ok = true :=
      fun i s o => (exec_later inp body (s.setVar (.i64,x) (BitVec.ofNat 64 i))).1 o
    have ok' := loop_ok mono _ _ _ _ ok
    exact Emb.loop mono (fun i s t h o => ih fit.2 (h.set _ _ x4) o) _ _ _ _ _ (h.need (and_ok ok').2) ok
  | set w x e =>
    have x4 : x ≠ 4 := by simpa [fitsRoom] using fit
    simp only [housed,Stmt.exec]; rw [h.vars]
    exact h.set _ _ (by intro e; exact x4 (Prod.mk.inj e).2)
  | vset n w x e => simp only [housed,Stmt.exec]; rw [h.vars]; exact h.set _ _ (by intro e; cases (Prod.mk.inj e).1)
  | lane n w x e i =>
    have x4 : x ≠ 4 := by simpa [fitsRoom] using fit
    simp only [housed,Stmt.exec]; rw [h.vars]
    exact h.set _ _ (by intro e; exact x4 (Prod.mk.inj e).2)
  | load w x src o =>
    have ok' := (and_ok ok).2
    cases src with
    | inp j =>
      have x4 : x ≠ 4 := by simpa [fitsRoom] using fit
      simp only [housed,Stmt.exec]; rw [h.vars]
      exact (h.need ok').set _ _ (by intro e; exact x4 (Prod.mk.inj e).2)
    | priv b =>
      simp only [fitsRoom,Bool.and_eq_true,bne_iff_ne,beq_iff_eq,decide_eq_true_eq] at fit
      obtain ⟨⟨⟨x4,rfl⟩,o8⟩,pos⟩ := fit
      have l := of_decide_eq_true ok'
      obtain ⟨e1,e2⟩ := h.src o8 pos l
      simp only [housed,Stmt.exec]; rw [e1]
      change Emb k c _ (St.setVar _ (.int w,x) (BitVec.ofNat w.bits (readLE (t.bufs.get 0) _ _)))
      rw [h.room.read (by rw [← h.room.size];exact l)]
      exact (h.need (decide_eq_true e2)).set _ _ (by intro e; exact x4 (Prod.mk.inj e).2)
  | vload n w x src o =>
    have ok' := (and_ok ok).2
    cases src with
    | inp j =>
      simp only [housed,Stmt.exec]; rw [h.vars]
      exact (h.need ok').set _ _ (by intro e; cases (Prod.mk.inj e).1)
    | priv b =>
      simp only [fitsRoom,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at fit
      obtain ⟨⟨rfl,o8⟩,pos⟩ := fit
      have l := of_decide_eq_true (and_ok ok').1
      obtain ⟨e1,e2⟩ := h.src o8 pos l
      simp only [housed,Stmt.exec]; rw [e1]
      have eq : (Vector.ofFn fun i : Fin n => BitVec.ofNat w.bits (readLE (t.bufs.get 0) (k*sliceBytes+roomAt+(o.eval s.vars).toNat+i.val*w.byteSize) w.byteSize)) =
          Vector.ofFn fun i : Fin n => BitVec.ofNat w.bits (readLE (s.bufs.get 1) ((o.eval s.vars).toNat+i.val*w.byteSize) w.byteSize) := by
        congr 1; funext i
        have := Nat.mul_le_mul_right w.byteSize (show i.val+1 ≤ n by omega)
        rw [Nat.succ_mul] at this
        change _ ≤ (s.bufs.get 1).size at l; rw [h.room.size] at l
        rw [Nat.add_assoc _ (o.eval s.vars).toNat,h.room.read (by omega)]
      change Emb k c _ (St.setVar _ (.vec n w,x) (Vector.ofFn fun i : Fin n => BitVec.ofNat w.bits (readLE (t.bufs.get 0) _ _)))
      rw [eq]
      refine (h.need ?_).set _ _ (by intro e; cases (Prod.mk.inj e).1)
      rw [(and_ok ok').2]; exact (Bool.and_true _).trans (decide_eq_true e2)
  | store w b o e =>
    simp only [fitsRoom,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at fit
    obtain ⟨⟨rfl,o8⟩,pos⟩ := fit
    simp only [housed,Stmt.exec] at ok ⊢
    split at ok
    · next l =>
      obtain ⟨e1,e2⟩ := h.src o8 pos l
      rw [e1,ite_eq_left e2,ite_eq_left l,show e.eval t.vars = e.eval s.vars from congrArg (fun v => e.eval v) h.vars]
      exact h.change (f := fun b => writeLE b (o.eval s.vars).toNat w.byteSize (e.eval s.vars).toNat)
          (g := fun b => writeLE b (k*sliceBytes+roomAt+(o.eval s.vars).toNat) w.byteSize (e.eval s.vars).toNat)
          (h.room.write (by rw [← h.room.size];exact l) _)
    · have := (and_ok ok).2; cases this
  | vstore n w b o e =>
    simp only [fitsRoom,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at fit
    obtain ⟨⟨rfl,o8⟩,pos⟩ := fit
    simp only [housed,Stmt.exec] at ok ⊢
    split at ok
    · next l =>
      have l' := of_decide_eq_true (and_ok l).1
      obtain ⟨e1,e2⟩ := h.src o8 pos l'
      rw [e1,ite_eq_left l,ite_eq_left (by rw [(and_ok l).2,decide_eq_true e2];rfl),
        show e.eval t.vars = e.eval s.vars from congrArg (fun v => e.eval v) h.vars]
      exact h.change (f := fun b => writeWords b (o.eval s.vars).toNat w.byteSize ((e.eval s.vars).toList.map BitVec.toNat))
        (g := fun b => writeWords b (k*sliceBytes+roomAt+(o.eval s.vars).toNat) w.byteSize ((e.eval s.vars).toList.map BitVec.toNat))
        (h.room.words _ (by rw [← h.room.size,List.length_map,Vector.length_toList];exact l'))
    · have := (and_ok ok).2; cases this
  | _ => cases fit

#print axioms housed_exec
end LeanNative.Life
