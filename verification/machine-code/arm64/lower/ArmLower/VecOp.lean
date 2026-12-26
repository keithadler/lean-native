import ArmLower.OpProof
import ArmLower.Sve

/-!
# One vector operation

`vset d r` puts `r.eval` into the vector register `d`; also bit counting, and memory accesses of 16
bytes.
-/

namespace ArmLower

open Arm64 Arm64.Sve Arm64.Sve.Arith AsmCore Feas LeanNative.Loop.Mach LeanNative.Backend.TargetIR
open LeanNative.Loop hiding St

variable {wr : BitVec 64 → Prop} {K : List Nat} {s : St} {P : St → Prop} {k : Nat}

theorem okK_iff : okK k = true ↔ k = 32 ∨ k = 64 := by simp [okK]

/-! ## Lanes -/

theorem x_add_sub (h : k = 32 ∨ k = 64) (u : Bool) (d n m : BitVec 5) :
    execInstPure (same u (size k) 0x10 d n m) s = (s.writeVReg128 d (vec k fun i =>
      if u then laneAt k (s.readVReg128 n) i - laneAt k (s.readVReg128 m) i
      else laneAt k (s.readVReg128 n) i + laneAt k (s.readVReg128 m) i)).advancePC := by
  have e : execInstPure (same u (size k) 0x10 d n m) s = (s.writeVReg128 d
      (zipSimdLanes true k (s.readVReg128 n) (s.readVReg128 m) fun a b => if u then a - b else a + b)).advancePC := by
    rcases h with rfl | rfl <;> rfl
  rw [e, zip_eq h]
  congr 3
  funext i
  cases u
  · exact (BitVec.setWidth_add _ _ (by omega)).trans (by simp [BitVec.setWidth_setWidth_of_le _ (show k ≤ 128 by omega)])
  · refine BitVec.eq_of_toNat_eq ?_
    have h1 := (laneAt k (s.readVReg128 n) i).isLt
    have h2 := (laneAt k (s.readVReg128 m) i).isLt
    rcases h with rfl | rfl <;> simp [BitVec.toNat_sub] <;> omega

/-- The comparison of the model that `op` turns into, with the operands swapped for orders. -/
theorem x_lanes (h : k = 32 ∨ k = 64) (u : Bool) (op : BitVec 5) (d n m : BitVec 5) (f : BitVec k → BitVec k → Bool)
    (g : BitVec 128 → BitVec 128 → Bool) (hg : ∀ a b : BitVec k, g (a.setWidth 128) (b.setWidth 128) = f a b)
    (e : execInstPure (same u (size k) op d n m) s = (s.writeVReg128 d
      (zipSimdLanes true k (s.readVReg128 n) (s.readVReg128 m) fun a b => if g a b then low k else 0#128)).advancePC) :
    execInstPure (same u (size k) op d n m) s = (s.writeVReg128 d (vec k fun i =>
      mask k (f (laneAt k (s.readVReg128 n) i) (laneAt k (s.readVReg128 m) i)))).advancePC := by
  rw [e, zip_eq h]
  congr 3
  funext i
  rw [hg, mask]
  split
  · rcases h with rfl | rfl <;> decide
  · simp

theorem mask_not (hk : 0 < k) (f : Nat → Bool) : ~~~vec k (fun i => mask k (f i)) = vec k fun i => mask k (!f i) := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  have := Nat.mod_lt j hk
  rw [BitVec.getLsbD_not, vec_bit, vec_bit]
  cases f (j / k) <;> simp [mask, hj, this]

section
variable {d a b : Nat} (hd : d < 16) (hk : okK k = true)
include hd hk

theorem vcmp_goes (op : CmpOp) : Goes wr [48 + d] (vcmp k d a b op) s fun u =>
    vg u (16 + d) = vec k fun i => mask k (op.eval (laneAt k (vg s (16 + a)) i) (laneAt k (vg s (16 + b)) i)) := by
  have h := okK_iff.1 hk
  have hm : 48 + d = 32 + (16 + d) := by omega
  have hK : 32 + (16 + d) ∈ [48 + d] := by simp; omega
  have eq : execInstPure (same true (size k) 0x11 (v d) (v a) (v b)) s = (s.writeVReg128 (v d) (vec k fun i =>
      mask k (laneAt k (vg s (16 + a)) i == laneAt k (vg s (16 + b)) i))).advancePC := by
    refine x_lanes h true 0x11 _ _ _ (· == ·) (· == ·) (fun x y => ?_) (by rcases h with rfl | rfl <;> rfl)
    rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq]
    refine ⟨fun e => ?_, fun e => by rw [e]⟩
    have := congrArg (·.setWidth k) e
    simpa [BitVec.setWidth_setWidth_of_le _ (show k ≤ 128 by omega)] using this
  cases op with
  | eq => exact .vone (by omega) hK eq nofun
  | ne =>
    refine Goes.after (is := [_]) (.vone (by omega) hK eq nofun) (fun _ h => h) ?_
    intro u _ hu
    refine Goes.imp (.vone (v := ~~~vg u (16 + d)) (by omega) hK rfl nofun) fun t ht => ?_
    rw [ht, hu, mask_not (by omega)]; rfl
  | ult =>
    exact .vone (by omega) hK (x_lanes h true 6 _ _ _ (fun x y => y.ult x) (fun x y => y.ult x)
      (fun x y => widen_ult (by omega) _ _) (by rcases h with rfl | rfl <;> rfl)) nofun
  | ule =>
    refine .vone (by omega) hK (x_lanes h true 7 _ _ _ (fun x y => y.ule x) (fun x y => y.ule x)
      (fun x y => ?_) (by rcases h with rfl | rfl <;> rfl)) nofun
    rw [BitVec.ule_eq_not_ult, BitVec.ule_eq_not_ult, widen_ult (by omega)]
  | slt =>
    exact .vone (by omega) hK (x_lanes h false 6 _ _ _ (fun x y => y.slt x)
      (fun x y => (y ^^^ 1#128 <<< (k - 1)).ult (x ^^^ 1#128 <<< (k - 1)))
      (fun x y => flip_slt h _ _) (by rcases h with rfl | rfl <;> rfl)) nofun
  | sle =>
    refine .vone (by omega) hK (x_lanes h false 7 _ _ _ (fun x y => y.sle x)
      (fun x y => (y ^^^ 1#128 <<< (k - 1)).ule (x ^^^ 1#128 <<< (k - 1)))
      (fun x y => ?_) (by rcases h with rfl | rfl <;> rfl)) nofun
    rw [BitVec.ule_eq_not_ult, flip_slt h, BitVec.sle_eq_not_slt]

end

theorem size_eq (h : k = 32 ∨ k = 64) : 8 <<< (size k).toNat = k := by rcases h with rfl | rfl <;> rfl

theorem vbin_goes {d a b : Nat} {op : VBin} (hd : d < 16) (h : k = 32 ∨ k = 64)
    (ho : (op == .and_ || op == .or_ || op == .xor || op == .add || op == .sub) = true) :
    Goes wr [48 + d] (vbin k d a b op) s fun u =>
      vg u (16 + d) = vec k fun i => op.eval (laneAt k (vg s (16 + a)) i) (laneAt k (vg s (16 + b)) i) := by
  have hK : 32 + (16 + d) ∈ [48 + d] := by simp; omega
  have bits : ∀ (f : ∀ {n}, BitVec n → BitVec n → BitVec n) (g : Bool → Bool → Bool) (_ : ∀ {n} (x y : BitVec n) j,
      j < n → (f x y).getLsbD j = g (x.getLsbD j) (y.getLsbD j)) (x y : BitVec 128),
      f x y = vec k fun i => f (laneAt k x i) (laneAt k y i) := by
    intro f g hf x y
    apply BitVec.eq_of_getLsbD_eq
    intro j hj
    have hk : 0 < k := by omega
    rw [vec_bit, hf _ _ _ hj, hf _ _ _ (Nat.mod_lt _ hk), laneAt_bit k x j hk, laneAt_bit k y j hk]
    simp [hj]
  cases op <;> first | exact absurd ho (by decide) | skip
  · exact .vone (by omega) hK (x_add_sub h false _ _ _) nofun
  · exact .vone (by omega) hK (x_add_sub h true _ _ _) nofun
  · exact Goes.imp (.vone (by omega) hK rfl nofun) fun u hu => hu.trans
      (bits (· &&& ·) (· && ·) (fun _ _ _ _ => BitVec.getLsbD_and) _ _)
  · exact Goes.imp (.vone (by omega) hK rfl nofun) fun u hu => hu.trans
      (bits (· ||| ·) (· || ·) (fun _ _ _ _ => BitVec.getLsbD_or) _ _)
  · exact Goes.imp (.vone (by omega) hK rfl nofun) fun u hu => hu.trans
      (bits (· ^^^ ·) (· ^^ ·) (fun _ _ _ _ => BitVec.getLsbD_xor) _ _)

theorem zr_field {r : Reg} (h : r = .xzr ∨ ∃ n < 31, r = x n) : s.readReg64 (Reg.fromZRBits (field r)) = s.readReg64 r := by
  rcases h with rfl | ⟨n, hn, rfl⟩
  · rfl
  · simp only [field, x, Reg.fromZRBits, ne31 hn]; rfl

theorem opR_reg {o : Opd Nat} (ho : okO o = true) : (opR 16 o).2 = .xzr ∨ ∃ n < 31, (opR 16 o).2 = x n := by
  cases o with
  | reg n => exact .inr ⟨n, by have : n < 16 := of_decide_eq_true ho; omega, rfl⟩
  | imm v =>
    rw [opR]
    split
    · exact .inl rfl
    · exact .inr ⟨16, by omega, rfl⟩

theorem x_dup (h : k = 32 ∨ k = 64) (r d : BitVec 5) :
    execInstPure (.simdInsDup true false (if k = 64 then 8 else 4) 1 r d) s =
      (s.writeVReg128 d (vec k fun _ => (s.readReg64 (Reg.fromZRBits r)).setWidth k)).advancePC := by
  have e : execInstPure (.simdInsDup true false (if k = 64 then 8 else 4) 1 r d) s =
      (s.writeVReg128 d (mapSimdLanes true k 0#128 fun _ =>
        (s.readReg64 (Reg.fromZRBits r)).setWidth 128 &&& low k)).advancePC := by
    rcases h with rfl | rfl <;> rfl
  rw [e, dup_eq h]
  congr 3
  funext i
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  simp [low_bit (.inr h), hj, show j < 128 by omega]

/-! ## Counting bits -/

theorem pop_goes {d : Nat} {r : Reg} (hd : d < 16) (hK : d ∈ K) (h32 : 32 ∈ K)
    (hr : r = .xzr ∨ ∃ n < 31, r = x n) :
    Goes wr K (pop d r) s fun u => rg u d = BitVec.ofNat 64 (ones (s.readReg64 r)) := by
  refine Goes.after (is := [_]) (.vone (d := 0) (v := (s.readReg64 (Reg.fromZRBits (field r))).setWidth 128)
    (by omega) h32 rfl nofun) (fun _ h => h) ?_
  intro u _ hu
  refine Goes.after (is := [_]) (.vone (d := 0) (v := cnt (vg u 0)) (by omega) h32 rfl nofun) (fun _ h => h) ?_
  intro u' _ hu'
  refine Goes.after (is := [_]) (.vone (d := 0) (v := BitVec.ofNat 128 (ones (s.readReg64 r))) (by omega) h32 ?_ nofun)
    (fun _ h => h) ?_
  · rw [← pop_eq, ← zr_field hr, ← hu, ← hu']
    exact congrArg (fun a => (u'.writeVReg128 0 (a &&& low 8)).advancePC)
      (loop_range 8 0#128 fun i acc => acc + ((vg u' 0 >>> (i * 8)) &&& low 8))
  intro w _ hw
  refine .val (v := (vg w 0).setWidth 64) (by omega) hK ?_ ?_ nofun
  · have : Reg.fromZRBits (BitVec.ofNat 5 d) = x d := by simp [Reg.fromZRBits, x, ne31 (show d < 31 by omega)]
    rw [← this]; rfl
  · have := ones_le (s.readReg64 r)
    rw [hw]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
    omega

/-! ## A lane as a word -/

theorem lane_goes {d i a : Nat} (hd : d < 16) (hK : d ∈ K) (hk : okK k = true) (hi : i < 128 / k) :
    Goes wr K (ins (.set d (.lane k i a))) s fun u => rg u d = (laneAt k (vg s (16 + a)) i).setWidth 64 := by
  have h := okK_iff.1 hk
  have e : Reg.fromZRBits (BitVec.ofNat 5 d) = x d := by simp [Reg.fromZRBits, x, ne31 (show d < 31 by omega)]
  have hv : ((vg s (16 + a) >>> (i * k)) &&& low k).setWidth 64 = (laneAt k (vg s (16 + a)) i).setWidth 64 := by
    rw [laneAt_wide h, BitVec.setWidth_setWidth_of_le _ (by omega)]
  rcases h with rfl | rfl
  · refine .val (v := ((((vg s (16 + a) >>> (i * 32)) &&& low 32).setWidth 64).setWidth 32).setWidth 64) (by omega) hK ?_
      ?_ nofun
    · rw [← e]
      have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
      rcases this with rfl | rfl | rfl | rfl <;> rfl
    · rw [hv, BitVec.setWidth_setWidth_of_le (l := 64) _ (by omega), BitVec.setWidth_eq]
  · refine .val (by omega) hK ?_ hv nofun
    rw [← e]
    have : i = 0 ∨ i = 1 := by omega
    rcases this with rfl | rfl <;> rfl

/-! ## Accesses of 16 bytes -/

theorem rdN_split (m : FlatMem) (p q : Nat) : ∀ a,
    rdN m a (p + q) = rdN m a p + 256 ^ p * rdN m (a + BitVec.ofNat 64 p) q := by
  induction p with
  | zero => intro a; simp [rdN]
  | succ p ih =>
    intro a
    have : a + 1 + BitVec.ofNat 64 p = a + BitVec.ofNat 64 (p + 1) := by
      rw [Nat.add_comm p, BitVec.ofNat_add, BitVec.add_assoc]; rfl
    rw [show p + 1 + q = p + q + 1 by omega, rdN, rdN, ih, this, Nat.pow_succ, Nat.mul_add,
      Nat.mul_comm (256 ^ p) 256, Nat.mul_assoc, Nat.add_assoc]

theorem wrN_split (p q : Nat) : ∀ (m : FlatMem) a v,
    wrN m a (p + q) v = wrN (wrN m a p v) (a + BitVec.ofNat 64 p) q (v / 256 ^ p) := by
  induction p with
  | zero => intro m a v; simp [wrN]
  | succ p ih =>
    intro m a v
    have : a + 1 + BitVec.ofNat 64 p = a + BitVec.ofNat 64 (p + 1) := by
      rw [Nat.add_comm p, BitVec.ofNat_add, BitVec.add_assoc]; rfl
    rw [show p + 1 + q = p + q + 1 by omega, wrN, wrN, ih, this, Nat.div_div_eq_div_mul, Nat.pow_succ,
      Nat.mul_comm (256 ^ p)]

theorem wrN_mod (n : Nat) : ∀ (m : FlatMem) a v, wrN m a n (v % 256 ^ n) = wrN m a n v := by
  induction n with
  | zero => intros; rfl
  | succ n ih =>
    intro m a v
    have h : BitVec.ofNat 8 (v % 256 ^ (n + 1)) = BitVec.ofNat 8 v := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.pow_succ]
      exact Nat.mod_mod_of_dvd _ (Nat.dvd_mul_left _ _)
    rw [wrN, wrN, h, Nat.pow_succ, Nat.mul_comm, Nat.mod_mul_right_div_self, ih]

theorem read_quad (m : Mem) (a : BitVec 64) : m.read128 a = BitVec.ofNat 128 (rdN m.read8 a 16) := by
  have h0 : m.read64 a = _ := read_word m a .i64 rfl
  have h1 : m.read64 (a + 8#64) = _ := read_word m (a + 8#64) .i64 rfl
  have l0 := rdN_lt m.read8 8 a
  have l1 := rdN_lt m.read8 8 (a + 8#64)
  rw [Mem.read128, h0, h1, rdN_split _ 8 8]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_append, BitVec.toNat_ofNat, IntWidth.byteSize]
  rw [← Nat.shiftLeft_add_eq_or_of_lt (by omega), Nat.shiftLeft_eq]
  omega

theorem write_quad (m : Mem) (a : BitVec 64) (v : BitVec 128) :
    (m.write128 a v).read8 = wrN m.read8 a 16 v.toNat := by
  have h0 : (m.write64 a (v.extractLsb' 0 64)).read8 = _ := write_word m a .i64 rfl _
  have h1 : ((m.write64 a (v.extractLsb' 0 64)).write64 (a + 8#64) (v.extractLsb' 64 64)).read8 = _ :=
    write_word _ (a + 8#64) .i64 rfl _
  rw [Mem.write128, h1, h0, wrN_split 8 8]
  simp only [BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow, Nat.pow_zero, Nat.div_one, IntWidth.byteSize]
  rw [← wrN_mod 8 m.read8 a v.toNat, ← wrN_mod 8 _ _ (v.toNat / 256 ^ 8)]

theorem write_keepQ (m : Mem) (a : BitVec 64) (v : BitVec 128) (h : Span wr a 16) : Keep wr m (m.write128 a v) := by
  refine (write_keep m a .i64 rfl (v.extractLsb' 0 64) fun i hi => h i ?_).trans
    (write_keep _ (a + 8#64) .i64 rfl (v.extractLsb' 64 64) fun i hi => ?_)
  · exact Nat.lt_trans hi (by decide)
  · have hi : i < 8 := hi
    have := h (8 + i) (by omega)
    rwa [BitVec.ofNat_add, ← BitVec.add_assoc] at this

theorem x_ldrQ {d : BitVec 5} {md : AddrMode} {a : BitVec 64} (he : evalAddrMode s md = (a, none))
    (hs : checkAddrSPAligned s md = true) (hr : s.mem.canRead a 16 = true) :
    execInstPure (.ldrSimd .Q128 d md) s =
      (s.writeVReg128 d (BitVec.ofNat 128 (rdN s.mem.read8 a 16))).advancePC := by
  have hr' : s.mem.canRead a SimdMemSize.Q128.bytes = true := hr
  rw [← read_quad]
  simp only [execInstPure, hs, he, hr', Bool.not_true, Bool.false_eq_true, ite_false]
  rfl

theorem x_strQ {d : BitVec 5} {md : AddrMode} {a : BitVec 64} (he : evalAddrMode s md = (a, none))
    (hs : checkAddrSPAligned s md = true) (hr : s.mem.canWrite a 16 = true) :
    execInstPure (.strSimd .Q128 d md) s = (s.setMem (s.mem.write128 a (s.vregs.regs d))).advancePC := by
  have hr' : s.mem.canWrite a SimdMemSize.Q128.bytes = true := hr
  simp only [execInstPure, hs, he, hr', Bool.not_true, Bool.false_eq_true, ite_false]
  rfl

/-! ## Compaction -/

theorem compress_goes {d c a : Nat} (hd : d < 16) (h : k = 32 ∨ k = 64) (hc : c < 16) (ha : a < 16) :
    Goes wr [48 + d] (vset d (.compress k c a)) s fun u =>
      vg u (16 + d) = vec k fun i => (kept k (vg s (16 + c)) (vg s (16 + a))).getD i 0 := by
  obtain ⟨p, e1, h1⟩ := x_ptrue h s
  refine Goes.after (is := [_]) (K := []) (P := fun u => ∀ e, e < count k u →
      activePredElem (u.readPReg 0) e (k / 8) = decide (e < 128 / k))
    (.step e1 nofun rfl ⟨rfl, rfl, rfl, fun _ _ _ => rfl, fun _ _ _ => rfl⟩ fun e he => ?_) (by simp) ?_
  · refine Eq.trans ?_ (h1 e he)
    refine (congrArg (activePredElem · e (k / 8)) (readP_writeP_same s 0 p)).trans (act_mask h s p e he)
  intro u hu h2
  obtain ⟨q, ps, e2, h3⟩ := x_cmpne h u (v c) h2
  refine Goes.after (is := [_]) (K := []) (P := fun t => ∀ e, e < count k t →
      activePredElem (t.readPReg 1) e (k / 8) = decide (e < 128 / k ∧ laneAt k (vg s (16 + c)) e ≠ 0))
    (.step e2 nofun rfl ⟨rfl, rfl, rfl, fun _ _ _ => rfl, fun _ _ _ => rfl⟩ fun e he => ?_) (by simp) ?_
  · rw [← hu.vreg (16 + c) (by omega) (by simp)]
    refine Eq.trans ?_ (h3 e he)
    refine (congrArg (activePredElem · e (k / 8)) (readP_writeP_same u 1 q)).trans (act_mask h u q e he)
  intro t ht h4
  obtain ⟨z, e3, h5⟩ := x_compact h t (vg s (16 + c)) (v a) (v d) h4
  refine .step e3 nofun rfl ⟨rfl, rfl, rfl, fun n hn hk => ?_, fun _ _ _ => rfl⟩ ?_
  · refine (writeZ_lo t (v d) _ z).trans (ite_eq_right fun e => hk ?_)
    rw [ofNat5_inj hn (by omega) e]; simp; omega
  · rw [← hu.vreg (16 + a) (by omega) (by simp), ← ht.vreg (16 + a) (by omega) (by simp)]
    exact writeZ_vec h t (v d) z _ h5

/-! ## All operations -/

theorem vset_goes {rd : BitVec 64 → Prop} {t : MSt Nat} {d : Nat} {r : VRhs Nat} (hd : d < 16)
    (hr : okVR r = true) (hs : Sim t s) (hp : Perms rd wr s.mem) (ho : r.Ok rd wr t) :
    Goes wr [48 + d, 16, 17, 32, 33] (vset d r) s fun u => vg u (16 + d) = r.eval t := by
  have hK : 32 + (16 + d) ∈ [48 + d, 16, 17, 32, 33] := by simp; omega
  have wide : ∀ {is : Arm} {P : St → Prop}, Goes wr [48 + d] is s P → Goes wr [48 + d, 16, 17, 32, 33] is s P :=
    fun ⟨u, a, b, c⟩ => ⟨u, a, b.mono (by simp), c⟩
  cases r with
  | mov a =>
    have ha : a < 16 := of_decide_eq_true hr
    refine Goes.imp (.vone (v := vg s (16 + a) ||| vg s (16 + a)) (by omega) hK rfl nofun) fun u hu => ?_
    rw [hu, BitVec.or_self, hs.v a ha]; rfl
  | splat k a =>
    simp only [okVR, Bool.and_eq_true] at hr
    have h := okK_iff.1 hr.1
    refine (opR_goes (k := 16) (by omega) hr.2).after (by simp) ?_
    rintro u hu ⟨-, h1⟩
    refine .vone (by omega) hK ?_ nofun
    rw [x_dup h, zr_field (opR_reg hr.2), h1, hs.ov hr.2]; rfl
  | bin k op a b =>
    simp only [okVR, Bool.and_eq_true, okV, decide_eq_true_eq] at hr
    refine (wide (vbin_goes hd (okK_iff.1 hr.1.1.2) hr.1.1.1)).imp fun u hu => ?_
    rw [hu, hs.v a hr.1.2, hs.v b hr.2]; rfl
  | cmp k op a b =>
    simp only [okVR, Bool.and_eq_true, okV, decide_eq_true_eq] at hr
    refine (wide (vcmp_goes hd hr.1.1 op)).imp fun u hu => ?_
    rw [hu, hs.v a hr.1.2, hs.v b hr.2]; rfl
  | blend c a b =>
    simp only [okVR, Bool.and_eq_true, okV, decide_eq_true_eq] at hr
    refine Goes.after (is := [_]) (K := [32]) (.vone (d := 0) (v := vg s (16 + a) &&& vg s (16 + c)) (by omega)
      (by simp) rfl nofun) (by simp) ?_
    intro u hu h1
    refine Goes.after (is := [_]) (K := [33]) (.vone (d := 1) (v := vg u (16 + b) &&& ~~~vg u (16 + c)) (by omega)
      (by simp) rfl nofun) (by simp) ?_
    intro u' hu' h2
    refine Goes.imp (.vone (v := vg u' 0 ||| vg u' 1) (by omega) hK rfl nofun) fun w hw => ?_
    rw [hw, h2, hu'.vreg 0 (by omega) (by simp), h1, hu.vreg _ (by omega) (by simp),
      hu.vreg _ (by omega) (by simp), hs.v a hr.1.2, hs.v b hr.2, hs.v c hr.1.1]
    rfl
  | ext n a b =>
    simp only [okVR, Bool.and_eq_true, okV, decide_eq_true_eq] at hr
    refine Goes.imp (.vone (v := ((vg s (16 + b) ++ vg s (16 + a) : BitVec 256) >>>
      ((BitVec.ofNat 4 n).toNat * 8)).setWidth 128) (by omega) hK rfl nofun) fun u hu => ?_
    rw [hu, hs.v a hr.1.2, hs.v b hr.2, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hr.1.1, Nat.mul_comm]; rfl
  | compress k c a =>
    simp only [okVR, Bool.and_eq_true, okV, decide_eq_true_eq] at hr
    refine (wide (compress_goes hd (okK_iff.1 hr.1.1) hr.1.2 hr.2)).imp fun u hu => ?_
    rw [hu, hs.v a hr.2, hs.v c hr.1.2]; rfl
  | load b o =>
    simp only [okVR, Bool.and_eq_true, decide_eq_true_eq] at hr
    refine (address_goes hr.1 hr.2).after (by simp) ?_
    rintro u hu ⟨h1, h2⟩
    rw [hs.x b hr.1, hs.ov hr.2] at h1
    refine Goes.imp (.vone (by omega) hK (x_ldrQ h1 h2 ?_) nofun) fun w hw => ?_
    · rw [canRead_iff, hu.mem]
      intro i hi
      exact (ho i hi).elim (hp.rd _) fun h => (hp.wr _ h).1
    · rw [hw, hu.mem, ← hs.m]; rfl

end ArmLower
