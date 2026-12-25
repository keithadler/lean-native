import LeanNative.Driver.LifeSlabs
import LeanNative.Driver.LifeBands
import LeanNative.Roadmap.Loop.MatmulParPack
import LeanNative.Roadmap.Loop.WrapPipe

/-! The stage for the bands on threads keeps its obligation. -/

namespace LeanNative.Life
open Loop KRules

/-- Rounds that fill slices of `8 * m` bytes, one after the other. As `E3.slices_run`, for 64-bit words. -/
theorem word_slices {P : Par} {m N n : Nat} {F : Nat → W} {xs : List Arg} (hk : P.kind = .slices (8*m))
    (hi : (initVars 0 P.params xs []).2 = true) (hN : EvN (P.vars0 xs) P.count N) (hz : N*(8*m) < 2^63)
    (hm : 0 < m) (hx : P.idx ≠ 0) (ha : (Ty.i64,0) ∉ P.elem.assigned)
    (r0 : ((P.vars0 xs).get (.i64,0)).toNat = n)
    (hs : ∀ k t, k < N → t.ok = true → (t.bufs.get 0).size = N*m*8 → Val t 0 n → Val t P.idx k →
      (P.elem.exec (inputBuf xs) t).ok = true ∧
      ∀ x, atW (P.elem.exec (inputBuf xs) t) 0 x = if k*m ≤ x ∧ x < k*m+m then F x else atW t 0 x) :
    P.seq.inBounds xs = true ∧ P.Splittable xs ∧ P.seq.outSize xs = BitVec.ofNat 64 (N*m*8) ∧
      ∃ B, P.seq.denote xs = .buf B ∧ B.size = N*m*8 ∧ ∀ x, x < N*m → word B x = F x := by
  have hz' : N*(8*m) = N*m*8 := by rw [Nat.mul_comm 8 m,Nat.mul_assoc]
  have hNm : N ≤ N*m := Nat.le_mul_of_pos_right N hm
  have hp : P.seq.params = P.params := by unfold Par.seq; rw [hk]
  have hb : P.seq.body = .for_ P.idx (lit64 0) P.count (lit64 1) P.elem := by unfold Par.seq; rw [hk]
  have ho : P.seq.out = .into (.bin .mul P.count (.lit (BitVec.ofNat 64 (8*m)))) := by
    unfold Par.seq; rw [hk]; rfl
  have hr : P.rounds xs = N := hN
  have hsz : P.seq.outSize xs = BitVec.ofNat 64 (N*m*8) := by
    rw [Par.seq_outSize,Par.total,hk,hr]; exact congrArg _ hz'
  have hse : (Exp.eval (initVars 0 P.seq.params xs []).1 (.bin .mul P.count (.lit (BitVec.ofNat 64 (8*m))))).toNat =
      N*m*8 := by
    have : P.seq.outSize xs = Exp.eval (initVars 0 P.seq.params xs []).1 (.bin .mul P.count (.lit (BitVec.ofNat 64 (8*m)))) := by
      unfold K.outSize; rw [ho]
    rw [← this,hsz]; exact (BitVec.toNat_ofNat ..).trans (Nat.mod_eq_of_lt (by change _ < 2^64; omega))
  obtain ⟨b0,ok0⟩ := Hist.start_into (k := P.seq) (xs := xs) (z := N*m*8) ho (by rw [hp]; exact hi) (by omega) hse
  have v0 : (P.seq.start xs).vars = P.vars0 xs := by
    unfold K.start; rw [ho,hp]; rfl
  have key : (P.seq.body.exec (inputBuf xs) (P.seq.start xs)).ok = true ∧
      ∀ x, x < N*m → atW (P.seq.body.exec (inputBuf xs) (P.seq.start xs)) 0 x = F x := by
    have hz1 : ((P.seq.start xs).bufs.get 0).size = N*m*8 := by rw [b0,size_zeros]
    have r0' : Val (P.seq.start xs) 0 n := by unfold Val EvN; rw [v0]; exact r0
    have hN' : EvN (P.seq.start xs).vars P.count N := by rw [v0]; exact hN
    rw [hb]
    generalize P.seq.start xs = s at ok0 hz1 r0' hN' ⊢
    have := for_rule (inp := inputBuf xs) (x := P.idx) (lo := lit64 0) (hi := P.count) (step := lit64 1) (s := s)
      (body := P.elem) (fun k t => ∀ x, x < k*m → atW t 0 x = F x)
      (EvN.lit 0 (by omega)) hN' (EvN.lit 1 (by omega)) (by omega) (by omega) ok0 (fun _ _ _ h => h)
      (fun x hx => by omega) ?_
    · rw [trip_to] at this; exact this
    · intro k t hk' T ht A h
      rw [Nat.zero_add,Nat.mul_one] at hk' h
      obtain ⟨h1,h2⟩ := hs k t hk' ht ((A.size 0).trans hz1)
        ((congrArg BitVec.toNat (A.vars _ (fun e => hx (Prod.mk.inj e).2.symm) ha)).trans r0') h
      refine ⟨h1,fun x hx => ?_⟩
      rw [Nat.succ_mul] at hx
      rw [h2]
      by_cases c : x < k*m
      · rw [ite_eq_right (by omega)]; exact T x c
      · rw [ite_eq_left (by omega)]
  obtain ⟨j1,j2⟩ := Hist.into_result (k := P.seq) (xs := xs) ho ⟨key.1,rfl⟩
  refine ⟨j1,?_,hsz,_,j2,?_,key.2⟩
  · unfold Par.Splittable; rw [hk,hr]; exact hz
  · rw [exec_size,b0,size_zeros]

theorem slab_side {W n : Nat} (h : n ∈ slabSides W) : n = 64*64 ∨ n = 64*128 := by
  unfold slabSides at h; split at h <;> simp at h <;> omega

theorem slab_of {w : Nat} (h : 64*w = 64*64 ∨ 64*w = 64*128) : ∃ H, Slab w H := by
  rcases h with h | h
  · obtain rfl : w = 64 := by omega
    exact ⟨128,by decide,by decide,by decide,⟨32,rfl⟩,by decide⟩
  · obtain rfl : w = 128 := by omega
    exact ⟨64,by decide,by decide,by decide,⟨128,rfl⟩,by decide⟩

theorem truth_or (a b : Exp .i1) (env : Env) :
    truth ((Exp.bin .or_ a b).eval env) = (truth (a.eval env) || truth (b.eval env)) := by
  change truth (a.eval env ||| b.eval env) = _
  generalize a.eval env = x; generalize b.eval env = y
  revert x y; decide

theorem go_side {env : Env} {n : Nat} (hn : EvN env (q 0) n) : ∀ l : List Nat, (∀ m ∈ l, m < 2^64) →
    truth ((l.foldr (fun n e => .bin .or_ (.cmp .eq (q 0) (lit n)) e) (.lit 0) : Exp .i1).eval env) = true → n ∈ l
  | [], _, h => by cases h
  | m::l, b, h => by
    rw [List.foldr_cons,truth_or] at h
    rcases (Bool.or_eq_true _ _).mp h with h | h
    · have e : n = m := of_decide_eq_true ((cmpEq hn (.lit m (b m (by simp)))).symm.trans h)
      simp [e]
    · exact List.mem_cons_of_mem _ (go_side hn l (fun m h => b m (by simp [h])) h)

theorem args_size {n : Nat} {g : ByteArray} (l : n < 2^31) :
    ((initVars 0 bands.params (args n g) []).1.get (.i64,0)).toNat = n := by
  change (BitVec.ofNat 64 n).toNat = n
  rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]

set_option maxHeartbeats 1500000 in
theorem slabs_seq {w H : Nat} {g : ByteArray} (a : Slab w H) (b : Binary (64*w) g) :
    slabs.seq.inBounds (args (64*w) g) = true ∧ slabs.Splittable (args (64*w) g) ∧
    slabs.seq.outSize (args (64*w) g) = BitVec.ofNat 64 g.size ∧ slabs.seq.denote (args (64*w) g) = .buf (life (64*w) g) := by
  obtain ⟨N,hN⟩ := a.div
  have area := a.area; have wl := a.low; have l := a.lim; have hp := a.pos
  have lim : 64*cells w < 2^63 := by
    have x := Nat.mul_le_mul (show 64*w ≤ 2^31-1 by omega) (show 64*w ≤ 2^31-1 by omega)
    rw [Nat.mul_left_comm (64*w) 64 w] at x; unfold cells; omega
  have total : N*65536*8 = 64*cells w := by
    have e : N*(H*(64*w)) = 64*w*(64*w) := by rw [← Nat.mul_assoc,Nat.mul_comm N H,← hN]
    rw [Nat.mul_left_comm H,area] at e
    unfold cells; rw [Nat.mul_left_comm 64 (64*w) w,← e]; omega
  have few : N ≤ 64*w := by rw [hN];exact Nat.le_mul_of_pos_left _ hp
  have v0 : EvN (slabs.vars0 (args (64*w) g)) (q 0) (64*w) := args_size l
  have cnt : EvN (slabs.vars0 (args (64*w) g)) slabs.count N := by
    have r := (rows_eval (s := {vars := slabs.vars0 (args (64*w) g)}) (j := 1) a (Val.fine v0 (by decide))).now
    refine (E3.udiv_ok v0 r).to ?_
    rw [hN]; exact Nat.mul_div_cancel_left _ hp
  have sz : g.size = 64*cells w := b.1.trans (Nat.mul_left_comm ..)
  obtain ⟨h1,h2,h3,B,h4,h5,h6⟩ := word_slices (P := slabs) (m := 65536) (N := N) (n := 64*w) (F := word (life (64*w) g))
    (xs := args (64*w) g) rfl rfl cnt (by omega) (by decide) (by decide) (by decide +kernel) v0 (by
      intro k t hk ok z size vk
      have e := Nat.mul_le_mul_left H (show k+1 ≤ N by omega)
      rw [← hN,Nat.mul_succ,Nat.mul_comm H k] at e
      exact slab_round (inputBuf (args (64*w) g)) a ok size vk e b (z.trans total) lim)
  refine ⟨h1,h2,by rw [h3,total,sz],h4.trans (congrArg Res.buf ?_)⟩
  have r : Binary (64*w) (life (64*w) g) := (passes_correct b 8).1
  refine ext_rd (w := .i64) (n := N*65536) (by decide) ?_ ?_ h6
  · rw [h5]; rfl
  · rw [r.1,Nat.mul_left_comm (64*w) 64 w]; exact total.symm

theorem slab_stage_fits (W : Nat) (n : Nat) (g : ByteArray) (pos : 0 < n) (multiple : 64 ∣ n) (lim : n < 2^31)
    (b : Binary n g) : slabStage.Fits W (args n g) := by
  obtain ⟨c1,c2,_⟩ := bands_correct n g pos multiple lim b
  refine ⟨c1,fun go => ?_⟩
  have side : n ∈ slabSides W := go_side (args_size lim) _ (by
    intro m h; have := slab_side h; omega) go
  obtain ⟨w,rfl⟩ := multiple
  obtain ⟨H,a⟩ := slab_of (slab_side side)
  obtain ⟨h1,h2,h3,h4⟩ := slabs_seq a b
  exact ⟨h1,h2,h3,h4.trans c2.symm⟩

#print axioms slab_stage_fits
end LeanNative.Life
