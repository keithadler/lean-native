import LeanNative.Driver.TailProof
import LeanNative.Roadmap.Loop.OwnDesc
import LeanNative.Roadmap.Loop.Own
import LeanNative.Roadmap.Loop.Lanes

/-!
# The program that overwrites its message computes the same bytes

`own_program`: started on a buffer that holds the message, `ownProgram` leaves there what
`InPlace.allSizes` writes into a new buffer. The invariant is `InPlace.Rel` of `InPlaceProof.lean`: what is
written agrees, and what is not yet written is still the message.
-/

set_option linter.unusedSimpArgs false

namespace LeanNative.Loop

open LeanNative.Backend.TargetIR
open LeanNative.InPlace
open LeanNative.KRules (q)

/-- A quiet statement reads the inputs 0 and 1 only. -/
theorem quiet_inputs {inp inp' : Nat → ByteArray} (h : ∀ j, j < 2 → inp j = inp' j) (c : Stmt)
    (hc : quiet c = true) (s : St) : c.exec inp s = c.exec inp' s := by
  induction c generalizing s with
  | skip | set | vset => rfl
  | seq a b ha hb =>
    obtain ⟨ca, cb⟩ := Bool.and_eq_true_iff.mp hc
    simp only [Stmt.exec]; rw [ha ca, hb cb]
  | load w x src off =>
    cases src with
    | priv => cases hc
    | inp u =>
      have hu : u < 2 := of_decide_eq_true (Bool.and_eq_true_iff.mp hc).1
      exact congrArg (fun b : ByteArray =>
        (s.need (decide ((off.eval s.vars).toNat + w.byteSize ≤ b.size))).setVar (.int w, x)
          (BitVec.ofNat w.bits (readLE b (off.eval s.vars).toNat w.byteSize))) (h u hu)
  | for_ x lo hi d body ih =>
    have e : (fun i (t : St) => body.exec inp (t.setVar (.i64, x) (BitVec.ofNat 64 i))) =
        fun i t => body.exec inp' (t.setVar (.i64, x) (BitVec.ofNat 64 i)) :=
      funext fun i => funext fun t => ih hc _
    simp only [Stmt.exec]; rw [e]
  | _ => cases hc

/-- Two sequences of statements do the same if the statements do. -/
theorem chunks_same (inp ali : Nat → ByteArray) {f g : Nat → Stmt} (P : St → Prop)
    (h : ∀ j t, P t → (f j).exec inp t = (g j).exec ali t ∧ P ((f j).exec inp t)) (n : Nat) :
    ∀ (j : Nat) (t : St), P t → (chunks f j n).exec inp t = (chunks g j n).exec ali t ∧
      P ((chunks f j n).exec inp t) := by
  induction n with
  | zero => intro _ _ p; exact ⟨rfl, p⟩
  | succ n ih =>
    intro j t p
    obtain ⟨e, q⟩ := h j t p
    obtain ⟨e', q'⟩ := ih (j + 1) _ q
    refine ⟨?_, q'⟩
    show (chunks f (j + 1) n).exec inp ((f j).exec inp t) = (chunks g (j + 1) n).exec ali ((g j).exec ali t)
    rw [← e]; exact e'

theorem guarded_same (inp ali : Nat → ByteArray) {f g : Nat → Stmt} (P : St → Prop)
    (h : ∀ j t, P t → (f j).exec inp t = (g j).exec ali t ∧ P ((f j).exec inp t)) (j : Nat) (t : St) (p : P t) :
    (guarded f j).exec inp t = (guarded g j).exec ali t ∧ P ((guarded f j).exec inp t) := by
  simp only [guarded, Stmt.exec]
  split
  · exact h j t p
  · exact ⟨rfl, p⟩

/-- Reading from buffer 0 is reading from an input with its content. -/
theorem read_own (inp ali : Nat → ByteArray) (j : Nat) (t : St) (h : ali 2 = t.bufs.get 0) :
    (ownRead j).exec inp t = (readChunk j).exec ali t ∧ ali 2 = ((ownRead j).exec inp t).bufs.get 0 :=
  ⟨congrArg (fun b : ByteArray =>
    (t.need (decide (((off j).eval t.vars).toNat + 16 * IntWidth.i32.byteSize ≤ b.size) &&
      laneOk 16 .i32)).setVar (.vec 16 .i32, 80 + j)
      (Vector.ofFn fun i => BitVec.ofNat IntWidth.i32.bits
        (readLE b (((off j).eval t.vars).toNat + i.1 * IntWidth.i32.byteSize) IntWidth.i32.byteSize))) h.symm, h⟩

theorem seq_exec (inp : Nat → ByteArray) (a b : Stmt) (t : St) :
    (Stmt.seq a b).exec inp t = b.exec inp (a.exec inp t) := rfl

theorem ite_exec (inp : Nat → ByteArray) (c : Exp .i1) (a b : Stmt) (t : St) :
    (Stmt.ite c a b).exec inp t = if truth (c.eval t.vars) then a.exec inp t else b.exec inp t := by rw [Stmt.exec]

/-! ## Chunk by chunk, or all reads before all writes -/

/-- Chunks `i ≠ j` of one batch do not overlap, also where the address wraps around. -/
theorem off_apart (env : Env) {i j : Nat} (hi : i < 16) (hj : j < 16) (h : i ≠ j) :
    ((off i).eval env).toNat + 64 ≤ ((off j).eval env).toNat ∨
    ((off j).eval env).toNat + 64 ≤ ((off i).eval env).toNat := by
  have e : ∀ k, ((off k).eval env).toNat = (((q 3).eval env).toNat + 64 * k % 2 ^ 64) % 2 ^ 64 := fun k => by
    have l : ((KRules.lit (64 * k) : Exp .i64).eval env).toNat = 64 * k % 2 ^ 64 := by
      rw [KRules.lit, Exp.eval, BitVec.toNat_ofNat]; rfl
    exact (BitVec.toNat_add _ _).trans (by rw [l]; rfl)
  have b := ((q 3).eval env).isLt
  rw [e, e]
  change ((q 3).eval env).toNat < 2 ^ 64 at b
  omega

/-- 16 words read at `p` do not see 16 words written 64 bytes or more away. -/
theorem read_words_out (b : ByteArray) (o p : Nat) (v : Vector (BitVec IntWidth.i32.bits) 16)
    (hs : o + 16 * IntWidth.i32.byteSize ≤ b.size) (h : o + 64 ≤ p ∨ p + 64 ≤ o) :
    (Vector.ofFn fun k : Fin 16 => BitVec.ofNat IntWidth.i32.bits (readLE
      (writeWords b o IntWidth.i32.byteSize (v.toList.map BitVec.toNat)) (p + k * IntWidth.i32.byteSize)
      IntWidth.i32.byteSize)) =
    Vector.ofFn fun k : Fin 16 => BitVec.ofNat IntWidth.i32.bits (readLE b (p + k * IntWidth.i32.byteSize)
      IntWidth.i32.byteSize) := by
  have w : IntWidth.i32.byteSize = 4 := rfl
  have l : (v.toList.map BitVec.toNat).length = 16 := by simp
  congr 1; funext k
  have hk := k.isLt
  rw [readLE_congr fun r hr => Lanes.getB_words_out b o _ _ _ (by rw [l]; exact hs) (by rw [l]; rw [w] at hr ⊢; omega)]

/-- A write to chunk `i` and a read of chunk `j ≠ i` may change places. -/
theorem read_store (inp : Nat → ByteArray) {i j : Nat} (hi : i < 16) (hj : j < 16) (h : i ≠ j) (t : St) :
    (ownRead j).exec inp ((storeChunk i).exec inp t) = (storeChunk i).exec inp ((ownRead j).exec inp t) := by
  have n1 : ∀ (k : Nat) (b : (Ty.vec 16 .i32).Val), ((t.vars.set (.vec 16 .i32, 80 + j) b)).get (.i64, k) =
      t.vars.get (.i64, k) := fun k b => Env.get_set_ne _ _ (by simp)
  have n2 : ∀ (k : Nat) (b : (Ty.vec 16 .i32).Val), k ≠ 80 + j →
      ((t.vars.set (.vec 16 .i32, 80 + j) b)).get (.vec 16 .i32, k) = t.vars.get (.vec 16 .i32, k) :=
    fun k b hk => Env.get_set_ne _ _ (by simp [hk])
  have o : ∀ (b : (Ty.vec 16 .i32).Val), (off i).eval (t.vars.set (.vec 16 .i32, 80 + j) b) = (off i).eval t.vars :=
    fun b => congrArg (· + BitVec.ofNat 64 (64 * i)) (n1 3 b)
  have x : ∀ (b : (Ty.vec 16 .i32).Val),
      (VExp.bin .xor (.var (64 + i)) (.var (80 + i)) : VExp 16 .i32).eval (t.vars.set (.vec 16 .i32, 80 + j) b) =
      (VExp.bin .xor (.var (64 + i)) (.var (80 + i)) : VExp 16 .i32).eval t.vars := fun b => by
    simp only [VExp.eval]; rw [n2 _ b (by omega), n2 _ b (by omega)]
  have w : IntWidth.i32.byteSize = 4 := rfl
  have far := off_apart t.vars hi hj h
  simp only [ownRead, storeChunk, Stmt.exec, Src.get, St.setVar, St.need, o, x]
  split
  · rename_i c
    have c := of_decide_eq_true (Bool.and_eq_true_iff.mp c).1
    have pos := lt_of_get_size (bs := t.bufs) (b := 0) (by omega)
    simp only [get_modify _ _ _ _ pos, ite_true, size_writeWords]
    rw [read_words_out _ _ _ _ c far]; rfl
  · simp only [Bool.and_false, Bool.false_and]

/-- Two families of statements that may change places: all of `f` first gives the same. -/
theorem chunks_apart (inp : Nat → ByteArray) (f g : Nat → Stmt)
    (h : ∀ i j, i < j → j < 16 → ∀ t, (f j).exec inp ((g i).exec inp t) = (g i).exec inp ((f j).exec inp t)) (n : Nat) :
    ∀ j t, j + n ≤ 16 → (chunks (fun j => .seq (f j) (g j)) j n).exec inp t =
      (chunks g j n).exec inp ((chunks f j n).exec inp t) := by
  have past : ∀ n i j t, i < j → j + n ≤ 16 →
      (chunks f j n).exec inp ((g i).exec inp t) = (g i).exec inp ((chunks f j n).exec inp t) := by
    intro n
    induction n with
    | zero => intros; rfl
    | succ n ih =>
      intro i j t hij hn
      show (chunks f (j + 1) n).exec inp ((f j).exec inp ((g i).exec inp t)) = _
      rw [h i j hij (by omega), ih i (j + 1) _ (by omega) (by omega)]; rfl
  induction n with
  | zero => intros; rfl
  | succ n ih =>
    intro j t hn
    show (chunks _ (j + 1) n).exec inp ((g j).exec inp ((f j).exec inp t)) = _
    rw [ih (j + 1) _ (by omega), past n j (j + 1) _ (by omega) (by omega)]; rfl

theorem chunks_congr (inp : Nat → ByteArray) {f g : Nat → Stmt} (h : ∀ j t, (f j).exec inp t = (g j).exec inp t)
    (n : Nat) : ∀ j t, (chunks f j n).exec inp t = (chunks g j n).exec inp t := by
  induction n with
  | zero => intros; rfl
  | succ n ih =>
    intro j t
    show (chunks f (j + 1) n).exec inp ((f j).exec inp t) = (chunks g (j + 1) n).exec inp ((g j).exec inp t)
    rw [h, ih]

/-- The guard of chunk `j`. -/
def fits (j : Nat) (t : St) : Bool := truth ((Exp.cmp .ule (off (j + 1)) (q 2)).eval t.vars)

theorem guarded_exec (inp : Nat → ByteArray) (f : Nat → Stmt) (j : Nat) (t : St) :
    (guarded f j).exec inp t = if fits j t then (f j).exec inp t else t := by
  rw [guarded, ite_exec]; rfl

theorem fits_vars {t u : St} (h : ∀ k : Nat, u.vars.get (.i64, k) = t.vars.get (.i64, k)) (j : Nat) :
    fits j u = fits j t := by
  have e : ∀ k, (q k).eval u.vars = (q k).eval t.vars := h
  show truth (BitVec.ofBool (((q 3).eval u.vars + _).ule ((q 2).eval u.vars))) = _
  rw [e, e]; rfl

theorem fits_read (inp : Nat → ByteArray) (i j : Nat) (t : St) : fits j ((ownRead i).exec inp t) = fits j t :=
  fits_vars (fun _ => Env.get_set_ne _ _ (by simp)) j

theorem fits_store (inp : Nat → ByteArray) (i j : Nat) (t : St) : fits j ((storeChunk i).exec inp t) = fits j t := by
  refine fits_vars (fun k => ?_) j
  simp only [storeChunk, Stmt.exec]; split <;> rfl

/-- **Chunk by chunk is the same as all reads before all writes.** -/
theorem access_apart (inp : Nat → ByteArray) (t : St) : ownAccess.exec inp t =
    (Stmt.ite (.cmp .ule (off 16) (q 2)) (.seq (chunks ownRead 0 16) (chunks storeChunk 0 16))
      (.seq (chunks (guarded ownRead) 0 15) (chunks (guarded storeChunk) 0 15))).exec inp t := by
  rw [ownAccess, ite_exec, ite_exec]
  split
  · exact chunks_apart inp ownRead storeChunk (fun i j hij hj t => read_store inp (by omega) hj (by omega) t) 16 0 t
      (by omega)
  · refine (chunks_congr inp (fun j t => ?_) 15 0 t).trans
      (chunks_apart inp (guarded ownRead) (guarded storeChunk) (fun i j hij hj t => ?_) 15 0 t (by omega))
    · rw [seq_exec, guarded_exec, guarded_exec, guarded_exec]
      by_cases c : fits j t = true
      · rw [ite_eq_left c, ite_eq_left c, ite_eq_left ((fits_read inp j j t).trans c)]; rfl
      · rw [ite_eq_right c, ite_eq_right c, ite_eq_right c]
    · simp only [guarded_exec]
      by_cases a : fits i t = true <;> by_cases b : fits j t = true <;>
        simp only [a, b, fits_read, fits_store, ite_true, ite_false, Bool.false_eq_true]
      exact read_store inp (by omega) hj (by omega) t

/-- **One access, on the buffer or on an input with its content.** -/
theorem access_own (inp ali : Nat → ByteArray) (t : St) (h : ali 2 = t.bufs.get 0) :
    ownAccess.exec inp t = access.exec ali t := by
  rw [access_apart]
  have st := fun (j : Nat) (t : St) (_ : True) =>
    (⟨rfl, trivial⟩ : (storeChunk j).exec inp t = (storeChunk j).exec ali t ∧ True)
  have r := read_own inp ali
  rw [access, partialBatch, ite_exec, ite_exec]
  split
  · rw [seq_exec, seq_exec, (chunks_same inp ali (fun t => ali 2 = t.bufs.get 0) r 16 0 t h).1]
    exact (chunks_same inp ali (fun _ => True) st 16 0 _ trivial).1
  · rw [seq_exec, seq_exec, (chunks_same inp ali (fun t => ali 2 = t.bufs.get 0) (guarded_same inp ali _ r) 15 0 t h).1]
    exact (chunks_same inp ali (fun _ => True) (guarded_same inp ali _ st) 15 0 _ trivial).1

/-- The arguments of `ownProgram`. -/
def ownArgsOf (key nonce : ByteArray) (n : Nat) : List Arg :=
  [.bytes key, .bytes nonce, .word .i64 (BitVec.ofNat 64 n)]

/-- **The program in place.** -/
theorem own_program (name name' : String) {pre work : Stmt} (hp : quiet pre = true) (hw : quiet work = true)
    (key nonce msg : ByteArray) (small : msg.size < 2 ^ 63) (whole : msg.size % 64 = 0) :
    let u := (ownProgram name pre work).runOn (ownArgsOf key nonce msg.size) msg
    let r := (allSizes name' pre work).run (args key nonce msg)
    u.bufs.get 0 = r.bufs.get 0 ∧ u.ok = r.ok := by
  let xs := args key nonce msg
  let inp := inputBuf xs
  let inp' := inputBuf (ownArgsOf key nonce msg.size)
  have hin : ∀ j, j < 2 → inp' j = inp j := fun j hj => by
    have : j = 0 ∨ j = 1 := by omega
    rcases this with rfl | rfl <;> rfl
  let s := (allSizes name' pre work).start xs
  let t := (ownProgram name pre work).startOn (ownArgsOf key nonce msg.size) msg
  have count : (BitVec.ofNat 64 msg.size).toNat = msg.size := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have size : msg.size = msg.size / 64 * 64 := by omega
  have cs : Count s msg.size := count
  have blocks : (blockBytes.eval s.vars).toNat = msg.size := (output_length cs small).trans size.symm
  have h : Rel msg 0 s t := by
    refine ⟨rfl, ?_, ?_, ?_, fun _ h => by omega, fun _ _ => ?_⟩
    · show (true && decide ((blockBytes.eval s.vars).toNat < 2 ^ 63)) =
        (true && decide (msg.size < 2 ^ 63))
      rw [blocks]
    · show ((Bufs.put #[] 0 (zeros (blockBytes.eval s.vars).toNat)).get 0).size = msg.size
      rw [Bufs.get_put_same, size_zeros, blocks]
    · exact congrArg ByteArray.size (Bufs.get_put_same _ _ _)
    · exact congrArg (fun b => getB b _) (Bufs.get_put_same #[] 0 msg)
  obtain ⟨r, e⟩ := quiet_exec inp pre hp h
  have len : Count (pre.exec inp s) msg.size := (congrArg (BitVec.toNat (w := 64)) (e 2 (.inl rfl))).trans count
  have length : (blockBytes.eval (pre.exec inp s).vars).toNat = msg.size :=
    (output_length len small).trans size.symm
  have length' : ((q 2).eval (pre.exec inp t).vars).toNat = msg.size := by rw [← r.1]; exact len
  have result := all_batches inp (m := msg) (i := 0) ⟨Nat.le_refl _, fun _ _ => rfl⟩ work hw small size
    ((msg.size + 1023) / 1024) (by rw [Nat.sub_zero]) rfl (Nat.zero_le _) r len
  have tripEq : trip 0 msg.size 1024 = (msg.size + 1023) / 1024 := by unfold trip; simp
  have hn : decide (1024 ≠ (0 : Nat) ∧ msg.size + 1024 ≤ 2 ^ 64) = true := by simp; omega
  have need : ∀ a : St, a.need true = a := fun a => by simp [St.need]
  -- one round
  have round : (fun i (a : St) => (Stmt.seq work ownAccess).exec inp'
      (a.setVar (.i64, 3) (BitVec.ofNat 64 i))) = nextAll inp work true := by
    funext i a
    show ownAccess.exec inp' (work.exec inp' (a.setVar (.i64, 3) (BitVec.ofNat 64 i))) = _
    rw [quiet_inputs hin work hw]
    exact access_own _ _ _ rfl
  have hr : ∀ (x : Exp .i64) (f : Nat → St → St) (a : St), (x.eval a.vars).toNat = msg.size →
      loop f 1024 (trip 0 (x.eval a.vars).toNat 1024) 0
        (a.need (decide (1024 ≠ (0 : Nat) ∧ (x.eval a.vars).toNat + 1024 ≤ 2 ^ 64))) =
        loop f 1024 ((msg.size + 1023) / 1024) 0 a := by
    intro x f a ha; rw [ha, tripEq, hn, need]
  have eu : (ownProgram name pre work).runOn (ownArgsOf key nonce msg.size) msg =
      (loop (nextAll inp work true) 1024 ((msg.size + 1023) / 1024) 0 (pre.exec inp t)).setVar (.i64, 3)
        ((pre.exec inp t).vars.get (.i64, 3)) := by
    show (Stmt.for_ 3 (.lit 0) (q 2) (.lit 1024#64) _).exec inp' (pre.exec inp' t) = _
    rw [quiet_inputs hin pre hp, ← hr (q 2) _ _ length', ← round]; rfl
  have er : (allSizes name' pre work).run (args key nonce msg) =
      (loop (nextAll inp work false) 1024 ((msg.size + 1023) / 1024) 0 (pre.exec inp s)).setVar (.i64, 3)
        ((pre.exec inp s).vars.get (.i64, 3)) := by
    show (Stmt.for_ 3 0 blockBytes 1024 (.seq work access)).exec inp (pre.exec inp s) = _
    rw [← hr blockBytes _ _ length]; rfl
  dsimp only
  rw [eu, er]
  refine ⟨ext_getB (result.2.2.2.1.trans result.2.2.1.symm) fun j hj => ?_, result.2.1.symm⟩
  exact (result.2.2.2.2.1 j (Nat.lt_of_lt_of_eq hj result.2.2.2.1)).symm

/-- The kernel in place needs no room. -/
theorem own_used (name : String) {pre work : Stmt} (hp : pre.allocs = false) (hw : work.allocs = false)
    (xs : List Arg) (b : ByteArray) : ((ownProgram name pre work).runOn xs b).used = 0 := by
  refine exec_used _ _ ?_ _
  show (pre.allocs || (work.allocs || _)) = false
  rw [hp, hw]; rfl

end LeanNative.Loop
