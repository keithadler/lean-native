import LeanNative.Roadmap.Loop.ChaBytes

/-!
# The stream kernel computes ChaCha20

`chacha20_encrypts : Encrypts ChaCha.chacha20`: for every key, nonce and message of whole 64-byte blocks
the kernel stays in bounds and leaves the bytes of the source's result.
-/

set_option linter.unusedSimpArgs false

namespace LeanNative.Loop.Cha

open LeanNative.Backend.TargetIR LeanNative.Loop.Demo LeanNative.Loop.MaxSub
open LeanNative.Loop.Walsh (slots size_slots rd_slots)
open ChaCha (State initial keyByte outB)
open LeanNative.InPlace (chunks readChunk storeChunk off access access_eq Count output_length blockBytes address)

variable {inp : Nat → ByteArray} {k : Vector UInt32 8} {n : Vector UInt32 3} {msg : ByteArray}

/-! ## The words of the initial state -/

/-- The words of the initial state are in their variables. -/
def Words (k : Vector UInt32 8) (n : Vector UInt32 3) (J : Nat) (s : St) : Prop :=
  ∀ i (h : i < 16), i ≠ 12 → i < J → ∀ c, s.vars.get (.int .i32, 40 + i) = ((initial k n c)[i]).toBitVec

def prepS (i : Nat) : List Stmt :=
  if i < 4 then [Stmt.set .i32 (40 + i) (KRules.lit (chachaS.constants[i]?.getD 0))]
  else if i == 12 then [] else
    [Stmt.load .i64 6 (.inp (if i < 12 then 0 else 1)) (KRules.lit (8 * (if i < 12 then i - 4 else i - 13))),
     .set .i32 (40 + i) (KRules.slot 6)]

theorem pre_eq : streamPre chachaS = KRules.block ((List.range 16).flatMap prepS) := rfl

theorem kb_flat (g : Nat → List Stmt) (l : List Nat) (s : St) :
    (KRules.block (l.flatMap g)).exec inp s = (KRules.block (l.map fun i => KRules.block (g i))).exec inp s := by
  induction l generalizing s with
  | nil => rfl
  | cons i l ih => rw [List.flatMap_cons, kb_append, ih, List.map_cons, kb_cons]

/-- One word that is read from an argument. -/
theorem load_word {s : St} (hs : s.ok = true) (u j i : Nat) (a : Array UInt32) (ha : inp u = slots a)
    (hj : j < a.size) (hj' : j < 100) :
    let t := (KRules.block [Stmt.load .i64 6 (.inp u) (KRules.lit (8 * j)),
      .set .i32 (40 + i) (KRules.slot 6)]).exec inp s
    t.ok = true ∧ t.bufs = s.bufs ∧ t.vars.get (.int .i32, 40 + i) = (_root_.Walsh.val a j).toBitVec ∧
      ∀ v : Var, v ≠ (.i64, 6) → v ≠ (.int .i32, 40 + i) → t.vars.get v = s.vars.get v := by
  have e : (Stmt.load .i64 6 (.inp u) (KRules.lit (8 * j))).exec inp s =
      s.setVar (.i64, 6) (box32 (_root_.Walsh.val a j).toBitVec) := by
    refine (exec_load (i := j) ?_ ?_).trans ?_
    · show (BitVec.ofNat 64 (8 * j)).toNat = j * 8
      rw [BitVec.toNat_ofNat]; omega
    · show j * 8 + 8 ≤ (inp u).size
      rw [ha, size_slots]; omega
    · exact congrArg (s.setVar (.i64, 6)) ((congrArg (rd .i64 · j) ha).trans (rd_slots a hj))
  intro t
  have ht : t = (Stmt.set .i32 (40 + i) (KRules.slot 6)).exec inp
      (s.setVar (.i64, 6) (box32 (_root_.Walsh.val a j).toBitVec)) := by
    show (KRules.block _).exec inp s = _
    rw [kb_cons, e]; rfl
  subst t
  rw [ht]
  refine ⟨hs, rfl, (Env.get_set_same ..).trans ?_, fun v h1 h2 => (setVar_ne _ _ h2).trans (setVar_ne _ _ h1)⟩
  have : ∀ q : BitVec 64, (s.setVar (.i64, 6) (box32 (_root_.Walsh.val a j).toBitVec)).vars.get (.i64, 6) = q →
      (KRules.slot 6).eval (s.setVar (.i64, 6) (box32 (_root_.Walsh.val a j).toBitVec)).vars =
        (q >>> 1).setWidth 32 := fun q h => by subst h; rfl
  exact (this _ (Env.get_set_same ..)).trans (unbox_box _)

theorem val_toArray {m : Nat} (v : Vector UInt32 m) (i : Nat) (h : i < m) :
    _root_.Walsh.val v.toArray i = v[i] := by simp [_root_.Walsh.val, h]

theorem initial_key (c : UInt32) : ∀ i (h : i < 8), (initial k n c)[4 + i] = k[i]
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ => rfl

theorem initial_nonce (c : UInt32) : ∀ i (h : i < 3), (initial k n c)[13 + i] = n[i]
  | 0, _ | 1, _ | 2, _ => rfl

theorem initial_const (c : UInt32) : ∀ i (h : i < 4),
    ((initial k n c)[i]).toBitVec = BitVec.ofNat 32 (chachaS.constants[i]?.getD 0)
  | 0, _ | 1, _ | 2, _ | 3, _ => rfl

theorem pre_ok {s : St} (hs : s.ok = true) (h0 : inp 0 = slots k.toArray) (h1 : inp 1 = slots n.toArray) :
    let t := (streamPre chachaS).exec inp s
    t.ok = true ∧ t.bufs = s.bufs ∧ t.vars.get (.i64, 2) = s.vars.get (.i64, 2) ∧ Words k n 16 t := by
  rw [pre_eq]; intro t
  have ht : t = _ := kb_flat prepS (List.range 16) s
  rw [ht]
  refine kb_range (fun i => KRules.block (prepS i)) (fun J t => t.ok = true ∧ t.bufs = s.bufs ∧
    t.vars.get (.i64, 2) = s.vars.get (.i64, 2) ∧ Words k n J t) ⟨hs, rfl, rfl, fun _ _ _ h => by omega⟩ 16
    fun J t hJ ⟨a, b, c, d⟩ => ?_
  have grow : ∀ t' : St, (∀ v : Var, v ≠ (.i64, 6) → v ≠ (.int .i32, 40 + J) → t'.vars.get v = t.vars.get v) →
      (∀ c, t'.vars.get (.int .i32, 40 + J) = ((initial k n c)[J]).toBitVec) → Words k n (J + 1) t' :=
    fun t' g1 g2 i hi hn hJ' c => by
      by_cases e : i = J
      · subst e; exact g2 c
      · exact (g1 _ (by simp) (by simp; omega)).trans (d i hi hn (by omega) c)
  by_cases c1 : J < 4
  · have e : prepS J = [Stmt.set .i32 (40 + J) (KRules.lit (chachaS.constants[J]?.getD 0))] := ite_eq_left c1
    rw [e]
    exact ⟨a, b, (setVar_ne t _ (by simp)).trans c, grow _ (fun v _ h => setVar_ne t _ h) fun c =>
      (Env.get_set_same ..).trans (initial_const c J c1).symm⟩
  by_cases c2 : J = 12
  · subst c2
    exact ⟨a, b, c, fun i hi hn hJ' c => d i hi hn (by omega) c⟩
  by_cases c3 : J < 12
  · have e : prepS J = [Stmt.load .i64 6 (.inp 0) (KRules.lit (8 * (J - 4))),
        .set .i32 (40 + J) (KRules.slot 6)] := by
      unfold prepS
      rw [ite_eq_right c1, ite_eq_right (by simpa using c2), ite_eq_left c3, ite_eq_left c3]
    rw [e]
    obtain ⟨w1, w2, w3, w4⟩ := load_word (inp := inp) a 0 (J - 4) J k.toArray h0 (by simp; omega) (by omega)
    refine ⟨w1, w2.trans b, (w4 _ (by simp) (by simp)).trans c, grow _ w4 fun c => w3.trans ?_⟩
    have := initial_key (k := k) (n := n) c (J - 4) (by omega)
    rw [val_toArray _ _ (by omega), ← this]
    congr 2; omega
  · have e : prepS J = [Stmt.load .i64 6 (.inp 1) (KRules.lit (8 * (J - 13))),
        .set .i32 (40 + J) (KRules.slot 6)] := by
      unfold prepS
      rw [ite_eq_right c1, ite_eq_right (by simpa using c2), ite_eq_right c3, ite_eq_right c3]
    rw [e]
    obtain ⟨w1, w2, w3, w4⟩ := load_word (inp := inp) a 1 (J - 13) J n.toArray h1 (by simp; omega) (by omega)
    refine ⟨w1, w2.trans b, (w4 _ (by simp) (by simp)).trans c, grow _ w4 fun c => w3.trans ?_⟩
    have := initial_nonce (k := k) (n := n) c (J - 13) (by omega)
    rw [val_toArray _ _ (by omega), ← this]
    congr 2; omega

/-! ## One batch of 1024 bytes -/

theorem chunks_inv (f : Nat → Stmt) (P : Nat → St → Prop) (m i : Nat) (s : St) (h0 : P i s)
    (h : ∀ j t, i ≤ j → j < i + m → P j t → P (j + 1) ((f j).exec inp t)) :
    P (i + m) ((chunks f i m).exec inp s) := by
  induction m generalizing i s with
  | zero => exact h0
  | succ m ih =>
    have := ih (i + 1) ((f i).exec inp s) (h i s (Nat.le_refl _) (by omega) h0)
      fun j t a b => h j t (by omega) (by omega)
    rw [show i + (m + 1) = i + 1 + m by omega]
    exact this

/-- Word `l` of chunk `j` of the message. -/
def word (msg : ByteArray) (m j l : Nat) : BitVec 32 := BitVec.ofNat 32 (readLE msg (1024 * m + 64 * j + l * 4) 4)

theorem reads_ok {s : St} {m κ : Nat} (hs : s.ok = true) (hi : inp 2 = msg) (small : msg.size < 2 ^ 63)
    (hm : 1024 * m + 64 * κ ≤ msg.size) (h3 : s.vars.get (.i64, 3) = BitVec.ofNat 64 (1024 * m)) :
    let t := (chunks readChunk 0 κ).exec inp s
    t.ok = true ∧ t.bufs = s.bufs ∧ t.vars.get (.i64, 3) = BitVec.ofNat 64 (1024 * m) ∧
      (∀ j, j < 16 → ∀ l, lv t (64 + j) l = lv s (64 + j) l) ∧
      ∀ j, j < κ → ∀ l, l < 16 → lv t (80 + j) l = word msg m j l := by
  have := chunks_inv (inp := inp) readChunk (fun J t => t.ok = true ∧ t.bufs = s.bufs ∧
      t.vars.get (.i64, 3) = BitVec.ofNat 64 (1024 * m) ∧
      (∀ j, j < 16 → ∀ l, lv t (64 + j) l = lv s (64 + j) l) ∧
      ∀ j, j < J → ∀ l, l < 16 → lv t (80 + j) l = word msg m j l) κ 0 s
    ⟨hs, rfl, h3, fun _ _ _ => rfl, fun _ h => by omega⟩ fun J t _ hJ ⟨a, b, c, d, e⟩ => by
      have ad : ((off J).eval t.vars).toNat = 1024 * m + 64 * J := address J c (by omega)
      have ex : (readChunk J).exec inp t = t.setVar (V16 (80 + J)) (Vector.ofFn fun i : Fin 16 =>
          word msg m J i) := by
        unfold readChunk
        simp only [Stmt.exec, Src.get, hi, ad]
        rw [need_true _ (by
          rw [Bool.and_eq_true]
          exact ⟨decide_eq_true (show 1024 * m + 64 * J + 16 * 4 ≤ msg.size by omega), by decide⟩)]
        rfl
      rw [ex]
      refine ⟨a, b, (setVar_ne t _ (by simp)).trans c, fun j hj l => ?_, fun j hj l hl => ?_⟩
      · exact (congrArg (at16 · l) (setVar_ne t _ (by simp; omega))).trans (d j hj l)
      · by_cases h : j = J
        · subst h
          exact (congrArg (at16 · l) (setVar_same t _ _)).trans (at16_ofFn _ hl)
        · exact (congrArg (at16 · l) (setVar_ne t _ (by simp; omega))).trans (e j (by omega) l hl)
  rw [Nat.zero_add] at this; exact this

/-- The first `K` bytes are done. -/
def Done (k : Vector UInt32 8) (n : Vector UInt32 3) (msg : ByteArray) (K : Nat) (t : St) : Prop :=
  t.ok = true ∧ (t.bufs.get 0).size = msg.size ∧ ∀ p, p < K → getB (t.bufs.get 0) p = outB k n msg p

/-- What one vector store writes. -/
theorem store_ok {t : St} {m J : Nat} (small : msg.size < 2 ^ 63) (hm : 1024 * m + 64 * (J + 1) ≤ msg.size)
    (h3 : t.vars.get (.i64, 3) = BitVec.ofNat 64 (1024 * m))
    (hk : ∀ l (hl : l < 16), lv t (64 + J) l = ((ChaCha.block k n (ctr (16 * m + J)))[l]).toBitVec)
    (hr : ∀ l, l < 16 → lv t (80 + J) l = word msg m J l) (h : Done k n msg (1024 * m + 64 * J) t) :
    ((storeChunk J).exec inp t).vars = t.vars ∧
      Done k n msg (1024 * m + 64 * (J + 1)) ((storeChunk J).exec inp t) := by
  obtain ⟨h1, h2, h4⟩ := h
  have ad : ((off J).eval t.vars).toNat = 1024 * m + 64 * J := address J h3 (by omega)
  have ex : (storeChunk J).exec inp t = { t with bufs := t.bufs.modify 0 (fun a =>
        writeWords a (1024 * m + 64 * J) 4 (((VExp.bin .xor (w32 (64 + J)) (w32 (80 + J)) : L16).eval t.vars).toList.map
          BitVec.toNat)) } := by
    unfold storeChunk
    simp only [Stmt.exec, ad]
    rw [ite_eq_left (by
      rw [Bool.and_eq_true]
      exact ⟨decide_eq_true (show 1024 * m + 64 * J + 16 * 4 ≤ (t.bufs.get 0).size by omega), by decide⟩)]
    rfl
  rw [ex]
  refine ⟨rfl, h1, ?_⟩
  generalize hv : (((VExp.bin .xor (w32 (64 + J)) (w32 (80 + J)) : L16).eval t.vars).toList.map BitVec.toNat) = vs
  have len : vs.length = 16 := by rw [← hv, List.length_map, Vector.length_toList]
  have at_ : ∀ l (hl : l < 16), vs[l]'(by omega) =
      (((ChaCha.block k n (ctr (16 * m + J)))[l]).toBitVec ^^^ word msg m J l).toNat := fun l hl => by
    subst hv
    rw [List.getElem_map, Vector.getElem_toList]
    refine congrArg BitVec.toNat (Eq.trans (at16_get _ hl).symm <| (le_bin .xor (w32 (64 + J)) (w32 (80 + J)) hl).trans ?_)
    rw [le_var, le_var, hk l hl, hr l hl]; rfl
  have pos := lt_of_get_size (bs := t.bufs) (b := 0) (by omega)
  show ((Bufs.get (t.bufs.modify 0 _) 0).size = msg.size) ∧ ∀ p, _ → getB (Bufs.get (t.bufs.modify 0 _) 0) p = _
  rw [get_modify _ _ _ _ pos, ite_eq_left rfl]
  refine ⟨(size_writeWords ..).trans h2, fun p hp => ?_⟩
  by_cases c : p < 1024 * m + 64 * J
  · rw [getB_writeWords_out _ _ _ _ _ (by omega) (.inl c)]; exact h4 p c
  · obtain ⟨l, r, hl, hr', e⟩ : ∃ l r, l < 16 ∧ r < 4 ∧ p = 1024 * m + 64 * J + l * 4 + r :=
      ⟨(p - (1024 * m + 64 * J)) / 4, (p - (1024 * m + 64 * J)) % 4, by omega, by omega, by omega⟩
    rw [e, getB_writeWords_in _ _ _ _ l r (by omega) (by omega) hr', at_ l hl]
    refine (xor_byte _ _ r _ hr' (readLE_digit msg _ 4 r hr')).trans ?_
    have e1 : (1024 * m + 64 * J + l * 4 + r) / 64 = 16 * m + J := by omega
    have e2 : (1024 * m + 64 * J + l * 4 + r) % 64 = 4 * l + r := by omega
    have e3 : (4 * l + r) / 4 = l := by omega
    have e4 : (4 * l + r) % 4 = r := by omega
    simp only [outB, keyByte, e1, e2, e3, e4]; rfl

/-- One round of the loop. -/
def round : Stmt := .seq (streamWork chachaS) access

theorem round_frame : (∀ i, i < 16 → (Ty.int IntWidth.i32, 40 + i) ∉ round.assigned) ∧
    (Ty.i64, 2) ∉ round.assigned := by
  decide +kernel

theorem work_frame : (Ty.i64, 3) ∉ (streamWork chachaS).assigned ∧ 0 ∉ (streamWork chachaS).writes ∧
    (Ty.i64, 2) ∉ (streamWork chachaS).assigned := by
  decide +kernel

/-- A round with `κ` blocks: 16, or all that are left. -/
theorem batch_ok {s : St} {m κ : Nat} (hi : inp 2 = msg) (small : msg.size < 2 ^ 63) (hκ : κ ≤ 16)
    (hm : 1024 * m + 64 * κ ≤ msg.size) (last : κ = 16 ∨ msg.size < 1024 * m + 64 * (κ + 1))
    (h2 : Count s msg.size) (h3 : s.vars.get (.i64, 3) = BitVec.ofNat 64 (1024 * m))
    (hw : Words k n 16 s) (h : Done k n msg (1024 * m) s) :
    Words k n 16 (round.exec inp s) ∧ Count (round.exec inp s) msg.size ∧
      Done k n msg (1024 * m + 64 * κ) (round.exec inp s) := by
  refine ⟨fun i hi' hn hJ c => (exec_vars inp _ (round_frame.1 i hi') s).trans (hw i hi' hn hJ c),
    (congrArg BitVec.toNat (exec_vars inp _ round_frame.2 s)).trans h2, ?_⟩
  show Done k n msg _ (access.exec inp ((streamWork chachaS).exec inp s))
  obtain ⟨a1, a2⟩ := work_ok (inp := inp) (k := k) (n := n) (m := m) ⟨h3, fun i hi' e c => hw i hi' e hi' c⟩
    (by omega) h.1
  have a3 := (exec_vars inp _ work_frame.1 s).trans h3
  have a4 := exec_bufs inp _ work_frame.2.1 s
  have a5 : Count ((streamWork chachaS).exec inp s) msg.size :=
    (congrArg BitVec.toNat (exec_vars inp _ work_frame.2.2 s)).trans h2
  generalize (streamWork chachaS).exec inp s = s1 at *
  rw [access_eq inp κ a3 a5 small hκ hm last]
  obtain ⟨b1, b2, b3, b4, b5⟩ := reads_ok (inp := inp) a1 hi small hm a3
  generalize (chunks readChunk 0 κ).exec inp s1 = s2 at *
  have b6 : s2.bufs.get 0 = s.bufs.get 0 := (congrArg (Bufs.get · 0) b2).trans a4
  have := chunks_inv (inp := inp) storeChunk (fun J t => t.vars = s2.vars ∧ Done k n msg (1024 * m + 64 * J) t) κ 0
    s2 ⟨rfl, b1, by rw [b6]; exact h.2.1, by rw [b6]; exact h.2.2⟩ fun J t _ hJ ⟨e, d⟩ => by
      have hJ' : J < κ := by omega
      have hJ : J < 16 := by omega
      obtain ⟨r1, r2⟩ := store_ok (inp := inp) small (by omega) ((congrArg (Env.get · (.i64, 3)) e).trans b3)
        (fun l hl => (congrArg (fun v => at16 (Env.get v (V16 (64 + J))) l) e).trans
          ((b4 J hJ l).trans (a2 J hJ l hl)))
        (fun l hl => (congrArg (fun v => at16 (Env.get v (V16 (80 + J))) l) e).trans (b5 J hJ' l hl)) d
      exact ⟨r1.trans e, r2⟩
  have r := this.2
  rwa [Nat.zero_add] at r

/-! ## The whole program -/

theorem chacha20_encrypts : Encrypts ChaCha.chacha20 := by
  intro key nonce msg small whole r
  let xs : List Arg := [.bytes (slots key.toArray), .bytes (slots nonce.toArray), .bytes msg]
  let s := (streamInto chachaS).start xs
  have count : (BitVec.ofNat 64 msg.size).toNat = msg.size := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have s2 : s.vars.get (.i64, 2) = BitVec.ofNat 64 msg.size := Env.get_set_same ..
  have blocks : (blockBytes.eval s.vars).toNat = msg.size := (output_length (s := s) count small).trans (by omega)
  have s1 : s.ok = true := by
    show (true && decide ((blockBytes.eval s.vars).toNat < 2 ^ 63)) = true
    rw [blocks, decide_eq_true small]; rfl
  have s3 : (s.bufs.get 0).size = msg.size := by
    show ((Bufs.put #[] 0 (zeros (blockBytes.eval s.vars).toNat)).get 0).size = msg.size
    rw [Bufs.get_put_same, size_zeros, blocks]
  have hr : r = (Stmt.for_ 3 (KRules.lit 0) blockBytes (KRules.lit 1024) round).exec
      (inputBuf xs) ((streamPre chachaS).exec (inputBuf xs) s) := rfl
  obtain ⟨p1, p2, p3, p4⟩ := pre_ok (inp := inputBuf xs) (k := key) (n := nonce) s1 rfl rfl
  rw [hr]
  generalize (streamPre chachaS).exec (inputBuf xs) s = t at *
  have ct : Count t msg.size := by
    have : (KRules.q 2).eval t.vars = BitVec.ofNat 64 msg.size := p3.trans s2
    unfold Count EvN; rw [this]; exact count
  have key' := for_rule (inp := inputBuf xs) (x := 3) (body := round) (s := t)
    (lo := KRules.lit 0) (hi := blockBytes) (step := KRules.lit 1024) (l := 0) (h := msg.size) (d := 1024)
    (fun K t => Words key nonce 16 t ∧ Count t msg.size ∧ (t.bufs.get 0).size = msg.size ∧
      ∀ p, p < 1024 * K → p < msg.size → getB (t.bufs.get 0) p = outB key nonce msg p)
    (by unfold EvN; rfl) ((output_length ct small).trans (by omega)) (by unfold EvN; rfl) (by decide) (by omega) p1
    (fun K t a ⟨h1, h2, h3⟩ => ⟨fun i hi hn hJ c => (setVar_ne t _ (by simp)).trans (h1 i hi hn hJ c),
      (congrArg BitVec.toNat (setVar_ne t _ (by simp))).trans h2, h3⟩)
    ⟨p4, ct, by rw [p2]; exact s3, fun _ h => by omega⟩
    (fun K t hK ⟨h1, hc, h2, h2'⟩ ok _ hx => by
      have h3 : t.vars.get (.i64, 3) = BitVec.ofNat 64 (1024 * K) := by
        apply BitVec.eq_of_toNat_eq
        refine hx.trans ?_
        show _ = (BitVec.ofNat 64 (1024 * K)).toNat
        rw [BitVec.toNat_ofNat]; omega
      obtain ⟨κ, k1, k2, k3⟩ : ∃ κ, κ ≤ 16 ∧ 1024 * K + 64 * κ ≤ msg.size ∧
          (κ = 16 ∨ 1024 * K + 64 * κ = msg.size) :=
        ⟨min 16 ((msg.size - 1024 * K) / 64), by omega, by omega, by omega⟩
      obtain ⟨g1, g0, g2, g3, g4⟩ := batch_ok (inp := inputBuf xs) (msg := msg) rfl small k1 k2 (by omega) hc h3 h1
        ⟨ok, h2, fun p hp => h2' p hp (by omega)⟩
      exact ⟨g2, g1, g0, g3, fun p hp hp' => g4 p (by omega)⟩)
  obtain ⟨e1, _, _, e2, e3⟩ := key'
  refine ⟨e1, ?_⟩
  have tr : trip 0 msg.size 1024 = (msg.size + 1023) / 1024 := by unfold trip; simp
  rw [tr] at e3
  obtain ⟨c1, c2⟩ := ChaCha.chacha20_bytes key nonce msg
  refine ext_getB (e2.trans (by rw [c1]; omega)) fun p hp => ?_
  rw [e2] at hp
  exact (e3 p (by omega) hp).trans (c2 p (by omega)).symm

end LeanNative.Loop.Cha
