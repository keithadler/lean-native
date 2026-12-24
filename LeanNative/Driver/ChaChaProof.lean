import LeanNative.Driver.ChaChaWork

/-! # The chacha20 kernel computes `programs/chacha20/naive.lean` -/

namespace LeanNative.ChaChaProof
open Loop Loop.Lanes KRules InPlace Backend.TargetIR Backend.LLVMAst

variable {inp : Nat → ByteArray} {key : Vector UInt32 8} {nonce : Vector UInt32 3}

/-! ## The source, byte by byte -/

/-- Byte `p` of the output. -/
def target (key : Vector UInt32 8) (nonce : Vector UInt32 3) (msg : ByteArray) (p : Nat) : UInt8 :=
  getB msg p ^^^ ChaCha.keyByte (ChaCha.block key nonce ((p / 64).toUInt32 + 1))
    ⟨p % 64, Nat.mod_lt _ (by omega)⟩

theorem get_getB (b : ByteArray) (i : Nat) : b.get! i = getB b i := by
  unfold getB
  show b.data[i]! = _
  by_cases h : i < b.size
  · rw [dite_eq_left h]; exact getElem!_pos b.data i h
  · rw [dite_eq_right h]; exact getElem!_neg b.data i h

theorem getB_push (b : ByteArray) (v : UInt8) (i : Nat) :
    getB (b.push v) i = if i = b.size then v else getB b i := by
  unfold getB
  have hs : (b.push v).size = b.size + 1 := Array.size_push _
  by_cases h : i < b.size
  · rw [dite_eq_left (by omega), ite_eq_right (by omega), dite_eq_left h]
    exact Array.getElem_push_lt h
  · by_cases e : i = b.size
    · subst e
      rw [dite_eq_left (by omega), ite_eq_left rfl]
      exact Array.getElem_push_eq
    · rw [dite_eq_right (by omega), ite_eq_right e, dite_eq_right h]

/-- `out` has `n` bytes, those of the target. -/
def Upto (f : Nat → UInt8) (n : Nat) (out : ByteArray) : Prop :=
  out.size = n ∧ ∀ i, i < n → getB out i = f i

theorem Upto.push {f : Nat → UInt8} {n : Nat} {out : ByteArray} (H : Upto f n out) {v : UInt8}
    (hv : v = f n) : Upto f (n + 1) (out.push v) := by
  refine ⟨(Array.size_push _).trans (congrArg (· + 1) H.1), fun i hi => ?_⟩
  rw [getB_push, H.1]
  by_cases e : i = n
  · rw [ite_eq_left e, e, hv]
  · rw [ite_eq_right e]; exact H.2 i (by omega)

theorem fold_ind {α : Type} (P : Nat → α → Prop) {n : Nat} (f : (i : Nat) → i < n → α → α) (a : α)
    (h0 : P 0 a) (hs : ∀ i (h : i < n) b, P i b → P (i + 1) (f i h b)) : P n (n.fold f a) := by
  induction n with
  | zero => exact h0
  | succ n ih =>
    rw [Nat.fold_succ]
    exact hs n (by omega) _ (ih (fun i h => f i (by omega)) fun i h => hs i (by omega))

theorem source_bytes (key : Vector UInt32 8) (nonce : Vector UInt32 3) (msg : ByteArray) :
    Upto (target key nonce msg) (64 * (msg.size / 64)) (ChaCha.chacha20 key nonce msg) := by
  unfold ChaCha.chacha20
  refine fold_ind (fun b out => Upto (target key nonce msg) (64 * b) out) _ _
    ⟨rfl, fun i h => by omega⟩ fun b _ out H => ?_
  refine fold_ind (fun i out => Upto (target key nonce msg) (64 * b + i) out) _ _ H
    fun i hi out H => H.push ?_
  unfold target
  rw [get_getB]
  have e1 : (64 * b + i) / 64 = b := by omega
  have e2 : (64 * b + i) % 64 = i := by omega
  simp only [e1, e2]

/-! ## One byte -/

/-- Byte `k` of the word stored in lane `i`. -/
theorem byte_xor (S : ChaCha.State) (b : ByteArray) (o i k : Nat) (hi : i < 16) (hk : k < 4)
    (h : i * 4 + k < 64) :
    UInt8.ofNat ((S[i].toBitVec ^^^ BitVec.ofNat 32 (readLE b o 4)).toNat / 256 ^ k) =
      getB b (o + k) ^^^ ChaCha.keyByte S ⟨i * 4 + k, h⟩ := by
  have e1 : (i * 4 + k) / 4 = i := by omega
  have e2 : (i * 4 + k) % 4 = k := by omega
  have hw : (BitVec.ofNat 32 (readLE b o 4)).toNat = readLE b o 4 := by
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (readLE_lt b o 4)
  have hs : (8 * k).toUInt32.toNat = 8 * k := by
    show 8 * k % 2 ^ 32 = _; omega
  apply UInt8.toNat_inj.mp
  rw [UInt8.toNat_xor, ← readLE_digit b o 4 k hk, UInt8.toNat_ofNat', BitVec.toNat_xor, hw]
  unfold ChaCha.keyByte
  simp only [e1, e2]
  rw [UInt32.toNat_toUInt8, UInt32.toNat_shiftRight, hs, Nat.mod_eq_of_lt (show 8 * k < 32 by omega),
    show 256 ^ k = 2 ^ (8 * k) from (Nat.pow_mul 2 8 k).symm, ← Nat.shiftRight_eq_div_pow,
    ← Nat.shiftRight_eq_div_pow, Nat.shiftRight_xor_distrib, show 256 = 2 ^ 8 from rfl,
    Nat.xor_mod_two_pow, Nat.xor_comm]
  rfl

/-! ## The preparation -/

theorem initial_key (c : UInt32) : ∀ j (h : j < 8),
    (ChaCha.initial key nonce c)[j + 4] = Walsh.val key.toArray j
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ => by simp [ChaCha.initial, Walsh.val]
  | _ + 8, h => by omega

theorem initial_nonce (c : UInt32) : ∀ j (h : j < 3),
    (ChaCha.initial key nonce c)[j + 13] = Walsh.val nonce.toArray j
  | 0, _ | 1, _ | 2, _ => by simp [ChaCha.initial, Walsh.val]
  | _ + 3, h => by omega

/-- Load slot `j` of the array in argument `a` and unbox it. -/
theorem slot_exec {s : St} (A : Array UInt32) {a j x : Nat} (ha : inp a = Loop.Walsh.slots A)
    (hj : j < A.size) (hA : A.size < 2 ^ 32) :
    let t := (seqs [.load .i64 6 (.inp a) (lit (8 * j)), .set .i32 x (slot 6)]).exec inp s
    t.ok = s.ok ∧ t.vars.get (i32v x) = (Walsh.val A j).toBitVec := by
  have e : (Stmt.load .i64 6 (.inp a) (lit (8 * j))).exec inp s =
      s.setVar (.i64, 6) (box32 (Walsh.val A j).toBitVec) := by
    have h1 : EvN s.vars (lit (8 * j)) (j * 8) := by
      show (BitVec.ofNat 64 (8 * j)).toNat = j * 8
      rw [BitVec.toNat_ofNat]; omega
    have h2 : j * 8 + 8 ≤ (inp a).size := by rw [ha, Loop.Walsh.size_slots]; omega
    have h3 : rd .i64 (inp a) j = box32 (Walsh.val A j).toBitVec := by
      rw [ha]; exact Loop.Walsh.rd_slots A hj
    exact (exec_load (w := .i64) (x := 6) (src := .inp a) (off := lit (8 * j)) (s := s)
      (i := j) h1 h2).trans (congrArg (s.setVar (.i64, 6)) h3)
  intro t
  have et : t = ((s.setVar (.i64, 6) (box32 (Walsh.val A j).toBitVec)).setVar (i32v x)
      ((slot 6).eval (s.setVar (.i64, 6) (box32 (Walsh.val A j).toBitVec)).vars)) := by
    show (Stmt.set .i32 x (slot 6)).exec inp ((Stmt.load .i64 6 (.inp a) (lit (8 * j))).exec inp s) = _
    rw [e]; rfl
  rw [et]
  refine ⟨rfl, (setVar_same _ (i32v x) _).trans ?_⟩
  exact (congrArg (fun v : BitVec 64 => (v >>> 1).setWidth 32) (setVar_same s (.i64, 6) _)).trans
    (unbox_box _)

theorem prepOne_exec {s : St} (h0 : inp 0 = Loop.Walsh.slots key.toArray)
    (h1 : inp 1 = Loop.Walsh.slots nonce.toArray) {i : Nat} (hi : i < 16) (h12 : i ≠ 12) :
    let t := (seqs (prepOne i)).exec inp s
    t.ok = s.ok ∧ t.vars.get (i32v (40 + i)) = ((ChaCha.initial key nonce 0)[i]).toBitVec := by
  by_cases h : i < 4
  · have e : prepOne i = [.set .i32 (40+i) (lit (params.constants[i]?.getD 0))] := ite_eq_left h
    rw [e]
    refine ⟨rfl, (setVar_same s (i32v (40 + i)) _).trans ?_⟩
    match i, h with
    | 0, _ | 1, _ | 2, _ | 3, _ => rfl
  · have e : prepOne i = [.load .i64 6 (.inp (if i < 12 then 0 else 1))
        (lit (8*(if i < 12 then i-4 else i-13))), .set .i32 (40+i) (slot 6)] :=
      (ite_eq_right h).trans (ite_eq_right (by simp [h12]))
    rw [e]
    by_cases c : i < 12
    · rw [ite_eq_left c, ite_eq_left c]
      obtain ⟨r1, r2⟩ := slot_exec (inp := inp) (s := s) key.toArray (x := 40 + i) (j := i - 4) h0
        (by simp; omega) (by simp)
      refine ⟨r1, r2.trans (congrArg _ ?_)⟩
      rw [← initial_key (nonce := nonce) 0 (i - 4) (by omega)]
      simp only [show i - 4 + 4 = i by omega]
    · rw [ite_eq_right c, ite_eq_right c]
      obtain ⟨r1, r2⟩ := slot_exec (inp := inp) (s := s) nonce.toArray (x := 40 + i) (j := i - 13) h1
        (by simp; omega) (by simp)
      refine ⟨r1, r2.trans (congrArg _ ?_)⟩
      rw [← initial_nonce (key := key) 0 (i - 13) (by omega)]
      simp only [show i - 13 + 13 = i by omega]

theorem prep_frame (k : Nat) (hk : k < 16) (i : Nat) (hi : i < 16) : i = k ∨
    i32v (40 + i) ∉ (seqs (prepOne k)).assigned := by
  have h : ((List.range 16).all fun k => (List.range 16).all fun i =>
      i == k || !((seqs (prepOne k)).assigned.contains (i32v (40 + i)))) = true := by decide +kernel
  have := List.all_eq_true.1 (List.all_eq_true.1 h k (List.mem_range.2 hk)) i (List.mem_range.2 hi)
  rcases Bool.or_eq_true_iff.1 this with e | e
  · exact Or.inl (beq_iff_eq.1 e)
  · refine Or.inr fun m => ?_
    rw [List.contains_iff_mem.2 m] at e; cases e

theorem prep_exec {s : St} (h0 : inp 0 = Loop.Walsh.slots key.toArray)
    (h1 : inp 1 = Loop.Walsh.slots nonce.toArray) (hok : s.ok = true) :
    (prepS.exec inp s).ok = true ∧ ∀ i (h : i < 16), i ≠ 12 →
      (prepS.exec inp s).vars.get (i32v (40 + i)) = ((ChaCha.initial key nonce 0)[i]).toBitVec := by
  have := flat_rule (inp := inp) prepOne (fun k t => t.ok = true ∧ ∀ i (h : i < 16), i ≠ 12 → i < k →
      t.vars.get (i32v (40 + i)) = ((ChaCha.initial key nonce 0)[i]).toBitVec)
    ⟨hok, fun _ _ _ h => by omega⟩ 16 fun k t hk ⟨p1, p2⟩ => by
      by_cases h12 : k = 12
      · subst h12; exact ⟨p1, fun i hi h h' => p2 i hi h (by omega)⟩
      · obtain ⟨r1, r2⟩ := prepOne_exec (inp := inp) (s := t) h0 h1 hk h12
        refine ⟨r1.trans p1, fun i hi h h' => ?_⟩
        by_cases e : i = k
        · subst e; exact r2
        · exact (exec_vars inp _ ((prep_frame k hk i hi).resolve_left e) t).trans (p2 i hi h (by omega))
  exact ⟨this.1, fun i hi h => this.2 i hi h hi⟩

/-! ## One batch of 1024 bytes -/

theorem chunks_rule (f : Nat → Stmt) (P : Nat → St → Prop) : ∀ (n i : Nat) (s : St), P i s →
    (∀ k t, k < i + n → P k t → P (k + 1) ((f k).exec inp t)) → P (i + n) ((chunks f i n).exec inp s)
  | 0, _, _, h0, _ => h0
  | n + 1, i, s, h0, h => by
    rw [show i + (n + 1) = i + 1 + n by omega] at h ⊢
    exact chunks_rule f P n (i + 1) _ (h i s (by omega) h0) h

theorem off_ev {s : St} {o : Nat} (h : s.vars.get (.i64, 3) = BitVec.ofNat 64 o) (j : Nat)
    (hb : o + 64 * j < 2 ^ 64) : EvN s.vars (off j) (o + 64 * j) := address j h hb

theorem reads_exec {msg : ByteArray} {s : St} {o : Nat} (h2 : inp 2 = msg)
    (h3 : s.vars.get (.i64, 3) = BitVec.ofNat 64 o) (hb : o + 1024 ≤ msg.size)
    (small : msg.size < 2 ^ 63) :
    let t := (chunks readChunk 0 16).exec inp s
    t.ok = s.ok ∧ (∀ j, j < 16 → ∀ l, l < 16 →
      lv t (80 + j) l = BitVec.ofNat 32 (readLE msg (o + 64 * j + l * 4) 4)) := by
  have := chunks_rule (inp := inp) readChunk (fun k t => t.ok = s.ok ∧
      t.vars.get (.i64, 3) = BitVec.ofNat 64 o ∧ ∀ j, j < k → ∀ l, l < 16 →
        lv t (80 + j) l = BitVec.ofNat 32 (readLE msg (o + 64 * j + l * 4) 4)) 16 0 s
    ⟨rfl, h3, fun _ h => by omega⟩ fun k t hk ⟨p1, p2, p3⟩ => by
      have ev := off_ev p2 k (by omega)
      have hs : o + 64 * k + 64 ≤ ((Src.inp 2).get inp t).size := by
        show _ ≤ (inp 2).size; rw [h2]; omega
      have fr : ∀ v : Var, v ≠ V16 (80 + k) → ((readChunk k).exec inp t).vars.get v = t.vars.get v :=
        fun v hv => exec_vars inp _ (by simpa [readChunk, Stmt.assigned] using hv) t
      refine ⟨?_, (fr _ (by simp)).trans p2, fun j hj l hl => ?_⟩
      · exact (congrArg St.ok (vload_exec (inp := inp) (x := 80 + k) ev hs)).trans p1
      · by_cases e : j = k
        · subst e
          exact (vload_lane (inp := inp) (x := 80 + j) ev hs hl).trans (by
            show BitVec.ofNat 32 (readLE (inp 2) _ 4) = _; rw [h2])
        · exact (congrArg (at16 · l) (fr (V16 (80 + j)) (by simp; omega))).trans (p3 j (by omega) l hl)
  exact ⟨this.1, this.2.2⟩

/-- The first `n` bytes of the output buffer are done. -/
def Done (key : Vector UInt32 8) (nonce : Vector UInt32 3) (msg : ByteArray) (n : Nat) (s : St) : Prop :=
  (s.bufs.get 0).size = msg.size ∧ ∀ p, p < n → getB (s.bufs.get 0) p = target key nonce msg p

theorem stores_exec {msg : ByteArray} {s : St} {q : Nat}
    (h3 : s.vars.get (.i64, 3) = BitVec.ofNat 64 (1024 * q)) (hb : 1024 * q + 1024 ≤ msg.size)
    (small : msg.size < 2 ^ 63) (hk : ∀ j, j < 16 → ∀ i (hi : i < 16),
      lv s (64 + j) i = ((ChaCha.block key nonce (ctr (1024 * q) j))[i]).toBitVec)
    (hm : ∀ j, j < 16 → ∀ l, l < 16 →
      lv s (80 + j) l = BitVec.ofNat 32 (readLE msg (1024 * q + 64 * j + l * 4) 4))
    (H : Done key nonce msg (1024 * q) s) :
    let t := (chunks storeChunk 0 16).exec inp s
    t.ok = s.ok ∧ Done key nonce msg (1024 * (q + 1)) t := by
  have := chunks_rule (inp := inp) storeChunk (fun k t => t.ok = s.ok ∧ t.vars = s.vars ∧
      Done key nonce msg (1024 * q + 64 * k) t) 16 0 s
    ⟨rfl, rfl, H⟩ fun k t hk' ⟨p1, p2, p3, p4⟩ => by
      have ev : EvN t.vars (off k) (1024 * q + 64 * k) := by
        rw [p2]; exact off_ev h3 k (by omega)
      obtain ⟨r1, r2, r3, r4, r5⟩ := vstore_exec (inp := inp) (b := 0)
        (e := .bin .xor (.var (64+k)) (.var (80+k))) ev (by rw [p3]; omega)
      refine ⟨r2.trans p1, r1.trans p2, r3.trans p3, fun p hp => ?_⟩
      by_cases c : p < 1024 * q + 64 * k
      · exact (r4 p (Or.inl c)).trans (p4 p c)
      · obtain ⟨i, m, hi, hm', rfl⟩ : ∃ i m, i < 16 ∧ m < 4 ∧ p = 1024 * q + 64 * k + i * 4 + m :=
          ⟨(p - (1024 * q + 64 * k)) / 4, (p - (1024 * q + 64 * k)) % 4, by omega, by omega, by omega⟩
        refine (r5 i m hi hm').trans ?_
        have el : le t.vars (.bin .xor (.var (64+k)) (.var (80+k))) i =
            ((ChaCha.block key nonce (ctr (1024 * q) k))[i]).toBitVec ^^^
              BitVec.ofNat 32 (readLE msg (1024 * q + 64 * k + i * 4) 4) := by
          rw [le_bin _ _ _ hi, p2, le_var, le_var, hk k (by omega) i hi, hm k (by omega) i hi]; rfl
        rw [el, byte_xor _ _ _ _ _ hi hm' (by omega)]
        unfold target
        have e1 : (1024 * q + 64 * k + i * 4 + m) / 64 = 1024 * q / 64 + k := by omega
        have e2 : (1024 * q + 64 * k + i * 4 + m) % 64 = i * 4 + m := by omega
        simp only [e1, e2]; rfl
  exact ⟨this.1, this.2.2⟩

theorem work_quiet : quiet workS = true := by decide +kernel
theorem work_writes : 0 ∉ workS.writes := by decide +kernel

theorem batch_split (w : Stmt) (s : St) : (batch w).exec inp s = (chunks storeChunk 0 16).exec inp
    ((chunks readChunk 0 16).exec inp (w.exec inp s)) := by
  unfold batch; rw [Stmt.exec, Stmt.exec]

theorem work_index : (.i64, 3) ∉ workS.assigned := by decide +kernel
theorem reads_index : (.i64, 3) ∉ (chunks readChunk 0 16).assigned := by decide +kernel
theorem reads_keep : ∀ j, j < 16 → V16 (64 + j) ∉ (chunks readChunk 0 16).assigned := by
  decide +kernel
theorem reads_writes : 0 ∉ (chunks readChunk 0 16).writes := by decide +kernel

/-- Reading and storing, after the work. -/
theorem tail_exec {msg : ByteArray} {u : St} {q : Nat} (h2 : inp 2 = msg)
    (h3 : u.vars.get (.i64, 3) = BitVec.ofNat 64 (1024 * q)) (hok : u.ok = true)
    (hb : 1024 * q + 1024 ≤ msg.size) (small : msg.size < 2 ^ 63)
    (hk : ∀ j, j < 16 → ∀ i (hi : i < 16),
      lv u (64 + j) i = ((ChaCha.block key nonce (ctr (1024 * q) j))[i]).toBitVec)
    (H : Done key nonce msg (1024 * q) u) :
    ((chunks storeChunk 0 16).exec inp ((chunks readChunk 0 16).exec inp u)).ok = true ∧
      Done key nonce msg (1024 * (q + 1))
        ((chunks storeChunk 0 16).exec inp ((chunks readChunk 0 16).exec inp u)) := by
  obtain ⟨b1, b2⟩ := reads_exec (inp := inp) h2 h3 hb small
  have b3 := (exec_vars inp _ reads_index u).trans h3
  have b4 := exec_bufs inp _ reads_writes u
  have b5 := fun j hj => exec_vars inp _ (reads_keep j hj) u
  generalize (chunks readChunk 0 16).exec inp u = t at b1 b2 b3 b4 b5
  obtain ⟨c1, c2⟩ := stores_exec (inp := inp) (key := key) (nonce := nonce) b3 hb small
    (fun j hj i hi => (congrArg (at16 · i) (b5 j hj)).trans (hk j hj i hi)) b2
    (by unfold Done; rw [b4]; exact H)
  exact ⟨c1.trans (b1.trans hok), c2⟩

theorem batch_exec {msg : ByteArray} {s : St} {q : Nat} (h2 : inp 2 = msg)
    (R : Ready key nonce (1024 * q) s) (hok : s.ok = true) (hb : 1024 * q + 1024 ≤ msg.size)
    (small : msg.size < 2 ^ 63) (H : Done key nonce msg (1024 * q) s) :
    ((batch workS).exec inp s).ok = true ∧
      Done key nonce msg (1024 * (q + 1)) ((batch workS).exec inp s) := by
  rw [batch_split]
  obtain ⟨a1, a2⟩ := work_exec (inp := inp) R hok (by omega)
  have a3 := (exec_vars inp _ work_index s).trans R.offset
  have a4 := exec_bufs inp _ work_writes s
  generalize workS.exec inp s = u at a1 a2 a3 a4 ⊢
  exact tail_exec h2 a3 a1 hb small a2 (by unfold Done; rw [a4]; exact H)

/-! ## The program -/

/-- The kernel that the driver installs for the source program. -/
def chachaK : K := KRules.stream params

theorem chachaK_eq : chachaK = program "e2_stream" prepS workS := by
  unfold chachaK KRules.stream; rw [parts]

theorem chachaK_check : InPlace.check chachaK = true := by decide +kernel

/-- **Source equality.** For every key, nonce and message whose size is a multiple of 1024 below
`2^63`, the kernel computes the source function, stays in its buffers and allocates nothing. -/
theorem chacha_correct (key : Vector UInt32 8) (nonce : Vector UInt32 3) (msg : ByteArray)
    (small : msg.size < 2 ^ 63) (whole : msg.size % 1024 = 0) :
    let xs := args (Loop.Walsh.slots key.toArray) (Loop.Walsh.slots nonce.toArray) msg
    chachaK.inBounds xs = true ∧ chachaK.denote xs = .buf (ChaCha.chacha20 key nonce msg) ∧
      chachaK.used xs = 0 := by
  intro xs
  rw [chachaK_eq]
  have count : (BitVec.ofNat 64 msg.size).toNat = msg.size := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  let s0 := (program "e2_stream" prepS workS).start xs
  let s1 := prepS.exec (inputBuf xs) s0
  have ok0 : s0.ok = true := by
    show (true && decide ((BitVec.ofNat 64 msg.size).toNat < 2 ^ 63)) = true
    rw [count, Bool.true_and]; exact decide_eq_true small
  have b0 : (s0.bufs.get 0).size = msg.size := by
    show (zeros (BitVec.ofNat 64 msg.size).toNat).size = _
    rw [size_zeros, count]
  obtain ⟨p1, p2⟩ := prep_exec (inp := inputBuf xs) (key := key) (nonce := nonce) (s := s0) rfl rfl ok0
  have b1 : (s1.bufs.get 0).size = msg.size := (exec_size _ _ _ _).trans b0
  have q1 : EvN s1.vars (q 2) msg.size :=
    (congrArg (BitVec.toNat (w := 64)) (exec_vars (inputBuf xs) prepS (v := (.i64, 2))
      (by decide +kernel) s0)).trans count
  obtain ⟨r1, r2⟩ := for_rule (inp := inputBuf xs) (x := 3) (lo := 0) (hi := q 2) (step := 1024)
    (body := batch workS) (s := s1) (l := 0) (h := msg.size) (d := 1024)
    (fun k t => Done key nonce msg (1024 * k) t) rfl q1 rfl (by omega) (by omega) p1
    (fun _ _ _ h => h) ⟨b1, fun _ h => by omega⟩ (fun k t hk hP hok ha hv => by
      have words : ∀ i, i < 16 → i32v (40 + i) ∉ (batch workS).assigned := by decide +kernel
      refine batch_exec (inp := inputBuf xs) rfl ⟨fun i hi h => ?_, ?_⟩ hok (by omega) small hP
      · exact (ha.vars _ (by simp) (words i hi)).trans (p2 i hi h)
      · apply BitVec.eq_of_toNat_eq
        exact hv.trans (show 0 + k * 1024 = (BitVec.ofNat 64 (1024 * k)).toNat by
          rw [BitVec.toNat_ofNat]; omega))
  have ht : 1024 * trip 0 msg.size 1024 = msg.size := by
    unfold trip; rw [ite_eq_right (by omega)]; omega
  simp only [ht] at r2
  have src := source_bytes key nonce msg
  rw [show 64 * (msg.size / 64) = msg.size by omega] at src
  refine ⟨r1, congrArg Res.buf (ext_getB (r2.1.trans src.1.symm) fun p hp => ?_), ?_⟩
  · have hp' : p < msg.size := Nat.lt_of_lt_of_eq hp r2.1
    exact (r2.2 p hp').trans (src.2 p hp').symm
  · exact exec_used (inputBuf xs) (program "e2_stream" prepS workS).body (by decide +kernel) s0

/-- For the function of the user, by `Eq.refl`. -/
theorem user_chacha {f : Vector UInt32 8 → Vector UInt32 3 → ByteArray → ByteArray}
    (h : f = ChaCha.chacha20) (key : Vector UInt32 8) (nonce : Vector UInt32 3) (msg : ByteArray)
    (small : msg.size < 2 ^ 63) (whole : msg.size % 1024 = 0) :
    let xs := args (Loop.Walsh.slots key.toArray) (Loop.Walsh.slots nonce.toArray) msg
    chachaK.inBounds xs = true ∧ chachaK.denote xs = .buf (f key nonce msg) ∧
      chachaK.used xs = 0 := by
  subst h; exact chacha_correct key nonce msg small whole

/-- The run that overwrites the message computes the same. -/
theorem user_chacha_inplace {f : Vector UInt32 8 → Vector UInt32 3 → ByteArray → ByteArray}
    (h : f = ChaCha.chacha20) (key : Vector UInt32 8) (nonce : Vector UInt32 3) (msg : ByteArray)
    (small : msg.size < 2 ^ 63) (whole : msg.size % 1024 = 0) :
    execute chachaK (Loop.Walsh.slots key.toArray) (Loop.Walsh.slots nonce.toArray) msg =
      .buf (f key nonce msg) :=
  (checked chachaK chachaK_check _ _ msg small whole).trans
    (user_chacha h key nonce msg small whole).2.1

#print axioms chacha_correct
#print axioms user_chacha
#print axioms user_chacha_inplace

end LeanNative.ChaChaProof
