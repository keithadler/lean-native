import LeanNative.Roadmap.Loop.WrapOwn

/-!
# ChaCha20, from the Lean function to the called function

`chachaS` is the stream that the driver finds in the user's function. `Encrypts f` is the statement that
the kernel computes `f`; it is proved for ChaCha20 in `ChaProof.lean`.
-/

set_option linter.unusedSimpArgs false

namespace LeanNative.Loop

open LeanNative.Backend.TargetIR LeanNative.Backend.LLVMAst
open LeanNative.LoopABI (Ptr offset Object)
open LeanNative.Loop.Walsh (slots size_slots)
open LeanNative.InPlace (args)

theorem chacha_checks : (streamInto chachaS).check = true ∧ (streamOwn chachaS).check = true ∧
    InPlace.quiet (streamPre chachaS) = true ∧ InPlace.quiet (streamWork chachaS) = true ∧
    (streamPre chachaS).allocs = false ∧ (streamWork chachaS).allocs = false ∧
    (streamInto chachaS).body.allocs = false := by decide +kernel

/-- **The kernel computes `f`** for all keys of 8 words, nonces of 3 words and messages that the function
accepts. -/
def Encrypts (f : Vector UInt32 8 → Vector UInt32 3 → ByteArray → ByteArray) : Prop :=
  ∀ key nonce msg, msg.size < 2 ^ 63 → msg.size % 64 = 0 →
    let r := (streamInto chachaS).run [.bytes (slots key.toArray), .bytes (slots nonce.toArray), .bytes msg]
    r.ok = true ∧ r.bufs.get 0 = f key nonce msg

/-! ## The function that makes a new object -/

theorem stream_wraps (name old : String) : (streamDesc name old).Wraps (streamInto chachaS) :=
  ⟨rfl, rfl, chacha_checks.1, rfl⟩

theorem stream_size (name old : String) {a b m : ByteArray}
    (small : m.size < 2 ^ 63) (whole : m.size % 64 = 0) :
    ((streamDesc name old).size [.bytes a, .bytes b, .bytes m]).toNat = m.size := by
  have c : (BitVec.ofNat 64 m.size).toNat = m.size := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  exact (InPlace.output_length (s := { vars := (streamDesc name old).env [.bytes a, .bytes b, .bytes m] }) c small).trans
    (by omega)

theorem stream_hit (name old : String) {a b m : ByteArray} (ha : a.size < 2 ^ 63) (hb : b.size < 2 ^ 63)
    (hm : ownHit m.size = true) :
    (streamDesc name old).hit [.bytes a, .bytes b, .bytes m] = true := by
  have small : m.size < 2 ^ 63 := by
    simp only [ownHit, Bool.and_eq_true, decide_eq_true_eq] at hm; exact hm.2
  have e0 : ((streamDesc name old).env [.bytes a, .bytes b, .bytes m]).get (.i64, 0) = BitVec.ofNat 64 a.size :=
    (Env.get_set_ne _ _ (by decide)).trans ((Env.get_set_ne _ _ (by decide)).trans (Env.get_set_same ..))
  have e1 : ((streamDesc name old).env [.bytes a, .bytes b, .bytes m]).get (.i64, 1) = BitVec.ofNat 64 b.size :=
    (Env.get_set_ne _ _ (by decide)).trans (Env.get_set_same ..)
  have e2 : ((streamDesc name old).env [.bytes a, .bytes b, .bytes m]).get (.i64, 2) = BitVec.ofNat 64 m.size :=
    Env.get_set_same ..
  have t0 := (small_eval (by omega) e0).trans (decide_eq_true ha)
  have t1 := (small_eval (by omega) e1).trans (decide_eq_true hb)
  have t2 := (small_eval (by omega) e2).trans (decide_eq_true small)
  have t3 := (ownTest_eval (by omega) e2).trans hm
  exact (truth_andE _ _ _).trans (congr (congrArg and ((truth_andE _ _ _).trans (congr (congrArg and t0)
    ((truth_andE _ _ _).trans (congr (congrArg and t1) ((truth_andE _ _ _).trans
      (congr (congrArg and t2) rfl))))))) t3)

theorem stream_inner {A : Allocator} (R : Runtime A) {f : Vector UInt32 8 → Vector UInt32 3 → ByteArray → ByteArray}
    (hf : Encrypts f) {name old : String} {M : LLVMModule}
    (hp : (streamDesc name old).placed (streamInto chachaS) M = true) (st : ExecState) (hm : WF st.mem)
    {a b p : Ptr} (key : Vector UInt32 8) (nonce : Vector UInt32 3) (msg : ByteArray)
    (oa : Object st.mem a 8 key.toArray.size (slots key.toArray))
    (ob : Object st.mem b 8 nonce.toArray.size (slots nonce.toArray)) (op : Object st.mem p 1 msg.size msg)
    (hg : ownHit msg.size = true) {rest : List Ptr} (href : R.refs.Refs st.mem (p :: rest))
    (hr : A.Room (allocCost (24 + msg.size)) st.mem) :
    Hands A R M st name [.ptr a, .ptr b, .ptr p] p rest (f key nonce msg) := by
  have ⟨whole, small⟩ : msg.size % 64 = 0 ∧ msg.size < 2 ^ 63 := by
    simpa only [ownHit, Bool.and_eq_true, decide_eq_true_eq] using hg
  have za : (slots key.toArray).size = 64 := by rw [size_slots, key.size_toArray]
  have zb : (slots nonce.toArray).size = 24 := by rw [size_slots, nonce.size_toArray]
  have hit := stream_hit name old (a := slots key.toArray) (b := slots nonce.toArray) (by omega) (by omega) hg
  have hz : ((streamDesc name old).size [.bytes (slots key.toArray), .bytes (slots nonce.toArray),
      .bytes msg]).toNat = msg.size := stream_size name old small whole
  obtain ⟨r1, r2⟩ := hf key nonce msg small whole
  have r3 : (streamInto chachaS).used [.bytes (slots key.toArray), .bytes (slots nonce.toArray), .bytes msg] = 0 :=
    exec_used _ _ chacha_checks.2.2.2.2.2.2 _
  obtain ⟨hL, hH⟩ := Desc.placed_links hp
  have hD := wrap_correct R hL (stream_wraps name old) hH st
    (xs := [.bytes (slots key.toArray), .bytes (slots nonce.toArray), .bytes msg])
    (vs := [.ptr a, .ptr b, .ptr p]) hm (.words false _ a oa (.words false _ b ob (.bytes true _ p op .nil)))
    (need := 0) (fun _ => ⟨r1, Nat.le_of_eq r3, by
      show ((streamDesc name old).size _).toNat < 2 ^ 63
      rw [hz]; exact small⟩) (rest := rest) href (fun _ => by
      have : (streamDesc name old).cost [.bytes (slots key.toArray), .bytes (slots nonce.toArray), .bytes msg] =
          allocCost (24 + msg.size) := by
        show allocCost (24 + ((streamDesc name old).size _).toNat) = _
        rw [hz]
      rw [this, Nat.zero_add]; exact hr)
  obtain ⟨v, m', g, h1, h2, h3, h4⟩ := hD.fast hit
  obtain ⟨r, c, e, rfl, g⟩ : ∃ r c, (streamInto chachaS).denote [.bytes (slots key.toArray),
    .bytes (slots nonce.toArray), .bytes msg] = .buf c ∧ v = .ptr r ∧ New st.mem m' r 1 248 1 c.size c := g
  have hd : (streamInto chachaS).denote [.bytes (slots key.toArray), .bytes (slots nonce.toArray), .bytes msg] =
      .buf (f key nonce msg) := congrArg Res.buf r2
  obtain rfl : f key nonce msg = c := Res.buf.inj (hd.symm.trans e)
  exact ⟨r, m', .inr ⟨g, h2⟩, h1, h3, h4⟩

/-! ## The function -/

/-- **The function called `name` computes `f`.** In every module that passes the check, for every key and
nonce (arrays of 8 and 3 words, lent) and every message (given away): if the message has a multiple of 64
bytes, less than `2^63`, the call returns an object with the bytes `f key nonce msg`. It is the object of
the message if the caller had the only reference, and else a new one (`Hands`). For another size the call
is the call of the function that Lean compiled. -/
def ComputesStream (f : Vector UInt32 8 → Vector UInt32 3 → ByteArray → ByteArray) (name : String) : Prop :=
  ∀ {A : Allocator} (R : Runtime A), Asks A R.refs → ∀ (old inner : String) (ext : Option ParamAttr) (M : LLVMModule),
    (streamOwned name old inner ext).placed (streamInto chachaS) (streamOwn chachaS) M = true →
  ∀ (st : ExecState), WF st.mem → ∀ (a b p : Ptr) (key : Vector UInt32 8) (nonce : Vector UInt32 3)
    (msg : ByteArray), Object st.mem a 8 key.toArray.size (slots key.toArray) →
    Object st.mem b 8 nonce.toArray.size (slots nonce.toArray) → Object st.mem p 1 msg.size msg →
  ∀ (rest : List Ptr), R.refs.Refs st.mem (p :: rest) → A.Room (allocCost (24 + msg.size)) st.mem →
    (msg.size % 64 = 0 ∧ msg.size < 2 ^ 63 →
      Hands A R M st name [.ptr a, .ptr b, .ptr p] p rest (f key nonce msg)) ∧
    (¬ (msg.size % 64 = 0 ∧ msg.size < 2 ^ 63) → ∀ n dst,
      runCallWith M (n + 2) st (some dst) .ccc ptrTy name [.ptr a, .ptr b, .ptr p] A.oracle =
        runCallWith M (n + 1) st (some dst) .ccc ptrTy old [.ptr a, .ptr b, .ptr p] A.oracle)

theorem stream_placed {f : Vector UInt32 8 → Vector UInt32 3 → ByteArray → ByteArray} (hf : Encrypts f)
    (name : String) : ComputesStream f name := by
  intro A R Q old inner ext M hp st hm a b p key nonce msg oa ob op rest href hr
  obtain ⟨hi, hL, hk, hH⟩ := Owned.placed_links hp
  constructor
  · intro ⟨whole, small⟩
    have hg : ownHit msg.size = true := by
      rw [ownHit, decide_eq_true whole, decide_eq_true small]; rfl
    have ka := key.size_toArray
    have kb := nonce.size_toArray
    obtain ⟨r1, r2⟩ := hf key nonce msg small whole
    obtain ⟨c1, c2⟩ := own_program "k1_stream_own" "e2_stream" chacha_checks.2.2.1 chacha_checks.2.2.2.1
      (slots key.toArray) (slots nonce.toArray) msg small whole
    refine own_fast R Q hL hk hH chacha_checks.2.1 rfl rfl st hm oa ob op hg
      (by rw [size_slots, ka]; rfl) (by rw [size_slots, kb]; rfl)
      (by rw [size_slots, ka]; omega) (by rw [size_slots, kb]; omega) href
      ⟨c2.trans r1, own_used _ chacha_checks.2.2.2.2.1 chacha_checks.2.2.2.2.2.1 _ _, c1.trans r2⟩
      (A.room_mono hr (Nat.zero_le _)) fun s hs => ?_
    have := stream_inner R hf hi s (hs ▸ hm) key nonce msg (hs ▸ oa) (hs ▸ ob) (hs ▸ op) hg (rest := rest)
      (by rw [hs]; exact href) (hs ▸ hr)
    exact this
  · intro h n dst
    refine own_fallback hL A.oracle st hm op ?_ n dst
    rw [ownHit, ← Bool.decide_and]; exact decide_eq_false h

end LeanNative.Loop
