import LeanNative.Roadmap.Loop.Reason

/-!
# ChaCha20: a copy of the source and its bytes

The definitions have the text of `programs/chacha20/naive.lean` (RFC 8439). `chacha20_size` and
`chacha20_byte` give the size and every byte of the result.
-/

namespace ChaCha

abbrev State := Vector UInt32 16

def rotl (x r : UInt32) : UInt32 := (x <<< r) ||| (x >>> (32 - r))

def quarter (s : State) (a b c d : Fin 16) : State :=
  let s := s.set a (s[a] + s[b])
  let s := s.set d (rotl (s[d] ^^^ s[a]) 16)
  let s := s.set c (s[c] + s[d])
  let s := s.set b (rotl (s[b] ^^^ s[c]) 12)
  let s := s.set a (s[a] + s[b])
  let s := s.set d (rotl (s[d] ^^^ s[a]) 8)
  let s := s.set c (s[c] + s[d])
  s.set b (rotl (s[b] ^^^ s[c]) 7)

def doubleRound (s : State) : State :=
  let s := quarter s 0 4 8 12
  let s := quarter s 1 5 9 13
  let s := quarter s 2 6 10 14
  let s := quarter s 3 7 11 15
  let s := quarter s 0 5 10 15
  let s := quarter s 1 6 11 12
  let s := quarter s 2 7 8 13
  quarter s 3 4 9 14

def initial (k : Vector UInt32 8) (n : Vector UInt32 3) (ctr : UInt32) : State :=
  #v[0x61707865, 0x3320646e, 0x79622d32, 0x6b206574, k[0], k[1], k[2], k[3],
     k[4], k[5], k[6], k[7], ctr, n[0], n[1], n[2]]

def block (k : Vector UInt32 8) (n : Vector UInt32 3) (ctr : UInt32) : State :=
  let s := initial k n ctr
  let r := Nat.fold 10 (fun _ _ s => doubleRound s) s
  r.zipWith (· + ·) s

/-- Byte `i` of the keystream block `s`, little-endian words. -/
def keyByte (s : State) (i : Fin 64) : UInt8 := (s[i.val / 4] >>> (8 * (i.val % 4)).toUInt32).toUInt8

def chacha20 (k : Vector UInt32 8) (n : Vector UInt32 3) (msg : ByteArray) : ByteArray :=
  (msg.size / 64).fold (fun b _ out =>
    let s := block k n (b.toUInt32 + 1)
    Nat.fold 64 (fun i h out => out.push (msg.get! (64 * b + i) ^^^ keyByte s ⟨i, h⟩)) out)
    (ByteArray.emptyWithCapacity msg.size)

/-- `chacha20` with a proof at the read that the position is in the message. -/
def chacha20In (k : Vector UInt32 8) (n : Vector UInt32 3) (msg : ByteArray) : ByteArray :=
  (msg.size / 64).fold (fun b hb out =>
    let s := block k n (b.toUInt32 + 1)
    Nat.fold 64 (fun i h out => out.push (msg[64 * b + i]'(by omega) ^^^ keyByte s ⟨i, h⟩)) out)
    (ByteArray.emptyWithCapacity msg.size)

theorem fold_congr {α : Type} {n : Nat} {f g : (i : Nat) → i < n → α → α} (h : ∀ i hi a, f i hi a = g i hi a) (a : α) :
    n.fold f a = n.fold g a := by
  have : f = g := by funext i hi a; exact h i hi a
  rw [this]

theorem get!_in (b : ByteArray) (i : Nat) (h : i < b.size) : b.get! i = b[i] := getElem!_pos b.data i h

/-- **`chacha20` reads only bytes of the message**, so `get!` never writes its message to the error stream. -/
theorem chacha20_reads (k : Vector UInt32 8) (n : Vector UInt32 3) (msg : ByteArray) :
    chacha20 k n msg = chacha20In k n msg := by
  unfold chacha20 chacha20In
  refine fold_congr (fun b hb out => ?_) _
  generalize block k n (b.toUInt32 + 1) = s
  refine fold_congr (fun i h out => ?_) _
  rw [get!_in msg (64 * b + i) (by omega)]

open LeanNative.Loop (getB getB_eq)

theorem fold_inv {α : Type} (P : Nat → α → Prop) : ∀ (n : Nat) (f : (i : Nat) → i < n → α → α) (a : α),
    P 0 a → (∀ i h x, P i x → P (i + 1) (f i h x)) → P n (n.fold f a)
  | 0, _, _, h0, _ => h0
  | n + 1, f, a, h0, hs => by
    rw [Nat.fold_succ]
    exact hs n _ _ (fold_inv P n _ a h0 fun i h x => hs i (by omega) x)

theorem get!_eq (b : ByteArray) (i : Nat) : b.get! i = getB b i := by
  rw [getB_eq]
  show b.data[i]! = _
  rw [getElem!_def]
  cases b.data[i]? <;> rfl

theorem size_push (b : ByteArray) (x : UInt8) : (b.push x).size = b.size + 1 := Array.size_push ..

theorem getB_push (b : ByteArray) (x : UInt8) (p : Nat) :
    getB (b.push x) p = if p = b.size then x else getB b p := by
  rw [getB_eq, getB_eq]
  show ((b.data.push x)[p]?).getD 0 = _
  rw [Array.getElem?_push]
  by_cases h : p = b.size
  · rw [ite_eq_left h, ite_eq_left (show p = b.data.size from h)]; rfl
  · rw [ite_eq_right h, ite_eq_right (show ¬ p = b.data.size from h)]

/-- Byte `p` of the result. -/
def outB (k : Vector UInt32 8) (n : Vector UInt32 3) (msg : ByteArray) (p : Nat) : UInt8 :=
  getB msg p ^^^ keyByte (block k n ((p / 64).toUInt32 + 1)) ⟨p % 64, Nat.mod_lt _ (by decide)⟩

theorem chacha20_bytes (k : Vector UInt32 8) (n : Vector UInt32 3) (msg : ByteArray) :
    (chacha20 k n msg).size = 64 * (msg.size / 64) ∧
      ∀ p, p < 64 * (msg.size / 64) → getB (chacha20 k n msg) p = outB k n msg p := by
  refine fold_inv (fun b (out : ByteArray) => out.size = 64 * b ∧ ∀ p, p < 64 * b → getB out p = outB k n msg p)
    _ _ _ ⟨rfl, fun p h => by omega⟩ fun b _ out ⟨h1, h2⟩ => ?_
  refine fold_inv (fun i (o : ByteArray) => o.size = 64 * b + i ∧
    ∀ p, p < 64 * b + i → getB o p = outB k n msg p) 64 _ out ⟨h1, h2⟩ fun i hi o ⟨g1, g2⟩ => ?_
  refine ⟨by rw [size_push, g1]; rfl, fun p hp => ?_⟩
  rw [getB_push, g1]
  split
  · rename_i e
    subst e
    have e1 : (64 * b + i) / 64 = b := by omega
    have e2 : (64 * b + i) % 64 = i := by omega
    simp only [outB, e1, e2, get!_eq]
  · exact g2 p (by omega)

end ChaCha
