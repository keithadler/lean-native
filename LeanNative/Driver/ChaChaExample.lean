import Lean.Elab.Command
import LeanNative.Driver.ChaChaProof

/-! # The theorems applied to a function of a user: a second copy of the source text, by `Eq.refl` -/

namespace ChaChaUser

/-! RFC 8439. -/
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

end ChaChaUser

namespace LeanNative.ChaChaProof
open InPlace Lean

/- For the kernel `Eq.refl` is enough. The elaborator runs into its limit on `doubleRound`, so the
declaration goes to the kernel directly. -/
run_meta
  let a := mkConst ``ChaChaUser.chacha20
  let b := mkConst ``ChaCha.chacha20
  let t ← Meta.inferType a
  addDecl (.thmDecl { name := `LeanNative.ChaChaProof.same_source, levelParams := []
                      type := mkApp3 (mkConst ``Eq [1]) t a b
                      value := mkApp2 (mkConst ``Eq.refl [1]) t a })

theorem example_user (key : Vector UInt32 8) (nonce : Vector UInt32 3) (msg : ByteArray)
    (small : msg.size < 2 ^ 63) (whole : msg.size % 1024 = 0) :
    execute chachaK (Loop.Walsh.slots key.toArray) (Loop.Walsh.slots nonce.toArray) msg =
      .buf (ChaChaUser.chacha20 key nonce msg) :=
  user_chacha_inplace same_source key nonce msg small whole

#print axioms same_source
#print axioms example_user

end LeanNative.ChaChaProof
