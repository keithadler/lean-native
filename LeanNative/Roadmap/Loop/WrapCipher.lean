import LeanNative.Roadmap.Loop.ChaProof

/-!
# ChaCha20 in the user's file
-/

namespace LeanNative.Loop

/-- **The function called `name` computes `f`** if `f` is ChaCha20: see `ComputesStream`. -/
theorem user_chacha20 {f : Vector UInt32 8 → Vector UInt32 3 → ByteArray → ByteArray}
    (h : f = ChaCha.chacha20) (name : String) : ComputesStream f name :=
  stream_placed (h ▸ Cha.chacha20_encrypts) name

end LeanNative.Loop
