import Checks
import Block
open LeanNative.Replace
theorem useRec : topWord = K.denote (.mk [] (.lit (nat_lit 0)) (.lit (nat_lit 18446744073709551615)) .acc .acc) :=
  ReviewToken.rec (motive := fun _ => topWord = K.denote (.mk [] (.lit (nat_lit 0)) (.lit (nat_lit 18446744073709551615)) .acc .acc)) width ReviewToken.fresh
