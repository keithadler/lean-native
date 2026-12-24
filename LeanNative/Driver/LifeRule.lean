import Init

namespace LeanNative.Life

abbrev W := BitVec 64
def sum3 (x y z : W) := x ^^^ y ^^^ z
def carry (x y z : W) := (x &&& y) ||| ((x ^^^ y) &&& z)
def bit (w : W) (i : Nat) := (w.getLsbD i).toNat

theorem fullAdder (x y z : W) (i : Nat) :
    bit (sum3 x y z) i + 2 * bit (carry x y z) i = bit x i + bit y i + bit z i := by
  simp only [bit,sum3,carry,BitVec.getLsbD_xor,BitVec.getLsbD_or,BitVec.getLsbD_and]
  cases x.getLsbD i <;> cases y.getLsbD i <;> cases z.getLsbD i <;> decide

structure Count where
  one : W
  two : W
  four : W
  eight : W

-- Same FIFO carry-save tree as planes and vectorCell, for a single word.
def count (a b c d e f g h : W) : Count :=
  let s0 := sum3 a b c
  let s1 := sum3 d e f
  let s2 := sum3 g h s0
  let c0 := carry a b c
  let c1 := carry d e f
  let c2 := carry g h s0
  let c3 := carry s1 s2 0
  let s4 := sum3 c0 c1 c2
  let c4 := carry c0 c1 c2
  let c5 := carry c3 s4 0
  ⟨sum3 s1 s2 0, sum3 c3 s4 0, sum3 c4 c5 0, carry c4 c5 0⟩

def Count.value (w : Count) (i : Nat) :=
  bit w.one i + 2 * bit w.two i + 4 * bit w.four i + 8 * bit w.eight i

theorem exact_count (a b c d e f g h : W) (i : Nat) :
    (count a b c d e f g h).value i = bit a i + bit b i + bit c i + bit d i +
      bit e i + bit f i + bit g i + bit h i := by
  have h0 := fullAdder a b c i
  have h1 := fullAdder d e f i
  have h2 := fullAdder g h (sum3 a b c) i
  have h3 := fullAdder (sum3 d e f) (sum3 g h (sum3 a b c)) 0 i
  let u := carry a b c; let v := carry d e f; let w := carry g h (sum3 a b c)
  let r := carry (sum3 d e f) (sum3 g h (sum3 a b c)) 0
  have h4 := fullAdder u v w i
  have h5 := fullAdder r (sum3 u v w) 0 i
  have h6 := fullAdder (carry u v w) (carry r (sum3 u v w) 0) 0 i
  have hz : bit 0 i = 0 := by simp [bit]
  dsimp only [u,v,w,r] at h4 h5 h6
  unfold Count.value count; dsimp only; omega

def rule (alive : W) (w : Count) : W :=
  (w.one &&& w.two &&& ~~~w.four &&& ~~~w.eight) |||
  (alive &&& ~~~w.one &&& w.two &&& ~~~w.four &&& ~~~w.eight)

theorem rule_bit (alive : W) (w : Count) (i : Nat) (hi : i < 64) :
    (rule alive w).getLsbD i = (w.value i == 3 || (w.value i == 2 && alive.getLsbD i)) := by
  simp only [rule,Count.value,bit,BitVec.getLsbD_or,BitVec.getLsbD_and,BitVec.getLsbD_not,hi,decide_true,Bool.true_and]
  cases w.one.getLsbD i <;> cases w.two.getLsbD i <;> cases w.four.getLsbD i <;>
    cases w.eight.getLsbD i <;> cases alive.getLsbD i <;> decide

theorem lane_rule (alive a b c d e f g h : W) (i : Nat) (hi : i < 64) :
    let n := bit a i + bit b i + bit c i + bit d i + bit e i + bit f i + bit g i + bit h i
    (rule alive (count a b c d e f g h)).getLsbD i = (n == 3 || (n == 2 && alive.getLsbD i)) := by
  rw [rule_bit _ _ _ hi,exact_count]

#print axioms lane_rule
end LeanNative.Life
