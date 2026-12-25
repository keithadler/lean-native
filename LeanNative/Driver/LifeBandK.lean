import LeanNative.Driver.KRules

/-!
# Eight generations in bands of rows

A band is `h` rows of the grid, with the first row `b`. Two private buffers have `h + 16` rows of `w + 2` words: `A` at
word 0, `B` after it. `A` gets the rows `b - 8` to `b + h + 7` of the grid (around the torus). Generation `k` is right in
the rows `k` to `h + 15 - k`, so after eight generations the rows 8 to `h + 7` are the rows of the band.

Variables: 0 is the side, 4 belongs to the caller (the band), 5 counts pairs of generations, 6 rows and 7 words.
-/

namespace LeanNative.Life
open Loop KRules

def wQ := q 0 >>> 6
def pitchQ := wQ+2
def copyQ (a b : Q) := block [.load .i64 8 (.priv 1) a,.store .i64 1 b (q 8)]
def haloQ (p r len : Q) := block [
  .load .i64 8 (.priv 1) (p+8*(r+len-1)), .store .i64 1 (p+8*(r-1)) (q 8),
  .load .i64 8 (.priv 1) (p+8*r), .store .i64 1 (p+8*(r+len)) (q 8)]

/-- The first word of row `y` of the buffers. -/
def lineQ (y : Q) : Q := y*pitchQ+1
/-- `h + 16` rows, in words. -/
def tallQ (h : Q) : Q := (h+16)*pitchQ
def bandCell (v : Bool) (src dst : Q) :=
  if v then vectorCell src dst (lineQ (q 6-1)) (lineQ (q 6)) (lineQ (q 6+1)) (q 7) 3 2 false
  else cell src dst (lineQ (q 6-1)) (lineQ (q 6)) (lineQ (q 6+1)) (q 7) 3 2 false
def bandCut := (wQ >>> 3)*8
def bandRow (src dst : Q) := block [.for_ 7 0 bandCut 8 (bandCell true src dst),
  .for_ 7 bandCut wQ 1 (bandCell false src dst),haloQ dst (lineQ (q 6)) wQ]
def bandStep (src dst lo hi : Q) := Stmt.for_ 6 lo hi 1 (bandRow src dst)
def bandGens (h : Q) := Stmt.for_ 5 0 (lit 4) 1 (.seq
  (bandStep 0 (8*tallQ h) (2*q 5+1) (h+15-2*q 5)) (bandStep (8*tallQ h) 0 (2*q 5+2) (h+14-2*q 5)))
/-- Row 8 of `A` is the first row of the output; `at_` is the place of word `x` of row `y`. -/
def bandOut (h at_ : Q) := Stmt.for_ 6 0 h 1 (.for_ 7 0 wQ 1 (unpack 0 (lineQ (q 6+8)+q 7) at_))
/-- The row of the grid that is row `y` of the buffers: `b + y - 8` around the torus. -/
def wrapQ (b : Q) : Q :=
  .sel (.cmp .ult (b+q 6) 8) (b+q 6+q 0-8) (.sel (.cmp .ult (b+q 6-8) (q 0)) (b+q 6-8) (b+q 6-8-q 0))

/-! ## One core: the whole grid is packed first, behind the two buffers -/

def highQ : Q := lit 128
def fromQ : Q := .sel (.cmp .ult (q 0) (q 4+highQ)) (q 0-highQ) (q 4)
def baseQ : Q := 2*tallQ highQ
def bandPack := Stmt.for_ 6 0 (q 0) 1 (block [.for_ 7 0 wQ 1 (pack (q 6*wQ+q 7) (baseQ+(lineQ (q 6)+q 7))),
  haloQ (8*baseQ) (lineQ (q 6)) wQ])
def bandCopy := Stmt.for_ 6 0 (highQ+16) 1 (.for_ 7 0 pitchQ 1
  (copyQ (8*(baseQ+(wrapQ fromQ*pitchQ+q 7))) (8*(q 6*pitchQ+q 7))))
def bandOne := Stmt.seq bandCopy (.seq (bandGens highQ) (bandOut highQ ((fromQ+q 6)*wQ+q 7)))
def bandBody := Stmt.alloc 1 (8*(baseQ+q 0*pitchQ)) (.seq bandPack (.for_ 4 0 (q 0) highQ bandOne))

/-- Sides below this one keep the old order. -/
def bandFrom : Nat := 2048
def bandLimit (n : Nat) : K := { grid 8 3 2 with body := .ite (.cmp .ult (q 0) (lit n)) (grid 8 3 2).body bandBody }
def bands : K := bandLimit bandFrom

end LeanNative.Life
