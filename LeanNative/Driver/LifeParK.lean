import LeanNative.Driver.LifeEmbed
import LeanNative.Driver.LifeUnpack
import LeanNative.Roadmap.Loop.PipeCode

/-!
# The bands on threads

Round `k` owns `2 ^ 19` bytes of the output: `h = 2 ^ 19 / n` rows of `n` cells. It has its two band buffers and its packed
result in its own slice (`housed`), and writes the cells over them at last, from the front to the back: the packed words are
at the end of the slice, so no word is lost before it is read. No round allocates or reads another slice.
-/

namespace LeanNative.Life
open Loop KRules

def rowsQ : Q := .bin .udiv (.lit (BitVec.ofNat 64 sliceBytes)) (q 0)
/-- The first word of the packed result in the room. -/
def slabAt : Nat := 24576
def slabPack := Stmt.for_ 6 0 (rowsQ+16) 1 (block [
  .for_ 7 0 wQ 1 (pack (wrapQ (q 4*rowsQ)*wQ+q 7) (lineQ (q 6)+q 7)),haloQ 0 (lineQ (q 6)) wQ])
def slabKeep := Stmt.for_ 6 0 rowsQ 1 (.for_ 7 0 wQ 1
  (copyQ (8*(lineQ (q 6+8)+q 7)) (8*(lit slabAt+(q 6*wQ+q 7)))))
def slabRoom := Stmt.seq slabPack (.seq (bandGens rowsQ) slabKeep)
def slabOne : Stmt := block [
  .load .i64 21 (.priv 0) (.bin .add sliceQ (.bin .add (.lit (BitVec.ofNat 64 (roomAt+8*slabAt))) (8*q 6))),
  .vset 8 .i64 82 shiftE,.vstore 8 .i64 0 (.bin .add sliceQ (64*q 6)) expandE]
def slabOut := Stmt.for_ 6 0 (lit 8192) 1 slabOne

def slabs : Par where
  name := "lean_native_life_slab"
  params := [.word .i64,.bytes]
  count := .bin .udiv (q 0) rowsQ
  elem := .seq (housed slabRoom) slabOut
  kind := .slices sliceBytes

/-- The sides that go on threads: those where it was faster than one core. -/
def slabSides (W : Nat) : List Nat := if W < 4 then [] else [4096,8192]
def slabGo (W : Nat) : Exp .i1 := (slabSides W).foldr (fun n e => .bin .or_ (.cmp .eq (q 0) (lit n)) e) (.lit 0)
def slabStage : PipeStage where
  name := "lean_native_life_s"
  whole := bands
  go := slabGo
  lets := []
  last := slabs

theorem room_fits : fitsRoom slabRoom = true := by decide +kernel
#guard slabs.indep
#guard [2,4,8].all fun W => slabStage.placed W (slabStage.module W)

end LeanNative.Life
