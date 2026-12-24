import LeanNative.Driver.KRules
import LeanNative.Roadmap.Loop.Lower

namespace LeanNative.InPlace
open Loop KRules Backend.LLVMAst

deriving instance DecidableEq for Exp
deriving instance DecidableEq for VExp
deriving instance DecidableEq for Stmt
deriving instance DecidableEq for Out

def quiet : Stmt → Bool
  | .skip | .vset .. => true
  | .set w x _ => w != .i64 || (x != 2 && x != 3)
  | .load w x (.inp j) _ => j < 2 && (w != .i64 || (x != 2 && x != 3))
  | .seq a b => quiet a && quiet b
  | .for_ _ _ _ _ body => quiet body
  | _ => false

def off (j : Nat) := q 3 + lit (64*j)
def readChunk (j : Nat) := Stmt.vload 16 .i32 (80+j) (.inp 2) (off j)
def storeChunk (j : Nat) := Stmt.vstore 16 .i32 0 (off j)
  (.bin .xor (.var (64+j)) (.var (80+j)))
def chunks (f : Nat → Stmt) (i : Nat) : Nat → Stmt
  | 0 => .skip
  | n+1 => .seq (f i) (chunks f (i+1) n)
def batch (work : Stmt) := Stmt.seq work (.seq (chunks readChunk 0 16) (chunks storeChunk 0 16))
def program (name : String) (pre work : Stmt) : K :=
  {name, params := [.bytes,.bytes,.bytes], out := .into (q 2)
   body := .seq pre (.for_ 3 0 (q 2) 1024 (batch work))}

def check (k : K) : Bool := match k.body with
  | .seq pre (.for_ _ _ _ _ (.seq work _)) =>
    k.check && quiet pre && quiet work && k.params == [.bytes,.bytes,.bytes] &&
      decide (k.out = .into (q 2)) && decide (k.body = (program k.name pre work).body)
  | _ => false

-- The source folds over floor(size/64) whole blocks. In the last batch
-- guard each 64-byte access, with all reads still before all writes.
def blockBytes := (q 2 >>> 6) <<< 6
def guarded (f : Nat → Stmt) (j : Nat) := Stmt.ite (.cmp .ule (off (j+1)) (q 2)) (f j) .skip
def partialBatch := Stmt.seq (chunks (guarded readChunk) 0 15) (chunks (guarded storeChunk) 0 15)
def allSizes (name : String) (pre work : Stmt) : K :=
  {name, params := [.bytes,.bytes,.bytes], out := .into blockBytes
   body := .seq pre (.for_ 3 0 blockBytes 1024 (.seq work
     (.ite (.cmp .ule (off 16) (q 2)) (.seq (chunks readChunk 0 16) (chunks storeChunk 0 16)) partialBatch)))}

def checkAll (k : K) : Bool := match k.body with
  | .seq pre (.for_ _ _ _ _ (.seq work _)) =>
    k.check && quiet pre && quiet work && k.params == [.bytes,.bytes,.bytes] &&
      decide (k.out = .into blockBytes) && decide (k.body = (allSizes k.name pre work).body)
  | _ => false

end LeanNative.InPlace

def LeanNative.KRules.stream (s : LeanNative.KRules.Stream) : LeanNative.Loop.K :=
  let (pre,work) := streamParts s
  LeanNative.InPlace.program "e2_stream" pre work

def LeanNative.KRules.streamAll (s : LeanNative.KRules.Stream) : LeanNative.Loop.K :=
  let (pre,work) := streamParts s
  LeanNative.InPlace.allSizes "e2_stream" pre work
