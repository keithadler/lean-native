import LeanNative.Proofs.Countdown.Word

/-! A witness for arithmetic in the slow path. Expand a sequence to exact
LLVM instructions and recover the result expression by symbolic evaluation.
The pointer register cannot be overwritten. A temporary used for shift masking
is invalidated in the symbolic environment before the shifted value is read. -/
namespace LeanNative.Countdown.Arithmetic

open LeanNative.Backend.TargetIR LeanNative.Backend.LLVMAst

abbrev Table := RegName → Option WordExpr

def write (env : Table) (d : RegName) (e : Option WordExpr) : Table :=
  fun r => if r = d then e else env r

inductive Arg where
  | reg (r : RegName)
  | lit (n : UInt64)

def Arg.op : Arg → Operand
  | .reg r => .reg r
  | .lit n => c64 n

def Arg.read (env : Table) : Arg → Option WordExpr
  | .reg r => env r
  | .lit n => some (.lit n)

inductive Kind where
  | add | sub | mul | xor
  | shl (mask : RegName)

structure Chunk where
  kind : Kind
  dst : RegName
  x : Arg
  y : Arg

def Chunk.code (c : Chunk) : List LLVMInstr :=
  let a := c.x.op
  let b := c.y.op
  match c.kind with
  | .add => [.add c.dst .none .i64 a b]
  | .sub => [.sub c.dst .none .i64 a b]
  | .mul => [.mul c.dst .none .i64 a b]
  | .xor => [.xor c.dst .i64 a b]
  | .shl m => [.and_ m .i64 b (c64 63), .shl c.dst .none .i64 a (.reg m)]

def Kind.expr : Kind → WordExpr → WordExpr → WordExpr
  | .add => .add
  | .sub => .sub
  | .mul => .mul
  | .xor => .xor
  | .shl _ => .shl

def Kind.prepare (env : Table) : Kind → Table
  | .shl m => write env m none
  | _ => env

def Kind.safe (ptr dst : RegName) : Kind → Bool
  | .shl m => ptr != m && dst != m
  | _ => true

def advance (ptr : RegName) (env : Table) (c : Chunk) : Option Table := do
  if ptr == c.dst || !c.kind.safe ptr c.dst then none else
    let env' := c.kind.prepare env
    let some x := c.x.read env' | none
    let some y := c.y.read env | none
    return write env' c.dst (some (c.kind.expr x y))

variable {a n : BitVec 64} {env : Table} {st : ExecState}

def Realizes (a n : BitVec 64) (env : Table) (st : ExecState) : Prop :=
  ∀ r e, env r = some e → lookupReg st r = some (.bits .i64 (e.denote a n))

theorem read_ok (good : Realizes a n env st) {x : Arg} {e : WordExpr}
    (h : x.read env = some e) : evalOperand st x.op = .bits .i64 (e.denote a n) := by
  cases x with
  | reg r => simp only [Arg.op, evalOperand, good r e h, Option.getD_some]
  | lit v =>
    simp only [Arg.read, Option.some.injEq] at h
    subst e
    rfl

theorem bind_ok (good : Realizes a n env st) (d : RegName) (e : WordExpr) :
    Realizes a n (write env d (some e)) (bindReg st d (.bits .i64 (e.denote a n))) := by
  intro r w h
  by_cases eq : r = d
  · subst r
    simp [write] at h
    subst w
    simp [lookupReg, bindReg]
  · have old := good r w (by simpa [write, eq] using h)
    simpa [lookupReg, bindReg, List.lookup, beq_false_of_ne eq] using old

theorem mask_ok (good : Realizes a n env st) (m : RegName) (v : BitVec 64) :
    Realizes a n (write env m none) (bindReg st m (.bits .i64 v)) := by
  intro r w h
  by_cases eq : r = m
  · simp [write, eq] at h
  · have old := good r w (by simpa [write, eq] using h)
    simpa [lookupReg, bindReg, List.lookup, beq_false_of_ne eq] using old

theorem advance_ok (rc : RunCall) {ptr : RegName} (good : Realizes a n env st)
    {c : Chunk} {next : Table} (ok : advance ptr env c = some next) :
    ∃ out, execInstrsBy rc st c.code = .inr out ∧ Realizes a n next out ∧
      lookupReg out ptr = lookupReg st ptr ∧ out.mem = st.mem ∧ out.globals = st.globals := by
  obtain ⟨kind, dst, x, y⟩ := c
  by_cases hd : ptr = dst
  · simp [advance, hd] at ok
  by_cases hs : kind.safe ptr dst = true
  · cases hx : x.read (kind.prepare env) with
    | none => simp [advance, hd, hs, hx] at ok
    | some ex =>
      cases hy : y.read env with
      | none => simp [advance, hd, hs, hx, hy] at ok
      | some ey =>
        simp [advance, hd, hs, hx, hy] at ok
        subst next
        have ry := read_ok good hy
        cases kind with
        | shl m =>
          simp [Kind.safe] at hs
          let v := ey.denote a n &&& 63#64
          let tmp := bindReg st m (.bits .i64 v)
          have gm := mask_ok good m v
          have rx := read_ok gm hx
          have hm : evalOperand tmp (.reg m) = .bits .i64 v := by
            simp [tmp, evalOperand, lookupReg, bindReg]
          have mask := step_and rc st m y.op (c64 63) _ 63#64 ry rfl
          have shift := step_shl rc tmp dst x.op (.reg m) _ v rx hm (mask63_lt _)
          refine ⟨_, ?_, bind_ok gm dst (.shl ex ey), ?_, rfl, rfl⟩
          · simp only [Chunk.code, execInstrsBy, mask]
            change (match stepInstrBy rc tmp (.shl dst .none .i64 x.op (.reg m)) with
              | .inl err => Sum.inl err
              | .inr s => execInstrsBy rc s []) = _
            rw [shift]
            rfl
          · simp [bindReg, lookupReg, List.lookup, beq_false_of_ne hd, beq_false_of_ne hs.1]
        | add | sub | mul | xor =>
          have rx := read_ok good hx
          first
          | refine ⟨_, ?_, bind_ok good dst (.add ex ey), ?_, rfl, rfl⟩
          | refine ⟨_, ?_, bind_ok good dst (.sub ex ey), ?_, rfl, rfl⟩
          | refine ⟨_, ?_, bind_ok good dst (.mul ex ey), ?_, rfl, rfl⟩
          | refine ⟨_, ?_, bind_ok good dst (.xor ex ey), ?_, rfl, rfl⟩
          · simp only [Chunk.code, execInstrsBy]
            first
            | rw [step_add rc st dst _ _ _ _ rx ry]
            | rw [step_sub rc st dst _ _ _ _ rx ry]
            | rw [step_mul rc st dst _ _ _ _ rx ry]
            | rw [step_xor rc st dst _ _ _ _ rx ry]
            rfl
          · simp [lookupReg, bindReg, List.lookup, beq_false_of_ne hd]
  · simp [advance, hs] at ok

def replay (ptr : RegName) (env : Table) : List Chunk → Option Table
  | [] => some env
  | c :: rest => (advance ptr env c).bind fun next => replay ptr next rest

theorem replay_ok (rc : RunCall) {ptr : RegName} (cs : List Chunk) (good : Realizes a n env st)
    {next : Table} (ok : replay ptr env cs = some next) :
    ∃ out, execInstrsBy rc st (cs.flatMap Chunk.code) = .inr out ∧ Realizes a n next out ∧
      lookupReg out ptr = lookupReg st ptr ∧ out.mem = st.mem ∧ out.globals = st.globals := by
  induction cs generalizing env st with
  | nil =>
    simp [replay] at ok
    subst next
    exact ⟨st, rfl, good, rfl, rfl, rfl⟩
  | cons c cs ih =>
    cases h : advance ptr env c with
    | none => simp [replay, h] at ok
    | some mid =>
      obtain ⟨s, run, valid, hp, hm, hg⟩ := advance_ok rc good h
      obtain ⟨out, tail, last, hp', hm', hg'⟩ :=
        ih valid (by simpa [replay, h] using ok)
      refine ⟨out, ?_, last, hp'.trans hp, hm'.trans hm, hg'.trans hg⟩
      rw [List.flatMap_cons, execInstrsBy_append, run]
      exact tail

def start (seed word : RegName) : Table :=
  write (write (fun _ => none) seed (some .acc)) word (some .pred)

def recover (seed word ptr : RegName) (cs : List Chunk) (result : Arg) : Option WordExpr :=
  (replay ptr (start seed word) cs).bind fun table => result.read table

theorem recover_ok (rc : RunCall) {seed word ptr : RegName} {cs : List Chunk}
    {result : Arg} {step : WordExpr} (hs : lookupReg st seed = some (.bits .i64 a))
    (hw : lookupReg st word = some (.bits .i64 n))
    (ok : recover seed word ptr cs result = some step) :
    ∃ out, execInstrsBy rc st (cs.flatMap Chunk.code) = .inr out ∧
      evalOperand out result.op = .bits .i64 (step.denote a n) ∧
      lookupReg out ptr = lookupReg st ptr ∧ out.mem = st.mem ∧ out.globals = st.globals := by
  have good : Realizes a n (start seed word) st := by
    intro r e h
    by_cases w : r = word
    · subst r
      simp [start, write] at h
      subst e
      exact hw
    · by_cases s : r = seed
      · subst r
        simp [start, write, w] at h
        subst e
        exact hs
      · simp [start, write, w, s] at h
  cases h : replay ptr (start seed word) cs with
  | none => simp [recover, h] at ok
  | some table =>
    obtain ⟨out, run, valid, hp, hm, hg⟩ := replay_ok rc cs good h
    exact ⟨out, run, read_ok valid (by simpa [recover, h] using ok), hp, hm, hg⟩

end LeanNative.Countdown.Arithmetic
#print axioms LeanNative.Countdown.Arithmetic.recover_ok
