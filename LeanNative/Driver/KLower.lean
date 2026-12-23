import LeanNative.Driver.K

namespace LeanNative.K
open Backend Backend.LLVMAst Backend.TargetIR

private def width : W → IntWidth | .b => .i8 | .h => .i16 | .d => .i32 | .q => .i64
private def ptr := LLVMType.ptr 0
private def c (n : Nat) (w := IntWidth.i64) := Operand.constInt w (BitVec.ofNat _ n)
private structure Builder where
  next : Nat := 0
  label : String := "entry"
  phis : List PhiNode := []
  code : Array LLVMInstr := #[]
  blocks : Array LLVMBlock := #[]
  locals : List (String × LLVMType) := []
  input : Operand := .constNull
  arg : Operand := c 0
  len : Operand := c 0
  mem : Operand := .constNull
  src : Operand := .constNull

private abbrev M := StateM Builder
private def fresh : M String := do
  let i := (← get).next
  modify fun s => { s with next := i+1 }
  return s!"k{i}"
private def emit (ins : LLVMInstr) : M Unit := modify fun s => { s with code := s.code.push ins }
private def reg (f : String → LLVMInstr) : M Operand := do
  let r ← fresh
  emit (f r)
  return .reg r
private def finish (t : Terminator) (next := "") : M Unit := modify fun s =>
  { s with blocks := s.blocks.push ⟨s.label,s.phis,s.code.toList,t⟩, label := next, code := #[], phis := [] }
private def gep (p i : Operand) (w := IntWidth.i8) := reg fun r =>
  .getelementptr r false (.int w) p [(.i64,i)]
private def readAt (p : Operand) (w := IntWidth.i64) := reg fun r => .load r false (.int w) p 1
private def test (v : Operand) := reg fun r => .icmp r .ne (.int .i64) v (c 0)
private def localPtr (w : W) (i : Nat) : M Operand := do
  let key := s!"r{w.bits}_{i}"
  unless (← get).locals.any (·.1 == key) do
    modify fun s => { s with locals := (key,.int (width w)) :: s.locals }
  return .reg key

private def vt := LLVMType.vec 8 (.int .i64)
private def vecPtr (i : Nat) : M Operand := do
  let key := s!"vec{i}"
  unless (← get).locals.any (·.1 == key) do
    modify fun s => { s with locals := (key,vt) :: s.locals }
  return .reg key
private def vr (i : Nat) : M Operand := do
  let p ← vecPtr i
  reg fun r => .load r false vt p 8

private def expr {w : W} : E w → M Operand
  | .lit n => pure (c n (width w))
  | .var i => do readAt (← localPtr w i) (width w)
  | .size => return (← get).len
  | .arg => return (← get).arg
  | .pop x => do
    let v ← expr x
    reg fun r => .call (some r) (.int .i64) "llvm.ctpop.i64" [(.int .i64,v)]
  | .lane i j => do
    let v ← vr i
    reg fun r => .extractelement r 8 (.int .i64) v .i32 (c j .i32)
  | .slot i => do
    let raw ← readAt (← gep (← get).src (← expr i) .i64)
    let v ← reg fun r => .lshr r false .i64 raw (c 1)
    reg fun r => .trunc r .i64 v .i32
  | .byte i => do readAt (← gep (← get).src (← expr i)) .i8
  | .gatherBits i => do
    let p ← gep (← get).src (← expr i)
    let ty := LLVMType.vec 64 (.int .i8)
    let v ← reg fun r => .load r false ty p 1
    let bits ← reg fun r => .bitcast r ty v (.vec 512 (.int .i1))
    let mask ← reg fun r => .shufflevector r 512 512 (.int .i1) bits .poison ((List.range 64).map (·*8))
    reg fun r => .bitcast r (.vec 64 (.int .i1)) mask (.int .i64)
  | .load i => do readAt (← gep (← get).mem (← expr i)) (width w)
  | @E.cast u _ sign x => do
    let v ← expr x
    if u == w then return v
    reg fun r => (if u.bits > w.bits then LLVMInstr.trunc else if sign then .sext else .zext) r (width u) v (width w)
  | .sel p x y => do
    let cond ← test (← expr p)
    let l ← expr x
    let r ← expr y
    reg fun t => .select t cond (.int (width w)) l r
  | .bin op x y => do
    let l ← expr x
    let r ← expr y
    let u := width w
    let cmp := fun p => do
      let b ← reg fun t => .icmp t p (.int u) l r
      reg fun t => .zext t .i1 b u
    match op with
    | .add => reg fun t => .add t .none u l r
    | .sub => reg fun t => .sub t .none u l r
    | .mul => reg fun t => .mul t .none u l r
    | .band => reg fun t => .and_ t u l r
    | .bor => reg fun t => .or_ t u l r
    | .xor => reg fun t => .xor t u l r
    | .shl | .shr =>
      let d ← reg fun t => .and_ t u r (c (w.bits-1) u)
      reg fun t => match op with | .shl => .shl t .none u l d | _ => .lshr t false u l d
    | .eq => cmp .eq | .lt => cmp .ult | .slt => cmp .slt

-- The induction phi is independent of the body. Mutable bindings are entry
-- allocas promoted to SSA (including loop-carried phis) by LLVM's mem2reg.
private def loop (i : Nat) (l h d : Operand) (body : M Unit) : M Unit := do
  let pre := (← get).label
  let header ← fresh
  let work ← fresh
  let latch ← fresh
  let done ← fresh
  let idx ← fresh
  let inc ← fresh
  finish (.br header) header
  modify fun s => { s with phis := [⟨idx,.int .i64,[(l,pre),(.reg inc,latch)]⟩] }
  let ok ← reg fun t => .icmp t .ult (.int .i64) (.reg idx) h
  finish (.condBr ok work done) work
  emit (.store false (.int .i64) (.reg idx) (← localPtr .q i) 1)
  body
  finish (.br latch) latch
  emit (.add inc .none .i64 (.reg idx) d)
  finish (.br header) done

private def splat (n : Nat) : M Operand := do
  let t ← reg fun r => .insertelement r 8 (.int .i64) .poison (c n) .i32 (c 0 .i32)
  reg fun r => .shufflevector r 8 8 (.int .i64) t .poison (List.replicate 8 0)
private def vec : V → M Operand
  | .splat n => splat n
  | .slots a b => do
    let half := fun i => do
      let p ← gep (← get).src (← expr i) .i64
      reg fun r => .load r false (.vec 4 (.int .i64)) p 8
    let l ← half a
    let h ← half b
    let raw ← reg fun r => .shufflevector r 4 4 (.int .i64) l h (List.range 8)
    let one ← splat 1
    reg fun r => .vbin r .lshr 8 .i64 raw one
  | .shuffle a b mask => do
    let l ← vr a
    let h ← vr b
    reg fun r => .shufflevector r 8 8 (.int .i64) l h mask
  | .signed32 i => do
    let v ← vr i
    let d ← splat 32
    let t ← reg fun r => .vbin r .shl 8 .i64 v d
    reg fun r => .vbin r .ashr 8 .i64 t d
  | .bin op a b => do
    let l ← vr a
    let h ← vr b
    match op with
    | .add => reg fun r => .vbin r .add 8 .i64 l h
    | .sub => reg fun r => .vbin r .sub 8 .i64 l h
    | .smin | .smax =>
      let fn := match op with | .smin => "llvm.smin.v8i64" | _ => "llvm.smax.v8i64"
      reg fun r => .call (some r) vt fn [(vt,l),(vt,h)]

private def stmt : S → M Unit
  | .skip => pure ()
  | .lanes i x => do emit (.store false vt (← vec x) (← vecPtr i) 8)
  | @S.bind w i x => do emit (.store false (.int (width w)) (← expr x) (← localPtr w i) 1)
  | @S.store w i x => do emit (.store false (.int (width w)) (← expr x) (← gep (← get).mem (← expr i)) 1)
  | .seq x y => stmt x *> stmt y
  | .loop i lo hi d body => do loop i (← expr lo) (← expr hi) (← expr d) (stmt body)
  | .repeatWhile limit cond body => do
    let w := if limit < 2^64 then IntWidth.i64 else .i256
    let pre := (← get).label
    let header ← fresh
    let work ← fresh
    let latch ← fresh
    let done ← fresh
    let idx ← fresh
    let inc ← fresh
    finish (.br header) header
    modify fun s => { s with phis := [⟨idx,.int w,[(c limit w,pre),(.reg inc,latch)]⟩] }
    let fuel ← reg fun r => .icmp r .ne (.int w) (.reg idx) (c 0 w)
    let ok ← test (← expr cond)
    let both ← reg fun r => .and_ r .i1 ok fuel
    finish (.condBr both work done) work
    stmt body
    finish (.br latch) latch
    emit (.sub inc .none w (.reg idx) (c 1 w))
    finish (.br header) done
  | .branch cond x y => do
    let yes ← fresh
    let no ← fresh
    let join ← fresh
    finish (.condBr (← test (← expr cond)) yes no) yes
    stmt x
    finish (.br join) no
    stmt y
    finish (.br join) join

private def alloc (bytes : Bool) (n : Operand) : M Operand := do
  let t ← reg fun r => .shl r .none .i64 n (c 1)
  let tag ← reg fun r => .or_ r .i64 t (c 1)
  let cap ← reg fun r => .inttoptr r .i64 tag 0
  let fn := if bytes then "lean_native_rt_mk_empty_byte_array" else "lean_native_rt_mk_empty_array_with_capacity"
  reg fun r => .call (some r) ptr fn [(ptr,cap)]
private def release (p : Operand) := emit (.call none .void "lean_native_rt_dec_ref" [(ptr,p)])
private def output (bytes owned : Bool) : M Operand := do
  let s ← get
  let create ← fresh
  let join ← fresh
  if owned then
    let ex ← reg fun r => .call (some r) (.int .i8) "lean_native_rt_is_exclusive_obj" [(ptr,s.input)]
    let ok ← reg fun r => .icmp r .ne (.int .i8) ex (c 0 .i8)
    finish (.condBr ok join create) create
  let obj ← alloc bytes s.len
  emit (.store false (.int .i64) s.len (← gep obj (c 8)) 8)
  if !owned then return obj
  release s.input
  finish (.br join) join
  let dst ← fresh
  modify fun t => { t with phis := [⟨dst,ptr,[(s.input,s.label),(obj,create)]⟩] }
  return .reg dst

private def build (k : Program) (fn : LLVMFn) (fallback : String) (owned releaseSlow : Bool) : M Unit := do
  let args := fn.params.map fun p => (p.ty, Operand.reg p.name)
  let mut tag := c 1
  for (ty,v) in args do
    if ty == ptr then
      if args.length == 2 && v == args.head!.2 then
        let bits ← reg fun r => .ptrtoint r 0 v .i64
        tag ← reg fun r => .and_ r .i64 bits (c 1)
        let arg ← reg fun r => .lshr r false .i64 bits (c 1)
        modify fun s => { s with arg }
        continue
      let n ← readAt (← gep v (c 8))
      let src ← gep v (c 24)
      modify fun s => { s with len := n, input := v, src := src }
    else
      let x ← if ty == .int .i32 then reg fun r => .zext r .i32 v .i64 else pure v
      modify fun s => { s with arg := x }
  stmt k.check
  let good ← expr k.guard
  let valid ← test tag
  let passed ← test good
  let accept ← reg fun r => .and_ r .i1 valid passed
  finish (.condBr accept "fast" "fallback") "fallback"
  let slow ← reg fun r => .call (some r) fn.retTy fallback args
  if releaseSlow then release (← get).input
  finish (.ret (some (fn.retTy,slow))) "fast"
  let scratch ← match k.scratch with
    | .lit 0 => pure none
    | count => do
      let buf ← alloc true (← expr count)
      let mem ← gep buf (c 24)
      modify fun s => { s with mem }
      pure (some buf)
  stmt k.body
  let n := (← get).len
  let result ← match k.result with
    | .scalar x => do
      let v ← expr x
      if owned then release (← get).input
      pure v
    | .array i x => do
      let o ← output false owned
      let dst ← gep o (c 24)
      loop i (c 0) n (c 1) do
        let value ← expr x
        let v ← reg fun r => .zext r .i32 value .i64
        let t ← reg fun r => .shl r .none .i64 v (c 1)
        let raw ← reg fun r => .or_ r .i64 t (c 1)
        emit (.store false (.int .i64) raw (← gep dst (← expr (.var i : Q)) .i64) 8)
      pure o
    | .bits i x => do
      let o ← output true owned
      let dst ← gep o (c 24)
      let count ← reg fun r => .lshr r false .i64 n (c 6)
      loop i (c 0) count (c 1) do
        let word ← expr x
        let mask ← reg fun r => .bitcast r (.int .i64) word (.vec 64 (.int .i1))
        let spread := (List.range 512).map fun j => if j%8 == 0 then j/8 else 64
        let bits ← reg fun r => .shufflevector r 64 64 (.int .i1) mask .constZero spread
        let v ← reg fun r => .bitcast r (.vec 512 (.int .i1)) bits (.vec 64 (.int .i8))
        let idx ← expr (.var i : Q)
        let off ← reg fun r => .shl r .none .i64 idx (c 6)
        emit (.store false (.vec 64 (.int .i8)) v (← gep dst off) 1)
      pure o
    | .bytes i x => do
      let o ← output true owned
      let dst ← gep o (c 24)
      loop i (c 0) n (c 1) do
        emit (.store false (.int .i8) (← expr x) (← gep dst (← expr (.var i : Q))) 1)
      pure o
  if let some buf := scratch then release buf
  finish (.ret (some (fn.retTy,result)))

def lower (k : Program) (fn : LLVMFn) (fallback : String) (owned releaseSlow : Bool) : LLVMFn :=
  let s := ((build k fn fallback owned releaseSlow).run {}).2
  let allocas := s.locals.map fun (name,ty) => LLVMInstr.alloca name ty 8
  { fn with blocks := (s.blocks.modify 0 fun b => { b with body := allocas ++ b.body }).toList }

end LeanNative.K
