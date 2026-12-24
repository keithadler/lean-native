import LeanNative.Driver.InPlace

namespace LeanNative.LoopABI
open Backend.LLVMAst Backend.TargetIR KRules

private def ptr := LLVMType.ptr 0
private def u := LLVMType.int .i64
private def c (n : Nat) := Operand.constInt .i64 (BitVec.ofNat 64 n)
private def r := Operand.reg
private def gep (name : String) (p : Operand) (off : Nat) : LLVMInstr :=
  .getelementptr name false (.int .i8) p [(.i64,c off)]
private def release (x : Operand) : LLVMInstr := .call none .void "lean_native_rt_dec_ref" [(ptr,x)]
private def mkArray := "lean_native_rt_mk_empty_array_with_capacity"
private def mkBytes := "lean_native_rt_mk_empty_byte_array"
private def exclusive := "lean_native_rt_is_exclusive_obj"

def deps : List LLVMExtern := [
  Loop.pclDecl,
  Loop.cmpDecl,
  ⟨"calloc",ptr,[u,u],none,[]⟩, ⟨"free",.void,[ptr],none,[]⟩, ⟨"memcpy",ptr,[ptr,ptr,u],none,[]⟩,
  ⟨mkArray,ptr,[ptr],none,[]⟩, ⟨mkBytes,ptr,[ptr],none,[]⟩,
  ⟨"lean_native_rt_dec_ref",.void,[ptr],none,[]⟩, ⟨exclusive,.int .i8,[ptr],none,[]⟩]

def arrayView (a : Operand) : List LLVMInstr :=
  [gep "sz" a 8, .load "n" false u (r "sz") 8, gep "src" a 24]

def slotView (a : Operand) : List LLVMInstr := arrayView a ++ [.shl "len" .none .i64 (r "n") (c 3)]

def walshTest : List LLVMInstr :=
  let n := r "n"
  [.icmp "small" .ult u n (c (2^32)), .icmp "nz" .ne u n (c 0),
    .sub "pred" .none .i64 n (c 1), .and_ "rest" .i64 n (r "pred"),
    .icmp "power" .eq u (r "rest") (c 0), .and_ "fits" .i1 (r "small") (r "nz"),
    .and_ "ok" .i1 (r "power") (r "fits")]

-- The adapter never runs a kernel loop. The borrowed view ends before reuse.
def wrap (plan : Plan) (fn : LLVMFn) (old : String) (owned : Bool) : Option LLVMFn := do
  let args := fn.params.map fun p => (p.ty,r p.name)
  let (_,a) ← args.getLast?
  let slow := [LLVMInstr.call (some "slow") fn.retTy old args]
  let fallback : LLVMBlock := ⟨"fallback",[],slow,.ret (some (fn.retTy,r "slow"))⟩
  if plan.abi == .board then
    guard (args.map Prod.fst == [.int .i32] && fn.retTy == u)
    let entry : LLVMBlock := ⟨"entry",[],[.zext "size" .i32 a .i64,
      .icmp "ok" .ule u (r "size") (c 32)],.condBr (r "ok") "fast" "fallback"⟩
    let fast : LLVMBlock := ⟨"fast",[],[.call (some "ans") u plan.kernel.name [(u,r "size")]],
      .ret (some (u,r "ans"))⟩
    return { fn with blocks := [entry,fallback,fast] }
  let view := arrayView a
  let n := r "n"
  if plan.abi == .crc then
    guard (args.map Prod.fst == [ptr] && fn.retTy == .int .i32)
    let entry : LLVMBlock := ⟨"entry",[],view ++ [
      .icmp "nz" .ne u n (c 0), .and_ "rem" .i64 n (c 255), .icmp "aligned" .eq u (r "rem") (c 0),
      .and_ "ok" .i1 (r "nz") (r "aligned")],.condBr (r "ok") "fast" "fallback"⟩
    let fast : LLVMBlock := ⟨"fast",[],[.call (some "ans") (.int .i32) plan.kernel.name [(ptr,r "src"),(u,n)]] ++
      (if owned then [release a] else []),.ret (some (.int .i32,r "ans"))⟩
    return {fn with blocks := [entry,fallback,fast]}
  if plan.abi == .stream then
    guard (args.map Prod.fst == [ptr,ptr,ptr] && fn.retTy == ptr && plan.kernel.out.isInto)
    guard (InPlace.checkAll plan.kernel)
    let bytes := r "blockBytes"
    let entry : LLVMBlock := ⟨"entry",[],view ++ [
      .and_ "blockBytes" .i64 n (c (2^64-64)), .icmp "ok" .ult u n (c (2^63))],
      .condBr (r "ok") "fast" "fallback"⟩
    -- Experimental alias ABI: last operand is the clear extent, zero only
    -- for a checked full overwrite. This call is outside lower_into_correct.
    let reuse := owned
    let dispatch := if reuse then [LLVMBlock.mk "fast" [] [
      .call (some "unique") (.int .i8) exclusive [(ptr,a)],
      .icmp "one" .eq (.int .i8) (r "unique") (.constInt .i8 1)] (.condBr (r "one") "inplace" "fresh"),
      LLVMBlock.mk "inplace" [] [gep "ik" args[0]!.2 24, gep "inonce" args[1]!.2 24,
        .call (some "same") ptr plan.kernel.name
          [(ptr,r "ik"),(u,c 64),(ptr,r "inonce"),(u,c 24),(ptr,r "src"),(u,n),(ptr,r "src"),(u,c 0)],
        .store false u bytes (r "sz") 8]
        (.ret (some (ptr,a)))] else []
    let fast : LLVMBlock := ⟨if reuse then "fresh" else "fast",[],[
      gep "key" args[0]!.2 24, gep "nonce" args[1]!.2 24,
      .shl "twice" .none .i64 bytes (c 1), .or_ "tag" .i64 (r "twice") (c 1),
      .inttoptr "cap" .i64 (r "tag") 0, .call (some "new") ptr mkBytes [(ptr,r "cap")],
      gep "dst" (r "new") 24, .call (some "filled") ptr plan.kernel.name
        [(ptr,r "key"),(u,c 64),(ptr,r "nonce"),(u,c 24),(ptr,r "src"),(u,n),(ptr,r "dst"),(u,bytes)],
      gep "newsz" (r "new") 8, .store false u bytes (r "newsz") 8] ++
      (if owned then [release a] else []), .ret (some (ptr,r "new"))⟩
    return { fn with blocks := [entry,fallback] ++ dispatch ++ [fast] }
  let slots := slotView a
  let input := [(ptr,r "src"),(u,r "len")]
  if plan.abi == .scan then
    guard (args.map Prod.fst == [ptr] && fn.retTy == u)
    let entry : LLVMBlock := ⟨"entry",[],slots ++ [.icmp "ok" .ult u n (c (2^32))],
      .condBr (r "ok") "fast" "fallback"⟩
    let fast : LLVMBlock := ⟨"fast",[],[LLVMInstr.call (some "ans") u plan.kernel.name input] ++
      (if owned then [release a] else []), .ret (some (u,r "ans"))⟩
    return { fn with blocks := [entry,fallback,fast] }
  let grid := plan.abi == .grid
  let len := if grid then n else r "len"
  let mut checkBlocks := []
  let mut actual := input
  let mut guardCode := slots ++ walshTest
  if grid then
    let test ← plan.checkInput
    let dim := r "dim"
    guardCode := view ++ [.ptrtoint "raw" 0 args.head!.2 .i64, .and_ "scalar" .i64 (r "raw") (c 1),
      .icmp "tagged" .eq u (r "scalar") (c 1), .lshr "dim" false .i64 (r "raw") (c 1),
      .icmp "small" .ult u dim (c (2^31)), .icmp "nz" .ne u dim (c 0),
      .and_ "mod" .i64 dim (c 63), .icmp "whole" .eq u (r "mod") (c 0),
      .mul "area" .none .i64 dim dim, .icmp "square" .eq u n (r "area"),
      .and_ "fits" .i1 (r "small") (r "nz"), .and_ "shape" .i1 (r "whole") (r "square"),
      .and_ "valid" .i1 (r "fits") (r "shape"), .and_ "ok" .i1 (r "valid") (r "tagged")]
    actual := [(u,dim),(ptr,r "src"),(u,n)]
    checkBlocks := [LLVMBlock.mk "check" [] [.call (some "bad") u test.name [(ptr,r "src"),(u,n)],
      .icmp "binary" .ule u (r "bad") (c 1)] (.condBr (r "binary") "fast" "fallback")]
  let entry : LLVMBlock := ⟨"entry",[],guardCode,.condBr (r "ok") (if grid then "check" else "fast") "fallback"⟩
  guard (args.map Prod.fst == (if grid then [ptr,ptr] else [ptr]) && fn.retTy == ptr)
  if plan.kernel.out.isInto then
    guard (plan.abi == .slots || grid)
    let fast : LLVMBlock := ⟨"fast",[],[
      .shl "twice" .none .i64 n (c 1), .or_ "tag" .i64 (r "twice") (c 1),
      .inttoptr "cap" .i64 (r "tag") 0, .call (some "new") ptr (if grid then mkBytes else mkArray) [(ptr,r "cap")],
      gep "dst" (r "new") 24, .call (some "filled") ptr plan.kernel.name (actual ++ [(ptr,r "dst"),(u,len)]),
      gep "newsz" (r "new") 8, .store false u n (r "newsz") 8] ++
      (if owned then [release a] else []), .ret (some (ptr,r "new"))⟩
    return { fn with blocks := [entry,fallback] ++ checkBlocks ++ [fast] }
  let call := LLVMInstr.call (some "buf") ptr plan.kernel.name actual
  let fast : LLVMBlock := if !owned then ⟨"fast",[],[call],.br "fresh"⟩ else ⟨"fast",[],[call,
    .call (some "unique") (.int .i8) exclusive [(ptr,a)],
    .icmp "reuse" .ne (.int .i8) (r "unique") (.constInt .i8 0)],.condBr (r "reuse") "copy" "fresh"⟩
  let fresh : LLVMBlock := ⟨"fresh",[],[
    .shl "twice" .none .i64 n (c 1), .or_ "tag" .i64 (r "twice") (c 1),
    .inttoptr "cap" .i64 (r "tag") 0, .call (some "new") ptr (if grid then mkBytes else mkArray) [(ptr,r "cap")],
    gep "newsz" (r "new") 8, .store false u n (r "newsz") 8] ++ (if owned then [release a] else []), .br "copy"⟩
  let incoming := (if owned then [(a,"fast")] else []) ++ [(r "new","fresh")]
  let copy : LLVMBlock := ⟨"copy",[⟨"out",ptr,incoming⟩],[
    gep "dst" (r "out") 24,
    .call (some "copied") ptr "memcpy" [(ptr,r "dst"),(ptr,r "buf"),(u,len)],
    .call none .void "free" [(ptr,r "buf")]],.ret (some (ptr,r "out"))⟩
  return { fn with blocks := [entry,fallback] ++ checkBlocks ++ [fast,fresh,copy] }

end LeanNative.LoopABI
