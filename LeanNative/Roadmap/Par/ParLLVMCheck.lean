import LeanNative.Backend.ParLLVMCheck
import LeanNative.Roadmap.Par.ParCheck
/-! # P1: `threadsOk` answers both ways -/
namespace ThreadRules
open LeanNative.IR LeanNative.IR.LNIR0
open LeanNative.Backend.LLVMAst LeanNative.Backend.LLVMLower

/-! ## The check answers both ways -/

def llOf (e : LeanNative.Replace.Exp) : Option (Module × LLVMModule) := do
  let m ← installPar (beforeE e) "f" e 4 65536
  return (m, ← lowerPar m "f" e 4 65536)
def onFn (n : String) (g : LLVMFn → LLVMFn) (ll : LLVMModule) : LLVMModule :=
  { ll with fns := ll.fns.map fun x => if x.name = n then g x else x }
def onBody (n : String) (g : List LLVMInstr → List LLVMInstr) : LLVMModule → LLVMModule :=
  onFn n fun x => { x with blocks := x.blocks.map fun b => { b with body := g b.body } }
def modE : LeanNative.Replace.Exp := .bin .mod (.param 0) (.bin .add .idx (.lit 1))
def try_ (e : LeanNative.Replace.Exp) (g : LLVMModule → LLVMModule) : Option Bool :=
  (llOf e).map fun (m, ll) => threadsOk m (g ll) "f" e 4 65536
def firstIn (n : String) (i : LLVMInstr) := onFn n fun x => { x with blocks := match x.blocks with
  | b :: k => { b with body := i :: b.body } :: k | [] => [] }

#eval [sqE, modE, .bin .div (.param 0) .idx].map fun e => try_ e id -- all true
#eval try_ sqE (firstIn "g" (.call (some "q") w64 "f" [(w64, .constInt .i64 1)])) -- control: true
#eval -- every line must be false
  [ try_ sqE (firstIn "g" (.call none .void "abort" [])),
    try_ sqE (firstIn "g" (.call (some "q") w64 "f__seq" [(w64, .constInt .i64 1)])),
    try_ sqE (firstIn "g" (.call none .void "puts" [(ptrTy, .global "f__par_start")])),
    try_ sqE (firstIn "g" (.ptrtoint "q" 0 (.global "pthread_join") .i64)),
    try_ sqE (firstIn "g" (.ptrtoint "q" 0 (.global "thread_join") .i64)),
    try_ sqE (firstIn "g" (.ptrtoint "q" 0 (.global "nowhere") .i64)),
    try_ sqE (firstIn "g" (.call (some "q") w64 "f" [(w64, .constInt .i64 1)] .fastcc)),
    try_ sqE (firstIn "g" (.call (some "q") w64 "f" [(ptrTy, .constNull)])),
    try_ sqE (firstIn "g" (.call (some "q") w32 "f" [(w64, .constInt .i64 1)])),
    try_ sqE (firstIn "g" (.call (some "q") w64 "f" [(w64, .constInt .i64 1)] .ccc (some .noundef))),
    try_ sqE (firstIn "g" (.call (some "q") w64 "f" [(w64, .constInt .i64 1)] .ccc none [some .noundef])),
    try_ sqE (fun l => { l with triple := "i686-unknown-linux-gnu" }),
    try_ sqE (fun l => { l with dataLayout := "" }),
    try_ sqE (firstIn "f__par_worker" (.call none .void "puts" [])),
    try_ sqE (firstIn "f__par_worker" (.store false w64 (.constInt .i64 1) (.reg "v25_0") 8)),
    try_ sqE (firstIn "f__par_start" (.alloca "x" w64 8)),
    try_ sqE (firstIn "f" (.call none .void "lean_native_rt_inc" [])),
    try_ sqE (onFn "f__par_worker" fun x => { x with params := x.params.map fun p => { p with ty := w64 } }),
    try_ sqE (onFn "f__par_join" fun x => { x with blocks := x.blocks.take 2 }),
    try_ sqE (onBody "f__par_worker" (·.map fun | .mul r _ w a b => .mul r .nuw w a b | i => i)),
    try_ modE (onBody "f__par_worker" (·.map fun | .urem r w a _ => .urem r w a (.constInt .i64 0) | i => i)),
    try_ modE (onBody "f__seq" (·.map fun | .select r c t _ b => .select r c t (.constInt .i64 0) b | i => i)),
    try_ sqE (fun l => { l with externs := l.externs.map fun x => if x.name = "pthread_join" then { x with retTy := w64 } else x }),
    try_ sqE (fun l => { l with externs := l.externs ++ [{ name := "f__seq", retTy := w64, paramTys := [] }] }),
    try_ sqE (fun l => { l with globals := [{ name := "p", ty := ptrTy, init := some (.global "f__par_worker") }] }),
    try_ sqE (fun l => { l with fns := l.fns.filter (·.name ≠ "f__par_spawn") }),
    (llOf sqE).map fun (m, ll) => threadsOk m ll "f" sqE 3 65536,
    (llOf sqE).map fun (m, ll) => threadsOk m ll "f" sqE 4 65535,
    (llOf sqE).map fun (m, ll) => threadsOk m ll "f" modE 4 65536 ]
end ThreadRules
