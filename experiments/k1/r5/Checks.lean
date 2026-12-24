import LeanNative.Driver.Wrapped
import LeanNative.Backend.ExtAttrs
/-! Each check of the driver on a module that it must accept and on broken ones. -/
open LeanNative LeanNative.Loop LeanNative.Backend.LLVMAst LeanNative.Backend.TargetIR

def q : Wrapped.Proved := Wrapped.table.head (by decide)
def d : Desc := walshDesc "f" "old" true
def fn : LLVMFn := { wrap d with blocks := [⟨"entry", [], [], .ret (some (ptrTy, .reg "r0"))⟩] }
def rest : LLVMModule := lowerModule q.kernel
def why (M : LLVMModule) (g : LLVMFn := fn) : String := match Wrapped.wrapper? q g "old" true [false] id .x86_64 M with | .ok _ => "ok" | .error e => e
def called (g : String) : LLVMFn := { fn with name := g }
def addFn (g : String) : LLVMModule := { rest with fns := called g :: rest.fns }

#guard why rest == "ok"
#guard why (addFn "other") == "ok"
#guard why (addFn "old") == "Desc.fresh"
#guard why (addFn "f") == "Desc.fresh"
#guard why (addFn mkArray) == "Desc.fresh"
#guard why (addFn decRef) == "Desc.fresh"
#guard why { rest with fns := called q.kernel.name :: rest.fns } == "kernel name taken"
#guard why rest { fn with retTy := .int .i64 } == "signature"
#guard why rest { fn with params := [] } == "signature"
#guard why rest (called "calloc") == "Desc.fresh"

-- ssaCheck: the double register name of round 4, and a register without definition
#guard ssaCheck (wrap d)
def rename (g : LLVMFn) (a b : String) : LLVMFn :=
  { g with blocks := g.blocks.map fun x => { x with term := match x.term with
      | .ret (some (t, .reg r)) => .ret (some (t, .reg (if r == a then b else r))) | t => t } }
#guard rename (wrap d) "old" "missing" != wrap d
#guard !ssaCheck (rename (wrap d) "old" "missing")
def twice (g : LLVMFn) : LLVMFn := { g with blocks := g.blocks.map fun x => { x with body := x.body ++ x.body.take 1 } }
#guard !ssaCheck (twice (wrap d))

-- Desc.placed on the finished module
def out : LLVMModule := wrapInto d rest
#guard d.placed q.kernel out
#guard !d.placed q.kernel rest
#guard !d.placed q.kernel { out with fns := out.fns.map fun g => if g.name == "f" then rename g "old" "r0" else g }
#guard !d.placed q.kernel { out with fns := out.fns.map fun g => if g.name == q.kernel.name then twice g else g }
#guard !d.placed q.kernel { out with fns := called "calloc" :: out.fns }
#guard !d.placed q.kernel { out with fns := called "f" :: out.fns }

-- printer round trip
#guard (Backend.ExtAttrs.verifyAnnotatedExtAttrs? .x86_64 out).isSome
#guard (Backend.ExtAttrs.verifyAnnotatedExtAttrs? .x86_64 { out with fns := called "two words\"" :: out.fns }).isNone
