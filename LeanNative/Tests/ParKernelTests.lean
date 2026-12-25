import LeanNative.Driver.ParKernel

/-! The checks for proved kernels on threads (`Stage.placed`, `Shape.placed`, `soleThreads`, `objectsNamed`)
answer both ways, for every stage in the table of the driver. -/
namespace LeanNative.Wrapped.Tests
open LeanNative.Backend.LLVMAst LeanNative.Loop
open LeanNative.Wrapped

def d1 : Desc := sumDesc "f" "f0"
def d2 : Desc := intsDesc "f" "f0" true
def d3 : Desc := histDesc "f" "f0" true
def d4 : Desc := walshDesc "f" "f0" true
def old (d : Desc) : LLVMFn := { wrap d with name := "f0" }

/-- The finished module for a wrapper around a stage. -/
def whole (d : Desc) (s : Threaded) (W : Nat) : LLVMModule :=
  let M := s.module W
  { M with
    triple := LeanNative.IR.TargetArch.x86_64.triple
    externs := (ThreadRules.threadExterns ++ M.externs ++ LoopABI.deps).eraseDupsBy (·.name == ·.name)
    fns := s.fns W ++ [wrap (d.staged s), old d] }

def good (d : Desc) (s : Threaded) (W : Nat) (M : LLVMModule) : Bool :=
  (Shape.staged d s W).placed s.whole M && soleThreads M [(s, W)]

def stages : List (Desc × Threaded) :=
  [(d1, Divisor.divisorS), (d2, MaxSub.maxsubS), (d3, Hist.histS), (d4, WalshP.walshS)]
-- every stage of the table is here, or it is one of the two with wrappers of their own (below)
#guard (table.filterMap (·.parallel)).all fun p => stages.any (·.2.name == p.stage.name) ||
  [E3.matmulS.name, Life.slabStage.name].contains p.stage.name

/-- Two stages in one module: accepted together, refused if one of them is not named as a stage. -/
def both : LLVMModule :=
  let a := whole d1 Divisor.divisorS 2
  let b := whole { d3 with name := "h", old := "h0" } Hist.histS 4
  { a with externs := (a.externs ++ b.externs).eraseDupsBy (·.name == ·.name)
           fns := a.fns ++ b.fns.map fun f => if f.name == "f0" then { f with name := "h0" } else f }
#guard (Shape.staged d1 Divisor.divisorS 2).placed Divisor.divisorS.whole both &&
  (Shape.staged { d3 with name := "h", old := "h0" } Hist.histS 4).placed Hist.histS.whole both
#guard soleThreads both [(Divisor.divisorS, 2), (Hist.histS, 4)]
#guard !soleThreads both [(Divisor.divisorS, 2)] && !soleThreads both [(Hist.histS, 4)]

/-- One more function, with this body. -/
def withFn (is : List LLVMInstr) (M : LLVMModule) : LLVMModule :=
  { M with fns := M.fns ++ [{ name := "g", retTy := .void, params := [], blocks := [⟨"entry", [], is, .ret none⟩] }] }
def spoil (n : String) (M : LLVMModule) : LLVMModule :=
  { M with fns := M.fns.map fun f => if f.name == n then { f with blocks := f.blocks.drop 1 } else f }

#guard stages.all fun (d, s) => [2, 3, 4, 8, 16].all fun W =>
  good d s W (whole d s W) && good d s W (withFn [] (whole d s W)) &&
  good d s W (withFn [.call none .void s.name []] (whole d s W)) && (s.fns W).all fun f => f.name != s.name || ssaCheck f

-- another number of threads, a changed function, a missing one
#guard stages.all fun (d, s) =>
  !good d s 3 (whole d s 4) && !good d s 4 (whole d s 3) &&
  ("f" :: (s.fns 4).map (·.name)).all fun n => !good d s 4 (spoil n (whole d s 4)) &&
    !good d s 4 { whole d s 4 with fns := (whole d s 4).fns.filter (·.name != n) }

-- a function of the program that names a thread function or an inner function, or a global that does
#guard stages.all fun (d, s) =>
  let hidden := ["pthread_create", "pthread_join"] ++
    ((s.fns 4).map (·.name)).filter fun n => n != s.name && n != s.whole.name
  hidden.all fun n => !good d s 4 (withFn [.call none .void n []] (whole d s 4)) &&
    !good d s 4 (withFn [.ptrtoint "q" 0 (.global n) .i64] (whole d s 4)) &&
    !good d s 4 { whole d s 4 with globals := [{ name := "p", ty := .ptr 0, init := some (.global n) }] }

-- another target, no declaration of the thread functions, the allocator in the module
#guard stages.all fun (d, s) => let M := whole d s 4
  !good d s 4 { M with triple := "i686-unknown-linux-gnu" } && !good d s 4 { M with externs := [] } &&
  ["calloc", "free", "pthread_create"].all fun n => !good d s 4 { M with fns := M.fns ++ [{ old d with name := n }] }

/-! The wrapper is chosen by the number of workers. -/

def choice (W : Nat) (M : LLVMModule) : Option Bool := do
  let q ← table.find? (·.kernel.name == Divisor.sieveK.name)
  let r := wrapper? q (wrap d1) "f0" false [false] id .x86_64 M W
  match r with
  | .ok (.staged _ s W') => some (s.name == Divisor.divisorS.name && W' == W)
  | .ok _ => some false
  | .error _ => none

def rest : LLVMModule := { whole d1 Divisor.divisorS 4 with fns := [lower Divisor.sieveK] }
#guard choice 4 rest == some true && choice 1 rest == some false
-- a name of the stage is taken
#guard choice 4 { rest with fns := lower Divisor.sieveK :: [{ old d1 with name := Divisor.divisorS.name }] } == none

/-! The matrix product: four loops in one stage, and two functions around the wrapper. -/

def product (W : Nat) : Shape := .productPar "f" "f1" "f2" "f0" W
def wholeProduct (W : Nat) : LLVMModule :=
  let M := E3.matmulS.module W
  { M with
    triple := LeanNative.IR.TargetArch.x86_64.triple
    externs := (ThreadRules.threadExterns ++ M.externs ++ LoopABI.deps ++ Wrapped.externs).eraseDupsBy (·.name == ·.name)
    fns := lower E3.matmulK :: (product W).fns ++ [old d1] }
def goodProduct (W : Nat) (M : LLVMModule) : Bool :=
  (product W).placed E3.matmulK M && soleThreads M [(E3.matmulS, W)]

#guard [2, 3, 4, 8, 16].all fun W => goodProduct W (wholeProduct W) && goodProduct W (withFn [] (wholeProduct W))
#guard !goodProduct 3 (wholeProduct 4) && !goodProduct 4 (wholeProduct 3)
#guard E3.matmulS.pars.length == 4
-- a changed or missing function, among them the workers of all four loops
#guard ((product 4).fns.map (·.name)).all fun n => !goodProduct 4 (spoil n (wholeProduct 4)) &&
  !goodProduct 4 { wholeProduct 4 with fns := (wholeProduct 4).fns.filter (·.name != n) }
-- a function of the program that names an inner function
#guard (["pthread_create", "pthread_join"] ++ ((E3.matmulS.fns 4).map (·.name)).filter fun n =>
    n != E3.matmulS.name && n != E3.matmulK.name).all fun n =>
  !goodProduct 4 (withFn [.call none .void n []] (wholeProduct 4)) &&
  !goodProduct 4 (withFn [.ptrtoint "q" 0 (.global n) .i64] (wholeProduct 4))
-- names that are taken: the stage, one of its loops, a wrapper
def before : LLVMModule := { wholeProduct 4 with fns := [lower E3.matmulK] }
#guard (product 4).fresh before
#guard (E3.matmulS.name :: "f1" :: "f2" :: E3.matmulS.pars.map (·.chunk.name)).all fun n =>
  !(product 4).fresh { before with fns := { old d1 with name := n } :: before.fns }

/-! The grid: the threads are one phase of a checked function, with and without the array of the caller. -/

def grids : List (Shape × List K) :=
  [(.checkedPar (gridChecked "f" "f0" "f1" false) KRules.binary Life.slabStage 4, [Life.bands, KRules.binary]),
   (.consumingPar (gridCheckedOwn "f" "f0" "f1" "f2" (some .zeroext)) gridOwn KRules.binary Life.slabStage 4,
    [Life.bands, KRules.binary, gridOwn])]
def beforeGrid (ks : List K) : LLVMModule :=
  let M := Life.slabStage.module 4
  { M with
    triple := LeanNative.IR.TargetArch.x86_64.triple
    externs := (ThreadRules.threadExterns ++ M.externs ++ LoopABI.deps ++ Wrapped.externs).eraseDupsBy (·.name == ·.name)
    fns := ks.map lower }
def wholeGrid (g : Shape × List K) : LLVMModule :=
  let M := beforeGrid g.2
  { M with fns := M.fns ++ g.1.fns ++ [old d1] }
def goodGrid (g : Shape × List K) (M : LLVMModule) : Bool :=
  g.1.placed Life.bands M && soleThreads M [(Life.slabStage, 4)]

#guard grids.all fun g => goodGrid g (wholeGrid g) && goodGrid g (withFn [] (wholeGrid g))
#guard grids.all fun g => (g.1.fns.map (·.name) ++ g.2.map (·.name)).all fun n => !goodGrid g (spoil n (wholeGrid g)) &&
  !goodGrid g { wholeGrid g with fns := (wholeGrid g).fns.filter (·.name != n) }
#guard grids.all fun g => (["pthread_create", "pthread_join"] ++ ((Life.slabStage.fns 4).map (·.name)).filter fun n =>
    n != Life.slabStage.name && n != Life.bands.name).all fun n =>
  !goodGrid g (withFn [.call none .void n []] (wholeGrid g)) &&
  !goodGrid g (withFn [.ptrtoint "q" 0 (.global n) .i64] (wholeGrid g))
#guard grids.all fun g => g.1.fresh (beforeGrid g.2) &&
  (Life.slabStage.name :: "f1" :: Life.slabStage.pars.map (·.chunk.name)).all fun n =>
    !g.1.fresh { beforeGrid g.2 with fns := { old d1 with name := n } :: (beforeGrid g.2).fns }
-- the kernel that works in place is not called where the threads are used
#guard [2, 4, 8].all fun W => [2048, 4096, 8192, 12288].all fun n =>
  let e := (Env.set [] (.i64, 0) (BitVec.ofNat 64 n)).set (.i64, 1) (BitVec.ofNat 64 (n * n))
  truth (((gridCheckedOwn "f" "f0" "f1" "f2" none).staged Life.slabStage W).test.eval e) ==
    !(Life.slabSides W).contains n

/-! Objects: every function of the stage once, in our object only. -/

open LeanNative.Driver.Par (objectsNamed libcNames Input)
def names : List String := "f" :: (Divisor.divisorS.fns 4).map (·.name)
def objs (other : List (String × String)) : Array Input :=
  #[("/w/lnir.o", some (names.map ("T", ·) ++ libcNames.map ("U", ·))), ("/w/stock.o", some other)]
#guard objectsNamed (objs [("U", "f"), ("T", "main")]) names
#guard (names ++ libcNames).all fun n => !objectsNamed (objs [("T", n)]) names && !objectsNamed (objs [("t", n)]) names

/-! Receipt. -/
#guard LeanNative.Driver.Par.kernelEntry "l_f" Divisor.divisorS 8 ==
  "{\"decl\":\"l_f\",\"kernel\":\"k1s_divisor_sum\",\"worker\":\"k1p_divisor_pairs__chunk\",\"schedule\":\"static\",\"workers\":8,\"threads_if\":\"root of the odd part >= 3000000\"}"

end LeanNative.Wrapped.Tests
