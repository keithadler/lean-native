import LeanNative.Driver.ParallelPool
import LeanNative.Driver.Main

namespace LeanNative.Tests.ParallelPool
open LeanNative.Driver.ParallelPool LeanNative.Driver.BuildExe LeanNative.Dataflow

#guard checkedCuts 7 2 [] [⟨0,4⟩, ⟨4,7⟩] == some (4 :: List.replicate 14 0)
#guard checkedCuts 7 2 [] [⟨0,4⟩, ⟨3,7⟩] == none
#guard checkedCuts 7 2 [] [⟨0,3⟩, ⟨4,7⟩] == none
#guard checkedCuts 7 2 [] [⟨0,3⟩, ⟨3,7⟩] == none
#guard !(emitModule 7 0 {cpuCores := 2} [0,1,3]).contains "ln_pool_sumsq"
#guard !(emitModule 7 0 {cpuCores := 2} [2] [⟨0,"heap",.obj,false⟩]).contains "ln_pool_sumsq"
#guard !(emitModule 7 0 {cpuCores := 2} [2] [⟨0,"ByteArray",.obj,true⟩]).contains "ln_pool_sumsq"

-- Exercise real pthreads even on a single-core runner. Replace only the OS
-- capacity query, count spawn attempts, and enter a nested region on worker 1.
private def prelude := "
#include <stdint.h>
#include <stdlib.h>
#include <stdatomic.h>
#include <pthread.h>
#include <unistd.h>
#include <stdio.h>
static atomic_uint attempts, nested;
static long online = 4;
static unsigned fail_at;
static int spawn(pthread_t *t, const pthread_attr_t *a, void *(*f)(void *), void *p) {
    if (++attempts == fail_at) return 1;
    return pthread_create(t,a,f,p);
}
static uint64_t run(unsigned w);
"

private def harness := "
static uint64_t run(unsigned w) {
    return ln_pool_sumsq(7,w,2,4,6,0,0,0,0,0,0,0,0,0,0,0,0);
}
int main(void) {
    if (run(0) || run(5) || run(17) || attempts) return 1;
    fail_at = 2;
    if (run(4) || attempts != 2 || ln_pool_active) return 2;
    attempts = nested = fail_at = 0;
    uint64_t sum = run(4);
    if (attempts != 3 || nested != 1 || ln_pool_active) return 3;
    online = 16;
    attempts = 0;
    uint64_t full = ln_pool_sumsq(4194304,16,POOL_CUTS);
    if (attempts != 15 || full != (sum ? 6148905895144194048ULL : 0)) return 4;
    printf(\"%llu\\n\", (unsigned long long)sum);
}
"

private def nestedCheck := "
    if (slot->lo == 2 && slot->hi == 4) {
        uint64_t r = run(4);
        if (r) abort();
        for (uint64_t i = 0; i < 7; ++i) r += i*i;
        if (r != 91) abort();
        ++nested;
    }"

private def exercise (dir : System.FilePath) : IO Unit := do
  let root ← resolveLeanSysroot
  let clang ← resolveClangBin root
  let path (name : String) := (dir / name).toString
  let rt ← IO.FS.readFile "runtime/lean_native_rt.c"
  let marker := "enum { LN_POOL_CAP"
  let [_, pool] := rt.splitOn marker | throw <| IO.userError "missing pool"
  let some cuts := checkedCuts 4194304 16 [] (descriptors 4194304 16)
    | throw <| IO.userError "rejected canonical W=16"
  let src := prelude ++ marker ++ ((pool.splitOn "#ifdef __cplusplus").headD "") ++
    harness.replace "POOL_CUTS" (String.intercalate "," (cuts.map toString))
  let instrumented := (((src.replace "sysconf(_SC_NPROCESSORS_ONLN)" "online").replace
    "pthread_create(&threads" "spawn(&threads").replace "ln_pool_slot *slot = arg;"
    ("ln_pool_slot *slot = arg;" ++ nestedCheck))
  let differential (code : String) : IO String := do
    IO.FS.writeFile (path "pool.c") code
    let _ ← runCheckedCmd clang #["-O2", "-isystem", (root / "include/clang").toString,
      path "pool.c", "-lpthread", "-o", path "pool"]
    runCheckedCmd (path "pool") #[]
  unless (← differential instrumented) == "91\n" do throw <| IO.userError "bad pool result"
  -- Delay publication until after join and the consumer's first acquire.
  -- Inspect the raw entry: sequential replay would mask the missing publication.
  let publish := "atomic_store_explicit(&slot->ready, 1, memory_order_release);"
  let mutant := (instrumented.replace publish ("if (!slot->lo) " ++ publish)).replace
    "if (!atomic_load_explicit(&slots[i].ready, memory_order_acquire)) return 0;"
    ("unsigned seen = atomic_load_explicit(&slots[i].ready, memory_order_acquire);" ++
     "ln_pool_slot *slot = &slots[i];" ++ publish ++ "if (!seen) return 0;")
  unless (← differential mutant) == "0\n" do throw <| IO.userError "late publication survived"
  let widths := [1,2,4,8,16,0,17]
  IO.FS.writeFile (path "Jobs.lean") (emitModule 4194304 0 {cpuCores := 16} widths)
  IO.FS.writeFile (path "Cli.lean") "import LeanNative.Driver.Main\n"
  let build ← IO.Process.output {
    cmd := (root / "bin/lean").toString
    args := #["--run", path "Cli.lean", "build-exe", path "Jobs.lean", "--backend=hybrid",
      "--enable-dataflow", "-o", path "jobs"]
    env := #[("LEAN_NATIVE_RUNTIME_DIR", some "runtime"), ("LEAN_NATIVE_TELEMETRY", some "off")] }
  unless build.exitCode == 0 && build.stdout.contains "\"dataflow_rewritten\":1" do
    throw <| IO.userError s!"pool build: {build.stderr} {build.stdout}"
  let ir ← IO.FS.readFile (path "jobs.lnir.ll")
  unless (ir.splitOn "call i64 @ln_pool_sumsq").length ≥ 5 do
    throw <| IO.userError "missing native pool calls"
  let output ← runCheckedCmd (path "jobs") #[]
  unless output == String.join (List.replicate widths.length "4194304 0 6148905895144194048\n") do
    throw <| IO.userError s!"pool differential: {output}"
  IO.println s!"[ParallelPool] W={widths}\n{output}"
  -- The runtime keeps its two 17-parameter entries for boxed wrappers left to stock C. A program that
  -- exports one of these names wins, as with stock Lean; otherwise a closure reaches the runtime's entry.
  let params := " ".intercalate ((List.range 17).map (s!"x{·}"))
  let own (sym : String) := s!"@[export {sym}, noinline] def own (a : UInt64) : UInt64 := a + 1\n" ++
    "def main (xs : List String) : IO Unit := IO.println s!\"{own (xs.length.toUInt64 + 2)}\"\n"
  let closure := s!"@[extern \"ln_pool_sumsq\"] opaque pool ({params} : UInt64) : UInt64\n" ++
    s!"@[noinline] def wide ({params} : UInt64) : UInt64 := x0 + 2 * x1 + 3 * x2\n" ++
    s!"@[noinline] def app (g : {String.join (List.replicate 17 "UInt64 → ")}UInt64) : UInt64 :=\n" ++
    s!"  g 1000 2 500 {" ".intercalate (List.replicate 14 "0")}\n" ++
    "def main : IO Unit := IO.println s!\"{app wide} {app pool}\"\n"
  -- The same name with another number of parameters: LLVM must not adapt the call to the runtime's 17.
  let clash (sym : String) (n : Nat) :=
    let ps := " ".intercalate ((List.range n).map (s!"x{·}"))
    s!"@[export {sym}, noinline] def own ({ps} : UInt64) : UInt64 := x{n - 1} + 1\n" ++
    s!"@[extern \"{sym}\"] opaque pool ({ps} : UInt64) : UInt64\n" ++
    s!"@[noinline] def call (x : UInt64) : UInt64 := pool {" ".intercalate (List.replicate n "x")} + 1\n" ++
    "def main (xs : List String) : IO Unit := IO.println s!\"{call (xs.length.toUInt64 + 97)}\"\n"
  -- `f` has a body and a C name whose call must stay with stock C: native code must not call the body instead.
  let body := "@[export ln_pool_sumsq, noinline] def real (x y : UInt64) : UInt64 := x + 100 * y\n" ++
    "@[noinline] def f (x y : UInt64) : UInt64 := x + 10 * y\n" ++ "attribute [extern \"ln_pool_sumsq\"] f\n" ++
    "@[noinline] def call (x : UInt64) : UInt64 := f x (x + 1)\n" ++
    "def main (xs : List String) : IO Unit := IO.println s!\"{call (xs.length.toUInt64 + 5)}\"\n"
  for (name, program, expected) in [("Clash18", clash "ln_pool_sumsq" 18, "99\n"),
      ("Clash19", clash "ln_pool_eqwork" 19, "99\n"), ("Clash2", clash "ln_pool_sumsq" 2, "99\n"),
      ("Same17", clash "ln_pool_eqwork" 17, "99\n"),
      ("Body", body, "605\n"),
      ("Sumsq", own "ln_pool_sumsq", "3\n"),
      ("Eqwork", own "ln_pool_eqwork", "3\n"), ("Closure", closure, "2504 332833500\n")] do
    IO.FS.writeFile (path s!"{name}.lean") program
    for lto in ["off", "thin"] do
      let built ← IO.Process.output {
        cmd := (root / "bin/lean").toString
        args := #["--run", path "Cli.lean", "build-exe", path s!"{name}.lean", "--backend=hybrid",
          s!"--lto={lto}", "-o", path name]
        env := #[("LEAN_NATIVE_RUNTIME_DIR", some "runtime"), ("LEAN_NATIVE_TELEMETRY", some "off")] }
      unless built.exitCode == 0 do throw <| IO.userError s!"{name}, lto {lto}: {built.stderr} {built.stdout}"
      let got ← runCheckedCmd (path name) #[]
      unless got == expected do throw <| IO.userError s!"{name}, lto {lto}: expected {expected}, got {got}"

run_cmd do
  let dir := System.FilePath.mk ((← IO.getEnv "TMPDIR").getD "/tmp") / s!"ln-pool-{← IO.monoNanosNow}"
  IO.FS.createDirAll dir
  try exercise dir finally IO.FS.removeDirAll dir

end LeanNative.Tests.ParallelPool
