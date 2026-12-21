import LeanNative.Driver.EqualWorkPool
import LeanNative.Driver.Main

namespace LeanNative.Tests.EqualWorkPool
open LeanNative.Driver.EqualWorkPool LeanNative.Driver.BuildExe LeanNative.Dataflow

#guard mix64 0 == 16294208416658607535
#guard (descriptors 7 3).map (fun d => d.hi) == [3, 5, 7]
#guard poolDigest (descriptors 8 2) == digestRange (List.range 8)
#guard poolDigest [⟨0, 8⟩] == poolDigest (descriptors 8 4)
#guard poolDigest [⟨0, 1⟩, ⟨1, 2⟩] != digestRange (List.range 3)

-- Exercise real pthreads even on a single-core runner. Replace only the OS
-- capacity query, count spawn attempts, gate a nested re-entry on worker 1
-- so the sweep sees an undisturbed status word, and hold one slot unpublished
-- on demand so the status-6 refusal is injected rather than assumed.
private def prelude := "
#include <stdint.h>
#include <stdlib.h>
#include <stdatomic.h>
#include <pthread.h>
#include <unistd.h>
#include <stdio.h>
static atomic_uint attempts, nested, nested_on, unpublish_on;
static long online = 16;
static unsigned fail_at;
static int spawn(pthread_t *t, const pthread_attr_t *a, void *(*f)(void *), void *p) {
    if (++attempts == fail_at) return 1;
    return pthread_create(t,a,f,p);
}
static uint64_t run_nw(uint64_t n, unsigned w);
uint64_t ln_pool_eqwork_status(uint64_t ignored);
"

private def runner := "
static uint64_t run_nw(uint64_t n, unsigned w) {
    uint64_t b[15];
    uint64_t q = n / w, r = n % w, lo = 0;
    for (unsigned i = 0; i < 15; ++i) {
        if (i + 1 < w) { lo += q + (i < r ? 1 : 0); b[i] = lo; } else b[i] = 0;
    }
    return ln_pool_eqwork(n, w, b[0], b[1], b[2], b[3], b[4], b[5], b[6], b[7],
        b[8], b[9], b[10], b[11], b[12], b[13], b[14]);
}
static uint64_t run_raw(uint64_t n, unsigned w) {
    return ln_pool_eqwork(n, w, 0,0,0,0,0,0,0,0,0,0,0,0,0,0,0);
}
"

private def validator := "
int main(void) {
    uint64_t seq = run_nw(EQWORK_N, 1);
    if (seq != EQWORK_EXPECT || ln_pool_eqwork_status(0) != 0 || attempts) return 1;
    for (unsigned w = 2; w <= 16; ++w) {
        attempts = 0;
        uint64_t got = run_nw(EQWORK_N, w);
        if (got != EQWORK_EXPECT || ln_pool_eqwork_status(0) != 0 || attempts != w - 1) return 2;
    }
    if (run_raw(EQWORK_N, 0) != 0 || ln_pool_eqwork_status(0) != 1) return 3;
    if (run_raw(EQWORK_N, 17) != 0 || ln_pool_eqwork_status(0) != 1) return 4;
    online = 4;
    if (run_nw(EQWORK_N, 5) != 0 || ln_pool_eqwork_status(0) != 2) return 5;
    online = 16;
    if (run_raw(EQWORK_N, 2) != 0 || ln_pool_eqwork_status(0) != 3) return 6;
    fail_at = 2;
    attempts = 0;
    if (run_nw(EQWORK_N, 4) != 0 || ln_pool_eqwork_status(0) != 5 || attempts != 2
        || ln_eqwork_active) return 7;
    fail_at = 0;
    atomic_store_explicit(&unpublish_on, 1, memory_order_relaxed);
    attempts = 0;
    if (run_nw(EQWORK_N, 4) != 0 || ln_pool_eqwork_status(0) != 6 || attempts != 3
        || ln_eqwork_active) return 8;
    atomic_store_explicit(&unpublish_on, 0, memory_order_relaxed);
    attempts = 0;
    nested_on = 1;
    uint64_t sum = run_nw(EQWORK_N, 4);
    nested_on = 0;
    /* The inner refusal ran on a worker thread: it must see 4, the outer caller 0. */
    if (attempts != 3 || nested != 1 || ln_eqwork_active || sum != EQWORK_EXPECT
        || ln_pool_eqwork_status(0) != 0) return 9;
    printf(\"%llu\\n\", (unsigned long long)seq);
}
"

private def printer := "
int main(void) {
    printf(\"%llu\\n\", (unsigned long long)run_nw(EQWORK_N, 4));
}
"

private def nestedCheck := "
    if (nested_on && slot->lo == EQWORK_LO && slot->hi == EQWORK_HI) {
        uint64_t r = run_nw(EQWORK_N, 4);
        if (r || ln_pool_eqwork_status(0) != 4) abort();
        ++nested;
    }"

private def unpublishCheck := "
    if (atomic_load_explicit(&unpublish_on, memory_order_relaxed) && slot->lo == EQWORK_LO) {
    } else atomic_store_explicit(&slot->ready, 1, memory_order_release);"

private def jobSource (w : Nat) : String :=
  let cut := if w == 2 then "2048" else "0"
  s!"
@[extern \"ln_pool_eqwork\"]
opaque pool (n w c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13 c14 c15 : UInt64) : UInt64
@[noinline] def jobSeq (bound : UInt64) : UInt64 :=
  pool bound 1 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0
@[noinline] def jobPar (bound : UInt64) : UInt64 :=
  pool bound {w} {cut} 0 0 0 0 0 0 0 0 0 0 0 0 0 0
def main : IO Unit := do
  IO.println (toString (jobSeq 4096))
  IO.println (toString (jobPar 4096))
"

/-- Online CPUs, for the capacity-aware hybrid job: `nproc`, then `getconf`.
Falls back to 2 when neither answers, which keeps the historical W = 2 job. -/
private def onlineCpus : IO Nat := do
  for probe in [("nproc", #[]), ("getconf", #["_NPROCESSORS_ONLN"])] do
    let out ← IO.Process.output { cmd := probe.1, args := probe.2 }
    if out.exitCode == 0 then
      let digits := String.ofList (out.stdout.toList.filter Char.isDigit)
      if let some n := digits.toNat? then
        if n > 0 then return n
  return 2

private def exercise (dir : System.FilePath) : IO Unit := do
  let root ← resolveLeanSysroot
  let clang ← resolveClangBin root
  let path (name : String) := (dir / name).toString
  let rt ← IO.FS.readFile "runtime/lean_native_rt.c"
  let marker := "enum { LN_EQWORK_CAP"
  let [_, pool] := rt.splitOn marker | throw <| IO.userError "missing equal-work pool"
  let block := marker ++ ((pool.splitOn "#ifdef __cplusplus").headD "")
  let n := 4096
  let expected := digestRange (List.range n)
  let fill (src : String) : String :=
    (((src.replace "EQWORK_EXPECT" (toString expected ++ "ULL")).replace "EQWORK_N"
      (toString n)).replace "EQWORK_LO" (toString (n / 4))).replace "EQWORK_HI" (toString (n / 2))
  let withOnline := (prelude ++ block).replace "sysconf(_SC_NPROCESSORS_ONLN)" "online"
  let withSpawn := withOnline.replace "pthread_create(&threads" "spawn(&threads"
  let withNested := withSpawn.replace "ln_eqwork_slot *slot = arg;"
    ("ln_eqwork_slot *slot = arg;" ++ nestedCheck)
  let instrumented := withNested.replace
    "atomic_store_explicit(&slot->ready, 1, memory_order_release);" unpublishCheck
  let differential (code : String) (mainSrc : String) : IO String := do
    IO.FS.writeFile (path "pool.c") (fill (code ++ mainSrc))
    let _ ← runCheckedCmd clang #["-O2", "-isystem", (root / "include/clang").toString,
      path "pool.c", "-lpthread", "-o", path "pool"]
    runCheckedCmd (path "pool") #[]
  unless (← differential instrumented (runner ++ validator)) == s!"{expected}\n" do
    throw <| IO.userError "bad equal-work result"
  -- The digest gate must have teeth: a kernel that accumulates the index
  -- instead of the finalizer cannot reproduce the contract digest.
  let mutant := instrumented.replace "acc += z;" "acc += i;"
  unless (← differential mutant (runner ++ printer)) != s!"{expected}\n" do
    throw <| IO.userError "mutated chunk kernel survived"
  let cpus ← onlineCpus
  let jobW := if cpus >= 2 then 2 else 1
  IO.FS.writeFile (path "Jobs.lean") (jobSource jobW)
  IO.FS.writeFile (path "Cli.lean") "import LeanNative.Driver.Main\n"
  let build ← IO.Process.output {
    cmd := (root / "bin/lean").toString
    args := #["--run", path "Cli.lean", "build-exe", path "Jobs.lean", "--backend=hybrid",
      "--lto=off", "-o", path "jobs"]
    env := #[("LEAN_NATIVE_RUNTIME_DIR", some "runtime"), ("LEAN_NATIVE_TELEMETRY", some "off")] }
  unless build.exitCode == 0 do
    throw <| IO.userError s!"equal-work build: {build.stderr} {build.stdout}"
  let ir ← IO.FS.readFile (path "jobs.lnir.ll")
  unless (ir.splitOn "call i64 @ln_pool_eqwork").length ≥ 3 do
    throw <| IO.userError "missing native equal-work pool calls"
  let output ← runCheckedCmd (path "jobs") #[]
  unless output == s!"{expected}\n{expected}\n" do
    throw <| IO.userError s!"equal-work differential: {output}"
  IO.println s!"[EqualWorkPool] W=1..16 n={n} digest={expected} hybrid_job_W={jobW} online_cpus={cpus}"

run_cmd do
  let dir := System.FilePath.mk ((← IO.getEnv "TMPDIR").getD "/tmp") / s!"ln-eqwork-{← IO.monoNanosNow}"
  IO.FS.createDirAll dir
  try exercise dir finally IO.FS.removeDirAll dir

end LeanNative.Tests.EqualWorkPool
