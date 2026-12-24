#!/usr/bin/env python3
"""Selftest of demo_par_sum_squares.py. Everything here is a STAND-IN, never evidence about the feature.

Part A: the oracle. Part B: a C program with the helper symbols, correct and with one bug at a time; each
bug must be reported under its own name. Part C: all the tests run against a fake driver and a fake
compiler tree, so their own code is exercised before the feature exists. Part D: the fake driver with one
planted fault at a time; the test concerned must fail for that fault's reason. Exit 0 only if all match.
"""
from __future__ import annotations

import os
import re
import shutil
import sys
import tempfile
from pathlib import Path

sys.dont_write_bytecode = True
import demo_par_sum_squares as demo  # noqa: E402

STANDIN_C = r"""
#define _GNU_SOURCE
#include <dlfcn.h>
#include <pthread.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <unistd.h>

typedef struct { uint64_t hdr, n, w, k; } args_t;
typedef struct { uint64_t hdr, tid, res; } cell_t;

uint64_t l_sumSquares__seq(uint64_t n) {
  uint64_t acc = PROGRAM == 1 ? 1 : 0, len = PROGRAM == 3 ? n + 1 : n;
  for (uint64_t i = 0; i < len; i++) acc = PROGRAM == 2 ? acc - i : acc + i * i;
  return acc;
}

#ifndef SEQUENTIAL
uint64_t l_sumSquares__par_worker(const args_t *a) {
  uint64_t q = a->w ? a->n / a->w : 0, lo = a->k * q, len = a->k + 1 == a->w ? a->n - lo : q, acc = 0;
  for (uint64_t j = 0; j < len; j++) acc += (lo + j) * (lo + j);
#ifdef BUG_BADVAL
  if (a->k == 2) acc++;
#endif
  return acc;
}

void *l_sumSquares__par_start(void *a) { return (void *)(uintptr_t)l_sumSquares__par_worker(a); }

int l_sumSquares__par_spawn(cell_t *c, args_t *a) {
  return pthread_create((pthread_t *)&c->tid, 0, l_sumSquares__par_start, a);
}

int l_sumSquares__par_join(cell_t *c) {
  int s = pthread_join((pthread_t)c->tid, (void **)&c->res);
#ifndef BUG_IGNORE_JOIN
  if (s) abort();
#endif
  return s;
}
#endif

uint64_t l_sumSquares(uint64_t n) {
#ifdef SEQUENTIAL
  return l_sumSquares__seq(n);
#else
  static args_t a[W];
  static cell_t c[W];
  int rc[W];
  uint64_t total = 0;
  if (n < MIN_N) return l_sumSquares__seq(n);
  for (int k = 0; k < W; k++) {
    a[k] = (args_t){0, n, W, (uint64_t)k};
    rc[k] = -1;
#ifdef BUG_MISS
    if (k == W - 1) continue;
#endif
#ifdef BUG_DUP
    if (k == 2) a[k].k = 1;
#endif
    rc[k] = l_sumSquares__par_spawn(&c[k], &a[k]);
#ifdef BUG_SERIAL
    if (!rc[k]) l_sumSquares__par_join(&c[k]);
#endif
  }
  for (int k = 0; k < W; k++) {
    uint64_t v;
    if (!rc[k]) {
#if defined(BUG_SERIAL)
      v = c[k].res;
#else
#ifdef BUG_NOJOIN
      if (k == 1) {
        usleep(300000);
        total += l_sumSquares__par_worker(&a[k]);
        continue;
      }
#endif
      l_sumSquares__par_join(&c[k]);
      v = c[k].res;
#endif
    } else {
#ifdef BUG_DROP_REFUSED
      v = 0;
#else
      v = l_sumSquares__par_worker(&a[k]);
#ifdef BUG_TWICE
      v = l_sumSquares__par_worker(&a[k]);
#endif
#endif
    }
    total += v;
  }
#ifdef BUG_IGNORE_RESULTS
  total = l_sumSquares__seq(n);
#endif
  return total;
#endif
}

#ifdef STARTUP
__attribute__((constructor)) static void startup(void) { fputs("start-up action ran\n", stderr); }
#endif
#ifdef SECOND
#define CAT_(a, b) a##b
#define CAT(a, b) CAT_(a, b)
uint64_t SECOND(uint64_t n) {
  uint64_t acc = 0;
  for (uint64_t i = 0; i < n; i++) acc += i * i;
  return acc;
}
#ifdef SECOND_HELPERS
void CAT(SECOND, __seq)(void) {}
void CAT(SECOND, __par_worker)(void) {}
void CAT(SECOND, __par_start)(void) {}
void CAT(SECOND, __par_spawn)(void) {}
void CAT(SECOND, __par_join)(void) {}
#endif
#endif

int main(int argc, char **argv) {
  /* Two threads that are not ours, like the Lean runtime's: the observer must not count them. */
  void *(*outside)(void *) = (void *(*)(void *))dlsym(RTLD_DEFAULT, "getpid");
  pthread_t other[2];
  for (int i = 0; i < 2; i++)
    if (!pthread_create(&other[i], 0, outside, 0)) pthread_join(other[i], 0);
  uint64_t n = argc > 1 ? strtoull(argv[1], 0, 10) : 0;
#ifdef SECOND
  uint64_t m = argc > 2 ? strtoull(argv[2], 0, 10) : 0;
  printf("%llu\n", (unsigned long long)SECOND(m));
#endif
  printf("%llu\n", (unsigned long long)l_sumSquares(n));
  return 0;
}
"""

FAKE_DRIVER = r'''#!/usr/bin/env python3
# FAKE compiler for the selftest: compiles the C stand-in and writes the interface files.
import hashlib, json, os, re, subprocess, sys
from pathlib import Path
tree = Path(__file__).resolve().parents[3]
args = sys.argv[1:]
FLAG = "--dataflow-workers"
BUG = os.environ.get("FAKE_BUG", "")
def die():
    if BUG == "output-left": Path(args[args.index("-o") + 1] + ".lnir.ll").write_text("x")
    sys.stderr.write(f"[fake] refused: {FLAG}\n"); sys.exit(1)
src, out = Path(args[1]), Path(args[args.index("-o") + 1])
flags = [a for a in args[2:] if a != str(out) and a != "-o"]
w_flags = [a for a in flags if a.split("=")[0] == FLAG]
opts = [a.split("=", 1)[1] for a in flags if a.startswith("--opt=")]
W = 1
if w_flags:
    _, eq, value = w_flags[0].partition("=")
    if BUG == "leading-zero": value = value.lstrip("0")
    if len(w_flags) > 1 or not eq or value not in [str(i) for i in range(1, 17)]: die()
    W = int(value)
    combo = ("--enable-dataflow" not in flags or "--backend=hybrid" not in flags or "--lto=thin" in flags
             or len(opts) > 1 or (opts and opts[0] not in ("-O0", "-O1", "-O2", "-O3")))
    if combo and not (BUG == "combo-at-W1" and W == 1): die()
opt = opts[0] if opts else "-O3"
text = src.read_text()
program = 1 if ") 1\n" in text else 2 if "acc - x" in text else 3 if "n.toNat + 1" in text else 0
lean = "".join(p.read_text() for p in sorted((tree / "LeanNative").rglob("*.lean")))
startup = text.startswith(("initialize", "@[init]"))
names = re.findall(r"^def (\w+Squares) ", text, re.M)
refused = None
if W > 1:
    if startup and BUG != "startup-ignored": refused = "install" if BUG == "startup-reason" else "startup"
    elif program: refused = "lowerPar" if BUG == "variant-reason" else "recognition"
    elif "Module := none" in lean: refused = "install"
    elif "parOkReal_" in lean or "parOk (x : Nat) : Bool := false" in lean: refused = "parOk"
    elif "threadsOk (x : Nat) : Bool := false" in lean: refused = "threadsOk"
    elif "IO Bool := pure false" in lean: refused = "link"
parallel = W > 1 and refused is None
min_n = 65536 if W <= (5 if BUG == "minN-5" else 4) else 1048576
defs = [f"-DPROGRAM={program}"] + ([f"-DW={W}", f"-DMIN_N={min_n}"] if parallel else ["-DSEQUENTIAL", "-DW=1"])
if BUG == "minN-5-binary" and W == 5: defs = [d.replace("MIN_N=1048576", "MIN_N=65536") for d in defs]
if startup: defs.append("-DSTARTUP")
sym = "l_sumSquares"
if len(names) == 2:
    first, second = names[::-1] if BUG == "second-parallel" else names
    sym = "l_" + first
    defs += [f"-Dl_sumSquares{h}={sym}{h}" for h in ("", "__seq", "__par_worker", "__par_start", "__par_spawn", "__par_join")]
    defs.append(f"-DSECOND=l_{second}")
    if BUG == "both-parallel" and parallel: defs.append("-DSECOND_HELPERS")
c = out.parent.parent / "standin.c"
c.write_text((tree / "standin.c").read_text())
p = subprocess.run(["cc", opt, *defs, str(c), "-o", str(out), "-pthread", "-ldl"])
if p.returncode: sys.exit(p.returncode)
Path(f"{out}.lnir.ll").write_text(f"; fake {program} {parallel and W}\n")
receipt = {"executable_sha256": hashlib.sha256(out.read_bytes()).hexdigest()}
if parallel:
    receipt["dataflow_parallel"] = [{"decl": sym, "worker": sym + "__par_worker",
                                     "schedule": "static", "workers": W, "min_n": min_n}]
if refused:
    receipt["dataflow_parallel_refused"] = refused
    if BUG != "no-empty-list": receipt["dataflow_parallel"] = []
cache = Path(os.environ.get("LEAN_NATIVE_CACHE_DIR", "/nonexistent"))
cache.mkdir(parents=True, exist_ok=True)
marker = cache / "marker"
hits = int(marker.exists()); marker.write_text("x")
for f in args:
    if f.startswith("--backend-receipt="): Path(f.split("=", 1)[1]).write_text(json.dumps(receipt))
    if f.startswith("--receipt-out="): Path(f.split("=", 1)[1]).write_text(json.dumps({"decl_cache_hits": hits}))
'''

FAKE_CHECKS = """def installPar (x : Nat) : Option Module :=
  some x

def parOk (x : Nat) : Bool :=
  true

def threadsOk (x : Nat) : Bool :=
  true
"""
FAKE_LINK = "def parLinkOk (x : Nat) : IO Bool := do\n  pure true\n"

results: list[bool] = []


def report(name: str, ok: bool, detail: str = "") -> None:
    results.append(ok)
    print(f"{name}: {'PASS' if ok else 'FAIL'} {detail}", flush=True)


def part_a() -> None:
    ok = all(demo.squares_below(m) == sum(i * i for i in range(m)) for m in range(300))
    for n in (0, 1, 7, 65535, 65536, 65537):
        for w in demo.WORKERS_ON:
            ok &= sum(demo.oracle_chunk(n, w, k) for k in range(w)) & demo.MASK64 == demo.oracle_total("sq", n)
    ok &= demo.oracle_total("sq", demo.BIG_N) == demo.BIG_VALUE
    ok &= demo.oracle_total("sq", demo.BIG_N + 1) != demo.BIG_VALUE
    report("A-oracle", ok, "closed form equals brute force; chunks add up; contract constant matches")


def standin(work: Path, bug: str | None, W: int = 4, opt: str = "-O0") -> Path:
    exe = work / f"standin-{bug}-{W}{opt}"
    if not exe.exists():
        src = work / "standin.c"
        src.write_text(STANDIN_C)
        defs = [f"-DW={W}", f"-DMIN_N={demo.MIN_N.get(W, 65536)}", "-DPROGRAM=0"] + ([f"-D{bug}"] if bug else [])
        p = demo.run(["cc", opt, *defs, str(src), "-o", str(exe), "-pthread", "-ldl"])
        demo.require(p.returncode == 0, f"stand-in does not compile: {p.stderr[-500:]}")
    return exe


def part_b(work: Path) -> None:
    obs = demo.compile_observer(work)
    n = 65537  # minN + 1 for W <= 4

    def case(name, bug, expect, *, check="parallel", W=4, opt="-O0", **kw):
        try:
            r = demo.observe(obs, standin(work, bug, W, opt), demo.MIN_N[W] + 1, W, work, **kw)
            if check == "failed-join":
                bad = demo.check_failed_join(r)
            else:
                bad = demo.check_parallel(r, mask=None if kw.get("nproc") else kw.get("refuse", 0),
                                          delta_k=kw.get("delta_k"), caller_breakpoint=kw.get("breakpoint_on", False))
            got = bad[0][0] if bad else None
            report(f"B-{name}", got == expect, f"expected {expect or 'no finding'}, got {got or 'no finding'}"
                   + (f" ({bad[0][1][:110]})" if bad else ""))
        except Exception as e:
            report(f"B-{name}", False, f"{type(e).__name__}: {e}")

    for W in demo.WORKERS_ON:
        case(f"correct-W{W}", None, None, W=W)
    case("correct-O2", None, None, opt="-O2")
    case("correct-breakpoint", None, None, breakpoint_on=True)
    case("correct-refused-0101", None, None, refuse=5, breakpoint_on=True)
    case("correct-all-refused", None, None, refuse=15, breakpoint_on=True)
    case("correct-refused-W16", None, None, W=16, refuse=43690, breakpoint_on=True)
    case("correct-perturbed", None, None, delta_k=2)
    case("correct-failed-join", None, None, check="failed-join", fail_join=2)
    case("start-missing", "BUG_MISS", "start-count")
    case("chunk-run-twice", "BUG_DUP", "duplicate-chunk")
    case("wrong-chunk-value", "BUG_BADVAL", "chunk-value")
    case("join-left-out", "BUG_NOJOIN", "join-count")
    case("one-after-another", "BUG_SERIAL", "meeting-timeout")
    case("no-threads-at-all", "SEQUENTIAL", "start-count")
    case("refused-chunk-dropped", "BUG_DROP_REFUSED", "caller-chunk", refuse=2, breakpoint_on=True)
    case("refused-chunk-dropped-total", "BUG_DROP_REFUSED", "total", refuse=2)
    case("caller-runs-chunk-twice", "BUG_TWICE", "caller-chunk", refuse=2, breakpoint_on=True)
    case("results-ignored", "BUG_IGNORE_RESULTS", "perturbation", delta_k=1)
    case("join-failure-ignored", "BUG_IGNORE_JOIN", "no-abort", check="failed-join", fail_join=1)

    exe = standin(work, None)
    r = demo.observe(obs, exe, 65535, 4, work)
    report("B-below-minN-zero-starts", not r.attempts and r.base is not None, f"{len(r.attempts)} starts")
    try:
        demo.check_link(exe)
        report("B-link-check-passes", True)
    except demo.Fail as e:
        report("B-link-check-passes", False, str(e))
    try:
        demo.check_link(Path(shutil.which("true")))
        report("B-link-check-fails", False, "accepted a program without the helpers")
    except demo.Fail as e:
        report("B-link-check-fails", True, str(e))
    seen = []
    for K in range(1, 12):
        r = demo.observe(obs, exe, n, 4, work, nproc=K, breakpoint_on=True)
        if r.attempts:
            bad = demo.check_parallel(r, mask=None, caller_breakpoint=True)
            seen.append((K, len(r.refused), bad[0][0] if bad else "ok"))
    report("B-real-process-limit", any(0 < c < 4 for _, c, _ in seen) and all(x == "ok" for *_, x in seen),
           f"(limit, refused, finding): {seen}")


def part_c(work: Path) -> tuple[Path, Path]:
    root = work / "fake-tree"
    (root / "LeanNative" / "Driver").mkdir(parents=True)
    (root / "LeanNative" / "ParCheck.lean").write_text(FAKE_CHECKS)
    (root / "LeanNative" / "Driver" / "ParLink.lean").write_text(FAKE_LINK)
    (root / "standin.c").write_text(STANDIN_C)
    driver = root / ".lake" / "build" / "bin" / "lean-native"
    driver.parent.mkdir(parents=True)
    driver.write_text(FAKE_DRIVER)
    driver.chmod(0o755)
    fake_bin = work / "fake-bin"
    fake_bin.mkdir()
    (fake_bin / "lake").write_text("#!/bin/sh\ntest -x .lake/build/bin/lean-native\n")
    (fake_bin / "lake").chmod(0o755)
    os.environ["PATH"] = f"{fake_bin}{os.pathsep}{os.environ['PATH']}"
    wd = work / "rehearsal"
    wd.mkdir(mode=0o755)
    ctx = demo.Ctx(root, driver, wd)
    for name, fn in demo.TESTS:
        try:
            report(f"C-rehearsal-{name}", True, f"(stand-in) {fn(ctx)}")
        except Exception as e:
            report(f"C-rehearsal-{name}", False, f"(stand-in) {type(e).__name__}: {e}")
    seen = {(r["schedule"], r["schedule_source"]) for r in ctx.receipts}
    want = {(s, demo.SCHEDULE_SOURCE) for s in (demo.SCHEDULE, None)}
    report("C-run-receipt-schedule-marked-as-copied", seen == want, f"(stand-in) {sorted(seen, key=repr)}")
    (root / "LeanNative" / "ParCheck.lean").write_text(FAKE_CHECKS.replace("def threadsOk", "def other"))
    try:
        demo.find_anchor(root, "LeanNative/**/*.lean", "threadsOk")
        report("C-missing-anchor-is-loud", False, "no error")
    except demo.Fail as e:
        report("C-missing-anchor-is-loud", "PATCH ANCHOR MISSING" in str(e), str(e))
    (root / "LeanNative" / "ParCheck.lean").write_text(FAKE_CHECKS)
    return root, driver


def part_d(work: Path, root: Path, driver: Path) -> None:
    def case(name: str, test: str, pattern: str, bug: str = "") -> None:
        wd = work / f"fault-{name}"
        wd.mkdir(mode=0o755)
        os.environ["FAKE_BUG"] = bug
        try:
            dict(demo.TESTS)[test](demo.Ctx(root, driver, wd))
            report(f"D-{name}", False, f"{test} passed with the fault planted")
        except Exception as e:
            hit = re.search(pattern, str(e))
            report(f"D-{name}", bool(hit), f"{test} failed: " + (hit[0][:110] if hit else f"for another reason: {e}"[:600]))
        finally:
            del os.environ["FAKE_BUG"]

    cache, start, two = "9-cache-and-options", "startup-action", "one-candidate"
    case("leading-zero-accepted", cache, r"value '04' \(rc=0", "leading-zero")
    case("combination-accepted-at-W1", cache, r"--lto=thin at W=1 \(rc=0", "combo-at-W1")
    case("output-left-on-refusal", cache, r"left \['sq\.lnir\.ll'\]", "output-left")
    case("minN-wrong-for-W5", cache, r"build receipt W=5: .{0,160}'min_n': 65536", "minN-5")
    case("minN-wrong-in-the-W5-binary", cache, r"W=5 n=1048575: 5 thread starts", "minN-5-binary")
    case("variant-wrong-reason", "7-zero-starts", r"dataflow_parallel_refused='lowerPar', expected 'recognition'", "variant-reason")
    case("refused-list-absent", "7-zero-starts", r"dataflow_parallel=None, expected \[\]", "no-empty-list")
    case("startup-not-refused", start, r"initialize n=65536: 4 thread starts", "startup-ignored")
    case("startup-wrong-reason", start, r"dataflow_parallel_refused='install', expected 'startup'", "startup-reason")
    case("both-functions-parallel", two,
         r"only, found \['l_alphaSquares__[^\]]*'l_zetaSquares__[^\]]*\]", "both-parallel")
    case("second-function-parallel", two,
         r"those of l_zetaSquares only, found \[(?:'l_alphaSquares__\w+'(?:, )?)+\]", "second-parallel")

    deny = work / "deny-bin"
    deny.mkdir()
    for tool in ("unshare", "setpriv"):
        (deny / tool).write_text("#!/bin/sh\necho 'Operation not permitted' >&2\nexit 1\n")
        (deny / tool).chmod(0o755)
    path = os.environ["PATH"]
    os.environ["PATH"] = f"{deny}{os.pathsep}{path}"
    try:
        case("no-real-process-limit", "5-refused-starts", r"cannot set the real process limit on this machine")
    finally:
        os.environ["PATH"] = path


def main() -> int:
    work = Path(tempfile.mkdtemp(prefix="par-selftest-"))
    work.chmod(0o755)
    try:
        part_a()
        part_b(work)
        part_d(work, *part_c(work))
    finally:
        shutil.rmtree(work, ignore_errors=True)
    print(f"selftest (stand-ins only): {'PASS' if all(results) else 'FAIL'} {sum(results)}/{len(results)}")
    return 0 if all(results) else 1


if __name__ == "__main__":
    sys.exit(main())
