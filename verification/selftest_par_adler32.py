#!/usr/bin/env python3
"""Selftest of demo_par_adler32.py. Everything here is a STAND-IN, never evidence about the feature.

Part A: the oracles. Part B: the whole test, run as a command, against a fake driver (stock Lean, with
`adler32` swapped for a C stand-in on threads) and a fake compiler tree; all eight checks must pass.
Part C: one planted fault at a time; the check concerned must fail with that fault's reason code.
Exit 0 only if all match. Needs lean, cc, nm; no built lean-native.
"""
from __future__ import annotations

import argparse
import json
import os
import re
import shutil
import sys
import tempfile
from pathlib import Path

sys.dont_write_bytecode = True
import demo_par_adler32 as demo  # noqa: E402

STANDIN_C = r"""
#include <lean/lean.h>
#include <pthread.h>
#include <stdatomic.h>
#include <stdlib.h>
#include <unistd.h>
#define MOD 65521u

typedef struct { const uint8_t *p; size_t lo, hi; lean_object *buf; } job_t;
static _Atomic int finished;

uint32_t l_adler32__seq(const uint8_t *p, size_t n) {
  uint32_t a = 1, b = 0;
  for (size_t i = 0; i < n; i++) { a = (a + p[i]) % MOD; b = (b + a) % MOD; }
  return (b << 16) | a;
}

uint64_t l_adler32__par_worker(const job_t *j) {
  uint32_t a = 0, b = 0;
  for (size_t i = j->lo; i < j->hi; i++) { a = (a + j->p[i]) % MOD; b = (b + a) % MOD; }
#ifdef BUG_WORKER_REF
  if (j->lo == 0) lean_inc_ref(j->buf);
#endif
  atomic_fetch_add(&finished, 1);
  return a | (uint64_t)b << 32;
}

void *l_adler32__par_start(void *j) { return (void *)(uintptr_t)l_adler32__par_worker(j); }

int l_adler32__par_spawn(pthread_t *t, job_t *j) { return pthread_create(t, 0, l_adler32__par_start, j); }

uint64_t l_adler32__par_join(pthread_t t) {
  void *r = 0;
  int s = pthread_join(t, &r);
#ifndef BUG_IGNORE_JOIN
  if (s) abort();
#endif
  (void)s;
  return (uint64_t)(uintptr_t)r;
}

static void wait_for(int count) { while (atomic_load(&finished) < count) usleep(200); }

static uint32_t parallel(lean_object *d, const uint8_t *p, size_t n) {
  job_t job[W];
  pthread_t t[W];
  int rc[W], accepted = 0;
  uint64_t res[W];
  size_t q = n / W;
  atomic_store(&finished, 0);
  for (int k = 0; k < W; k++) {
    size_t lo = (size_t)k * q, hi = k == W - 1 ? n : lo + q;
#ifdef BUG_GAP
    if (k == 0) hi--;
#endif
#ifdef BUG_OVERLAP
    if (k == 1) lo--;
#endif
    job[k] = (job_t){p, lo, hi, d};
    rc[k] = l_adler32__par_spawn(&t[k], &job[k]);
    accepted += !rc[k];
#ifdef BUG_SERIAL
    if (!rc[k]) { res[k] = l_adler32__par_join(t[k]); }
#endif
  }
#ifdef BUG_EARLY
  wait_for(accepted);
  lean_dec_ref(d);
#endif
  for (int k = 0; k < W; k++) {
    if (rc[k]) {
#ifdef BUG_DROP_REFUSED
      res[k] = 0;
#else
      res[k] = l_adler32__par_worker(&job[k]);
#endif
      continue;
    }
#if defined(BUG_SERIAL)
    continue;
#endif
#ifdef BUG_NOJOIN
    if (k == 0) { wait_for(accepted); res[k] = l_adler32__par_worker(&job[k]); continue; }
#endif
    res[k] = l_adler32__par_join(t[k]);
  }
#ifdef BUG_NOJOIN
  usleep(100000); /* let the unjoined thread be recorded before the process ends */
#endif
  uint64_t a = 0, b = 0;
  for (int i = 0; i < W; i++) {
#ifdef BUG_ORDER
    int k = W - 1 - i;
#else
    int k = i;
#endif
    uint64_t ya = res[k] & 0xffffffffu, yb = res[k] >> 32, len = job[k].hi - job[k].lo;
    b = (b + yb + len % MOD * a) % MOD;
    a = (a + ya) % MOD;
  }
  uint32_t value = (uint32_t)((b + n % MOD) % MOD) << 16 | (uint32_t)((a + 1) % MOD);
#ifdef BUG_IGNORE_RESULTS
  value = l_adler32__seq(p, n);
#endif
  return value;
}

LEAN_EXPORT uint32_t l_adler32(lean_obj_arg d) {
  const uint8_t *p = lean_sarray_cptr(d);
  size_t n = lean_sarray_size(d);
  int big = n >= MIN_N;
  uint32_t value = big ? parallel(d, p, n) : l_adler32__seq(p, n);
#ifdef BUG_ONE_LENGTH
  if (n == 5553) value++;
#endif
#ifdef BUG_EARLY
  if (big) return value;
#endif
  lean_dec_ref(d);
  return value;
}
"""

FAKE_DRIVER = r'''#!/usr/bin/env python3
# FAKE compiler for the selftest: stock Lean, with adler32 replaced by the C stand-in.
import hashlib, json, os, subprocess, sys
from pathlib import Path
tree = Path(__file__).resolve().parents[3]
args = sys.argv[1:]
BUG = os.environ.get("FAKE_BUG", "")
FN = (tree / "fn.lean").read_text()
src, out = Path(args[1]), Path(args[args.index("-o") + 1])
W = next((int(a.split("=")[1]) for a in args if a.startswith("--dataflow-workers=")), 1)
text = src.read_text()
lean_src = "".join(p.read_text() for p in sorted((tree / "LeanNative").rglob("*.lean")))
if BUG != "by-name": text = text.replace((tree / "renamed.lean").read_text(), (tree / "frozen.lean").read_text())
recognized = FN in text
if BUG == "near-miss-parallel" and "2 * a * a" in text: recognized = True
refused = None
if W > 1:
    if not recognized: refused = "recognition"
    elif BUG != "disable-ignored":
        if "Module := none" in lean_src: refused = "install"
        elif "parOk (x : Nat) : Bool := false" in lean_src: refused = "parOk"
        elif "threadsOk (x : Nat) : Bool := false" in lean_src: refused = "threadsOk"
        elif "IO Bool := pure false" in lean_src: refused = "link"
parallel = W > 1 and refused is None
min_n = 65536 if W <= 4 else 1048576
build = out.parent.parent
extra = []
if parallel:
    start = text.index("@[noinline] def adler32")
    end = text.index("def main")
    text = text[:start] + '@[extern "l_adler32"] opaque adler32 (data : ByteArray) : UInt32\n\n' + text[end:]
    bugs = {"order": "ORDER", "gap": "GAP", "overlap": "OVERLAP", "early-release": "EARLY", "missing-join": "NOJOIN",
            "one-length": "ONE_LENGTH", "serial": "SERIAL", "join-failure-ignored": "IGNORE_JOIN",
            "refused-dropped": "DROP_REFUSED", "worker-counts": "WORKER_REF", "results-ignored": "IGNORE_RESULTS"}
    extra = [str(tree / "standin.c"), f"-DW={W}", f"-DMIN_N={0 if BUG == 'tiny-threads' else min_n}"]
    if BUG in bugs: extra.append(f"-DBUG_{bugs[BUG]}")
(build / "fake.lean").write_text(text)
subprocess.run(["lean", f"--root={build}", "-c", str(build / "fake.c"), str(build / "fake.lean")], check=True, cwd=tree)
prefix = subprocess.run(["lean", "--print-prefix"], capture_output=True, text=True, check=True, cwd=tree).stdout.strip()
subprocess.run(["cc", "-O1", f"-I{prefix}/include", str(build / "fake.c"), *extra, "-o", str(out),
                f"-L{prefix}/lib/lean", "-lInit_shared", "-lleanshared_2", "-lleanshared_1", "-lleanshared",
                f"-Wl,-rpath,{prefix}/lib/lean", "-pthread"], check=True)
receipt = {"executable_sha256": hashlib.sha256(out.read_bytes()).hexdigest()}
if parallel:
    receipt["dataflow_parallel"] = [{"decl": "l_adler32", "worker": "l_adler32__par_worker",
                                     "schedule": "static", "workers": W, "min_n": min_n}]
if refused:
    receipt["dataflow_parallel"] = []
    if not (BUG == "no-reason" and refused == "recognition"): receipt["dataflow_parallel_refused"] = refused
for f in args:
    if f.startswith("--backend-receipt="): Path(f.split("=", 1)[1]).write_text(json.dumps(receipt))
'''

FAKE_CHECKS = """def installPar (x : Nat) : Option Module :=
  some x

def parOk (x : Nat) : Bool :=
  true

def threadsOk (x : Nat) : Bool :=
  true
"""
FAKE_LINK = "def parLinkOk (x : Nat) : IO Bool := do\n  pure true\n"

# fault, check it must fail, reason code, something the message must say
FAULTS = [
    ("order", "3-order", "wrong-order", r"chunks in order \(1, 0\)"),
    ("gap", "4-uneven-split", "gap", r"no thread's result depends on byte \d+"),
    ("overlap", "4-uneven-split", "overlap", r"is read by chunks \[0, 1\]"),
    ("early-release", "6-buffer", "early-release", r"released before the last worker"),
    ("missing-join", "2-threads", "join-count", r"joined \[1, 2, 3\]"),
    ("one-length", "1-values", "value", r'15 wrong of 252: \["W=2 n=5553 '),
    ("serial", "2-threads", "meeting-timeout", r"never all alive together"),
    ("join-failure-ignored", "5-refused-and-failed-join", "no-abort", r"abort was not called"),
    ("refused-dropped", "5-refused-and-failed-join", "refused-value", r"expected"),
    ("worker-counts", "6-buffer", "buffer-changed", r"rc tag size"),
    ("results-ignored", "3-order", "swap-unseen", r"left the answer right"),
    ("tiny-threads", "2-threads", "tiny-starts", r"n=0: 2 thread starts"),
    ("by-name", "7-receipt-and-disable", "no-parallel-receipt", r"dataflow_parallel=\[\]"),
    ("disable-ignored", "7-receipt-and-disable", "disable", r"no-install: \[receipt\]"),
    ("near-miss-parallel", "8-near-misses", "near-miss-value", r"operator-without-the-law"),
    ("no-reason", "8-near-misses", "near-miss-reason", r"no stated reason"),
]

results: list[bool] = []


def report(name: str, ok: bool, detail: str = "") -> None:
    results.append(ok)
    print(f"{name}: {'PASS' if ok else 'FAIL'} {detail}", flush=True)


def part_a() -> None:
    def plain(data: bytes) -> int:
        a, b = 1, 0
        for x in data:
            a = (a + x) % 65521
            b = (b + a) % 65521
        return (b << 16) | a

    ok = all(demo.adler(demo.content(k, n)) == plain(demo.content(k, n))
             for k in demo.CONTENTS for n in (0, 1, 2, 5551, 5553, 65536))
    ok &= demo.adler(b"Wikipedia") == 0x11E60398
    report("A-oracle", ok, "zlib.adler32 equals the definition in Python and a published value")


def fake_tree(work: Path, repo: Path) -> tuple[Path, Path]:
    root = work / "fake-tree"
    (root / "LeanNative" / "Driver").mkdir(parents=True)
    (root / "LeanNative" / "ParCheck.lean").write_text(FAKE_CHECKS)
    (root / "LeanNative" / "Driver" / "ParLink.lean").write_text(FAKE_LINK)
    (root / "standin.c").write_text(STANDIN_C)
    (root / "fn.lean").write_text(demo.FN)
    (root / "frozen.lean").write_text(demo.FROZEN)
    (root / "renamed.lean").write_text(demo.RENAMED)
    shutil.copy(repo / "lean-toolchain", root / "lean-toolchain")
    driver = root / ".lake" / "build" / "bin" / "lean-native"
    driver.parent.mkdir(parents=True)
    driver.write_text(FAKE_DRIVER)
    driver.chmod(0o755)
    fake_bin = work / "fake-bin"
    fake_bin.mkdir()
    (fake_bin / "lake").write_text("#!/bin/sh\ntest -x .lake/build/bin/lean-native\n")
    (fake_bin / "lake").chmod(0o755)
    os.environ["PATH"] = f"{fake_bin}{os.pathsep}{os.environ['PATH']}"
    return root, driver


def part_b(work: Path, root: Path, driver: Path, keep_json: Path | None) -> None:
    out = keep_json or work / "correct.json"
    p = demo.run([sys.executable, demo.__file__, "--lean-native", str(root), "--driver", str(driver),
                  "--json", str(out)], timeout=3000)
    for line in p.stdout.splitlines():
        print("  (stand-in) " + line[:400])
    data = json.loads(out.read_text())
    report("B-correct-fake-passes", p.returncode == 0 and [r["pass"] for r in data["results"]] == [True] * 8,
           f"(stand-in) exit {p.returncode}, {len(data['run_receipts'])} observed runs {p.stderr[-300:]}")


def part_c(work: Path, root: Path, driver: Path, only: list | None) -> None:
    for fault, check, code, pattern in FAULTS:
        if only and fault not in only:
            continue
        wd = work / f"fault-{fault}"
        wd.mkdir()
        os.environ["FAKE_BUG"] = fault
        try:
            dict(demo.CHECKS)[check](demo.Ctx(root, driver, wd))
            report(f"C-{fault}", False, f"{check} passed with the fault planted")
        except demo.Fail as e:
            hit = re.search(pattern, str(e))
            report(f"C-{fault}", e.code == code and bool(hit), f"{check} failed: {str(e)[:220]}")
        except Exception as e:
            report(f"C-{fault}", False, f"{check} crashed: {type(e).__name__}: {e}"[:600])
        finally:
            del os.environ["FAKE_BUG"]
            shutil.rmtree(wd, ignore_errors=True)


def main() -> int:
    ap = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    ap.add_argument("--only", action="append", help="run only these faults (and not part B)")
    ap.add_argument("--json", type=Path, help="keep the correct fake's results and receipts")
    args = ap.parse_args()
    repo = Path(__file__).resolve().parents[1]
    work = Path(tempfile.mkdtemp(prefix="adler-selftest-"))
    try:
        part_a()
        root, driver = fake_tree(work, repo)
        if not args.only:
            part_b(work, root, driver, args.json and args.json.resolve())
        part_c(work, root, driver, args.only)
    finally:
        shutil.rmtree(work, ignore_errors=True)
    print(f"selftest (stand-ins only): {'PASS' if all(results) else 'FAIL'} {sum(results)}/{len(results)}")
    return 0 if all(results) else 1


if __name__ == "__main__":
    sys.exit(main())
