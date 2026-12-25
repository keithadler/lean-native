#!/usr/bin/env python3
"""Acceptance test for `build-exe --dataflow-workers=W` (P0 contract draft 23).

Tests 1-9 of the contract, then `startup-action` and `one-candidate`. Exit 0 only if all eleven pass. A test that cannot run fails; nothing is skipped.
Needs: a built driver, lake, cc, nm, objdump, unshare, prlimit, user namespaces, x86-64 glibc.
The interface assumed beyond the contract is verification/INTERFACE.md.
"""
from __future__ import annotations

import argparse
import hashlib
import json
import os
import re
import shutil
import signal
import subprocess
import sys
import tempfile
from pathlib import Path

# --- Everything the contract may still change -------------------------------
WORKERS_ON = (2, 3, 4, 8, 16)
WORKERS_ALL = (1,) + WORKERS_ON
MIN_N = {w: 65536 if w <= 4 else 1048576 for w in range(2, 17)}
WORKERS_ACCEPTED = tuple(w for w in range(2, 17) if w not in WORKERS_ON)
BIG_N = 4194304
BIG_VALUE = 6148905895144194048
SYM = "l_sumSquares"
SEQ, WORKER, START = "__seq", "__par_worker", "__par_start"
HELPERS = ("__seq", "__par_worker", "__par_start", "__par_spawn", "__par_join")
ARG_OFFSETS = (8, 16, 24)                    # n, w, k in the args object
REFUSAL_MASKS = {4: tuple(range(16)), 16: (0, 1, 32768, 21845, 43690, 65535)}
MEETING_SECONDS = 10
RECEIPT_PARALLEL = "dataflow_parallel"
RECEIPT_DIGEST = "executable_sha256"
RECEIPT_REFUSED = "dataflow_parallel_refused"
SCHEDULE = "static"
SCHEDULE_SOURCE = "copied from the build receipt, not observed"
STARTUP_MARKER = "start-up action ran"
TWO_NAMES = ("zetaSquares", "alphaSquares")
FLAG = "--dataflow-workers"
# Disable tests: name -> (file glob, function, mode, Lean text, refusal reason)
#   mode "body": the definition body is replaced by the text.
#   mode "wrap": the check still runs, but on a module spoiled by the text (in terms of m and f).
_SRC = "LeanNative/**/*.lean"
_ADDR = ('{{ m with decls := m.decls ++ [{{ name := "spoil_addr", params := [], retTy := .obj, '
         'body := .letOp 0 .obj (.fnAddr {sym}) [] (.ret 0) }}] }}')
PATCHES = {
    "no-install": (_SRC, "installPar", "body", "none", "install"),
    "parOk-refuses": (_SRC, "parOk", "body", "false", "parOk"),
    "threadsOk-refuses": (_SRC, "threadsOk", "body", "false", "threadsOk"),
    "link-refuses": ("LeanNative/Driver/**/*.lean", "parLinkOk", "body", "pure false", "link"),
}
SPOILS = {
    "spoiled-helper-body": (_SRC, "parOk", "wrap",
        '{ m with decls := m.decls.map fun d => if d.name == f ++ "__par_worker" '
        'then { d with body := .unreachable } else d }', "parOk"),
    "other-decl-calls-helper": (_SRC, "parOk", "wrap",
        '{ m with decls := m.decls ++ (m.decls.filter fun d => d.name == f).map '
        'fun d => { d with name := "spoil_other" } }', "parOk"),
    "takes-helper-address": (_SRC, "parOk", "wrap", _ADDR.format(sym='(f ++ "__par_start")'), "parOk"),
    "takes-thread-op-address": (_SRC, "parOk", "wrap", _ADDR.format(sym='"thread_join"'), "parOk"),
}
# ----------------------------------------------------------------------------

MASK64 = (1 << 64) - 1
DELTA = 0x9E3779B97F4A7C15

SOURCE = """def sumSquares (n : UInt64) : UInt64 :=
  (List.range %(range)s).foldl (fun acc i =>
    let x := UInt64.ofNat i
    %(step)s) %(seed)s

def main (args : List String) : IO UInt32 := do
  let n := (args[0]?.bind String.toNat?).getD 0
  IO.println s!"{sumSquares (UInt64.ofNat n)}"
  return 0
"""

PROGRAMS = {
    "sq": dict(range="n.toNat", step="acc + x * x", seed="0"),
    "start-value-1": dict(range="n.toNat", step="acc + x * x", seed="1"),
    "acc-minus-x": dict(range="n.toNat", step="acc - x", seed="0"),
    "other-range": dict(range="(n.toNat + 1)", step="acc + x * x", seed="0"),
}

# The unchanged sum of squares with a start-up action beside it.
STARTUP = {
    "initialize": 'initialize IO.eprintln "%s"\n\n' % STARTUP_MARKER,
    "init-attribute": '@[init] def setup : IO Unit := IO.eprintln "%s"\n\n' % STARTUP_MARKER,
}

LOOP = """def %s (n : UInt64) : UInt64 :=
  (List.range n.toNat).foldl (fun acc i =>
    let x := UInt64.ofNat i
    acc + x * x) 0

"""

# main calls the second-declared function first, so call order differs from declaration order.
TWO_MAIN = """def main (args : List String) : IO UInt32 := do
  let n := (args[0]?.bind String.toNat?).getD 0
  let m := (args[1]?.bind String.toNat?).getD 0
  IO.println s!"{%(second)s (UInt64.ofNat m)}"
  IO.println s!"{%(first)s (UInt64.ofNat n)}"
  return 0
"""


def two_source(first: str, second: str) -> str:
    return LOOP % first + LOOP % second + TWO_MAIN % dict(first=first, second=second)


def squares_below(m: int) -> int:
    return (m - 1) * m * (2 * m - 1) // 6 if m else 0


def oracle_total(program: str, n: int) -> int:
    if program == "sq":
        return squares_below(n) & MASK64
    if program == "start-value-1":
        return (1 + squares_below(n)) & MASK64
    if program == "acc-minus-x":
        return (-(n * (n - 1) // 2)) & MASK64
    if program == "other-range":
        return squares_below(n + 1) & MASK64
    raise KeyError(program)


def oracle_chunk(n: int, w: int, k: int) -> int:
    lo = k * (n // w)
    hi = n if k == w - 1 else lo + n // w
    return (squares_below(hi) - squares_below(lo)) & MASK64


OBSERVER_C = r"""
#define _GNU_SOURCE
#include <dlfcn.h>
#include <errno.h>
#include <fcntl.h>
#include <pthread.h>
#include <signal.h>
#include <stdarg.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/auxv.h>
#include <sys/mman.h>
#include <sys/syscall.h>
#include <time.h>
#include <ucontext.h>
#include <unistd.h>

typedef int (*create_t)(pthread_t *, const pthread_attr_t *, void *(*)(void *), void *);
typedef int (*join_t)(pthread_t, void **);
static create_t real_create;
static join_t real_join;
static int logfd = -1;
static void *exe_base;
static pthread_mutex_t mu = PTHREAD_MUTEX_INITIALIZER;
static pthread_cond_t cv = PTHREAD_COND_INITIALIZER;
static int attempts, refused, arrived, joins, expect_w, gave_up;
#define CAP 256
static struct { pthread_t id; int live; } made[CAP];
/* Threads that are not ours (Lean's runtime): their joins are passed through silently. */
static struct { pthread_t id; int live; } others[CAP];
struct job { void *(*fn)(void *); void *arg; int idx; uint64_t n, w, k; };
static unsigned long long refuse_mask;
static int fail_join = -1, delta_k = -1;
static unsigned long long delta;
static unsigned char *bp_addr, *tramp;

static void say(const char *fmt, ...) {
  char buf[512];
  va_list ap;
  va_start(ap, fmt);
  int len = vsnprintf(buf, sizeof buf, fmt, ap);
  va_end(ap);
  if (logfd >= 0 && len > 0 && write(logfd, buf, (size_t)len) != len) _exit(97);
}
static long tid(void) { return syscall(SYS_gettid); }
static uint64_t word(const void *p, int off) { uint64_t v; memcpy(&v, (const char *)p + off, 8); return v; }
static int in_exe(const void *p) { Dl_info d; return dladdr(p, &d) && d.dli_fbase == exe_base; }

static void on_trap(int sig, siginfo_t *si, void *uc_) {
  ucontext_t *uc = uc_;
  greg_t *r = uc->uc_mcontext.gregs;
  if ((unsigned char *)r[REG_RIP] - 1 != bp_addr) _exit(98);
  const void *a = (const void *)r[REG_RDI];
  say("H %ld %llu %llu %llu\n", tid(), (unsigned long long)word(a, OFF_N),
      (unsigned long long)word(a, OFF_W), (unsigned long long)word(a, OFF_K));
  r[REG_RIP] = (greg_t)tramp;
}

/* int3 on the worker entry; its first instruction runs from a copy, so no thread ever sees it removed. */
static void arm_breakpoint(const char *spec) {
  unsigned long long addr; int len; char kind[4];
  if (sscanf(spec, "%3[a-z]:%llx:%d", kind, &addr, &len) != 3 || len < 1 || len > 15) _exit(96);
  bp_addr = (unsigned char *)(strcmp(kind, "rel") ? 0 : (uintptr_t)exe_base) + addr;
  tramp = mmap(0, 4096, PROT_READ | PROT_WRITE | PROT_EXEC, MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
  if (tramp == MAP_FAILED) _exit(96);
  memcpy(tramp, bp_addr, (size_t)len);
  memcpy(tramp + len, "\xff\x25\0\0\0\0", 6);
  uint64_t back = (uint64_t)(uintptr_t)(bp_addr + len);
  memcpy(tramp + len + 6, &back, 8);
  struct sigaction sa;
  memset(&sa, 0, sizeof sa);
  sa.sa_sigaction = on_trap;
  sa.sa_flags = SA_SIGINFO;
  sigaction(SIGTRAP, &sa, 0);
  uintptr_t page = (uintptr_t)bp_addr & ~(uintptr_t)4095;
  if (mprotect((void *)page, 4096, PROT_READ | PROT_WRITE | PROT_EXEC)) _exit(96);
  *bp_addr = 0xcc;
  say("P armed\n");
}

static unsigned long long envnum(const char *name, unsigned long long dflt) {
  const char *s = getenv(name);
  return s ? strtoull(s, 0, 0) : dflt;
}

__attribute__((constructor)) static void init(void) {
  real_create = (create_t)dlsym(RTLD_NEXT, "pthread_create");
  real_join = (join_t)dlsym(RTLD_NEXT, "pthread_join");
  const char *log = getenv("PAROBS_LOG");
  if (!log) return;
  logfd = open(log, O_WRONLY | O_APPEND | O_CREAT | O_CLOEXEC, 0666);
  Dl_info d;
  if (!dladdr((void *)getauxval(AT_ENTRY), &d)) _exit(95);
  exe_base = d.dli_fbase;
  expect_w = (int)envnum("PAROBS_W", 0);
  refuse_mask = envnum("PAROBS_REFUSE", 0);
  fail_join = (int)envnum("PAROBS_FAILJOIN", (unsigned long long)-1);
  delta_k = (int)envnum("PAROBS_DELTA_K", (unsigned long long)-1);
  delta = envnum("PAROBS_DELTA", 0);
  say("B %llx\n", (unsigned long long)(uintptr_t)exe_base);
  if (getenv("PAROBS_BREAK")) arm_breakpoint(getenv("PAROBS_BREAK"));
}

/* Hold every worker until all W starts were tried and every accepted thread is here. */
static void meet(void) {
  struct timespec until;
  clock_gettime(CLOCK_REALTIME, &until);
  until.tv_sec += MEETING;
  pthread_mutex_lock(&mu);
  arrived++;
  pthread_cond_broadcast(&cv);
  while (!gave_up && !(attempts >= expect_w && arrived >= attempts - refused))
    if (pthread_cond_timedwait(&cv, &mu, &until) == ETIMEDOUT) {
      gave_up = 1;
      say("M timeout %d %d %d\n", attempts, refused, arrived);
      pthread_cond_broadcast(&cv);
    }
  pthread_mutex_unlock(&mu);
}

static void *shim(void *p) {
  struct job j = *(struct job *)p;
  free(p);
  say("T %d %ld %llu %llu %llu\n", j.idx, tid(), (unsigned long long)j.n, (unsigned long long)j.w,
      (unsigned long long)j.k);
  meet();
  uint64_t got = (uint64_t)(uintptr_t)j.fn(j.arg);
  say("E %d %llu\n", j.idx, (unsigned long long)got);
  if (delta_k >= 0 && j.k == (uint64_t)delta_k) got += delta;
  return (void *)(uintptr_t)got;
}

int pthread_create(pthread_t *t, const pthread_attr_t *attr, void *(*fn)(void *), void *arg) {
  if (!real_create) real_create = (create_t)dlsym(RTLD_NEXT, "pthread_create");
  if (logfd < 0) return real_create(t, attr, fn, arg);
  if (!in_exe((const void *)fn)) {
    int rc = real_create(t, attr, fn, arg);
    pthread_mutex_lock(&mu);
    for (int i = 0; !rc && i < CAP; i++)
      if (!others[i].live) { others[i].id = *t; others[i].live = 1; break; }
    pthread_mutex_unlock(&mu);
    return rc;
  }
  struct job *j = malloc(sizeof *j);
  if (!j) _exit(94);
  j->fn = fn;
  j->arg = arg;
  j->n = word(arg, OFF_N);
  j->w = word(arg, OFF_W);
  j->k = word(arg, OFF_K);
  pthread_mutex_lock(&mu);
  int idx = attempts++;
  pthread_mutex_unlock(&mu);
  if (idx >= CAP) _exit(93);
  j->idx = idx;
  say("A %d %llx %llu %llu %llu %ld\n", idx, (unsigned long long)(uintptr_t)fn, (unsigned long long)j->n,
      (unsigned long long)j->w, (unsigned long long)j->k, tid());
  int forced = idx < 64 && ((refuse_mask >> idx) & 1);
  int rc = forced ? EAGAIN : real_create(t, attr, shim, j);
  pthread_mutex_lock(&mu);
  if (rc) {
    refused++;
    free(j);
    say("R %d %d %d\n", idx, rc, forced);
  } else {
    made[idx].id = *t;
    made[idx].live = 1;
    say("C %d\n", idx);
  }
  pthread_cond_broadcast(&cv);
  pthread_mutex_unlock(&mu);
  return rc;
}

int pthread_join(pthread_t t, void **ret) {
  if (!real_join) real_join = (join_t)dlsym(RTLD_NEXT, "pthread_join");
  if (logfd < 0) return real_join(t, ret);
  int idx = -1;
  pthread_mutex_lock(&mu);
  for (int i = 0; i < CAP; i++)
    if (made[i].live && pthread_equal(made[i].id, t)) { idx = i; break; }
  int nth = idx >= 0 ? joins++ : -1;
  int foreign = 0;
  for (int i = 0; idx < 0 && i < CAP; i++)
    if (others[i].live && pthread_equal(others[i].id, t)) { others[i].live = 0; foreign = 1; break; }
  int seen = attempts;
  if (idx >= 0 && nth != fail_join) made[idx].live = 0;
  pthread_mutex_unlock(&mu);
  if (idx < 0) {
    if (!foreign && in_exe(__builtin_return_address(0))) say("U join\n");
    return real_join(t, ret);
  }
  if (nth == fail_join) {
    say("J %d %d %d\n", idx, seen, EDEADLK);
    return EDEADLK;
  }
  int rc = real_join(t, ret);
  say("J %d %d %d\n", idx, seen, rc);
  return rc;
}

void abort(void) {
  void (*real)(void) = (void (*)(void))dlsym(RTLD_NEXT, "abort");
  if (logfd >= 0) say("X %s\n", in_exe(__builtin_return_address(0)) ? "exe" : "other");
  real();
  _exit(92);
}
"""


class Fail(Exception):
    pass


def require(cond: bool, message: str) -> None:
    if not cond:
        raise Fail(message)


def sha256(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def run(cmd, timeout=60, **kw) -> subprocess.CompletedProcess:
    try:
        return subprocess.run(cmd, capture_output=True, text=True, errors="replace", timeout=timeout, **kw)
    except subprocess.TimeoutExpired:
        raise Fail(f"timed out after {timeout}s: {' '.join(map(str, cmd))[:300]}")


def compile_observer(out_dir: Path) -> Path:
    cc = os.environ.get("CC") or shutil.which("cc") or shutil.which("gcc") or shutil.which("clang")
    require(bool(cc), "no C compiler for the observer")
    src, so = out_dir / "observer.c", out_dir / "observer.so"
    src.write_text(OBSERVER_C)
    p = run([cc, "-O1", "-fPIC", "-shared", "-pthread", f"-DMEETING={MEETING_SECONDS}",
             f"-DOFF_N={ARG_OFFSETS[0]}", f"-DOFF_W={ARG_OFFSETS[1]}", f"-DOFF_K={ARG_OFFSETS[2]}",
             str(src), "-o", str(so), "-ldl"])
    require(p.returncode == 0, f"observer does not compile: {p.stderr[-800:]}")
    so.chmod(0o755)
    return so


def symbols(exe: Path, *flags: str) -> list[tuple[str, str, int | None]]:
    p = run(["nm", *flags, str(exe)])
    require(p.returncode == 0, f"nm failed: {p.stderr[-300:]}")
    out = []
    for line in p.stdout.splitlines():
        parts = line.split()
        if len(parts) == 3:
            out.append((parts[2], parts[1], int(parts[0], 16)))
        elif len(parts) == 2:
            out.append((parts[1], parts[0], None))
    return out


def symbol_address(exe: Path, name: str) -> int:
    found = [a for s, t, a in symbols(exe) if s == name and t in "Tt" and a is not None]
    require(len(found) == 1, f"{name} is defined {len(found)} times in {exe.name}, expected once")
    return found[0]


def is_pie(exe: Path) -> bool:
    return int.from_bytes(exe.read_bytes()[16:18], "little") == 3


def breakpoint_spec(exe: Path, name: str) -> str:
    addr = symbol_address(exe, name)
    p = run(["objdump", "-d", "-w", f"--start-address={addr:#x}", f"--stop-address={addr + 32:#x}", str(exe)])
    m = re.search(rf"^\s*{addr:x}:\t([0-9a-f ]+?)\s*\t(.*)$", p.stdout, re.M)
    require(bool(m), f"cannot disassemble the first instruction of {name}")
    insn = m.group(2)
    require(not re.match(r"(j|call|ret|loop|int)", insn) and "%rip" not in insn,
            f"first instruction of {name} cannot be relocated: {insn}")
    return f"{'rel' if is_pie(exe) else 'abs'}:{addr:x}:{len(m.group(1).split())}"


class Run:
    """One execution of a program under the observer (always labelled instrumented)."""

    def __init__(self, exe: Path, start: str, n: int, W: int, proc, log: str, **settings):
        self.exe, self.start_symbol, self.n, self.W = exe, start, n, W
        self.settings = settings
        self.rc, self.stdout, self.stderr = proc.returncode, proc.stdout, proc.stderr
        self.base = None
        self.armed = self.timeout = False
        self.attempts, self.refused, self.threads, self.returned = {}, {}, {}, {}
        self.joins, self.hits, self.aborts, self.stray_joins = [], [], [], 0
        for line in log.splitlines():
            f = line.split()
            tag = f[0]
            if tag == "B":
                self.base = int(f[1], 16)
            elif tag == "P":
                self.armed = True
            elif tag == "A":
                self.attempts[int(f[1])] = dict(fn=int(f[2], 16), n=int(f[3]), w=int(f[4]), k=int(f[5]),
                                                caller=int(f[6]))
            elif tag == "R":
                self.refused[int(f[1])] = (int(f[2]), bool(int(f[3])))
            elif tag == "T":
                self.threads[int(f[1])] = dict(tid=int(f[2]), n=int(f[3]), w=int(f[4]), k=int(f[5]))
            elif tag == "E":
                self.returned[int(f[1])] = int(f[2])
            elif tag == "J":
                self.joins.append(dict(idx=int(f[1]), attempts=int(f[2]), rc=int(f[3])))
            elif tag == "H":
                self.hits.append(dict(tid=int(f[1]), n=int(f[2]), w=int(f[3]), k=int(f[4])))
            elif tag == "M":
                self.timeout = True
            elif tag == "X":
                self.aborts.append(f[1])
            elif tag == "U":
                self.stray_joins += 1

    def receipt(self, schedule: str | None = None) -> dict:
        caller = {a["caller"] for a in self.attempts.values()}
        by_caller = [h for h in self.hits if h["tid"] in caller]
        return {"label": "instrumented", "executable_sha256": sha256(self.exe),
                "start_routine": self.start_symbol if self.attempts else None, "schedule": schedule,
                "schedule_source": SCHEDULE_SOURCE,
                "configured_workers": self.W, "n": self.n, "threads_started": len(self.threads),
                "starts_refused": len(self.refused),
                "chunks_run_by_caller": len(by_caller) if self.armed and self.hits else None,
                "joins": len(self.joins), "return_code": self.rc, **self.settings}


def observe(observer: Path, exe: Path, n: int, W: int, work: Path, *, sym: str = SYM, refuse: int = 0,
            fail_join: int | None = None, delta_k: int | None = None, breakpoint_on: bool = False,
            nproc: int | None = None, more: tuple = ()) -> Run:
    fd, log = tempfile.mkstemp(dir=work, suffix=".log")
    os.close(fd)
    os.chmod(log, 0o666)
    env = {"LD_PRELOAD": str(observer), "PAROBS_LOG": log, "PAROBS_W": str(W), "PAROBS_REFUSE": str(refuse)}
    if fail_join is not None:
        env["PAROBS_FAILJOIN"] = str(fail_join)
    if delta_k is not None:
        env["PAROBS_DELTA_K"], env["PAROBS_DELTA"] = str(delta_k), str(DELTA)
    if breakpoint_on:
        env["PAROBS_BREAK"] = breakpoint_spec(exe, sym + WORKER)
    cmd = [str(exe), str(n), *map(str, more)]
    if nproc is None:
        full_env = {**os.environ, **env}
    else:
        full_env = dict(os.environ)
        cmd = limited(nproc, ["env", *(f"{k}={v}" for k, v in env.items()), *cmd])
    proc = run(cmd, timeout=MEETING_SECONDS + 50, env=full_env)
    r = Run(exe, sym + START, n, W, proc, Path(log).read_text(), refuse_mask=refuse, nproc=nproc)
    os.unlink(log)
    if nproc is None:  # under a process limit the program may die before the observer starts
        require(r.base is not None, f"observer was not loaded (rc={r.rc}, stderr={r.stderr[-300:]!r})")
    return r


def limited(nproc: int, cmd: list[str]) -> list[str]:
    """Run under a real RLIMIT_NPROC, counted inside a fresh user namespace. Real root is exempt, so drop it."""
    drop = ["setpriv", "--reuid=65534", "--regid=65534", "--clear-groups"] if os.geteuid() == 0 else []
    return [*drop, "unshare", "-U", "prlimit", f"--nproc={nproc}", "--", *cmd]


def printed(r) -> int | None:
    s = r.stdout.strip()
    return int(s) if re.fullmatch(r"\d+", s) else None


def check_parallel(r: Run, *, mask: int | None = 0, delta_k: int | None = None,
                   caller_breakpoint: bool = False, expected_stdout: str | None = None) -> list[tuple[str, str]]:
    """Every way an instrumented run differs from `W starts, W joins, right chunks`, most basic first.
    mask=None: refusals are real ones (process limit) and are taken as observed."""
    bad: list[tuple[str, str]] = []

    def no(reason, detail):
        bad.append((reason, detail))

    n, W = r.n, r.W
    if len(r.attempts) != W:
        no("start-count", f"{len(r.attempts)} starts of a routine in the executable, expected {W}")
    if r.timeout:
        no("meeting-timeout", f"workers were not all alive within {MEETING_SECONDS}s")
    if r.attempts:
        want = [a + (r.base if is_pie(r.exe) else 0)
                for s, _, a in symbols(r.exe) if s == r.start_symbol and a is not None]
        if len(want) != 1 or any(a["fn"] != want[0] for a in r.attempts.values()):
            no("start-symbol", f"a thread does not run {r.start_symbol}")
        ks = sorted(a["k"] for a in r.attempts.values())
        if len(set(ks)) != len(ks):
            no("duplicate-chunk", f"chunk indices started: {ks}")
        elif ks != list(range(W)) and len(ks) == W:
            no("missing-chunk", f"chunk indices started: {ks}")
        if any(a["n"] != n or a["w"] != W for a in r.attempts.values()):
            no("chunk-args", f"args differ from n={n}, W={W}")
    refused = set(r.refused)
    if mask is not None:
        want = {i for i in range(W) if mask >> i & 1}
        if refused != want or any(not forced for _, forced in r.refused.values()):
            no("refusal", f"refused starts {sorted(refused)}, asked for {sorted(want)}")
    accepted = set(r.attempts) - refused
    if set(r.threads) != accepted or set(r.returned) != accepted:
        no("thread-missing", f"accepted {sorted(accepted)}, ran {sorted(r.threads)}, returned {sorted(r.returned)}")
    tids = [t["tid"] for t in r.threads.values()]
    callers = {a["caller"] for a in r.attempts.values()}
    if len(set(tids)) != len(tids) or callers & set(tids):
        no("threads-not-distinct", f"thread ids {tids}, caller {sorted(callers)}")
    for i in sorted(set(r.returned) & set(r.attempts)):
        k = r.attempts[i]["k"]
        if k < W and r.returned[i] != oracle_chunk(n, W, k):
            no("chunk-value", f"chunk k={k} returned {r.returned[i]}, oracle {oracle_chunk(n, W, k)}")
    joined = [j["idx"] for j in r.joins]
    if sorted(joined) != sorted(accepted) or r.stray_joins:
        no("join-count", f"accepted {sorted(accepted)}, joined {joined}, unknown joins {r.stray_joins}")
    elif any(j["attempts"] != len(r.attempts) for j in r.joins):
        no("join-early", "a join happened before all starts were tried")
    elif [r.attempts[i]["k"] for i in joined] != sorted(r.attempts[i]["k"] for i in joined):
        no("join-order", f"join order {joined}")
    if caller_breakpoint:
        if not r.armed or (not r.hits and r.attempts):
            no("caller-chunk", "the worker was never entered: caller-run chunks cannot be observed")
        else:
            by_caller = sorted(h["k"] for h in r.hits if h["tid"] in callers)
            by_thread = sorted(h["k"] for h in r.hits if h["tid"] not in callers)
            want_caller = sorted(r.attempts[i]["k"] for i in refused)
            want_thread = sorted(r.attempts[i]["k"] for i in accepted)
            if by_caller != want_caller or by_thread != want_thread:
                no("caller-chunk", f"caller ran {by_caller} (expected {want_caller}), "
                                   f"threads ran {by_thread} (expected {want_thread})")
    expected = oracle_total("sq", n)
    if delta_k is not None:
        expected = (expected + DELTA) & MASK64
    if r.rc != 0:
        no("exit-code", f"return code {r.rc}: {r.stderr[-300:]!r}")
    elif expected_stdout is not None:
        if r.stdout != expected_stdout:
            no("total", f"printed {r.stdout[:80]!r}, expected {expected_stdout!r}")
    elif printed(r) != expected:
        no("perturbation" if delta_k is not None else "total", f"printed {r.stdout.strip()[:40]!r}, expected {expected}")
    return bad


def check_failed_join(r: Run) -> list[tuple[str, str]]:
    bad = []
    if not any(j["rc"] != 0 for j in r.joins):
        bad.append(("join-not-failed", f"no join was made to fail ({len(r.joins)} joins)"))
    if "exe" not in r.aborts:
        bad.append(("no-abort", f"abort was not called from the executable (abort callers: {r.aborts})"))
    if r.stdout.strip():
        bad.append(("result-printed", f"stdout {r.stdout.strip()[:40]!r}"))
    if r.rc not in (-signal.SIGABRT, 128 + signal.SIGABRT):
        bad.append(("exit-code", f"return code {r.rc}, expected SIGABRT"))
    return bad


def clean(bad, where: str) -> None:
    if bad:
        raise Fail(f"{where}: " + "; ".join(f"[{r}] {d}" for r, d in bad[:3]))


class Ctx:
    def __init__(self, root: Path, driver: Path, work: Path):
        self.root, self.driver, self.work = root, driver, work
        self.builds: dict = {}
        self.receipts: list = []
        self.schedules: dict = {}
        self._observer = None
        self._private = None
        self.cache = work / "cas-main"

    @property
    def observer(self) -> Path:
        if self._observer is None:
            self._observer = compile_observer(self.work)
        return self._observer

    def compile(self, program: str, flags: list[str], *, driver: Path | None = None, cwd: Path | None = None,
                cache: Path | None = None, tag: str | None = None, source: str | None = None) -> dict:
        d = Path(tempfile.mkdtemp(dir=self.work, prefix=f"b-{tag or program}-"))
        d.chmod(0o755)
        src, out, tmp = d / "sq.lean", d / "out", d / "tmp"
        out.mkdir(mode=0o755)
        tmp.mkdir()
        src.write_text(source or SOURCE % PROGRAMS[program])
        exe, rec, stage4 = out / "sq", out / "receipt.json", d / "stage4.json"
        env = {k: v for k, v in os.environ.items()
               if not k.startswith(("LEAN_NATIVE_", "TURBO_LEAN_", "XDG_CACHE"))}
        env.update(LEAN_NATIVE_CACHE_DIR=str(cache or self.cache), TMPDIR=str(tmp))
        p = run([str(driver or self.driver), "build-exe", str(src), "-o", str(exe), "--backend=hybrid",
                 "--enable-dataflow", f"--backend-receipt={rec}", f"--receipt-out={stage4}", *flags],
                timeout=900, cwd=cwd or self.root, env=env)
        receipt = json.loads(rec.read_text()) if rec.exists() else None
        entries = (receipt or {}).get(RECEIPT_PARALLEL)
        if entries and isinstance(entries, list) and isinstance(entries[0], dict):
            self.schedules[exe] = entries[0].get("schedule")
        return {"proc": p, "exe": exe, "out": out, "tmp": tmp, "stage4": stage4, "cache": cache or self.cache,
                "receipt": receipt}

    def build(self, program: str = "sq", W: int | None = None, opt: str | None = None) -> dict:
        key = (program, W, opt)
        if key not in self.builds:
            flags = ([] if W is None else [f"{FLAG}={W}"]) + ([] if opt is None else [f"--opt={opt}"])
            b = self.compile(program, flags)
            require(b["proc"].returncode == 0 and b["exe"].exists(),
                    f"build of {program} {flags} failed: {b['proc'].stderr[-600:]}")
            self.builds[key] = b
        return self.builds[key]

    def plain(self, exe: Path, n: int) -> subprocess.CompletedProcess:
        return run([str(exe), str(n)])

    def observe(self, exe: Path, n: int, W: int, **kw) -> Run:
        r = observe(self.observer, exe, n, W, self.work, **kw)
        self.receipts.append(r.receipt(self.schedules.get(exe)))
        return r

    # -- private compiler copy ------------------------------------------------
    def private_tree(self) -> Path:
        if self._private is None:
            dst = self.work / "compiler-copy"
            # Skip the repository's own .git only: lake needs the ones under .lake/packages.
            top = str(self.root)
            shutil.copytree(self.root, dst, symlinks=True, ignore=lambda d, names: {
                n for n in names if n == "lean-native-cas" or (n == ".git" and d == top)})
            self.lake_build(dst, "unpatched copy")
            self._private = dst
        return self._private

    @staticmethod
    def lake_build(tree: Path, what: str) -> None:
        p = run(["lake", "build", "lean-native"], timeout=3600, cwd=tree)
        require(p.returncode == 0, f"compiler rebuild failed ({what}): {(p.stdout + p.stderr)[-900:]}")

    def patched_build(self, name: str, spec) -> dict:
        key = ("patched", name)
        if key not in self.builds:
            glob, func, mode, text, _ = spec
            find_anchor(self.root, glob, func)
            tree = self.private_tree()
            path, original = apply_patch(tree, glob, func, mode, text)
            try:
                self.lake_build(tree, name)
                W = 4
                b = self.compile("sq", [f"{FLAG}={W}"], driver=tree / ".lake/build/bin/lean-native", cwd=tree,
                                 cache=self.work / f"cas-{name}", tag=name)
            finally:
                path.write_text(original)
            self.builds[key] = b
        return self.builds[key]


def find_anchor(tree: Path, glob: str, func: str) -> tuple[Path, int]:
    pat = re.compile(rf"^(?:(?:private|protected|partial|noncomputable|unsafe) )*def {re.escape(func)}(?=[\s:({{\[])",
                     re.M)
    hits = [(p, m.start()) for p in sorted(tree.glob(glob)) if p.is_file() for m in pat.finditer(p.read_text())]
    require(len(hits) == 1, f"PATCH ANCHOR MISSING: need exactly one `def {func}` under {glob}, found {len(hits)}")
    return hits[0]


def apply_patch(tree: Path, glob: str, func: str, mode: str, text: str) -> tuple[Path, str]:
    path, start = find_anchor(tree, glob, func)
    original = path.read_text()
    after = original.index("\n", start) + 1
    end_m = re.compile(r"^(?![ \t|\n]|where\b|termination_by\b|decreasing_by\b).", re.M).search(original, after)
    end = end_m.start() if end_m else len(original)
    decl = original[start:end]
    if mode == "body":
        depth, at = 0, None
        for i, c in enumerate(decl):
            depth += c in "([{⟨" and 1 or (c in ")]}⟩" and -1 or 0)
            if depth == 0 and decl.startswith(":=", i):
                at = i
                break
        require(at is not None, f"PATCH ANCHOR MISSING: `def {func}` has no `:=` body")
        new = decl[:at] + f":= {text}\n\n"
    else:
        real = f"{func}Real_"
        renamed = re.sub(rf"def {re.escape(func)}(?=[\s:({{\[])", f"def {real}", decl, count=1)
        new = (renamed.rstrip() + f"\n\ndef {func} := fun (m : LeanNative.IR.LNIR0.Module) (f : String) =>\n"
               f"  {real} ({text}) f\n\n")
    path.write_text(original[:start] + new + original[end:])
    return path, original


# -- the tests -----------------------------------------------------------

def sizes(W: int) -> list[int]:
    mins = [MIN_N[W]] if W in MIN_N else sorted(set(MIN_N.values()))
    return sorted({0, 1, BIG_N, *(m + d for m in mins for d in (-1, 0, 1))})


def test1_values(ctx: Ctx) -> str:
    require(oracle_total("sq", BIG_N) == BIG_VALUE, "oracle disagrees with the contract constant")
    runs = 0
    for W in WORKERS_ALL:
        exe = ctx.build(W=W)["exe"]
        for n in sizes(W):
            p = ctx.plain(exe, n)
            require(p.returncode == 0 and printed(p) == oracle_total("sq", n),
                    f"W={W} n={n}: rc={p.returncode} printed {p.stdout.strip()[:40]!r}, "
                    f"expected {oracle_total('sq', n)}")
            runs += 1
    return f"{runs} uninstrumented runs gave the oracle value"


def check_digest(b: dict, where: str) -> None:
    require((b["receipt"] or {}).get(RECEIPT_DIGEST) == sha256(b["exe"]),
            f"{where}: {RECEIPT_DIGEST} is not the executable's digest in lower-case hex")


def check_build_receipt(b: dict, W: int, sym: str = SYM) -> None:
    rec = b["receipt"] or {}
    want = [{"decl": sym, "worker": sym + WORKER, "schedule": SCHEDULE, "workers": W, "min_n": MIN_N[W]}]
    require(rec.get(RECEIPT_PARALLEL) == want,
            f"build receipt W={W}: {RECEIPT_PARALLEL}={rec.get(RECEIPT_PARALLEL)!r}, expected {want}")
    require(not rec.get(RECEIPT_REFUSED), f"build receipt W={W}: parallel build also says refused")
    check_digest(b, f"build receipt W={W}")


def check_link(exe: Path, sym: str = SYM) -> None:
    syms = symbols(exe)
    for h in HELPERS:
        defined = sum(1 for s, t, a in syms if s == sym + h and a is not None and t in "TtW")
        require(defined == 1, f"{sym + h} is defined {defined} times in the executable")
    # The dynamic table is what the loader reads; lld leaves the versions out of the static one.
    dynamic = symbols(exe, "-D", "--with-symbol-versions")
    for libc in ("pthread_create", "pthread_join", "abort"):
        hits = [(s, t) for s, t, _ in dynamic if s.split("@")[0] == libc]
        require(bool(hits) and all(t == "U" and "@GLIBC_" in s for s, t in hits),
                f"{libc} is not bound to a GLIBC version: {hits}")


def parallel_ok(ctx: Ctx, exe: Path, n: int, W: int, **kw) -> Run:
    r = ctx.observe(exe, n, W, **kw)
    clean(check_parallel(r, mask=kw.get("refuse", 0), delta_k=kw.get("delta_k"),
                         caller_breakpoint=kw.get("breakpoint_on", False)),
          f"W={W} n={n} " + " ".join(f"{k}={v}" for k, v in kw.items()))
    return r


def test2_threads(ctx: Ctx) -> str:
    for W in WORKERS_ON:
        b = ctx.build(W=W)
        for n in (MIN_N[W], MIN_N[W] + 1, BIG_N):
            parallel_ok(ctx, b["exe"], n, W)
        check_build_receipt(b, W)
        check_link(b["exe"])
    return "exactly W starts of the start routine, W joins, all threads alive together; receipts match"


def test3_chunks(ctx: Ctx) -> str:
    count = 0
    for W in WORKERS_ON:
        exe = ctx.build(W=W)["exe"]
        for n in (MIN_N[W], MIN_N[W] + 1, BIG_N):
            r = ctx.observe(exe, n, W)
            got = {(r.threads[i]["n"], r.threads[i]["w"], r.threads[i]["k"]): r.returned.get(i) for i in r.threads}
            want = {(n, W, k): oracle_chunk(n, W, k) for k in range(W)}
            require(got == want, f"W={W} n={n}: chunk records (n,w,k)->word {sorted(got.items())[:4]} "
                                 f"({len(got)} records) differ from the oracle ({len(want)})")
            count += len(got)
    return f"{count} chunk words equal the Python oracle"


def test4_perturbation(ctx: Ctx) -> str:
    count = 0
    for W in WORKERS_ON:
        exe = ctx.build(W=W)["exe"]
        for k in range(W):
            parallel_ok(ctx, exe, MIN_N[W] + 1, W, delta_k=k)
            count += 1
    return f"{count} single-word changes each moved the total by exactly delta"


def test5_refusals(ctx: Ctx) -> str:
    notes, patterns = [], 0
    for W, masks in REFUSAL_MASKS.items():
        builds = [(ctx.build(W=W)["exe"], False), (ctx.build(W=W, opt="-O0")["exe"], True)]
        n = MIN_N[W] + 1
        for exe, bp in builds:
            for mask in masks:
                parallel_ok(ctx, exe, n, W, refuse=mask, breakpoint_on=bp)
                patterns += 1
        probe = run(limited(4096, ["true"]))
        require(probe.returncode == 0, f"cannot set the real process limit on this machine: {probe.stderr[-300:]!r}")
        for exe, bp in builds:
            partial = []
            # K counts every task of the process; Lean's own threads use the first few.
            for K in range(1, W + 24):
                r = ctx.observe(exe, n, W, nproc=K, breakpoint_on=bp)
                if not r.attempts and r.rc != 0:
                    continue  # the limit is too low for the Lean runtime itself
                require(r.base is not None, f"observer not loaded under nproc={K}: {r.stderr[-300:]!r}")
                clean(check_parallel(r, mask=None, caller_breakpoint=bp), f"W={W} real limit nproc={K}")
                require(all(rc == 11 and not forced for rc, forced in r.refused.values()),
                        f"nproc={K}: refusals are not real EAGAIN: {r.refused}")
                p = run(limited(K, [str(exe), str(n)]))
                require(p.returncode == 0 and printed(p) == oracle_total("sq", n),
                        f"W={W} nproc={K} uninstrumented: rc={p.returncode} {p.stderr[-200:]!r}")
                if 0 < len(r.refused):
                    partial.append(len(r.refused))
                else:
                    break
            require(any(0 < c < W for c in partial),
                    f"W={W}: no process limit refused some but not all starts (refused counts {partial}); "
                    "needs unprivileged user namespaces and Linux >= 5.14")
            if not bp:
                notes.append(f"W={W} real refusals {sorted(set(partial))}")
    return f"{patterns} forced patterns; " + "; ".join(notes)


def test6_failed_join(ctx: Ctx) -> str:
    W = 4
    exe = ctx.build(W=W)["exe"]
    for k in range(W):
        r = ctx.observe(exe, MIN_N[W], W, fail_join=k)
        clean(check_failed_join(r), f"join {k} failing")
    return "a failure of each of the 4 joins calls abort from the executable and prints nothing"


def zero_starts(ctx: Ctx, exe: Path, n: int, program: str, where: str) -> None:
    r = ctx.observe(exe, n, 4)
    require(not r.attempts, f"{where} n={n}: {len(r.attempts)} thread starts, expected none")
    require(r.rc == 0 and printed(r) == oracle_total(program, n),
            f"{where} n={n}: rc={r.rc} printed {r.stdout.strip()[:40]!r}, expected {oracle_total(program, n)}")


def no_parallel_entry(b: dict, where: str, reason: str | None = None) -> None:
    """reason=None: the flag was absent or 1. Otherwise W >= 2 was asked and the build must say why not."""
    rec = b["receipt"]
    require(rec is not None, f"{where}: no build receipt")
    if reason is None:
        require(not rec.get(RECEIPT_PARALLEL), f"{where}: receipt claims a parallel build")
        return
    require(rec.get(RECEIPT_PARALLEL) == [],
            f"{where}: {RECEIPT_PARALLEL}={rec.get(RECEIPT_PARALLEL)!r}, expected []")
    require(rec.get(RECEIPT_REFUSED) == reason,
            f"{where}: {RECEIPT_REFUSED}={rec.get(RECEIPT_REFUSED)!r}, expected {reason!r}")
    check_digest(b, where)


def test7_zero_starts(ctx: Ctx) -> str:
    held, broken = [], []

    def attempt(name, fn):
        try:
            fn()
            held.append(name)
        except Exception as e:  # keep going: each case is reported
            broken.append(f"{name}: {e}")

    def absent_and_one():
        for W in (None, 1):
            b = ctx.build(W=W)
            no_parallel_entry(b, f"W={W}")
            for n in (65536, BIG_N):
                zero_starts(ctx, b["exe"], n, "sq", f"flag {'absent' if W is None else '=1'}")
        ll = [Path(f"{ctx.build(W=W)['exe']}.lnir.ll").read_bytes() for W in (None, 1)]
        require(ll[0] == ll[1], "LLVM text with W=1 differs from the flag being absent")

    def below_min():
        for W in WORKERS_ON:
            zero_starts(ctx, ctx.build(W=W)["exe"], MIN_N[W] - 1, "sq", f"W={W} below minN")

    def variant(name):
        b = ctx.build(program=name, W=4)
        for n in (65536, BIG_N):
            zero_starts(ctx, b["exe"], n, name, name)
        no_parallel_entry(b, name, "recognition")

    def spoiled(name):
        b = ctx.patched_build(name, SPOILS[name])
        require(b["proc"].returncode == 0, f"build failed: {b['proc'].stderr[-400:]}")
        zero_starts(ctx, b["exe"], BIG_N, "sq", name)
        no_parallel_entry(b, name, SPOILS[name][4])

    def control():
        parallel_ok(ctx, ctx.build(W=4)["exe"], MIN_N[4], 4)

    attempt("flag-absent-and-W1", absent_and_one)
    attempt("below-minN", below_min)
    for name in PROGRAMS:
        if name != "sq":
            attempt(name, lambda name=name: variant(name))
    for name in SPOILS:
        attempt(name, lambda name=name: spoiled(name))
    attempt("control-the-same-observer-sees-4-starts-at-minN", control)
    require(not broken, f"held: {held}; failed: " + " | ".join(broken))
    return f"no start in {len(held) - 1} cases, and the control saw 4"


def test8_disable(ctx: Ctx) -> str:
    anchors = []
    for name, spec in PATCHES.items():
        try:
            find_anchor(ctx.root, spec[0], spec[1])
        except Fail as e:
            anchors.append(f"{name}: {e}")
    require(not anchors, " | ".join(anchors))
    tree = ctx.private_tree()
    # patched_build restores the source only; without this the control would run the last spoiled compiler of test 7.
    ctx.lake_build(tree, "unpatched copy, sources restored")
    control = ctx.compile("sq", [f"{FLAG}=4"], driver=tree / ".lake/build/bin/lean-native", cwd=tree,
                          cache=ctx.work / "cas-control", tag="control")
    require(control["proc"].returncode == 0, f"unpatched copy cannot build: {control['proc'].stderr[-400:]}")
    parallel_ok(ctx, control["exe"], MIN_N[4], 4)
    seq_files = sorted(p.name for p in ctx.build(W=None)["out"].iterdir())
    broken = []
    for name, spec in PATCHES.items():
        try:
            b = ctx.patched_build(name, spec)
            require(b["proc"].returncode == 0, f"build failed: {b['proc'].stderr[-400:]}")
            for n in (MIN_N[4], BIG_N):
                p = ctx.plain(b["exe"], n)
                require(p.returncode == 0 and printed(p) == oracle_total("sq", n), f"wrong value at n={n}")
            r = ctx.observe(b["exe"], MIN_N[4], 4)
            reasons = [x for x, _ in check_parallel(r)]
            require("start-count" in reasons and not r.attempts,
                    f"test 2 should fail with zero starts, got {reasons} and {len(r.attempts)} starts")
            no_parallel_entry(b, name, spec[4])
            files = sorted(p.name for p in b["out"].iterdir())
            require(files == seq_files, f"files left {files}, a sequential build leaves {seq_files}")
            left = [p.name for p in b["tmp"].glob("lean-native-build-*")]
            require(not left, f"work directories left in TMPDIR: {left}")
            stale = [p for d in (b["out"], b["cache"]) if d.exists() for p in d.rglob("*")
                     if p.is_file() and b"__par_" in p.read_bytes()]
            require(not stale, f"rejected parallel code left in {[str(p) for p in stale][:4]}")
        except Exception as e:
            broken.append(f"{name}: {e}")
    require(not broken, " | ".join(broken))
    return f"{len(PATCHES)} disabled compilers: right value, no start, named reason, nothing left"


REFUSED_VALUES = ("0", "17", "-1", "abc", "", "4x", "1000", "04", "01", "016", "+4", "+1", " 4", "4 ", " 1")


def refused_forms() -> list[tuple[list[str], list[str], str]]:
    """(dataflow and backend flags, other flags, description)."""
    on, hybrid = ["--enable-dataflow"], ["--backend=hybrid"]
    forms = [(on + hybrid, [f"{FLAG}={v}"], f"value {v!r}") for v in REFUSED_VALUES]
    forms += [(on + hybrid, extra, what) for extra, what in (
        ([FLAG, "4"], "form without = (4)"), ([FLAG, "1"], "form without = (1)"), ([FLAG], "bare flag"))]
    forms += [(on + hybrid, [f"{FLAG}={a}", f"{FLAG}={b}"], f"given twice ({a}, {b})")
              for a, b in ((4, 4), (2, 4), (1, 1), (1, 4), (4, 1))]
    for W in (4, 1):
        flag = f"{FLAG}={W}"
        forms += [(on + hybrid, [flag, *extra], f"{' '.join(extra)} at W={W}") for extra in (
            ["--lto=thin"], ["--opt=-O2", "--opt=-O3"], ["--opt=-Os"], ["--opt=-O4"])]
        forms += [(on + [f"--backend={b}"], [flag], f"backend {b} at W={W}") for b in ("lnir", "lake-llvm")]
        forms += [(on, [flag], f"no --backend at W={W}"), (hybrid, [flag], f"no --enable-dataflow at W={W}")]
    return forms


def check_refused_forms(ctx: Ctx) -> int:
    forms, silent = refused_forms(), []
    for i, (base_flags, extra, what) in enumerate(forms):
        d = Path(tempfile.mkdtemp(dir=ctx.work, prefix=f"opt{i}-"))
        (d / "sq.lean").write_text(SOURCE % PROGRAMS["sq"])
        p = run([str(ctx.driver), "build-exe", str(d / "sq.lean"), "-o", str(d / "sq"), *base_flags, *extra],
                timeout=900, cwd=ctx.root, env={**os.environ, "LEAN_NATIVE_CACHE_DIR": str(ctx.cache)})
        files = sorted(f.name for f in d.iterdir() if f.name != "sq.lean")
        if not (p.returncode > 0 and FLAG in p.stderr and not files):
            silent.append(f"{what} (rc={p.returncode}{', left ' + str(files) if files else ''}"
                          f"{'' if FLAG in p.stderr else ', flag not named'})")
    require(not silent, f"{len(silent)}/{len(forms)} refused forms not refused by name: {silent}")
    return len(forms)


def check_accepted_values(ctx: Ctx) -> None:
    """The accepted texts test 1 does not build, each with its own minN."""
    for W in WORKERS_ACCEPTED:
        b = ctx.build(W=W)
        check_build_receipt(b, W)
        zero_starts(ctx, b["exe"], MIN_N[W] - 1, "sq", f"W={W}")
        parallel_ok(ctx, b["exe"], MIN_N[W], W)


def test9_cache_and_options(ctx: Ctx) -> str:
    broken = []
    try:
        cache = ctx.work / "cas-second"
        builds = [ctx.compile("sq", [f"{FLAG}=4"], cache=cache, tag=f"cache{i}") for i in (1, 2)]
        for b in builds:
            require(b["proc"].returncode == 0, f"cache build failed: {b['proc'].stderr[-300:]}")
        hits = json.loads(builds[1]["stage4"].read_text())
        found = re.search(r'"decl_cache_hits"\s*:\s*(\d+)', json.dumps(hits))
        require(bool(found) and int(found.group(1)) > 0, "the second build did not come from the cache")
        b = builds[1]
        for n in (MIN_N[4] - 1, MIN_N[4], MIN_N[4] + 1, BIG_N):
            p = ctx.plain(b["exe"], n)
            require(p.returncode == 0 and printed(p) == oracle_total("sq", n), f"cached build wrong at n={n}")
        for n in (MIN_N[4], MIN_N[4] + 1, BIG_N):
            parallel_ok(ctx, b["exe"], n, 4)
        for k in range(4):
            parallel_ok(ctx, b["exe"], MIN_N[4] + 1, 4, delta_k=k)
        for mask in REFUSAL_MASKS[4]:
            parallel_ok(ctx, b["exe"], MIN_N[4], 4, refuse=mask)
        clean(check_failed_join(ctx.observe(b["exe"], MIN_N[4], 4, fail_join=0)), "cached build, failed join")
        zero_starts(ctx, b["exe"], MIN_N[4] - 1, "sq", "cached build")
        check_build_receipt(b, 4)
        check_link(b["exe"])
        for W in (2, 8):  # W and minN are part of the cache key
            other = ctx.compile("sq", [f"{FLAG}={W}"], cache=cache, tag=f"cache-w{W}")
            require(other["proc"].returncode == 0, f"W={W} on a warm cache failed")
            parallel_ok(ctx, other["exe"], MIN_N[W], W)
            zero_starts(ctx, other["exe"], MIN_N[W] - 1, "sq", f"warm cache W={W}")
            check_build_receipt(other, W)
    except Exception as e:
        broken.append(f"cache: {e}")
    count = 0
    try:
        check_accepted_values(ctx)
    except Exception as e:
        broken.append(f"accepted values: {e}")
    try:
        count = check_refused_forms(ctx)
    except Exception as e:
        broken.append(f"options: {e}")
    require(not broken, " | ".join(broken))
    return f"cached build passes the same checks; W=2..16 accepted; {count} refused forms name the flag"


def test_startup(ctx: Ctx) -> str:
    broken = []
    for name, prefix in STARTUP.items():
        try:
            source = prefix + SOURCE % PROGRAMS["sq"]
            seq = ctx.compile("sq", [], source=source, tag=f"{name}-off")
            b = ctx.compile("sq", [f"{FLAG}=4"], source=source, tag=name)
            for x in (seq, b):
                require(x["proc"].returncode == 0, f"build failed: {x['proc'].stderr[-400:]}")
            for n in (MIN_N[4], BIG_N):
                want = ctx.plain(seq["exe"], n)
                require(STARTUP_MARKER in want.stderr, "the start-up action did not run with the flag absent")
                p = ctx.plain(b["exe"], n)
                require(p.returncode == 0 and printed(p) == oracle_total("sq", n), f"wrong value at n={n}")
                require(p.stderr == want.stderr, f"start-up output differs: {p.stderr[-200:]!r}")
                zero_starts(ctx, b["exe"], n, "sq", name)
            no_parallel_entry(b, name, "startup")
        except Exception as e:
            broken.append(f"{name}: {e}")
    try:
        parallel_ok(ctx, ctx.build(W=4)["exe"], MIN_N[4], 4)
    except Exception as e:
        broken.append(f"control without a start-up action: {e}")
    require(not broken, " | ".join(broken))
    return f"{len(STARTUP)} start-up spellings: refused as `startup`, right value, zero starts; control saw 4"


def check_two(ctx: Ctx, first: str, second: str) -> None:
    W, small = 4, MIN_N[4] - 1
    b = ctx.compile("sq", [f"{FLAG}={W}"], source=two_source(first, second), tag=f"two-{first}")
    require(b["proc"].returncode == 0, f"build failed: {b['proc'].stderr[-400:]}")
    sym = "l_" + first
    helpers = sorted(x for x, _, a in symbols(b["exe"])
                     if a is not None and x.endswith(HELPERS) and x.startswith("l_"))
    require(helpers == sorted(sym + h for h in HELPERS),
            f"helpers must be those of {sym} only, found {helpers}")
    check_build_receipt(b, W, sym)
    check_link(b["exe"], sym)

    def out(n, m):
        return f"{oracle_total('sq', m)}\n{oracle_total('sq', n)}\n"

    for n, m in ((BIG_N, BIG_N), (BIG_N, small), (small, BIG_N)):
        p = run([str(b["exe"]), str(n), str(m)])
        require(p.returncode == 0 and p.stdout == out(n, m), f"n={n} m={m}: wrong values {p.stdout[:80]!r}")
        r = ctx.observe(b["exe"], n, W, sym=sym, more=(m,))
        where = f"{first}={n}, {second}={m}"
        if n >= MIN_N[W]:
            clean(check_parallel(r, expected_stdout=out(n, m)), where)
        else:
            require(not r.attempts and r.stdout == out(n, m),
                    f"{where}: {len(r.attempts)} starts although only the second function is large")


def test_one_candidate(ctx: Ctx) -> str:
    broken = []
    for first, second in (TWO_NAMES, TWO_NAMES[::-1]):
        try:
            check_two(ctx, first, second)
        except Exception as e:
            broken.append(f"{first} declared before {second}: {e}")
    require(not broken, " | ".join(broken))
    return "in both declaration orders only the first function is parallel, both values right"


TESTS = [
    ("1-values", test1_values),
    ("2-threads", test2_threads),
    ("3-chunk-words", test3_chunks),
    ("4-perturbation", test4_perturbation),
    ("5-refused-starts", test5_refusals),
    ("6-failed-join", test6_failed_join),
    ("7-zero-starts", test7_zero_starts),
    ("8-disable", test8_disable),
    ("9-cache-and-options", test9_cache_and_options),
    ("startup-action", test_startup),
    ("one-candidate", test_one_candidate),
]


def repo_root() -> Path:
    return Path(__file__).resolve().parent.parent


def main() -> int:
    ap = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    ap.add_argument("--lean-native", type=Path, default=repo_root(), help="repository root")
    ap.add_argument("--driver", type=Path, help="built lean-native binary")
    ap.add_argument("--only", action="append", help="run some tests; the others count as failed")
    ap.add_argument("--json", type=Path, help="write results and run receipts")
    ap.add_argument("--keep", action="store_true", help="keep the work directory")
    args = ap.parse_args()
    root = args.lean_native.resolve()
    driver = (args.driver or root / ".lake/build/bin/lean-native").resolve()
    work = Path(tempfile.mkdtemp(prefix="par-sum-squares-"))
    work.chmod(0o755)
    ctx = Ctx(root, driver, work)
    results = []
    try:
        for name, fn in TESTS:
            try:
                require(args.only is None or name in args.only or name.split("-")[0] in args.only,
                        "not run (--only)")
                require(driver.is_file(), f"driver not built: {driver}")
                ok, detail = True, fn(ctx)
            except Exception as e:
                ok, detail = False, f"{type(e).__name__}: {e}" if not isinstance(e, Fail) else str(e)
            results.append({"test": name, "pass": ok, "detail": detail})
            print(f"{name}: {'PASS' if ok else 'FAIL'} {detail}", flush=True)
    finally:
        if args.json:
            args.json.write_text(json.dumps({"results": results, "run_receipts": ctx.receipts}, indent=1) + "\n")
        if args.keep:
            print(f"work directory kept: {work}")
        else:
            shutil.rmtree(work, ignore_errors=True)
    passed = sum(r["pass"] for r in results)
    print(f"par_sum_squares: {'PASS' if passed == len(TESTS) else 'FAIL'} {passed}/{len(TESTS)}")
    return 0 if passed == len(TESTS) else 1


if __name__ == "__main__":
    sys.exit(main())
