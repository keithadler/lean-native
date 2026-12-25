#!/usr/bin/env python3
"""Acceptance test for parallel Adler-32 (P2) in `build-exe --dataflow-workers=W`.

Eight checks; exit 0 only if all pass. A check that cannot run fails; nothing is skipped or retried.
No check uses a time as a pass criterion (the 60 s waits only turn a deadlock into a failure).
Needs: a built driver, lake, the Lean toolchain (lean, leanc, libleanshared), cc, nm, x86-64 glibc.
Shares helpers with demo_par_sum_squares.py, which must be in the same directory.

Observed from outside, by an LD_PRELOAD library: pthread_create/join of routines inside the executable,
the word each thread returns, abort, the input buffer (the destination of the file's fread) and every
call that releases it. No layout of the thread's argument object is assumed.
"""
from __future__ import annotations

import argparse
import itertools
import json
import os
import random
import shutil
import sys
import tempfile
import zlib
from pathlib import Path

sys.dont_write_bytecode = True
import demo_par_sum_squares as p1  # noqa: E402

run, sha256, symbols = p1.run, p1.sha256, p1.symbols

# --- what P2.md leaves open; every entry is a reading, listed in the report ---------------------
W_VALUES = (1, 2, 3, 4, 8, 16)
W_PAR = (2, 3, 4, 8, 16)
LENGTHS = (0, 1, 2, 5551, 5552, 5553, 11104, 65535, 65536, 2**20, 2**20 + 1, 2**24 + 7)
CONTENTS = ("zero", "ff", "random")
SEED = 20261225
TINY = (0, 1, 2)
LARGE = (2**20 + 7, 2**24 + 7)
UNEVEN = 2**20 + 7                        # not divisible by 2, 3, 4, 8 or 16
RECEIPT, DIGEST, REFUSED = p1.RECEIPT_PARALLEL, p1.RECEIPT_DIGEST, p1.RECEIPT_REFUSED
SCHEDULE = "static"
START_SUFFIX, WORKER_SUFFIX = "__par_start", "__par_worker"
FLAG = p1.FLAG
FROZEN_SHA = "0c11c95c716e966c0078aa8cca15d916d8dc2d931f0c29f95f876a0145d25609"
# ----------------------------------------------------------------------------------------------

FN = """@[noinline] def adler32 (data : ByteArray) : UInt32 :=
  let (a, b) := data.foldl (init := ((1 : UInt32), (0 : UInt32))) fun (a, b) x =>
    let a := (a + x.toUInt32) % 65521
    (a, (b + a) % 65521)
  (b <<< 16) ||| a

"""
# The frozen program, byte for byte (its digest is checked before anything runs).
FROZEN = FN + """def main (args : List String) : IO Unit := do
  for path in args do
    IO.println (adler32 (← IO.FS.readBinFile path))
"""
# Test-only callers of the same function: the frozen program never looks at the buffer again.
CALLERS = {
    "unshared-then-mutated": FN + """def main (args : List String) : IO Unit := do
  for path in args do
    let data ← IO.FS.readBinFile path
    IO.println (adler32 data)
    let data := data.set! 0 ((data.get! 0) + 1)
    IO.println (adler32 data)
    IO.println s!"{data.size} {data.get! 0} {data.get! (data.size - 1)}"
""",
    "shared-by-a-ref": FN + """def main (args : List String) : IO Unit := do
  for path in args do
    let data ← IO.FS.readBinFile path
    let held ← IO.mkRef data
    IO.println (adler32 data)
    let longer := data.push 7
    IO.println (adler32 longer)
    IO.println (adler32 data)
    IO.println s!"{data.size} {longer.size} {(← held.get).size}"
    IO.println (adler32 (← held.get))
""",
    "shared-with-a-task": FN + """def main (args : List String) : IO Unit := do
  for path in args do
    let data ← IO.FS.readBinFile path
    let t := Task.spawn (fun _ => data.get! 0) Task.Priority.dedicated
    let held ← IO.mkRef data
    IO.println (adler32 data)
    IO.println s!"{t.get} {data.size}"
    IO.println (adler32 (← held.get))
""",
}
RENAMED = (FROZEN.replace("adler32", "checksum").replace("data", "input").replace("(a, b)", "(low, high)")
           .replace("let a :=", "let low :=").replace("(a + x", "(low + x").replace("(a, (b + a)", "(low, (high + low)")
           .replace("(b <<< 16) ||| a", "(high <<< 16) ||| low"))
MAIN = """def main (args : List String) : IO Unit := do
  for path in args do
    IO.println (adler32 (← IO.FS.readBinFile path))
"""
NEAR_MISSES = {
    "operator-without-the-law": FROZEN.replace("(a, (b + a) % 65521)", "(a, (b + 2 * a * a) % 65521)"),
    "side-effect-in-the-loop": """@[noinline] def adler32 (data : ByteArray) : IO UInt32 := do
  let (a, b) ← data.foldlM (init := ((1 : UInt32), (0 : UInt32))) fun (a, b) x => do
    let a := (a + x.toUInt32) % 65521
    if x == 0 then IO.eprintln s!"zero at a={a}"
    pure (a, (b + a) % 65521)
  return (b <<< 16) ||| a

def main (args : List String) : IO Unit := do
  for path in args do
    IO.println (← adler32 (← IO.FS.readBinFile path))
""",
    "early-exit": """@[noinline] def adler32 (data : ByteArray) : UInt32 := Id.run do
  let mut a : UInt32 := 1
  let mut b : UInt32 := 0
  for x in data do
    if x == 0 then break
    a := (a + x.toUInt32) % 65521
    b := (b + a) % 65521
  return (b <<< 16) ||| a

""" + MAIN,
}

OBSERVER_C = r"""
#define _GNU_SOURCE
#include <dlfcn.h>
#include <errno.h>
#include <fcntl.h>
#include <pthread.h>
#include <stdarg.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <sys/auxv.h>
#include <sys/syscall.h>
#include <sys/uio.h>
#include <time.h>
#include <unistd.h>

typedef void *(*fn_t)(void *);
typedef int (*create_t)(pthread_t *, const pthread_attr_t *, fn_t, void *);
typedef int (*join_t)(pthread_t, void **);
#define CAP 512
static create_t real_create;
static join_t real_join;
static int logfd = -1;
static void *exe_base;
static pthread_mutex_t mu = PTHREAD_MUTEX_INITIALIZER;
static pthread_cond_t cv = PTHREAD_COND_INITIALIZER;
static int attempts, refused, arrived, joins, gave_up;
static int expect_w, fail_join = -1, swap_a = -1, swap_b = -1, swap_args;
static unsigned long long refuse_mask, want_size;
static struct { pthread_t id; int live; } made[CAP], others[CAP];
static void *args_of[CAP], *result_of[CAP];
static int done[CAP];
static struct job { fn_t fn; int idx; } jobs[CAP];
static unsigned char *reads[CAP];
static int nreads;
static unsigned char *buffer;

static void say(const char *fmt, ...) {
  char line[256];
  va_list ap;
  va_start(ap, fmt);
  int len = vsnprintf(line, sizeof line, fmt, ap);
  va_end(ap);
  if (logfd >= 0 && len > 0 && write(logfd, line, (size_t)len) != len) _exit(97);
}
static long tid(void) { return syscall(SYS_gettid); }
static int in_exe(const void *p) { Dl_info d; return dladdr(p, &d) && d.dli_fbase == exe_base; }

/* Read a Lean byte array header without faulting if the memory was given back. */
static int header(const void *o, int *rc, unsigned *tag, unsigned long long *size) {
  unsigned char h[16];
  struct iovec l = {h, sizeof h}, r = {(void *)o, sizeof h};
  if (process_vm_readv(getpid(), &l, 1, &r, 1, 0) != (ssize_t)sizeof h) return 0;
  __builtin_memcpy(rc, h, 4);
  *tag = h[7];
  __builtin_memcpy(size, h + 8, 8);
  return 1;
}
/* "rc tag size" of the input buffer, or "- - -". */
static void state(char *out, size_t cap) {
  int rc; unsigned tag; unsigned long long size;
  if (buffer && header(buffer, &rc, &tag, &size)) snprintf(out, cap, "%d %u %llu", rc, tag, size);
  else snprintf(out, cap, "- - -");
}

__attribute__((constructor)) static void init(void) {
  real_create = (create_t)dlsym(RTLD_NEXT, "pthread_create");
  real_join = (join_t)dlsym(RTLD_NEXT, "pthread_join");
  const char *log = getenv("ADOBS_LOG");
  if (!log) return;
  logfd = open(log, O_WRONLY | O_APPEND | O_CREAT | O_CLOEXEC, 0666);
  Dl_info d;
  if (!dladdr((void *)getauxval(AT_ENTRY), &d)) _exit(95);
  exe_base = d.dli_fbase;
#define NUM(name, dflt) (getenv(name) ? strtoll(getenv(name), 0, 0) : (dflt))
  expect_w = (int)NUM("ADOBS_W", 1);
  refuse_mask = (unsigned long long)NUM("ADOBS_REFUSE", 0);
  fail_join = (int)NUM("ADOBS_FAILJOIN", -1);
  swap_a = (int)NUM("ADOBS_SWAP_A", -1);
  swap_b = (int)NUM("ADOBS_SWAP_B", -1);
  swap_args = (int)NUM("ADOBS_SWAP_ARGS", 0);
  want_size = (unsigned long long)NUM("ADOBS_SIZE", -1);
  say("B %llx\n", (unsigned long long)(uintptr_t)exe_base);
}

size_t fread(void *p, size_t size, size_t n, FILE *f) {
  static size_t (*real)(void *, size_t, size_t, FILE *);
  if (!real) real = (size_t (*)(void *, size_t, size_t, FILE *))dlsym(RTLD_NEXT, "fread");
  size_t got = real(p, size, n, f);
  if (logfd >= 0 && size == 1 && n == want_size && got == n && nreads < CAP) reads[nreads++] = (unsigned char *)p - 24;
  return got;
}

static void find_buffer(void) {
  int rc; unsigned tag; unsigned long long size;
  for (int i = 0; !buffer && i < nreads; i++)
    if (header(reads[i], &rc, &tag, &size) && tag == 248 && size == want_size) {
      buffer = reads[i];
      say("S %d %u %llu\n", rc, tag, size);
    }
}

static void released(const char *how, void *o) {
  if (logfd < 0 || !buffer || o != (void *)buffer) return;
  int rc; unsigned tag; unsigned long long size;
  if (header(o, &rc, &tag, &size)) say("F %s %ld %d\n", how, tid(), rc);
}
#define RELEASE(name) \
  void name(void *o) { \
    static void (*real)(void *); \
    if (!real) real = (void (*)(void *))dlsym(RTLD_NEXT, #name); \
    released(#name, o); \
    real(o); \
  }
RELEASE(lean_dec_ref_cold)
RELEASE(lean_free_object)
RELEASE(lean_del_object)

static int wait_until(int (*ready)(int), int arg, const char *what) {
  struct timespec until;
  clock_gettime(CLOCK_REALTIME, &until);
  until.tv_sec += MEETING;
  while (!gave_up && !ready(arg))
    if (pthread_cond_timedwait(&cv, &mu, &until) == ETIMEDOUT) {
      gave_up = 1;
      say("M %s %d %d %d\n", what, attempts, refused, arrived);
      pthread_cond_broadcast(&cv);
    }
  return !gave_up;
}
/* all W starts of this call were tried, and every accepted thread has arrived */
static int all_here(int group_end) { return attempts >= group_end && arrived >= attempts - refused; }
static int both_done(int unused) { (void)unused; return done[swap_a] && done[swap_b]; }

static void *shim(void *p) {
  struct job *j = p;
  int idx = j->idx;
  say("T %d %ld\n", idx, tid());
  pthread_mutex_lock(&mu);
  arrived++;
  pthread_cond_broadcast(&cv);
  wait_until(all_here, (idx / expect_w + 1) * expect_w, "start");
  int swapping = idx == swap_a || idx == swap_b, partner = idx == swap_a ? swap_b : swap_a;
  void *arg = swapping && swap_args ? args_of[partner] : args_of[idx];
  pthread_mutex_unlock(&mu);
  void *got = j->fn(arg);
  char s[96];
  state(s, sizeof s);
  say("E %d %llu %s\n", idx, (unsigned long long)(uintptr_t)got, s);
  if (swapping) {
    /* neither returns before both have run, so both argument objects stay alive */
    pthread_mutex_lock(&mu);
    result_of[idx] = got;
    done[idx] = 1;
    pthread_cond_broadcast(&cv);
    if (wait_until(both_done, 0, "swap")) {
      if (!swap_args) got = result_of[partner];
      say("G %d %d\n", idx, partner);
    }
    pthread_mutex_unlock(&mu);
  }
  return got;
}

int pthread_create(pthread_t *t, const pthread_attr_t *attr, fn_t fn, void *arg) {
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
  pthread_mutex_lock(&mu);
  int idx = attempts++;
  pthread_mutex_unlock(&mu);
  if (idx >= CAP) _exit(93);
  find_buffer();
  args_of[idx] = arg;
  jobs[idx].fn = fn;
  jobs[idx].idx = idx;
  char s[96];
  state(s, sizeof s);
  say("A %d %llx %ld %s\n", idx, (unsigned long long)(uintptr_t)fn, tid(), s);
  int forced = idx < 64 && ((refuse_mask >> idx) & 1);
  int rc = forced ? EAGAIN : real_create(t, attr, shim, &jobs[idx]);
  pthread_mutex_lock(&mu);
  if (rc) {
    refused++;
    say("R %d %d %d\n", idx, rc, forced);
  } else {
    made[idx].id = *t;
    made[idx].live = 1;
  }
  pthread_cond_broadcast(&cv);
  pthread_mutex_unlock(&mu);
  return rc;
}

int pthread_join(pthread_t t, void **ret) {
  if (!real_join) real_join = (join_t)dlsym(RTLD_NEXT, "pthread_join");
  if (logfd < 0) return real_join(t, ret);
  int idx = -1, foreign = 0;
  pthread_mutex_lock(&mu);
  for (int i = 0; i < CAP; i++)
    if (made[i].live && pthread_equal(made[i].id, t)) { idx = i; break; }
  int nth = idx >= 0 ? joins++ : -1;
  for (int i = 0; idx < 0 && i < CAP; i++)
    if (others[i].live && pthread_equal(others[i].id, t)) { others[i].live = 0; foreign = 1; break; }
  if (idx >= 0 && nth != fail_join) made[idx].live = 0;
  int seen = attempts;
  pthread_mutex_unlock(&mu);
  if (idx < 0) {
    if (!foreign && in_exe(__builtin_return_address(0))) say("U\n");
    return real_join(t, ret);
  }
  int rc = nth == fail_join ? EDEADLK : real_join(t, ret);
  char s[96];
  state(s, sizeof s);
  say("J %d %d %d %s\n", idx, seen, rc, s);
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
    def __init__(self, code: str, message: str):
        super().__init__(f"[{code}] {message}")
        self.code = code


def require(cond: bool, code: str, message: str) -> None:
    if not cond:
        raise Fail(code, message)


def adler(data: bytes) -> int:
    return zlib.adler32(data) & 0xFFFFFFFF


def content(kind: str, n: int) -> bytes:
    if kind == "zero":
        return bytes(n)
    if kind == "ff":
        return b"\xff" * n
    return random.Random(SEED).randbytes(n)


def near_miss_input() -> bytes:
    data = bytearray(random.Random(SEED + 1).randbytes(UNEVEN).replace(b"\0", b"\1"))
    for i in (3, 4, 5):
        data[i * len(data) // 6] = 0
    return bytes(data)


def near_miss_oracle(name: str, data: bytes) -> tuple[str, str]:
    """(stdout, stderr) the near miss must give, computed without Lean."""
    if name == "early-exit":
        return f"{adler(data[:data.index(0)])}\n", ""
    a, b, err = 1, 0, []
    for x in data:
        a = (a + x) % 65521
        if name == "operator-without-the-law":
            b = ((b + 2 * a * a) & 0xFFFFFFFF) % 65521
        else:
            b = (b + a) % 65521
            if x == 0:
                err.append(f"zero at a={a}\n")
    return f"{(b << 16) | a}\n", "".join(err)


# -- one observed execution ----------------------------------------------------

class Run:
    def __init__(self, exe: Path, n: int, W: int, proc, log: str, settings: dict):
        self.exe, self.n, self.W, self.settings = exe, n, W, settings
        self.rc, self.stdout, self.stderr = proc.returncode, proc.stdout, proc.stderr
        self.base = self.buffer = None
        self.timeout, self.stray_joins = False, 0
        self.events = []                      # in log order
        self.attempts, self.refused, self.tids, self.returned, self.swapped = {}, {}, {}, {}, set()
        self.joins, self.releases, self.aborts = [], [], []
        for line in log.splitlines():
            f = line.split()
            tag = f[0]
            self.events.append(f)
            if tag == "B":
                self.base = int(f[1], 16)
            elif tag == "S":
                self.buffer = (int(f[1]), int(f[2]), int(f[3]))
            elif tag == "A":
                self.attempts[int(f[1])] = dict(fn=int(f[2], 16), caller=int(f[3]), state=f[4:7])
            elif tag == "R":
                self.refused[int(f[1])] = (int(f[2]), bool(int(f[3])))
            elif tag == "T":
                self.tids[int(f[1])] = int(f[2])
            elif tag == "E":
                self.returned[int(f[1])] = (int(f[2]), f[3:6])
            elif tag == "J":
                self.joins.append(dict(idx=int(f[1]), attempts=int(f[2]), rc=int(f[3]), state=f[4:7]))
            elif tag == "F":
                self.releases.append(dict(how=f[1], tid=int(f[2]), rc=int(f[3])))
            elif tag == "G":
                self.swapped.add(int(f[1]))
            elif tag == "M":
                self.timeout = True
            elif tag == "X":
                self.aborts.append(f[1])
            elif tag == "U":
                self.stray_joins += 1

    def words(self) -> list:
        return [self.returned[i][0] if i in self.returned else None for i in range(self.W)]

    def receipt(self) -> dict:
        return {"label": "instrumented", "executable_sha256": sha256(self.exe), "configured_workers": self.W,
                "n": self.n, "starts_tried": len(self.attempts), "threads_started": len(self.tids),
                "starts_refused": len(self.refused), "joins": len(self.joins), "return_code": self.rc,
                "stdout": self.stdout[:80], **self.settings}


def check_threads(r: Run, start_symbol: str, *, calls: int = 1, mask: int = 0) -> None:
    """Exactly W starts of one start routine and W joins per parallel call, all workers alive together."""
    W = r.W
    total = W * calls
    require(len(r.attempts) == total, "start-count", f"{len(r.attempts)} thread starts, expected {total} (W={W}, n={r.n})")
    require(not r.timeout, "meeting-timeout", "the W workers of one call were never all alive together")
    want = [a + r.base for s, t, a in symbols(r.exe) if s == start_symbol and a is not None and t in "Tt"]
    require(len(want) == 1, "start-symbol", f"{start_symbol} is defined {len(want)} times")
    require({a["fn"] for a in r.attempts.values()} == set(want), "start-symbol",
            f"a thread does not run {start_symbol}")
    refused = set(r.refused)
    require(refused == {i for i in range(total) if mask >> i & 1} and all(f for _, f in r.refused.values()),
            "refusal", f"refused starts {sorted(refused)}, asked for mask {mask:#x}")
    accepted = set(range(total)) - refused
    require(set(r.tids) == accepted and set(r.returned) == accepted, "thread-missing",
            f"accepted {sorted(accepted)}, ran {sorted(r.tids)}, returned {sorted(r.returned)}")
    callers = {a["caller"] for a in r.attempts.values()}
    require(len(set(r.tids.values())) == len(r.tids) and not callers & set(r.tids.values()), "threads-not-distinct",
            f"thread ids {r.tids}, caller {callers}")
    joined = [j["idx"] for j in r.joins]
    require(sorted(joined) == sorted(accepted) and not r.stray_joins, "join-count",
            f"accepted {sorted(accepted)}, joined {joined}, unknown joins {r.stray_joins}")
    require(all(j["rc"] == 0 for j in r.joins), "join-failed", f"{r.joins}")
    require(all(j["attempts"] >= (j["idx"] // W + 1) * W for j in r.joins), "join-early",
            "a join happened before all W starts were tried")
    require(joined == sorted(joined), "join-order", f"join order {joined}")


def check_value(r: Run, want: str, code: str = "value") -> None:
    require(r.rc == 0 and r.stdout == want, code,
            f"n={r.n} W={r.W}: rc={r.rc} printed {r.stdout[:120]!r}, expected {want[:120]!r}; {r.stderr[-200:]!r}")


def check_buffer(r: Run, *, final: bool) -> None:
    """The input buffer stays as it was until the last join; `final`: it is then released, once."""
    require(r.buffer is not None, "buffer-unseen", "the fread destination was not found as a byte array of size n")
    events = r.events
    first_start = next(i for i, e in enumerate(events) if e[0] == "A")
    last_join = max(i for i, e in enumerate(events) if e[0] == "J")
    last_end = max(i for i, e in enumerate(events) if e[0] == "E")
    last = max(last_join, last_end)
    held = events[first_start][4:7]
    finals = [i for i, e in enumerate(events) if e[0] == "F" and (e[1] != "lean_dec_ref_cold" or int(e[3]) in (1, -1))]
    early = [events[i] for i in finals if i < last]
    require(not early, "early-release", f"the buffer was released before the last worker ended and was joined: {early}")
    for i, e in enumerate(events[: last + 1]):
        state = e[3:6] if e[0] == "E" else e[4:7] if e[0] in "AJ" else None
        if state is not None:
            require(state == held and held[1] == "248" and held[2] == str(r.n) and int(held[0]) != 0, "buffer-changed",
                    f"buffer (rc tag size) was {held} at the first start and {state} at event {i} ({e[0]})")
    workers = {t for t in r.tids.values()}
    require(not [x for x in r.releases if x["tid"] in workers], "worker-counts-refs",
            f"a worker released the buffer: {r.releases}")
    if final:
        require(bool(finals), "release-unseen", "no release of the buffer was observed, so its order shows nothing")


# -- builds ------------------------------------------------------------------

class Ctx:
    def __init__(self, root: Path, driver: Path, work: Path):
        self.root, self.driver, self.work = root, driver, work
        self.builds, self.stocks, self.files, self.receipts = {}, {}, {}, []
        self._observer = self._private = self._ready = None

    @property
    def observer(self) -> Path:
        if self._observer is None:
            cc = os.environ.get("CC") or shutil.which("cc") or shutil.which("gcc") or shutil.which("clang")
            require(bool(cc), "setup", "no C compiler for the observer")
            src, so = self.work / "observer.c", self.work / "observer.so"
            src.write_text(OBSERVER_C)
            p = run([cc, "-O1", "-fPIC", "-shared", "-pthread", "-DMEETING=60", str(src), "-o", str(so), "-ldl"])
            require(p.returncode == 0, "setup", f"observer does not compile: {p.stderr[-800:]}")
            self._observer = so
        return self._observer

    def file(self, data: bytes) -> Path:
        import hashlib
        key = hashlib.sha256(data).hexdigest()
        if key not in self.files:
            path = self.work / f"in-{key[:24]}"
            path.write_bytes(data)
            self.files[key] = path
        return self.files[key]

    def input(self, kind: str, n: int) -> tuple[Path, int]:
        data = content(kind, n)
        return self.file(data), adler(data)

    def stock(self, source: str) -> Path:
        """The same source through stock Lean: `lean -c` and `leanc`."""
        if source not in self.stocks:
            d = Path(tempfile.mkdtemp(dir=self.work, prefix="stock-"))
            (d / "adler.lean").write_text(source)
            p = run(["lean", f"--root={d}", "-c", str(d / "adler.c"), str(d / "adler.lean")], timeout=900, cwd=self.root)
            require(p.returncode == 0, "setup", f"stock lean failed: {(p.stdout + p.stderr)[-600:]}")
            p = run(["leanc", "-O3", "-o", str(d / "adler"), str(d / "adler.c")], timeout=900, cwd=self.root)
            require(p.returncode == 0, "setup", f"leanc failed: {p.stderr[-600:]}")
            self.stocks[source] = d / "adler"
        return self.stocks[source]

    def compile(self, source: str, flags: list, *, driver: Path | None = None, cwd: Path | None = None,
                cache: str = "cas", tag: str = "b") -> dict:
        d = Path(tempfile.mkdtemp(dir=self.work, prefix=f"{tag}-"))
        (d / "tmp").mkdir()
        (d / "out").mkdir()
        src, exe, rec = d / "adler.lean", d / "out" / "adler", d / "out" / "receipt.json"
        src.write_text(source)
        env = {k: v for k, v in os.environ.items() if not k.startswith(("LEAN_NATIVE_", "TURBO_LEAN_", "XDG_CACHE"))}
        env.update(LEAN_NATIVE_CACHE_DIR=str(self.work / cache), TMPDIR=str(d / "tmp"))
        p = run([str(driver or self.driver), "build-exe", str(src), "-o", str(exe), "--backend=hybrid",
                 "--enable-dataflow", "--lto=off", f"--backend-receipt={rec}", *flags],
                timeout=900, cwd=cwd or self.root, env=env)
        require(p.returncode == 0 and exe.exists(), "build", f"build {flags} failed: {p.stderr[-800:]}")
        require(rec.exists(), "build", "no build receipt")
        return {"exe": exe, "receipt": json.loads(rec.read_text()), "stderr": p.stderr}

    def build(self, W: int | None, source: str = FROZEN) -> dict:
        key = (W, source)
        if key not in self.builds:
            self.builds[key] = self.compile(source, [] if W is None else [f"{FLAG}={W}"])
        return self.builds[key]

    def parallel(self, W: int, source: str = FROZEN, built: dict | None = None) -> tuple[Path, str]:
        """The executable and its start routine; fails unless the receipt says parallel."""
        b = built or self.build(W, source)
        rec = b["receipt"]
        entries = rec.get(RECEIPT)
        require(isinstance(entries, list) and len(entries) == 1 and isinstance(entries[0], dict),
                "no-parallel-receipt", f"W={W}: {RECEIPT}={entries!r}, {REFUSED}={rec.get(REFUSED)!r}")
        e = entries[0]
        require(not rec.get(REFUSED), "receipt", "a parallel receipt also says refused")
        require(e.get("schedule") == SCHEDULE and e.get("workers") == W, "receipt",
                f"W={W}: schedule={e.get('schedule')!r} workers={e.get('workers')!r}")
        decl = e.get("decl")
        require(bool(decl) and e.get("worker") == decl + WORKER_SUFFIX, "receipt", f"decl/worker: {e!r}")
        for s in (decl, decl + WORKER_SUFFIX, decl + START_SUFFIX):
            require(sum(1 for n, t, a in symbols(b["exe"]) if n == s and a is not None and t in "TtW") == 1,
                    "receipt", f"symbol {s} is not defined exactly once in the executable")
        require(rec.get(DIGEST) == sha256(b["exe"]), "receipt", f"{DIGEST} is not the executable's digest")
        return b["exe"], decl + START_SUFFIX

    def observe(self, exe: Path, path: Path, W: int, *, refuse: int = 0, fail_join: int | None = None,
                swap: tuple | None = None, swap_args: bool = False) -> Run:
        fd, log = tempfile.mkstemp(dir=self.work, suffix=".log")
        os.close(fd)
        n = path.stat().st_size
        env = {**os.environ, "LD_PRELOAD": str(self.observer), "ADOBS_LOG": log, "ADOBS_W": str(W),
               "ADOBS_REFUSE": str(refuse), "ADOBS_SIZE": str(n)}
        if fail_join is not None:
            env["ADOBS_FAILJOIN"] = str(fail_join)
        if swap:
            env.update(ADOBS_SWAP_A=str(swap[0]), ADOBS_SWAP_B=str(swap[1]), ADOBS_SWAP_ARGS=str(int(swap_args)))
        proc = run([str(exe), str(path)], timeout=200, env=env)
        r = Run(exe, n, W, proc, Path(log).read_text(),
                {"refuse_mask": refuse, "fail_join": fail_join, "swap": swap, "swap_args": swap_args})
        os.unlink(log)
        require(r.base is not None, "setup", f"observer was not loaded (rc={r.rc}, {r.stderr[-300:]!r})")
        self.receipts.append(r.receipt())
        return r

    def ready(self) -> None:
        """The control every check leans on: the frozen program at W=4 is parallel and the observer sees it."""
        if self._ready is None:
            try:
                exe, start = self.parallel(4)
                path, want = self.input("random", UNEVEN)
                check_threads(self.observe(exe, path, 4), start)
                self._ready = True
            except Fail as e:
                if e.code == "no-parallel-receipt":     # say what was seen at run time too
                    r = self.observe(self.build(4)["exe"], self.input("random", UNEVEN)[0], 4)
                    e = Fail(e.code, f"{str(e)[len(e.code) + 3:]}; observed {len(r.attempts)} thread starts")
                self._ready = e
        if self._ready is not True:
            raise Fail(self._ready.code, f"control (frozen program, W=4): {self._ready}")

    def plain(self, exe: Path, path: Path):
        return run([str(exe), str(path)], timeout=200)

    def private_tree(self) -> Path:
        if self._private is None:
            dst, top = self.work / "compiler-copy", str(self.root)
            shutil.copytree(self.root, dst, symlinks=True, ignore=lambda d, names: {
                n for n in names if n == "lean-native-cas" or (n == ".git" and d == top)})
            self.lake_build(dst)
            self._private = dst
        return self._private

    @staticmethod
    def lake_build(tree: Path) -> None:
        p = run(["lake", "build", "lean-native"], timeout=3600, cwd=tree)
        require(p.returncode == 0, "setup", f"compiler rebuild failed: {(p.stdout + p.stderr)[-900:]}")


def rejects(code: str, fn) -> None:
    """A control: `fn` must fail, and for this reason."""
    try:
        fn()
    except Fail as e:
        require(e.code == code, "control", f"the control failed as [{e.code}], expected [{code}]: {e}")
        return
    raise Fail("control", f"the control passed; [{code}] can not be detected")


# -- the checks ----------------------------------------------------------------

def check1_values(ctx: Ctx) -> str:
    stock = ctx.stock(FROZEN)
    builds = {W: ctx.build(W)["exe"] for W in W_VALUES}
    wrong, runs = [], 0
    for n in LENGTHS:
        for kind in CONTENTS:
            path, want = ctx.input(kind, n)
            for who, exe in [("stock", stock), *((f"W={W}", e) for W, e in builds.items())]:
                p = ctx.plain(exe, path)
                runs += 1
                if not (p.returncode == 0 and p.stdout == f"{want}\n"):
                    wrong.append(f"{who} n={n} {kind}: rc={p.returncode} {p.stdout[:30]!r} != {want}")
    require(not wrong, "value", f"{len(wrong)} wrong of {runs}: {wrong[:4]}")
    # control: one changed byte must be noticed by the same comparison
    for n in (1, 5553, 2**24 + 7):
        data = bytearray(content("random", n))
        data[n // 2] ^= 1
        p = ctx.plain(builds[4], ctx.file(bytes(data)))
        require(p.stdout != f"{adler(content('random', n))}\n" and p.stdout == f"{adler(bytes(data))}\n", "control",
                f"a changed byte at n={n} was not noticed: {p.stdout!r}")
    return f"{runs} uninstrumented runs equal zlib.adler32, stock Lean included; changed-byte control noticed"


def check2_threads(ctx: Ctx) -> str:
    ctx.ready()
    seen = 0
    for W in W_PAR:
        exe, start = ctx.parallel(W)
        for n in LARGE:
            path, want = ctx.input("random", n)
            r = ctx.observe(exe, path, W)
            check_threads(r, start)
            check_value(r, f"{want}\n")
            seen += 1
        for n in TINY:
            path, want = ctx.input("ff", n)
            r = ctx.observe(exe, path, W)
            require(not r.attempts, "tiny-starts", f"W={W} n={n}: {len(r.attempts)} thread starts")
            check_value(r, f"{want}\n")
            rejects("start-count", lambda: check_threads(r, start))
        min_n = ctx.build(W)["receipt"][RECEIPT][0].get("min_n")
        if min_n is not None:
            require(isinstance(min_n, int) and 2 < min_n <= LARGE[0], "receipt", f"min_n={min_n!r}")
            for n, starts in ((min_n - 1, 0), (min_n, W)):
                path, want = ctx.input("random", n)
                r = ctx.observe(exe, path, W)
                require(len(r.attempts) == starts, "start-count",
                        f"W={W} n={n} (min_n={min_n}): {len(r.attempts)} starts, expected {starts}")
                check_value(r, f"{want}\n")
    return (f"{seen} large runs: W starts of one start routine, W joins in order, all W alive together; "
            f"n={TINY} start nothing (and the W-start checker rejects those runs)")


def require_owner(got: frozenset, k: int, p: int, where: str) -> None:
    require(bool(got), "gap", f"{where}: no thread's result depends on byte {p} (expected chunk {k})")
    require(len(got) == 1, "overlap", f"{where}: byte {p} is read by chunks {sorted(got)}")
    require(got == {k}, "range-order", f"{where}: byte {p} belongs to chunk {sorted(got)}, expected {k}")


def ranges_of(ctx: Ctx, exe: Path, start: str, n: int, W: int) -> list:
    """Which input positions each thread's returned word depends on, found by changing one byte of zeros."""
    fd, name = tempfile.mkstemp(dir=ctx.work, prefix="probe-")
    os.write(fd, bytes(n))
    path = Path(name)
    base = ctx.observe(exe, path, W)
    check_threads(base, start)
    baseline, memo = base.words(), {}

    def owners(p: int) -> frozenset:
        if p not in memo:
            os.pwrite(fd, b"\1", p)
            r = ctx.observe(exe, path, W)
            os.pwrite(fd, b"\0", p)
            check_threads(r, start)
            memo[p] = frozenset(k for k, (a, b) in enumerate(zip(baseline, r.words())) if a != b)
        return memo[p]

    def one(p: int, k: int) -> None:
        require_owner(owners(p), k, p, f"W={W} n={n}")

    try:
        ranges, s = [], 0
        for k in range(W):
            require(s < n, "empty-chunk", f"W={W} n={n}: chunk {k} has no byte left")
            one(s, k)
            lo, hi = s, n - 1
            while lo < hi:
                mid = (lo + hi + 1) // 2
                if k in owners(mid):
                    lo = mid
                else:
                    hi = mid - 1
            one(lo, k)
            ranges.append((s, lo + 1))
            s = lo + 1
        require(s == n, "gap", f"W={W} n={n}: the last chunk ends at {s}")
        rng = random.Random(SEED + W)
        for k, (a, b) in enumerate(ranges):
            for p in [(a + b) // 2, *(rng.randrange(a, b) for _ in range(4))]:
                one(p, k)
        return ranges
    finally:
        os.close(fd)


def exchanged(data: bytes, ranges: list, order: tuple) -> int:
    return adler(b"".join(data[slice(*ranges[k])] for k in order))


def check3_order(ctx: Ctx) -> str:
    ctx.ready()
    swaps = unchanged = 0
    for W in W_PAR:
        exe, start = ctx.parallel(W)
        ranges = ranges_of(ctx, exe, start, UNEVEN, W)
        # chunk k is filled with its own byte, so no two chunks' summaries are equal
        data = b"".join(bytes([7 * k + 3]) * (b - a) for k, (a, b) in enumerate(ranges))
        path, want = ctx.file(data), adler(data)
        base = ctx.observe(exe, path, W)
        check_threads(base, start)
        if base.stdout != f"{want}\n":
            orders = itertools.permutations(range(W)) if W <= 4 else (
                tuple({i: j, j: i}.get(k, k) for k in range(W)) for i in range(W) for j in range(i + 1, W))
            for order in orders:
                require(base.stdout != f"{exchanged(data, ranges, order)}\n", "wrong-order",
                        f"W={W}: the answer is that of the chunks in order {order}")
        check_value(base, f"{want}\n")
        pairs = sorted({(i, i + 1) for i in range(W - 1)} | {(0, W - 1)})
        for i, j in pairs:
            for args in (False, True):
                what = "start values (argument objects)" if args else "results"
                r = ctx.observe(exe, path, W, swap=(i, j), swap_args=args)
                check_threads(r, start)
                require(r.swapped == {i, j}, "control", f"W={W}: the exchange of {i},{j} did not happen")
                require(r.rc == 0 and r.stdout.strip().isdigit(), "exit-code", f"{r.rc} {r.stderr[-200:]!r}")
                require(r.stdout != f"{want}\n", "swap-unseen",
                        f"W={W}: exchanging the {what} of chunks {i},{j} left the answer right")
                swaps += 1
        # control the other way round: exchanging two equal results must change nothing
        same = bytes([5]) * 2**20
        path = ctx.file(same)
        base = ctx.observe(exe, path, W)
        words = base.words()
        equal = [(i, j) for i in range(W) for j in range(i + 1, W) if words[i] == words[j]]
        if equal:
            r = ctx.observe(exe, path, W, swap=equal[0])
            check_value(r, f"{adler(same)}\n", "control")
            unchanged += 1
    require(unchanged > 0, "control", "no W gave two equal chunk results on constant input")
    return (f"{swaps} exchanges of two chunks' results or argument objects all changed the answer; "
            f"{unchanged} exchanges of equal results (the other control) did not")


def check4_split(ctx: Ctx) -> str:
    for code, got in (("gap", frozenset()), ("overlap", frozenset({0, 1})), ("range-order", frozenset({1}))):
        rejects(code, lambda: require_owner(got, 0, 0, "control"))
    ctx.ready()
    notes = []
    for W in W_PAR:
        exe, start = ctx.parallel(W)
        for n in (UNEVEN, *((2**24 + 7,) if W in (3, 16) else ())):
            require(n % W != 0, "setup", f"{n} is divisible by {W}")
            ranges = ranges_of(ctx, exe, start, n, W)
            sizes = sorted({b - a for a, b in ranges})
            notes.append(f"W={W} n={n} lengths {sizes}")
    return "chunks in start order are contiguous, once, without gap or overlap; " + "; ".join(notes)


def check5_refusals(ctx: Ctx) -> str:
    ctx.ready()
    W = 4
    exe, start = ctx.parallel(W)
    patterns = 0
    for kind, n in (("random", UNEVEN), ("ff", 2**24 + 7)):
        path, want = ctx.input(kind, n)
        for mask in range(2**W):
            r = ctx.observe(exe, path, W, refuse=mask)
            check_threads(r, start, mask=mask)
            check_value(r, f"{want}\n", "refused-value")
            patterns += 1
    path, want = ctx.input("random", UNEVEN)
    unrefused = ctx.observe(exe, path, W)
    rejects("refusal", lambda: check_threads(unrefused, start, mask=1))
    rejects("refused-value", lambda: check_value(unrefused, "0\n", "refused-value"))

    def aborted(r: Run) -> None:
        require(any(j["rc"] != 0 for j in r.joins), "join-not-failed", f"no join failed ({len(r.joins)} joins)")
        require("exe" in r.aborts, "no-abort", f"abort was not called from the executable: {r.aborts}, rc={r.rc}")
        require(not r.stdout, "result-printed", f"stdout {r.stdout[:40]!r}")
        require(r.rc in (-6, 134), "exit-code", f"return code {r.rc}, expected SIGABRT")

    for k in range(W):
        aborted(ctx.observe(exe, path, W, fail_join=k))
    rejects("join-not-failed", lambda: aborted(ctx.observe(exe, path, W)))
    return f"{patterns} runs over all 16 refusal patterns right; each of the 4 failed joins aborts, prints nothing"


def check6_buffer(ctx: Ctx) -> str:
    # values of the callers first: they hold with or without threads
    paths = [ctx.input("random", n) for n in (1, UNEVEN, 2**24 + 7)]
    for name, source in CALLERS.items():
        exe, stock = ctx.build(4, source)["exe"], ctx.stock(source)
        for path, _ in paths:
            p, q = ctx.plain(exe, path), ctx.plain(stock, path)
            require(q.returncode == 0, "setup", f"stock {name} failed: {q.stderr[-300:]!r}")
            require((p.returncode, p.stdout, p.stderr) == (q.returncode, q.stdout, q.stderr), "caller-value",
                    f"{name} n={path.stat().st_size}: rc={p.returncode} {p.stdout[:120]!r} != stock {q.stdout[:120]!r}")
    ctx.ready()
    runs = 0
    for W in (2, 4, 16):
        exe, start = ctx.parallel(W)
        for n in LARGE:
            path, want = ctx.input("random", n)
            r = ctx.observe(exe, path, W)
            check_threads(r, start)
            check_value(r, f"{want}\n")
            check_buffer(r, final=True)
            runs += 1
    # control: the same record with the release moved in front of the last join must be rejected
    moved = next(i for i, e in enumerate(r.events) if e[0] == "F" and int(e[3]) in (1, -1))
    release = r.events.pop(moved)
    r.events.insert(max(i for i, e in enumerate(r.events) if e[0] == "J"), release)
    rejects("early-release", lambda: check_buffer(r, final=True))
    for name, source in CALLERS.items():
        exe, start = ctx.parallel(4, source)
        path = paths[1][0]
        r = ctx.observe(exe, path, 4)
        calls = len(r.attempts) // 4            # Lean may merge equal calls, so only a lower bound
        require(calls >= 2, "start-count", f"{name}: {len(r.attempts)} starts for two or more calls at W=4")
        check_threads(r, start, calls=calls)
        want = ctx.plain(ctx.stock(source), path).stdout
        check_value(r, want, "caller-value")
        require(not [x for x in r.releases if x["tid"] in set(r.tids.values())], "worker-counts-refs",
                f"{name}: a worker released the buffer: {r.releases}")
        require(r.buffer is not None, "buffer-unseen", f"{name}: input buffer not found")
        # no release until the first call, which reads the file's own buffer, has joined
        first = [i for i, e in enumerate(r.events) if e[0] == "J"][3]
        early = [e for e in r.events[:first] if e[0] == "F" and (e[1] != "lean_dec_ref_cold" or int(e[3]) in (1, -1))]
        require(not early, "early-release", f"{name}: {early}")
    return (f"{runs} runs: buffer unchanged (rc, tag, size) at every start, worker end and join, released after the "
            f"last join; {len(CALLERS)} callers that reuse it (one unshared, two shared) equal stock")


def check7_receipt(ctx: Ctx) -> str:
    anchors = []
    for name, spec in p1.PATCHES.items():
        try:
            p1.find_anchor(ctx.root, spec[0], spec[1])
        except p1.Fail as e:
            anchors.append(f"{name}: {e}")
    require(not anchors, "patch-anchor", " | ".join(anchors))
    path, want = ctx.input("random", UNEVEN)

    def sequential(b: dict, where: str, reason: str | None) -> None:
        rec = b["receipt"]
        if reason is None:
            require(not rec.get(RECEIPT) and not rec.get(REFUSED), "receipt", f"{where}: {rec.get(RECEIPT)!r}")
        else:
            require(rec.get(RECEIPT) == [], "receipt", f"{where}: {RECEIPT}={rec.get(RECEIPT)!r}, expected []")
            require(rec.get(REFUSED) == reason, "reason", f"{where}: {REFUSED}={rec.get(REFUSED)!r} != {reason!r}")
            require(rec.get(DIGEST) == sha256(b["exe"]), "receipt", f"{where}: wrong {DIGEST}")
        r = ctx.observe(b["exe"], path, 4)
        require(not r.attempts, "disabled-starts", f"{where}: {len(r.attempts)} thread starts")
        check_value(r, f"{want}\n")

    rejects("receipt", lambda: sequential(ctx.build(4), "control", None))
    for W in (None, 1):
        sequential(ctx.build(W), f"flag {'absent' if W is None else '=1'}", None)
    ctx.ready()
    names = []
    for W in W_PAR:
        _, start = ctx.parallel(W)
        names.append(f"W={W} {ctx.build(W)['receipt'][RECEIPT][0]['decl']}")
    # requirement 5: the same loop under other names is still found
    exe, start = ctx.parallel(4, RENAMED)
    r = ctx.observe(exe, path, 4)
    check_threads(r, start)
    check_value(r, f"{want}\n")
    # control: the receipt checker rejects a receipt with the wrong W
    b = ctx.build(4)
    bad = dict(b, receipt={**b["receipt"], RECEIPT: [{**b["receipt"][RECEIPT][0], "workers": 3}]})
    rejects("receipt", lambda: ctx.parallel(4, built=bad))
    tree = ctx.private_tree()
    driver = tree / ".lake/build/bin/lean-native"
    ctx.parallel(4, built=ctx.compile(FROZEN, [f"{FLAG}=4"], driver=driver, cwd=tree, cache="cas-copy", tag="copy"))
    broken = []
    for name, (glob, func, mode, text, reason) in p1.PATCHES.items():
        target, original = p1.apply_patch(tree, glob, func, mode, text)
        try:
            ctx.lake_build(tree)
            b = ctx.compile(FROZEN, [f"{FLAG}=4"], driver=driver, cwd=tree, cache=f"cas-{name}", tag=name)
            sequential(b, name, reason)
        except Fail as e:
            broken.append(f"{name}: {e}")
        finally:
            target.write_text(original)
    require(not broken, "disable", " | ".join(broken))
    return f"receipts ({'; '.join(names)}); flag absent, W=1 and {len(p1.PATCHES)} disabled compilers start nothing"


def check8_near_misses(ctx: Ctx) -> str:
    data = near_miss_input()
    path, broken, reasons = ctx.file(data), [], []
    for name, source in NEAR_MISSES.items():
        try:
            out, err = near_miss_oracle(name, data)
            require(out != f"{adler(data)}\n" or bool(err), "control", "the near miss behaves like Adler-32")
            stock = ctx.plain(ctx.stock(source), path)
            require((stock.stdout, stock.stderr) == (out, err), "setup", f"stock differs from the oracle: {stock.stdout!r}")
            b = ctx.build(4, source)
            p = ctx.plain(b["exe"], path)
            require((p.returncode, p.stdout, p.stderr) == (0, out, err), "near-miss-value",
                    f"rc={p.returncode} {p.stdout[:60]!r} != {out!r} (stderr equal: {p.stderr == err})")
            r = ctx.observe(b["exe"], path, 4)
            require(not r.attempts, "near-miss-starts", f"{len(r.attempts)} thread starts")
            rec = b["receipt"]
            require(rec.get(RECEIPT) == [], "near-miss-receipt", f"{RECEIPT}={rec.get(RECEIPT)!r}, expected []")
            reason = rec.get(REFUSED)
            require(isinstance(reason, str) and bool(reason.strip()), "near-miss-reason", f"no stated reason: {reason!r}")
            reasons.append(f"{name}: {reason}")
        except Fail as e:
            broken.append((e.code, f"{name}: {e}"))
    require(not broken, broken[0][0] if broken else "", " | ".join(m for _, m in broken))
    ctx.ready()
    return "right value, no thread, stated reason (" + "; ".join(reasons) + ")"


CHECKS = [
    ("1-values", check1_values),
    ("2-threads", check2_threads),
    ("3-order", check3_order),
    ("4-uneven-split", check4_split),
    ("5-refused-and-failed-join", check5_refusals),
    ("6-buffer", check6_buffer),
    ("7-receipt-and-disable", check7_receipt),
    ("8-near-misses", check8_near_misses),
]


def main() -> int:
    ap = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    ap.add_argument("--lean-native", type=Path, default=p1.repo_root(), help="repository root")
    ap.add_argument("--driver", type=Path, help="built lean-native binary")
    ap.add_argument("--only", action="append", help="run some checks; the others count as failed")
    ap.add_argument("--json", type=Path, help="write results and run receipts")
    ap.add_argument("--keep", action="store_true", help="keep the work directory")
    args = ap.parse_args()
    root = args.lean_native.resolve()
    driver = (args.driver or root / ".lake/build/bin/lean-native").resolve()
    work = Path(tempfile.mkdtemp(prefix="par-adler32-"))
    ctx = Ctx(root, driver, work)
    results = []
    try:
        for name, fn in CHECKS:
            code = None
            try:
                require(args.only is None or name in args.only or name.split("-")[0] in args.only,
                        "not-run", "not run (--only)")
                require(driver.is_file(), "setup", f"driver not built: {driver}")
                import hashlib
                require(hashlib.sha256(FROZEN.encode()).hexdigest() == FROZEN_SHA, "setup", "frozen program changed")
                ok, detail = True, fn(ctx)
            except Fail as e:
                ok, detail, code = False, str(e), e.code
            except Exception as e:
                ok, detail, code = False, f"{type(e).__name__}: {e}", "error"
            results.append({"check": name, "pass": ok, "code": code, "detail": detail})
            print(f"{name}: {'PASS' if ok else 'FAIL'} {detail}", flush=True)
    finally:
        if args.json:
            args.json.write_text(json.dumps({"results": results, "run_receipts": ctx.receipts}, indent=1) + "\n")
        if args.keep:
            print(f"work directory kept: {work}")
        else:
            shutil.rmtree(work, ignore_errors=True)
    passed = sum(r["pass"] for r in results)
    codes = sorted({r["code"] for r in results if r["code"]})
    print(f"par_adler32: {'PASS' if passed == len(CHECKS) else 'FAIL'} {passed}/{len(CHECKS)}"
          + (f" failure codes: {codes}" if codes else ""))
    return 0 if passed == len(CHECKS) else 1


if __name__ == "__main__":
    sys.exit(main())
