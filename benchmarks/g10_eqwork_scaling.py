#!/usr/bin/env python3
"""WL-PAR-MIXSUM 64-cell equal-work scaling harness.

Compiles benchmarks/G10EqWork.lean through production `lean-native build-exe`
(`--backend=hybrid --lto=off --opt -O3`, without `--enable-dataflow`) so both
measured arms run the same compiled kernel. Compile time is recorded once,
separate from every execution sample. The backend receipt is kept and
summarized in the report.

Protocol (WL-PAR-MIXSUM):
  sizes   = [1024, 65536, 4194304, 100000000]
  workers = 1..16
  warmup_runs = 1 (validated), then per round one A/A pair and one A/B pair.
  A/B launch order alternates: seq then par on even rounds, par then seq
  on odd rounds. Stored ab_samples are normalized to [seq, par].
  ab_launch_orders records the actual order ("AB" or "BA").

Both arms call `ln_pool_eqwork`: `seq` with W = 1 (inline, no team) and `par`
with W = 2..16 (W threads, one chunk each). Per-index work is a SplitMix64
finalizer, so no closed form exists and the A/B pair measures multi-core
scaling of one loop rather than two different algorithms.

Every run must match the Python oracle digest for its n
(sum of mix64(i) for i in 0 ..< n, mod 2^64), work_units = n, error_count = 0,
fallback = 0 and status = 0. n = 4194304 must equal 10260985926281138929.

`steady_ns` is the in-process shot time (fork/join, no process launch).
`wall_time_ns` is the whole child process. Gains and the noise floor use
`steady_ns`. `peak_rss_bytes` is that child's GNU `time -f %M` (KiB * 1024),
written with `-o` under `LC_ALL=C` so it never mixes with child stderr.

Measurement scope (`measurement_scope` =
`shared_c_splitmix64_chunk_kernel_w1_vs_w2_16_equal_work_loop_scaling`,
`equal_work_loop_scaling` = true).

Gate A (mechanism): the linked binary keeps exactly one `ln_eqwork_chunk`
definition whose disassembly still contains the full mix chain, and no
closed-form magic constant. Gate B (property): `steady_ns` of the sequential
arm is proportional to n. Gate C (property): the digest is identical across
W = 1..16, equal to the memoized Python oracle, and equal to the fixture's
independent pure-Lean `ref` fold.

W = 9..16 needs 16 online CPUs (`ln_pool_eqwork` refuses with status 2 when
`sysconf(_SC_NPROCESSORS_ONLN) < w`). The harness fails fast unless
`--allow-oversubscribe-fallback` is set. That flag only bypasses CPU
preflight; the runtime still fails closed with `status=2`.

`--workers` must contain 1: the W = 1 cell is the sequential baseline of every
size and is never substituted by another width. `--warmup` must be at least 1.
On a host with fewer than 2 online CPUs the W = 2 probes are dropped instead of
asserting a digest the runtime refuses to produce.
"""
import argparse
import functools
import hashlib
import json
import multiprocessing
import os
import re
import shutil
import signal
import statistics
import subprocess
import sys
import tempfile
import time
from pathlib import Path

MASK = (1 << 64) - 1
UINT64_MAX = (1 << 64) - 1
CANON_N = 4194304
CANON_DIGEST = 10260985926281138929
MEASUREMENT_SCOPE = "shared_c_splitmix64_chunk_kernel_w1_vs_w2_16_equal_work_loop_scaling"
EQUAL_WORK_LOOP_SCALING = True
DEFAULT_SIZES = [1024, 65536, 4194304, 100000000]
DEFAULT_WORKERS = list(range(1, 17))
RUN_TIMEOUT = 900
ORACLE_CHUNK = 1 << 20
ORACLE_FANOUT_MIN_N = 1 << 24
RSS_SLACK_BYTES = 16 * 1024 * 1024
GATE_B_MIN_N = 1 << 20
LINE = re.compile(
    r"^digest=(\d+) work_units=(\d+) error_count=(\d+) fallback=(\d+) "
    r"status=(\d+) steady_ns=(\d+)$"
)
DIGEST_TABLE = {
    0: 0,
    1: 16294208416658607535,
    1024: 11314274931070665236,
    65536: 13571474533628603980,
    4194304: 10260985926281138929,
    100000000: 4400208849017623713,
}
REQUIRED_CONSTANTS = (
    "movabs $0x9e3779b97f4a7c15",
    "movabs $0xbf58476d1ce4e5b9",
    "movabs $0x94d049bb133111eb",
)
REQUIRED_SHIFTS = ("shr $0x1e", "shr $0x1b", "shr $0x1f")
FORBIDDEN_CONSTANT = "movabs $0x5555555555555556"


def mix64(i):
    z = (i + 0x9E3779B97F4A7C15) & MASK
    z = ((z ^ (z >> 30)) * 0xBF58476D1CE4E5B9) & MASK
    z = ((z ^ (z >> 27)) * 0x94D049BB133111EB) & MASK
    return z ^ (z >> 31)


def _oracle_span(bounds):
    lo, hi = bounds
    acc = 0
    for i in range(lo, hi):
        acc = (acc + mix64(i)) & MASK
    return acc


@functools.lru_cache(maxsize=None)
def ground_truth(n):
    """Memoized oracle: one evaluation per distinct size, fanned out when large."""
    if n <= 0:
        return 0
    cpus = os.cpu_count() or 1
    if n < ORACLE_FANOUT_MIN_N or cpus < 2:
        return _oracle_span((0, n))
    spans = [(lo, min(lo + ORACLE_CHUNK, n)) for lo in range(0, n, ORACLE_CHUNK)]
    ctx = multiprocessing.get_context("fork")
    with ctx.Pool(processes=min(len(spans), cpus)) as pool:
        parts = pool.map(_oracle_span, spans)
    return sum(parts) & MASK


def repo_root():
    return Path(__file__).resolve().parent.parent


def find_driver(explicit):
    if explicit:
        path = Path(explicit)
        if not path.is_file():
            sys.exit("lean-native binary not found: %s" % path)
        return path
    path = repo_root() / ".lake" / "build" / "bin" / "lean-native"
    if path.is_file():
        return path
    env_driver = os.environ.get("LEAN_NATIVE_DRIVER", "")
    if env_driver and Path(env_driver).is_file():
        return Path(env_driver)
    sys.exit("lean-native binary not found (pass --driver)")


def available_cpus():
    try:
        return sorted(os.sched_getaffinity(0))
    except AttributeError:
        return list(range(os.cpu_count() or 1))


def online_cpus():
    try:
        return int(os.sysconf("SC_NPROCESSORS_ONLN"))
    except (ValueError, OSError, AttributeError):
        return os.cpu_count() or 1


def parse_positive_list(text, name, lo, hi):
    if text.strip() == "":
        raise SystemExit("%s is empty" % name)
    out = []
    for part in text.split(","):
        part = part.strip()
        if part == "":
            raise SystemExit("%s has an empty entry" % name)
        try:
            value = int(part, 10)
        except ValueError:
            raise SystemExit("%s entry %r is not an integer" % (name, part))
        if value < lo or value > hi:
            raise SystemExit("%s entry %s outside %s..%s" % (name, value, lo, hi))
        out.append(value)
    return out


def runtime_search_dirs(driver, env_dir):
    """Mirror of `BuildExe.defaultRuntimeSearchDirs` (WIRE_CONTRACT.md 1.1)."""
    dirs = []
    if env_dir:
        dirs.append(Path(env_dir))
    dirs += [
        Path("/opt/leanci-nix/share/lean-native/runtime"),
        Path("/opt/leanci-nix/runtime"),
    ]
    bin_dir = Path(driver).resolve().parent
    dirs.append(bin_dir / ".." / "share" / "lean-native" / "runtime")
    dirs.append(Path("runtime"))
    dirs += [
        bin_dir / ".." / ".." / ".." / "runtime",
        bin_dir / ".." / "runtime",
        bin_dir / "runtime",
    ]
    return dirs


def resolve_runtime_artifact(driver, env_dir, lto_mode="off", stem="lean_native_rt"):
    """Mirror of `BuildExe.findRuntimeArtifact`: prebuilt first, then C source."""
    pre_ext = "bc" if lto_mode == "thin" else "o"
    dirs = runtime_search_dirs(driver, env_dir)
    for directory in dirs:
        cand = directory / ("%s.%s" % (stem, pre_ext))
        if cand.is_file() and cand.stat().st_size > 0:
            return ("prebuilt_%s" % pre_ext, cand)
    for directory in dirs:
        cand = directory / ("%s.c" % stem)
        if cand.is_file() and cand.stat().st_size > 0:
            return ("c_source", cand)
    return (None, None)


def _repo_relative(path):
    try:
        return str(path.resolve().relative_to(repo_root()))
    except ValueError:
        return str(path)


def compile_fixture(driver, src, out_bin):
    """Hybrid build with dataflow OFF and the optimization level pinned."""
    receipt_path = out_bin.with_suffix(".receipt.json")
    argv = [
        str(driver), "build-exe", str(src), "-o", str(out_bin),
        "--backend=hybrid", "--lto=off", "--opt", "-O3",
        "--backend-receipt", str(receipt_path),
    ]
    env = os.environ.copy()
    env["LEAN_NUM_THREADS"] = "1"
    env["LEAN_NATIVE_TELEMETRY"] = "off"
    runtime_dir = str(repo_root() / "runtime")
    env["LEAN_NATIVE_RUNTIME_DIR"] = runtime_dir
    kind, path = resolve_runtime_artifact(driver, runtime_dir, "off")
    if kind != "c_source":
        raise SystemExit(
            "runtime artifact is %s (%s); the receipt must measure the reviewed "
            "runtime/lean_native_rt.c" % (kind, path)
        )
    t0 = time.perf_counter()
    proc = subprocess.run(
        argv, capture_output=True, text=True, env=env, timeout=RUN_TIMEOUT,
        cwd=str(repo_root()),
    )
    compile_ms = int((time.perf_counter() - t0) * 1000)
    if proc.returncode != 0 or not out_bin.is_file() or not receipt_path.is_file():
        detail = (proc.stderr or proc.stdout or "").strip()
        raise SystemExit("build-exe failed (%s): %s" % (proc.returncode, detail[-2000:]))
    receipt = json.loads(receipt_path.read_text(encoding="utf-8"))
    if receipt.get("enable_dataflow") not in (False, 0, "false"):
        raise SystemExit("backend receipt enable_dataflow is not false: %s" % receipt.get("enable_dataflow"))
    rewritten = receipt.get("dataflow_rewritten")
    if rewritten not in (0, None):
        raise SystemExit("backend receipt dataflow_rewritten=%s; arms would not be equal work" % rewritten)
    provenance = {
        "kind": kind,
        "path": _repo_relative(path),
        "sha256": hashlib.sha256(path.read_bytes()).hexdigest(),
        "opt_flag": "-O3",
        "lto_mode": "off",
        "backend": "hybrid",
        "compile_argv": argv,
    }
    return compile_ms, receipt, provenance


def receipt_summary(receipt):
    keys = (
        "backend", "module", "lto_mode", "enable_dataflow", "dataflow_rewritten",
        "dataflow_fallback", "proved_count", "compiled_count", "fallback_count",
        "fully_proved_closure", "unexplained_fallback_count",
    )
    return {k: receipt.get(k) for k in keys if k in receipt}


def parse_line(text):
    lines = [ln.strip() for ln in text.splitlines() if ln.strip()]
    if len(lines) != 1:
        raise SystemExit("expected one stdout line, got %r" % text)
    m = LINE.match(lines[0])
    if not m:
        raise SystemExit("unparsed stdout: %r" % lines[0])
    digest, units, err, fb, status, steady = (int(g) for g in m.groups())
    return {
        "digest": digest, "work_units": units, "error_count": err,
        "fallback": fb, "status": status, "steady_ns": steady,
    }


def pin_prefix(workers):
    taskset = shutil.which("taskset")
    if not taskset:
        return []
    cpus = available_cpus()
    width = max(1, min(workers, len(cpus)))
    mask = ",".join(str(c) for c in cpus[:width])
    return [taskset, "-c", mask]


def parse_time_rss_file(path):
    """GNU time `-o` writes `%M` alone. Locale verbose text is not used."""
    try:
        text = Path(path).read_text(encoding="utf-8", errors="replace")
    except OSError:
        return None
    for line in reversed(text.splitlines()):
        line = line.strip()
        if line.isdigit():
            return int(line) * 1024
    return None


def kill_group(proc):
    try:
        os.killpg(proc.pid, signal.SIGKILL)
    except (ProcessLookupError, PermissionError):
        proc.kill()
    try:
        proc.communicate(timeout=5)
    except subprocess.TimeoutExpired:
        pass


def run_once(binary, mode, n, workers, iters=1, launch_log=None, timeout=None, raw=False):
    if raw:
        inner = [str(binary), str(mode), str(n), str(workers)]
    else:
        inner = pin_prefix(workers if mode == "par" else 1) + [
            str(binary), mode, str(n), str(workers), str(iters),
        ]
    # GNU `time -f %M -o <file>` is the per-child peak (KiB), kept off stderr.
    time_bin = "/usr/bin/time"
    if not Path(time_bin).is_file():
        raise SystemExit("GNU time is required at %s" % time_bin)
    limit = RUN_TIMEOUT if timeout is None else timeout
    if launch_log is not None:
        launch_log.append((mode, n, workers))
    rss_fd, rss_path = tempfile.mkstemp(prefix="g10eqwork-rss-")
    os.close(rss_fd)
    argv = [time_bin, "-f", "%M", "-o", rss_path, *inner]
    env = os.environ.copy()
    env["LC_ALL"] = "C"
    t0 = time.perf_counter_ns()
    proc = subprocess.Popen(
        argv, stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True,
        start_new_session=True, env=env,
    )
    try:
        try:
            stdout, stderr = proc.communicate(timeout=limit)
        except subprocess.TimeoutExpired:
            kill_group(proc)
            raise SystemExit("binary timed out after %ss: %s" % (limit, inner))
        wall = time.perf_counter_ns() - t0
        rss = parse_time_rss_file(rss_path)
        if rss is None:
            raise SystemExit("no per-child RSS from /usr/bin/time -f %%M -o: %s" % rss_path)
        if proc.returncode != 0:
            raise SystemExit("binary failed (%s): %s" % (proc.returncode, (stderr or "").strip()[-500:]))
        row = parse_line(stdout)
        row["wall_time_ns"] = wall
        row["peak_rss_bytes"] = rss
        row["mode"] = mode
        return row
    finally:
        try:
            os.unlink(rss_path)
        except OSError:
            pass


def check_row(row, n, expect_fallback, expect_status=0):
    problems = []
    if row["digest"] != ground_truth(n):
        problems.append("digest %s != %s" % (row["digest"], ground_truth(n)))
    if row["work_units"] != n:
        problems.append("work_units %s != %s" % (row["work_units"], n))
    if row["error_count"] != 0:
        problems.append("error_count %s" % row["error_count"])
    if row["fallback"] != (1 if expect_fallback else 0):
        problems.append("fallback %s" % row["fallback"])
    if row.get("status", 0) != expect_status:
        problems.append("status %s != %s" % (row.get("status"), expect_status))
    if n == CANON_N and row["digest"] != CANON_DIGEST:
        problems.append("canonical digest mismatch")
    if row.get("steady_ns", 1) <= 0:
        problems.append("steady_ns %s" % row.get("steady_ns"))
    if row.get("peak_rss_bytes", 1) <= 0:
        problems.append("peak_rss_bytes %s" % row.get("peak_rss_bytes"))
    return problems


def permille(num, den):
    if den <= 0:
        return 0
    return (num * 1000) // den


def gate_b_ratio(binary, n_small, n_big, rounds=7, iters=3):
    """Median of per-round ratios of the sequential arm, sizes interleaved.

    Per-child throughput on a shared host moves by up to 2x between processes,
    so one pair of samples is not evidence. Every round measures both sizes
    back to back, alternating which one goes first, which cancels slow drift,
    and every child runs `iters` shots so fixed per-child overhead shrinks
    relative to kernel work. Returns the median ratio, every round ratio and
    the two median steady times.
    """
    warm_small = run_once(binary, "seq", n_small, 1, iters=iters)
    warm_big = run_once(binary, "seq", n_big, 1, iters=iters)
    for row, n in ((warm_small, n_small), (warm_big, n_big)):
        bad = check_row(row, n, False, 0)
        if bad:
            raise SystemExit("gate B warmup n=%s: %s" % (n, "; ".join(bad)))
    ratios, small_ns, big_ns = [], [], []
    for i in range(rounds):
        if i % 2 == 0:
            small = run_once(binary, "seq", n_small, 1, iters=iters)
            big = run_once(binary, "seq", n_big, 1, iters=iters)
        else:
            big = run_once(binary, "seq", n_big, 1, iters=iters)
            small = run_once(binary, "seq", n_small, 1, iters=iters)
        for row, n in ((small, n_small), (big, n_big)):
            bad = check_row(row, n, False, 0)
            if bad:
                raise SystemExit("gate B sample n=%s: %s" % (n, "; ".join(bad)))
        if small["steady_ns"] <= 0 or big["steady_ns"] <= 0:
            raise SystemExit("gate B non-positive steady_ns at n=%s..%s" % (n_small, n_big))
        ratios.append((big["steady_ns"] / small["steady_ns"]) / (n_big / n_small))
        small_ns.append(small["steady_ns"])
        big_ns.append(big["steady_ns"])
    return (statistics.median(ratios), ratios,
            statistics.median(small_ns), statistics.median(big_ns))


def gate_a(binary):
    """Mechanism gate: one real loop, full mix chain, no closed-form constant."""
    nm = shutil.which("nm")
    objdump = shutil.which("objdump")
    if not nm or not objdump:
        return {"verdict": "unavailable", "reason": "nm or objdump missing"}
    syms = subprocess.run([nm, "--defined-only", str(binary)], capture_output=True, text=True)
    if syms.returncode != 0:
        return {"verdict": "unavailable", "reason": "nm failed: %s" % (syms.stderr or "").strip()[-200:]}
    defs = []
    for line in syms.stdout.splitlines():
        parts = line.split()
        if len(parts) >= 3 and parts[-1] == "ln_eqwork_chunk" and parts[-2] in ("T", "t"):
            defs.append(line.strip())
    if not defs:
        return {
            "verdict": "unavailable",
            "reason": "ln_eqwork_chunk absent from the symbol table",
            "symbol_definitions": 0,
        }
    dis = subprocess.run([objdump, "-d", "--no-show-raw-insn", str(binary)],
                         capture_output=True, text=True)
    if dis.returncode != 0:
        return {"verdict": "unavailable", "reason": "objdump failed: %s" % (dis.stderr or "").strip()[-200:]}
    text = dis.stdout
    body = []
    inside = False
    for line in text.splitlines():
        if line.endswith("<ln_eqwork_chunk>:"):
            inside = True
            continue
        if inside:
            if line.strip() == "":
                break
            body.append(line)
    body_text = re.sub(r"\s+", " ", "\n".join(body).lower())
    mnemonics = []
    backward_jump = False
    for line in body:
        parts = line.split("\t")
        if len(parts) < 2:
            continue
        addr = parts[0].strip().rstrip(":")
        rest = parts[1].split()
        if not rest:
            continue
        mnem = rest[0]
        mnemonics.append(mnem)
        if mnem.startswith("j") and mnem != "jmp" and len(rest) >= 2:
            target = rest[1]
            try:
                if int(target, 16) < int(addr, 16):
                    backward_jump = True
            except ValueError:
                pass
    imul_count = sum(1 for m in mnemonics if m.startswith("imul"))
    call_sites = text.count("<ln_eqwork_chunk>")
    call_refs = sum(1 for line in text.splitlines() if "call" in line and "<ln_eqwork_chunk" in line)
    missing = [c for c in REQUIRED_CONSTANTS if c not in body_text]
    missing += [s for s in REQUIRED_SHIFTS if s not in body_text]
    forbidden = [FORBIDDEN_CONSTANT] if FORBIDDEN_CONSTANT in body_text else []
    forbidden += [m for m in mnemonics if m.startswith("div") or m.startswith("idiv")]
    problems = []
    if len(defs) != 1:
        problems.append("symbol definitions %s" % len(defs))
    if missing:
        problems.append("missing %s" % ", ".join(missing))
    if forbidden:
        problems.append("forbidden %s" % ", ".join(sorted(set(forbidden))))
    if imul_count < 2:
        problems.append("imul count %s" % imul_count)
    if not backward_jump:
        problems.append("no backward conditional jump")
    if call_refs < 2:
        problems.append("call sites %s" % call_refs)
    verdict = "pass" if not problems else "fail"
    return {
        "verdict": verdict,
        "problems": problems,
        "symbol_definitions": len(defs),
        "imul_count": imul_count,
        "call_sites": call_refs,
        "symbol_mentions": call_sites,
        "backward_jump": backward_jump,
    }


def gate_b(small, big, ratio=None):
    """Property gate: steady_ns of the sequential arm is proportional to n."""
    if small["steady_ns"] <= 0 or big["steady_ns"] <= 0:
        return {"verdict": "fail", "reason": "non-positive steady_ns"}
    if not big["steady_ns"] > small["steady_ns"]:
        return {"verdict": "fail", "reason": "steady_ns not increasing"}
    if ratio is None:
        ratio = (big["steady_ns"] / small["steady_ns"]) / (big["n"] / small["n"])
    ok = 0.8 <= ratio <= 1.25
    return {
        "verdict": "pass" if ok else "fail",
        "ratio": round(ratio, 6),
        "band": [0.8, 1.25],
        "n_small": small["n"],
        "n_big": big["n"],
    }


def cell(binary, n, workers, runs, warmup, compile_ms):
    for _ in range(warmup):
        warm_seq = run_once(binary, "seq", n, 1)
        bad = check_row(warm_seq, n, False, 0)
        if bad:
            raise SystemExit("warmup seq n=%s: %s" % (n, "; ".join(bad)))
        if workers >= 2:
            warm_par = run_once(binary, "par", n, workers)
            bad = check_row(warm_par, n, False, 0)
            if bad:
                raise SystemExit("warmup par n=%s W=%s: %s" % (n, workers, "; ".join(bad)))
    aa, ab, orders = [], [], []
    for i in range(runs):
        a = run_once(binary, "seq", n, 1)
        b = run_once(binary, "seq", n, 1)
        aa.append([a, b])
        for row in (a, b):
            bad = check_row(row, n, False, 0)
            if bad:
                raise SystemExit("AA n=%s: %s" % (n, "; ".join(bad)))
        if workers == 1:
            # W = 1 is the same entry twice: a genuine A/A through ln_pool_eqwork.
            if i % 2 == 0:
                seq_row = run_once(binary, "seq", n, 1)
                par_row = run_once(binary, "seq", n, 1)
                orders.append("AB")
            else:
                par_row = run_once(binary, "seq", n, 1)
                seq_row = run_once(binary, "seq", n, 1)
                orders.append("BA")
        elif i % 2 == 0:
            seq_row = run_once(binary, "seq", n, 1)
            par_row = run_once(binary, "par", n, workers)
            orders.append("AB")
        else:
            par_row = run_once(binary, "par", n, workers)
            seq_row = run_once(binary, "seq", n, 1)
            orders.append("BA")
        for row in (seq_row, par_row):
            bad = check_row(row, n, False, 0)
            if bad:
                raise SystemExit("cell n=%s W=%s: %s" % (n, workers, "; ".join(bad)))
        ab.append([seq_row, par_row])
    aa_spread = statistics.median(
        permille(abs(a["steady_ns"] - b["steady_ns"]), a["steady_ns"]) for a, b in aa
    )
    seq_med = statistics.median(p[0]["steady_ns"] for p in ab)
    par_med = statistics.median(p[1]["steady_ns"] for p in ab)
    gain = permille(seq_med - par_med, seq_med)
    seq_rss = max(p[0]["peak_rss_bytes"] for p in ab)
    par_rss = max(p[1]["peak_rss_bytes"] for p in ab)
    rss_delta = par_rss - seq_rss
    if rss_delta > RSS_SLACK_BYTES:
        raise SystemExit(
            "parallel arm grew peak RSS by %s bytes at n=%s W=%s" % (rss_delta, n, workers)
        )
    return {
        "n": n,
        "workers": workers,
        "wall_time_ns": statistics.median(p[1]["wall_time_ns"] for p in ab),
        "seq_wall_time_ns": statistics.median(p[0]["wall_time_ns"] for p in ab),
        "steady_ns": par_med,
        "seq_steady_ns": seq_med,
        "compile_time_ms": compile_ms,
        "peak_rss_bytes": max(r["peak_rss_bytes"] for pair in aa + ab for r in pair),
        "peak_rss_delta_bytes_vs_seq": rss_delta,
        "work_units": n,
        "digest": ground_truth(n),
        "error_count": 0,
        "aa_spread_permille": aa_spread,
        "ab_gain_permille": gain,
        "noise_floor_cleared": abs(gain) > aa_spread,
        "gate_passed": gain > 0 and gain >= 2 * aa_spread,
        "equal_work_gate_passed": gain > 0 and gain >= 2 * aa_spread,
        "measurement_scope": MEASUREMENT_SCOPE,
        "equal_work_loop_scaling": EQUAL_WORK_LOOP_SCALING,
        "speedup_vs_w1": 0.0,
        "parallel_efficiency_permille": 0,
        "w1_reference_workers": 0,
        "aa_samples": aa,
        "ab_samples": ab,
        "ab_launch_orders": orders,
    }


def annotate_speedups(cells):
    """speedup_vs_w1 and parallel efficiency against the W = 1 cell of the same n."""
    by_n = {}
    for entry in cells:
        by_n.setdefault(entry["n"], []).append(entry)
    for group in by_n.values():
        base = None
        for entry in group:
            if entry["workers"] == 1:
                base = entry
                break
        if base is None:
            # Never substitute a wider cell for the W = 1 baseline.
            raise SystemExit(
                "no W = 1 cell for n=%s; --workers must include 1"
                % group[0]["n"]
            )
        w1 = base["steady_ns"]
        for entry in group:
            steady = entry["steady_ns"]
            speedup = (w1 / steady) if (w1 > 0 and steady > 0) else 0.0
            workers = entry["workers"]
            entry["speedup_vs_w1"] = round(speedup, 6)
            entry["parallel_efficiency_permille"] = (
                int(speedup * 1000) // workers if workers > 0 else 0
            )
            entry["w1_reference_workers"] = base["workers"]
    return cells


def ref_receipt(binary, sizes):
    """Third oracle: the fixture's independent pure-Lean fold, once per size."""
    rows = []
    for n in sizes:
        row = run_once(binary, "ref", n, 1)
        bad = check_row(row, n, False, 0)
        if bad:
            raise SystemExit("ref n=%s: %s" % (n, "; ".join(bad)))
        rows.append({"mode": "ref", "n": n, "workers": 1, **row})
    return rows


def fallback_receipt(binary):
    cases = [
        ("fallback", 1024, 2, True, 0),
        ("par", 1024, 0, True, 1),
        ("par", 1024, 17, True, 1),
        ("par", 1024, 65, True, 1),
        ("par", 0, 2, True, 3),
        ("seq", 0, 1, True, 3),
        ("seq", 1024, 1, False, 0),
        ("par", CANON_N, 2, False, 0),
    ]
    online = online_cpus()
    if online < 2:
        # A 1-CPU host refuses every par arm with status 2 before the cut is
        # examined, so the W = 2 rows cannot be asserted here.
        cases = [c for c in cases if not (c[0] == "par" and c[2] >= 2)]
    if online < 16:
        cases.append(("par", 1024, online + 1, True, 2))
    rows = []
    for mode, n, w, fb, st in cases:
        row = run_once(binary, mode, n, w)
        bad = check_row(row, n, fb, st)
        if bad:
            raise SystemExit("fallback %s n=%s W=%s: %s" % (mode, n, w, "; ".join(bad)))
        rows.append({
            "mode": mode, "n": n, "workers": w, "expect_fallback": int(fb),
            "expect_status": st, **row,
        })
    return rows


def validate_sample(row, n, expect_fallback, expect_status=0):
    return check_row(row, n, expect_fallback, expect_status)


def planned_launch(runs, workers):
    """Launch trace independent of serialization. AB means seq then par."""
    trace = []
    for _ in range(1):
        trace.append(("seq", "warmup"))
        if workers >= 2:
            trace.append(("par", "warmup"))
    for i in range(runs):
        trace.append(("seq", "aa"))
        trace.append(("seq", "aa"))
        if i % 2 == 0:
            trace.append(("seq", "ab"))
            trace.append(("seq" if workers == 1 else "par", "ab"))
        else:
            trace.append(("seq" if workers == 1 else "par", "ab"))
            trace.append(("seq", "ab"))
    return trace


def self_test(driver, src):
    failures = []

    def check(name, ok, detail):
        print("%s: %s %s" % (name, "PASS" if ok else "FAIL", detail))
        if not ok:
            failures.append(name)

    for n, want in sorted(DIGEST_TABLE.items()):
        got = ground_truth(n)
        check("digest n=%s" % n, got == want, "%s (want %s)" % (got, want))

    trace = planned_launch(4, 2)
    modes = [m for m, _ in trace]
    expect = ["seq", "par"] + ["seq", "seq", "seq", "par", "seq", "seq", "par", "seq"] * 2
    check("launch trace W=2", modes == expect, " ".join(modes))
    orders = []
    i = 2
    while i < len(modes):
        if modes[i:i + 2] == ["seq", "seq"] and i + 4 <= len(modes):
            pair = modes[i + 2:i + 4]
            orders.append("AB" if pair == ["seq", "par"] else "BA" if pair == ["par", "seq"] else "?")
            i += 4
        else:
            i += 1
    check("launch orders alternate", orders == ["AB", "BA", "AB", "BA"], " ".join(orders))

    try:
        parse_positive_list("1024,65536", "sizes", 0, UINT64_MAX)
        parse_positive_list("1,16", "workers", 0, 64)
        bounds_ok = True
    except SystemExit:
        bounds_ok = False
    check("sizes/workers bounds accept", bounds_ok, "defaults")
    rejected = False
    try:
        parse_positive_list("1,99", "workers", 0, 64)
    except SystemExit:
        rejected = True
    check("workers above 64 rejected", rejected, "99")
    rejected = False
    try:
        parse_positive_list("-1", "warmup-standin", 0, 100)
    except SystemExit:
        rejected = True
    check("negative entry rejected", rejected, "-1")

    with tempfile.TemporaryDirectory(prefix="g10eqwork-") as tmp:
        out = Path(tmp) / "g10eqwork"
        compile_ms, receipt, provenance = compile_fixture(driver, src, out)
        check("compile", out.is_file() and compile_ms >= 0, "%s ms rewritten=%s" % (
            compile_ms, receipt.get("dataflow_rewritten")))
        check("receipt dataflow off",
              receipt.get("enable_dataflow") in (False, 0) and receipt.get("dataflow_rewritten") in (0, None),
              "enable_dataflow=%s rewritten=%s" % (receipt.get("enable_dataflow"), receipt.get("dataflow_rewritten")))
        check("runtime artifact is C source", provenance["kind"] == "c_source",
              "%s %s" % (provenance["kind"], provenance["path"]))

        ga = gate_a(out)
        check("gate A objdump", ga["verdict"] == "pass",
              "verdict=%s defs=%s imul=%s calls=%s problems=%s" % (
                  ga["verdict"], ga.get("symbol_definitions"), ga.get("imul_count"),
                  ga.get("call_sites"), ga.get("problems") or ga.get("reason")))

        big = run_once(out, "seq", CANON_N, 1)
        check("rss after large child", big["peak_rss_bytes"] > 0, str(big["peak_rss_bytes"]))
        small_rss = []
        for _ in range(3):
            row = run_once(out, "seq", 1024, 1)
            small_rss.append(row["peak_rss_bytes"])
        check("rss after larger child still positive", all(v > 0 for v in small_rss), str(small_rss))

        launch_cases = [
            (1024, "seq", 1, False),
            (1024, "par", 2, False),
            (1024, "fallback", 2, True),
            (CANON_N, "seq", 1, False),
            (CANON_N, "par", 2, False),
            (CANON_N, "fallback", 2, True),
        ]
        online = online_cpus()
        if online < 2:
            launch_cases = [c for c in launch_cases if not (c[1] == "par" and c[2] >= 2)]
        launch_log = []
        for n, mode, w, fb in launch_cases:
            row = run_once(out, mode, n, w, launch_log=launch_log)
            bad = check_row(row, n, fb, 0)
            extra = ""
            if n == CANON_N:
                extra = " canon" if row["digest"] == CANON_DIGEST else " CANON MISMATCH"
            check("run %s n=%s W=%s" % (mode, n, w), not bad,
                  "digest=%s fallback=%s status=%s steady_ns=%s rss=%s%s" % (
                      row["digest"], row["fallback"], row["status"], row["steady_ns"],
                      row["peak_rss_bytes"], extra))
        check("recorded launch matches calls",
              [(m, n, w) for m, n, w in launch_log] == [
                  (mode, n, w) for n, mode, w, _ in launch_cases
              ],
              str(launch_log))

        for n in (1024, CANON_N):
            ref = run_once(out, "ref", n, 1)
            bad = check_row(ref, n, False, 0)
            check("ref oracle n=%s" % n, not bad and ref["digest"] == ground_truth(n),
                  "digest=%s status=%s" % (ref["digest"], ref["status"]))

        gate_b_small = GATE_B_MIN_N
        ratio, round_ratios, small_ns, big_ns = gate_b_ratio(out, gate_b_small, CANON_N)
        gb = gate_b({"n": gate_b_small, "steady_ns": small_ns},
                    {"n": CANON_N, "steady_ns": big_ns}, ratio=ratio)
        check("gate B linearity", gb["verdict"] == "pass",
              "ratio=%s band=%s n=%s..%s rounds=%s" % (
                  gb.get("ratio"), gb.get("band"), gate_b_small, CANON_N,
                  [round(r, 3) for r in round_ratios]))

        w1 = run_once(out, "seq", CANON_N, 1)
        check("W=1 seq status 0 and canonical digest",
              w1["status"] == 0 and w1["digest"] == CANON_DIGEST and w1["fallback"] == 0,
              "status=%s digest=%s" % (w1["status"], w1["digest"]))

        probes = [
            ("par", 1024, 0, True, 1),
            ("par", 1024, 17, True, 1),
            ("par", 1024, 65, True, 1),
            ("seq", 0, 1, True, 3),
        ]
        online = online_cpus()
        if online >= 2:
            probes.append(("par", 0, 2, True, 3))
        if online < 16:
            probes.append(("par", 1024, online + 1, True, 2))
        status_rows = []
        for mode, n, w, fb, st in probes:
            row = run_once(out, mode, n, w)
            bad = check_row(row, n, fb, st)
            check("forced refusal %s n=%s W=%s" % (mode, n, w), not bad,
                  "fallback=%s status=%s digest=%s" % (row["fallback"], row["status"], row["digest"]))
            status_rows.append((row, n, fb, st))

        wrapped = subprocess.run(
            [str(out), "par", str(1 << 64), "2", "1"],
            capture_output=True, text=True, timeout=RUN_TIMEOUT,
        )
        err = wrapped.stderr or ""
        check("n >= 2^64 refused", wrapped.returncode != 0 and "not a UInt64" in err,
              "rc=%s %s" % (wrapped.returncode, err.strip()[:120]))
        wrapped_w = subprocess.run(
            [str(out), "par", "1024", str((1 << 64) + 2), "1"],
            capture_output=True, text=True, timeout=RUN_TIMEOUT,
        )
        check("workers >= 2^64 refused", wrapped_w.returncode != 0, "rc=%s" % wrapped_w.returncode)

        for label, argv, needle in (
            ("shots 0 refused", [str(out), "seq", "1024", "1", "0"], "shots"),
            ("shots malformed refused", [str(out), "seq", "1024", "1", "abc"], "decimal naturals"),
            ("shots negative refused", [str(out), "seq", "1024", "1", "-1"], "decimal naturals"),
            ("shots overflow refused", [str(out), "seq", "1024", "1", str(1 << 64)], "shots"),
            ("missing shots refused", [str(out), "seq", "1024", "1"], "expected exactly"),
            ("extra argument refused", [str(out), "seq", "1024", "1", "1", "2"], "expected exactly"),
            ("unknown mode refused", [str(out), "bogus", "1024", "1", "1"], "unknown mode"),
        ):
            proc = subprocess.run(argv, capture_output=True, text=True, timeout=RUN_TIMEOUT)
            err_text = (proc.stderr or "").strip()
            check(label,
                  proc.returncode != 0 and needle in err_text
                  and "digest=" not in (proc.stdout or ""),
                  "rc=%s %s" % (proc.returncode, err_text[:120]))

        good = run_once(out, "seq", 1024, 1)
        mutated = dict(good)
        mutated["digest"] = good["digest"] ^ 1
        check("mutated digest refused", bool(validate_sample(mutated, 1024, False, 0)),
              "digest %s" % mutated["digest"])
        erred = dict(good)
        erred["error_count"] = 1
        check("nonzero error_count refused", bool(validate_sample(erred, 1024, False, 0)),
              "error_count=1")
        fb_row = run_once(out, "fallback", 1024, 2)
        missing = dict(fb_row)
        missing["fallback"] = 0
        check("missing fallback marker refused",
              fb_row["fallback"] == 1 and bool(validate_sample(missing, 1024, True, 0)),
              "mutated fallback %s -> 0" % fb_row["fallback"])
        forced = dict(status_rows[0][0])
        forced["status"] = 0
        check("status mutation refused",
              bool(validate_sample(forced, status_rows[0][1], status_rows[0][2], status_rows[0][3])),
              "status %s -> 0" % status_rows[0][0]["status"])

        emitted = [cell(out, 1024, 1, 1, 0, compile_ms)]
        if online >= 2:
            emitted.append(cell(out, 1024, 2, 1, 0, compile_ms))
        annotate_speedups(emitted)

    t_sleep = time.perf_counter()
    timed_out = False
    try:
        run_once(sys.executable, "-c", "import time; time.sleep(5)", 1, timeout=0.2, raw=True)
    except SystemExit as exc:
        timed_out = "timed out" in str(exc)
    elapsed = time.perf_counter() - t_sleep
    check("sleeper timeout", timed_out and elapsed < 1.0,
          "raised=%s elapsed=%.3f" % (timed_out, elapsed))

    report = {
        "measurement_scope": MEASUREMENT_SCOPE,
        "equal_work_loop_scaling": EQUAL_WORK_LOOP_SCALING,
        "cells": emitted,
    }
    check("measurement_scope",
          report["measurement_scope"] == MEASUREMENT_SCOPE
          and report["equal_work_loop_scaling"] is True
          and all(c.get("measurement_scope") == report["measurement_scope"]
                  and c.get("equal_work_loop_scaling") is True
                  for c in report["cells"]),
          report["measurement_scope"])
    check("cells carry speedup fields",
          all("speedup_vs_w1" in c and "parallel_efficiency_permille" in c
              and "equal_work_gate_passed" in c
              and "peak_rss_delta_bytes_vs_seq" in c for c in report["cells"]),
          "speedup_vs_w1=%s" % [c["speedup_vs_w1"] for c in report["cells"]])

    if failures:
        print("SELF-TEST FAILED: %s" % ", ".join(failures))
        return 1
    print("SELF-TEST PASSED")
    return 0


def main():
    ap = argparse.ArgumentParser(description="WL-PAR-MIXSUM 64-cell equal-work scaling harness")
    ap.add_argument("--driver", default=None)
    ap.add_argument("--sizes", default=",".join(str(s) for s in DEFAULT_SIZES))
    ap.add_argument("--workers", default=",".join(str(w) for w in DEFAULT_WORKERS))
    ap.add_argument("--aa-runs", type=int, default=11)
    ap.add_argument("--ab-runs", type=int, default=11)
    ap.add_argument("--warmup", type=int, default=1)
    ap.add_argument("--allow-oversubscribe-fallback", action="store_true")
    ap.add_argument("--self-test", action="store_true")
    ap.add_argument("--out", default="")
    args = ap.parse_args()
    if args.warmup < 1:
        sys.exit("warmup must be >= 1: every cell needs at least one validated warmup run")
    if not args.self_test and (args.aa_runs < 11 or args.ab_runs < 11):
        sys.exit("aa_runs and ab_runs must be >= 11")
    if not args.self_test and args.aa_runs != args.ab_runs:
        sys.exit("aa_runs and ab_runs must match: each round runs one A/A pair and one A/B pair")
    src = repo_root() / "benchmarks" / "G10EqWork.lean"
    driver = find_driver(args.driver)
    if args.self_test:
        return self_test(driver, src)
    sizes = parse_positive_list(args.sizes, "sizes", 0, UINT64_MAX)
    workers = parse_positive_list(args.workers, "workers", 0, 64)
    if 1 not in workers:
        sys.exit(
            "--workers must include 1: the W = 1 cell is the sequential baseline of "
            "every size and is never substituted by another width"
        )
    cpus = available_cpus()
    need = max(workers) if workers else 1
    if need > len(cpus) and not args.allow_oversubscribe_fallback:
        sys.exit(
            "max workers %s exceeds %s available CPUs; ln_pool_eqwork refuses W above online CPUs "
            "with status 2. --allow-oversubscribe-fallback bypasses CPU preflight (the runtime "
            "still fails closed)." % (need, len(cpus))
        )
    out_rel = args.out or "benchmarks/results/WL-PAR-MIXSUM_pool_scaling.json"
    with tempfile.TemporaryDirectory(prefix="g10eqwork-") as tmp:
        out = Path(tmp) / "g10eqwork"
        compile_ms, receipt, provenance = compile_fixture(driver, src, out)
        gate_a_verdict = gate_a(out)
        if gate_a_verdict["verdict"] == "fail":
            sys.exit("gate A failed: %s" % gate_a_verdict.get("problems"))
        runs = args.aa_runs
        cells = [cell(out, n, w, runs, args.warmup, compile_ms) for n in sizes for w in workers]
        annotate_speedups(cells)
        fb = fallback_receipt(out)
        refs = ref_receipt(out, sizes)
        gate_b_rows = []
        by_n = {c["n"]: c for c in cells if c["workers"] == 1}
        ordered = sorted(by_n)
        for n_small, n_big in zip(ordered, ordered[1:]):
            # Fixed per-child overhead dominates below GATE_B_MIN_N, so the
            # proportionality band is only claimed for pairs at or above it.
            if n_small < GATE_B_MIN_N:
                continue
            ratio, round_ratios, small_ns, big_ns = gate_b_ratio(out, n_small, n_big)
            row = gate_b({"n": n_small, "steady_ns": small_ns},
                         {"n": n_big, "steady_ns": big_ns}, ratio=ratio)
            row["round_ratios"] = [round(r, 6) for r in round_ratios]
            row["method"] = "median of 7 interleaved per-round ratios, 3 shots per child"
            gate_b_rows.append(row)
        if not gate_b_rows:
            # No qualifying pair is missing evidence, not a pass.
            gate_b_rows.append({
                "verdict": "insufficient_evidence",
                "reason": "no consecutive size pair with n_small >= %s" % GATE_B_MIN_N,
                "band": [0.8, 1.25],
                "sizes": ordered,
            })
        monotone = {
            "verdict": "pass" if all(
                by_n[a]["steady_ns"] < by_n[b]["steady_ns"]
                for a, b in zip(ordered, ordered[1:])
            ) else "fail",
            "check": "steady_ns strictly increasing across sizes",
            "sizes": ordered,
            "steady_ns": [by_n[n]["steady_ns"] for n in ordered],
        }
        receipt_copy = json.loads((out.with_suffix(".receipt.json")).read_text(encoding="utf-8"))
    report = {
        "workload": "WL-PAR-MIXSUM",
        "measurement_scope": MEASUREMENT_SCOPE,
        "equal_work_loop_scaling": EQUAL_WORK_LOOP_SCALING,
        "protocol": {
            "sizes": sizes,
            "workers": workers,
            "warmup_runs": args.warmup,
            "aa_runs": runs,
            "ab_runs": runs,
            "interleaved": True,
            "ab_launch": "even rounds seq then par (AB); odd rounds par then seq (BA); stored as [seq, par]",
            "timing": "steady_ns is in-process fork/join; wall_time_ns is the whole child; gains use steady_ns",
            "cpu_pin": "taskset -c first min(W, available) CPUs when taskset exists",
            "available_cpus": len(cpus),
            "online_cpus": online_cpus(),
            "timeout_seconds": RUN_TIMEOUT,
        },
        "compile_time_ms": compile_ms,
        "runtime_artifact": provenance,
        "backend_receipt": receipt_summary(receipt_copy),
        "gates": {
            "gate_a_objdump": gate_a_verdict,
            "gate_b_linearity": gate_b_rows,
            "gate_b_monotonic": monotone,
        },
        "error_count": 0,
        "cells": cells,
        "fallback_receipt": fb,
        "ref_receipt": refs,
    }
    dest = Path(out_rel) if Path(out_rel).is_absolute() else repo_root() / out_rel
    dest.parent.mkdir(parents=True, exist_ok=True)
    dest.write_text(json.dumps(report, indent=2) + "\n")
    print("cells=%s compile_ms=%s out=%s" % (len(cells), compile_ms, dest))
    if gate_a_verdict["verdict"] != "pass":
        print("gate A verdict=%s: recorded in the report, not skipped"
              % gate_a_verdict["verdict"], file=sys.stderr)
    failed_b = [row for row in gate_b_rows if row.get("verdict") != "pass"]
    if monotone["verdict"] != "pass":
        failed_b.append(monotone)
    if failed_b:
        print("gate B failed: %s" % failed_b, file=sys.stderr)
        return 1
    return 0


if __name__ == "__main__":
    sys.exit(main())
