#!/usr/bin/env python3
"""WL-PAR-SUMSQ 64-cell compiler-integrated scaling harness.

Compiles benchmarks/G10Pool.lean through production `lean-native build-exe`
(`--backend=hybrid`, without `--enable-dataflow`) so `sumSquares` stays a
range fold. Compile time is recorded once, separate from every execution
sample. The backend receipt is kept and summarized in the report.

Protocol (WL-PAR-SUMSQ):
  sizes   = [1024, 65536, 4194304, 100000000]
  workers = 1..16
  warmup_runs = 1 (validated), then per round one A/A pair and one A/B pair.
  A/B launch order alternates: seq then par on even rounds, par then seq
  on odd rounds. Stored ab_samples are normalized to [seq, par].
  ab_launch_orders records the actual order ("AB" or "BA").

Every run must match
  ((n - 1) * n * (2 * n - 1) // 6) & ((1 << 64) - 1)
and n = 4194304 must equal 6148905895144194048.
work_units = n and error_count = 0.

`steady_ns` is the in-process shot time (fork/join, no process launch).
`wall_time_ns` is the whole child process. Gains and the noise floor use
`steady_ns`. `peak_rss_bytes` is that child's GNU `time -f %M` (KiB * 1024),
written with `-o` under `LC_ALL=C` so it never mixes with child stderr.

Measurement scope (`measurement_scope` =
`lean_list_fold_vs_clang_o3_pool_runtime_not_equal_work_loop_scaling`,
`equal_work_loop_scaling` = false): `clang -O3` reduces `ln_pool_worker`'s
chunk loop in `runtime/lean_native_rt.c` to O(1) closed-form arithmetic
(`movabs $0x5555555555555556`). `par` compares an O(n) Lean `List.range`
fold against O(W) closed-form C chunk formulas plus pthread create/join
overhead, and is excluded from equal-work loop-scaling claims.
`gate_passed` is also emitted as `dispatch_vs_list_fold_gate_passed`.

W = 9..16 needs 16 online CPUs (`ln_pool_sumsq` refuses when
`sysconf(_SC_NPROCESSORS_ONLN) < w`). The harness fails fast unless
`--allow-oversubscribe-fallback` is set. That flag only bypasses CPU
preflight; the runtime still fails closed with `fallback=1`.
"""
import argparse
import json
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
CANON_DIGEST = 6148905895144194048
MEASUREMENT_SCOPE = "lean_list_fold_vs_clang_o3_pool_runtime_not_equal_work_loop_scaling"
EQUAL_WORK_LOOP_SCALING = False
DEFAULT_SIZES = [1024, 65536, 4194304, 100000000]
DEFAULT_WORKERS = list(range(1, 17))
RUN_TIMEOUT = 900
LINE = re.compile(
    r"^digest=(\d+) work_units=(\d+) error_count=(\d+) fallback=(\d+) steady_ns=(\d+)$"
)


def ground_truth(n):
    if n <= 0:
        return 0
    return ((n - 1) * n * (2 * n - 1) // 6) & MASK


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


def compile_fixture(driver, src, out_bin):
    """Hybrid build with dataflow OFF so sumSquares stays the range fold."""
    receipt_path = out_bin.with_suffix(".receipt.json")
    argv = [
        str(driver), "build-exe", str(src), "-o", str(out_bin),
        "--backend=hybrid", "--lto=off",
        "--backend-receipt", str(receipt_path),
    ]
    env = os.environ.copy()
    env["LEAN_NUM_THREADS"] = "1"
    env["LEAN_NATIVE_TELEMETRY"] = "off"
    t0 = time.perf_counter()
    proc = subprocess.run(argv, capture_output=True, text=True, env=env, timeout=RUN_TIMEOUT)
    compile_ms = int((time.perf_counter() - t0) * 1000)
    if proc.returncode != 0 or not out_bin.is_file() or not receipt_path.is_file():
        detail = (proc.stderr or proc.stdout or "").strip()
        raise SystemExit("build-exe failed (%s): %s" % (proc.returncode, detail[-2000:]))
    receipt = json.loads(receipt_path.read_text(encoding="utf-8"))
    if receipt.get("enable_dataflow") not in (False, 0, "false"):
        raise SystemExit("backend receipt enable_dataflow is not false: %s" % receipt.get("enable_dataflow"))
    rewritten = receipt.get("dataflow_rewritten")
    if rewritten not in (0, None):
        raise SystemExit("backend receipt dataflow_rewritten=%s; sequential arm would be closed form" % rewritten)
    return compile_ms, receipt


def receipt_summary(receipt):
    keys = (
        "enable_dataflow", "dataflow_rewritten", "dataflow_fallback",
        "backend", "lto_mode", "compiled_decls", "fallback_decls",
    )
    return {k: receipt.get(k) for k in keys if k in receipt}


def parse_line(text):
    lines = [ln.strip() for ln in text.splitlines() if ln.strip()]
    if len(lines) != 1:
        raise SystemExit("expected one stdout line, got %r" % text)
    m = LINE.match(lines[0])
    if not m:
        raise SystemExit("unparsed stdout: %r" % lines[0])
    digest, units, err, fb, steady = (int(g) for g in m.groups())
    return {
        "digest": digest, "work_units": units, "error_count": err,
        "fallback": fb, "steady_ns": steady,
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
    # `getrusage(RUSAGE_CHILDREN)` is a process-wide high-water mark and stays
    # 0 after the compiler child. `communicate` reaps the child, so `wait4`
    # cannot be the source.
    time_bin = "/usr/bin/time"
    if not Path(time_bin).is_file():
        raise SystemExit("GNU time is required at %s" % time_bin)
    limit = RUN_TIMEOUT if timeout is None else timeout
    if launch_log is not None:
        launch_log.append((mode, n, workers))
    rss_fd, rss_path = tempfile.mkstemp(prefix="g10pool-rss-")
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


def check_row(row, n, expect_fallback):
    problems = []
    if row["digest"] != ground_truth(n):
        problems.append("digest %s != %s" % (row["digest"], ground_truth(n)))
    if row["work_units"] != n:
        problems.append("work_units %s != %s" % (row["work_units"], n))
    if row["error_count"] != 0:
        problems.append("error_count %s" % row["error_count"])
    if row["fallback"] != (1 if expect_fallback else 0):
        problems.append("fallback %s" % row["fallback"])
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


def cell(binary, n, workers, runs, warmup, compile_ms):
    for _ in range(warmup):
        warm_seq = run_once(binary, "seq", n, 1)
        bad = check_row(warm_seq, n, False)
        if bad:
            raise SystemExit("warmup seq n=%s: %s" % (n, "; ".join(bad)))
        if workers >= 2:
            warm_par = run_once(binary, "par", n, workers)
            bad = check_row(warm_par, n, False)
            if bad:
                raise SystemExit("warmup par n=%s W=%s: %s" % (n, workers, "; ".join(bad)))
    aa, ab, orders = [], [], []
    for i in range(runs):
        a = run_once(binary, "seq", n, 1)
        b = run_once(binary, "seq", n, 1)
        aa.append([a, b])
        for row in (a, b):
            bad = check_row(row, n, False)
            if bad:
                raise SystemExit("AA n=%s: %s" % (n, "; ".join(bad)))
        if workers == 1:
            # W = 1 is sequential twice. Labels still alternate so the trace
            # records which launch was treated as the B arm.
            if i % 2 == 0:
                seq_row = run_once(binary, "seq", n, 1)
                par_row = run_once(binary, "seq", n, 1)
                orders.append("AB")
            else:
                par_row = run_once(binary, "seq", n, 1)
                seq_row = run_once(binary, "seq", n, 1)
                orders.append("BA")
            expect_fb = False
        elif i % 2 == 0:
            seq_row = run_once(binary, "seq", n, 1)
            par_row = run_once(binary, "par", n, workers)
            orders.append("AB")
            expect_fb = False
        else:
            par_row = run_once(binary, "par", n, workers)
            seq_row = run_once(binary, "seq", n, 1)
            orders.append("BA")
            expect_fb = False
        for row, fb in ((seq_row, False), (par_row, expect_fb)):
            bad = check_row(row, n, fb)
            if bad:
                raise SystemExit("cell n=%s W=%s: %s" % (n, workers, "; ".join(bad)))
        ab.append([seq_row, par_row])
    aa_spread = statistics.median(
        permille(abs(a["steady_ns"] - b["steady_ns"]), a["steady_ns"]) for a, b in aa
    )
    seq_med = statistics.median(p[0]["steady_ns"] for p in ab)
    par_med = statistics.median(p[1]["steady_ns"] for p in ab)
    gain = permille(seq_med - par_med, seq_med)
    return {
        "n": n,
        "workers": workers,
        "wall_time_ns": statistics.median(p[1]["wall_time_ns"] for p in ab),
        "seq_wall_time_ns": statistics.median(p[0]["wall_time_ns"] for p in ab),
        "steady_ns": par_med,
        "seq_steady_ns": seq_med,
        "compile_time_ms": compile_ms,
        "peak_rss_bytes": max(r["peak_rss_bytes"] for pair in aa + ab for r in pair),
        "work_units": n,
        "digest": ground_truth(n),
        "error_count": 0,
        "aa_spread_permille": aa_spread,
        "ab_gain_permille": gain,
        "noise_floor_cleared": abs(gain) > aa_spread,
        "gate_passed": gain > 0 and gain >= 2 * aa_spread,
        "dispatch_vs_list_fold_gate_passed": gain > 0 and gain >= 2 * aa_spread,
        "measurement_scope": MEASUREMENT_SCOPE,
        "equal_work_loop_scaling": EQUAL_WORK_LOOP_SCALING,
        "aa_samples": aa,
        "ab_samples": ab,
        "ab_launch_orders": orders,
    }


def fallback_receipt(binary):
    cases = [
        ("fallback", 1024, 2, True),
        ("par", 1024, 0, True),
        ("par", 1024, 65, True),
        ("par", 16, 4, True),
        ("seq", 1024, 1, False),
        ("par", CANON_N, 2, False),
    ]
    rows = []
    for mode, n, w, fb in cases:
        row = run_once(binary, mode, n, w)
        bad = check_row(row, n, fb)
        if bad:
            raise SystemExit("fallback %s n=%s W=%s: %s" % (mode, n, w, "; ".join(bad)))
        rows.append({"mode": mode, "n": n, "workers": w, "expect_fallback": int(fb), **row})
    return rows


def validate_sample(row, n, expect_fallback):
    return check_row(row, n, expect_fallback)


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

    for n in (0, 1, 1024, 65536, CANON_N, 100000000):
        got = ground_truth(n)
        ok = True
        if n == CANON_N:
            ok = got == CANON_DIGEST
        if n == 0:
            ok = got == 0
        if n == 1:
            ok = got == 0
        check("digest n=%s" % n, ok, str(got))

    trace = planned_launch(4, 2)
    modes = [m for m, _ in trace]
    # warmup seq, warmup par, then per round: seq seq, and AB / BA / AB / BA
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

    with tempfile.TemporaryDirectory(prefix="g10pool-") as tmp:
        out = Path(tmp) / "g10pool"
        compile_ms, receipt = compile_fixture(driver, src, out)
        check("compile", out.is_file() and compile_ms >= 0, "%s ms rewritten=%s" % (
            compile_ms, receipt.get("dataflow_rewritten")))
        check("receipt dataflow off",
              receipt.get("enable_dataflow") in (False, 0) and receipt.get("dataflow_rewritten") in (0, None),
              "enable_dataflow=%s rewritten=%s" % (receipt.get("enable_dataflow"), receipt.get("dataflow_rewritten")))

        big = run_once(out, "seq", CANON_N, 1)
        check("rss after large child", big["peak_rss_bytes"] > 0, str(big["peak_rss_bytes"]))
        small_rss = []
        for _ in range(3):
            row = run_once(out, "seq", 1024, 1)
            small_rss.append(row["peak_rss_bytes"])
        check("rss after larger child still positive", all(v > 0 for v in small_rss), str(small_rss))

        launch_log = []
        for n, mode, w, fb in (
            (1024, "seq", 1, False),
            (1024, "par", 2, False),
            (1024, "fallback", 2, True),
            (CANON_N, "seq", 1, False),
            (CANON_N, "par", 2, False),
            (CANON_N, "fallback", 2, True),
        ):
            row = run_once(out, mode, n, w, launch_log=launch_log)
            bad = check_row(row, n, fb)
            extra = ""
            if n == CANON_N:
                extra = " canon" if row["digest"] == CANON_DIGEST else " CANON MISMATCH"
            check("run %s n=%s W=%s" % (mode, n, w), not bad,
                  "digest=%s fallback=%s steady_ns=%s rss=%s%s" % (
                      row["digest"], row["fallback"], row["steady_ns"], row["peak_rss_bytes"], extra))
        check("recorded launch matches calls",
              [(m, n, w) for m, n, w in launch_log] == [
                  ("seq", 1024, 1), ("par", 1024, 2), ("fallback", 1024, 2),
                  ("seq", CANON_N, 1), ("par", CANON_N, 2), ("fallback", CANON_N, 2),
              ],
              str(launch_log))

        small = run_once(out, "seq", 1024, 1)
        huge = run_once(out, "seq", CANON_N, 1)
        check("seq steady_ns scales with n", huge["steady_ns"] > small["steady_ns"] * 8,
              "n=1024 %s n=%s %s" % (small["steady_ns"], CANON_N, huge["steady_ns"]))

        for mode, n, w in (("par", 1024, 0), ("par", 1024, 65), ("par", 7, 4)):
            row = run_once(out, mode, n, w)
            bad = check_row(row, n, True)
            check("forced-fallback %s n=%s W=%s" % (mode, n, w), not bad,
                  "fallback=%s digest=%s" % (row["fallback"], row["digest"]))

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

        good = run_once(out, "seq", 1024, 1)
        mutated = dict(good)
        mutated["digest"] = good["digest"] ^ 1
        check("mutated digest refused", bool(validate_sample(mutated, 1024, False)),
              "digest %s" % mutated["digest"])
        erred = dict(good)
        erred["error_count"] = 1
        check("nonzero error_count refused", bool(validate_sample(erred, 1024, False)),
              "error_count=1")
        fb_row = run_once(out, "fallback", 1024, 2)
        missing = dict(fb_row)
        missing["fallback"] = 0
        check("missing fallback marker refused",
              fb_row["fallback"] == 1 and bool(validate_sample(missing, 1024, True)),
              "mutated fallback %s -> 0" % fb_row["fallback"])
        emitted_cell = cell(out, 1024, 2, 1, 0, compile_ms)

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
        "cells": [emitted_cell],
    }
    check("measurement_scope",
          report["measurement_scope"] == MEASUREMENT_SCOPE
          and report["equal_work_loop_scaling"] is False
          and all(c.get("measurement_scope") == report["measurement_scope"]
                  and c.get("equal_work_loop_scaling") is False
                  for c in report["cells"]),
          report["measurement_scope"])

    if failures:
        print("SELF-TEST FAILED: %s" % ", ".join(failures))
        return 1
    print("SELF-TEST PASSED")
    return 0


def main():
    ap = argparse.ArgumentParser(description="WL-PAR-SUMSQ 64-cell pool scaling harness")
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
    if args.warmup < 0:
        sys.exit("warmup must be >= 0")
    if not args.self_test and (args.aa_runs < 11 or args.ab_runs < 11):
        sys.exit("aa_runs and ab_runs must be >= 11")
    if not args.self_test and args.aa_runs != args.ab_runs:
        sys.exit("aa_runs and ab_runs must match: each round runs one A/A pair and one A/B pair")
    src = repo_root() / "benchmarks" / "G10Pool.lean"
    driver = find_driver(args.driver)
    if args.self_test:
        return self_test(driver, src)
    sizes = parse_positive_list(args.sizes, "sizes", 0, UINT64_MAX)
    workers = parse_positive_list(args.workers, "workers", 0, 64)
    cpus = available_cpus()
    need = max(workers) if workers else 1
    if need > len(cpus) and not args.allow_oversubscribe_fallback:
        sys.exit(
            "max workers %s exceeds %s available CPUs; ln_pool_sumsq refuses W above online CPUs. "
            "--allow-oversubscribe-fallback bypasses CPU preflight (runtime still fails closed with fallback=1)."
            % (need, len(cpus))
        )
    out_rel = args.out or "benchmarks/results/WL-PAR-SUMSQ_pool_scaling.json"
    with tempfile.TemporaryDirectory(prefix="g10pool-") as tmp:
        out = Path(tmp) / "g10pool"
        compile_ms, receipt = compile_fixture(driver, src, out)
        runs = args.aa_runs
        cells = [cell(out, n, w, runs, args.warmup, compile_ms) for n in sizes for w in workers]
        fb = fallback_receipt(out)
        receipt_copy = json.loads((out.with_suffix(".receipt.json")).read_text(encoding="utf-8"))
    report = {
        "workload": "WL-PAR-SUMSQ",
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
            "timeout_seconds": RUN_TIMEOUT,
        },
        "compile_time_ms": compile_ms,
        "backend_receipt": receipt_summary(receipt_copy),
        "error_count": 0,
        "cells": cells,
        "fallback_receipt": fb,
    }
    dest = Path(out_rel) if Path(out_rel).is_absolute() else repo_root() / out_rel
    dest.parent.mkdir(parents=True, exist_ok=True)
    dest.write_text(json.dumps(report, indent=2) + "\n")
    print("cells=%s compile_ms=%s out=%s" % (len(cells), compile_ms, dest))
    return 0


if __name__ == "__main__":
    sys.exit(main())
