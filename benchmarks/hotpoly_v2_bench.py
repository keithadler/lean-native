#!/usr/bin/env python3
"""Steady-state HotPoly v2 harness.

New benchmark identity. Does not replace `benchmarks/HotPolyBenchmark.lean`
or the `benchmarkGate` in `LeanNative/Driver/Optimize.lean`.

Reference is `--backend=lake-llvm` and candidate is `--backend=hybrid`.
Both are built with matched `-O2` and `--lto=off` (the legacy optimize
path uses ThinLTO only on the hybrid side; this harness does not).

The promotion gate is computed on in-process steady-state nanoseconds.
Whole-process wall time and startup nanoseconds are recorded beside it
and never substituted into the gate.

`startup_ns = max(0, wall_ns - steady_ns)`: process start, runtime init,
and teardown outside the timed loop, measured by the harness. The fixture
prints `0` in that field; the harness does not use it.

    aa_spread_permille =
        |median(aa_1) - median(aa_2)| * 1000 // max(1, min(median(aa_1), median(aa_2)))
    ab_gain_permille =
        (median(ref) - median(opt)) * 1000 // max(1, median(ref))
        when median(opt) < median(ref), else 0

Gate (never weaker than the legacy gate):
    runs >= 11, len(aa) >= 11, len(ab) >= 11, error_count == 0,
    exact work_units and digest,
    ab_gain_permille > 0 and ab_gain_permille >= 2 * aa_spread_permille.
"""

from __future__ import annotations

import argparse
import json
import os
import shutil
import statistics
import subprocess
import sys
import tempfile
from pathlib import Path

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
SOURCE = HERE / "HotPolySteadyStateBenchmark.lean"
BIN = ROOT / ".lake" / "build" / "bin" / "lean-native"

WORK_UNITS = 2_000_000
DIGEST = 10_211_761_356_198_449_153
MIN_RUNS = 11
OPT_FLAG = "-O2"
LTO = "off"

RESULT_KEYS = (
    "schema",
    "identity",
    "workload",
    "source",
    "git_revision",
    "runs",
    "warmup_pairs",
    "opt_flag",
    "lto",
    "ref_backend",
    "opt_backend",
    "flags_matched",
    "cpu_pin",
    "work_units",
    "digest",
    "error_count",
    "work_units_matched",
    "digests_matched",
    "aa_steady_median_1_ns",
    "aa_steady_median_2_ns",
    "aa_spread_permille",
    "ab_steady_ref_median_ns",
    "ab_steady_opt_median_ns",
    "ab_gain_permille",
    "ab_wall_ref_median_ns",
    "ab_wall_opt_median_ns",
    "ab_startup_ref_median_ns",
    "ab_startup_opt_median_ns",
    "gate_passed",
    "gate_reason",
    "raw_samples",
)


def median_nat(xs: list[int]) -> int:
    """Upper-middle median, matching `medianNat` (`sorted[n / 2]`)."""
    if not xs:
        return 0
    arr = sorted(xs)
    return arr[len(arr) // 2]


def aa_spread_permille(a: list[int], b: list[int]) -> int:
    m1, m2 = median_nat(a), median_nat(b)
    return abs(m1 - m2) * 1000 // max(1, min(m1, m2))


def ab_gain_permille(ref: list[int], opt: list[int]) -> int:
    mref, mopt = median_nat(ref), median_nat(opt)
    if mopt >= mref:
        return 0
    return (mref - mopt) * 1000 // max(1, mref)


def benchmark_gate(
    runs: int,
    error_count: int,
    work_units_matched: bool,
    digests_matched: bool,
    gain: int,
    spread: int,
    aa_pair_count: int | None = None,
    ab_sample_count: int | None = None,
) -> tuple[bool, str]:
    """Three counters, matching `benchmarkGate`: runs, A/A pairs, A/B samples.

    `aa_pair_count` / `ab_sample_count` default to `runs` so a caller that
    only has the requested N still cannot pass below 11. `_aggregate` passes
    the actual list lengths.
    """
    aa_n = runs if aa_pair_count is None else aa_pair_count
    ab_n = runs if ab_sample_count is None else ab_sample_count
    if runs < MIN_RUNS or aa_n < MIN_RUNS or ab_n < MIN_RUNS:
        return False, f"runs {runs} aa {aa_n} ab {ab_n} < {MIN_RUNS}"
    if error_count != 0:
        return False, f"error_count {error_count} != 0"
    if not work_units_matched:
        return False, "work_units mismatch"
    if not digests_matched:
        return False, "digest mismatch"
    if gain == 0:
        return False, "ab_gain_permille = 0"
    if gain < 2 * spread:
        return False, f"ab_gain_permille {gain} < 2 * aa_spread_permille {spread}"
    return True, "ok"


def parse_stdout(text: str) -> tuple[int, int, int, int, int]:
    """Parse `<work_units> <error_count> <digest> <steady_ns> <startup_ns>`.

    Fail closed: any missing or non-numeric field yields error_count >= 1.
    """
    toks = text.split()
    if len(toks) < 5:
        return 0, 1, 0, 0, 0
    try:
        wu, err, dig, steady, startup = (int(toks[i]) for i in range(5))
    except ValueError:
        return 0, 1, 0, 0, 0
    if wu < 0 or err < 0 or dig < 0 or steady < 0 or startup < 0:
        return 0, 1, 0, 0, 0
    return wu, err, dig, steady, startup


def git_revision() -> str:
    try:
        out = subprocess.check_output(
            ["git", "rev-parse", "HEAD"], cwd=ROOT, text=True
        ).strip()
    except (subprocess.CalledProcessError, FileNotFoundError):
        return "0" * 40
    return out if len(out) == 40 else "0" * 40


def _pin_prefix() -> list[str]:
    if shutil.which("taskset") is None:
        return []
    try:
        cpus = sorted(os.sched_getaffinity(0))
    except AttributeError:
        return []
    if not cpus:
        return []
    return ["taskset", "-c", str(cpus[0])]


def run_trial(bin_path: Path, pin: list[str]) -> dict:
    cmd = pin + [str(bin_path)]
    t0 = _mono_ns()
    proc = subprocess.run(cmd, check=False, capture_output=True, text=True)
    wall = _mono_ns() - t0
    wu, err, dig, steady, _printed_startup = parse_stdout(proc.stdout)
    if proc.returncode != 0:
        err += 1
    # Honest startup: everything outside the timed loop, including process
    # start and teardown. The fixture's fifth field is a placeholder.
    startup = max(0, wall - steady)
    return {
        "wall_ns": wall,
        "steady_ns": steady,
        "startup_ns": startup,
        "work_units": wu,
        "error_count": err,
        "digest": dig,
        "exit_code": proc.returncode,
    }


def _mono_ns() -> int:
    return time_ns()


def time_ns() -> int:
    import time
    return time.monotonic_ns()


def build_pair(out_dir: Path) -> tuple[Path, Path, list[str]]:
    if not BIN.is_file():
        raise SystemExit(f"missing {BIN}; run: lake build lean-native")
    ref = out_dir / "hotpoly_v2_ref"
    opt = out_dir / "hotpoly_v2_opt"
    common = [
        str(BIN), "build-exe", str(SOURCE),
        "--opt", OPT_FLAG, "--lto", LTO,
    ]
    subprocess.run(
        common + ["--backend=lake-llvm", "-o", str(ref)],
        cwd=ROOT, check=True,
    )
    subprocess.run(
        common + ["--backend=hybrid", "-o", str(opt)],
        cwd=ROOT, check=True,
    )
    return ref, opt, _pin_prefix()


def measure(runs: int, out_dir: Path | None) -> dict:
    if runs < MIN_RUNS:
        raise SystemExit(f"--runs {runs} rejected: v2 gate requires N >= {MIN_RUNS}")
    own = out_dir is None
    if own:
        tmp = tempfile.TemporaryDirectory(prefix="hotpoly-v2-")
        out_dir = Path(tmp.name)
    else:
        tmp = None
        out_dir.mkdir(parents=True, exist_ok=True)
    try:
        ref, opt, pin = build_pair(out_dir)
        # One warmup pair, excluded from medians.
        run_trial(ref, pin)
        run_trial(opt, pin)
        # One A/A pair and one A/B pair per round, so the two series share
        # the same thermal window instead of A/A finishing before A/B starts.
        aa: list[dict] = []
        ab: list[dict] = []
        for i in range(runs):
            a1 = run_trial(ref, pin)
            a2 = run_trial(ref, pin)
            aa.append({"round": i, "ref_1": a1, "ref_2": a2})
            if i % 2 == 0:
                left, right = run_trial(ref, pin), run_trial(opt, pin)
                sample = {"ref": left, "opt": right, "order": "ref-opt"}
            else:
                right, left = run_trial(opt, pin), run_trial(ref, pin)
                sample = {"ref": left, "opt": right, "order": "opt-ref"}
            sample["round"] = i
            ab.append(sample)
        return _aggregate(runs, pin, aa, ab)
    finally:
        if tmp is not None:
            tmp.cleanup()


def _aggregate(runs: int, pin: list[str], aa: list[dict], ab: list[dict]) -> dict:
    def col(rows, side, field):
        return [row[side][field] for row in rows]

    aa1 = col(aa, "ref_1", "steady_ns")
    aa2 = col(aa, "ref_2", "steady_ns")
    ab_ref = col(ab, "ref", "steady_ns")
    ab_opt = col(ab, "opt", "steady_ns")
    spread = aa_spread_permille(aa1, aa2)
    gain = ab_gain_permille(ab_ref, ab_opt)

    observed = []
    for row in aa:
        observed.extend((row["ref_1"], row["ref_2"]))
    for row in ab:
        observed.extend((row["ref"], row["opt"]))
    error_count = sum(s["error_count"] for s in observed)
    error_count += sum(
        0 if row["ref_1"]["work_units"] == row["ref_2"]["work_units"]
        and row["ref_1"]["digest"] == row["ref_2"]["digest"] else 1
        for row in aa
    )
    wu_ok = all(s["work_units"] == WORK_UNITS for s in observed)
    dig_ok = all(s["digest"] == DIGEST for s in observed)
    passed, reason = benchmark_gate(
        runs, error_count, wu_ok, dig_ok, gain, spread,
        aa_pair_count=len(aa), ab_sample_count=len(ab),
    )
    return {
        "schema": "lean-native.hotpoly_steady_state.v2",
        "identity": "WL-NUM-HOTPOLY-STEADY",
        "workload": "WL-NUM-HOTPOLY-STEADY",
        "source": "benchmarks/HotPolySteadyStateBenchmark.lean",
        "git_revision": git_revision(),
        "runs": runs,
        "warmup_pairs": 1,
        "opt_flag": OPT_FLAG,
        "lto": LTO,
        "ref_backend": "lake-llvm",
        "opt_backend": "hybrid",
        "flags_matched": True,
        "cpu_pin": pin[2] if pin else None,
        "work_units": WORK_UNITS,
        "digest": DIGEST,
        "error_count": error_count,
        "work_units_matched": wu_ok,
        "digests_matched": dig_ok,
        "aa_steady_median_1_ns": median_nat(aa1),
        "aa_steady_median_2_ns": median_nat(aa2),
        "aa_spread_permille": spread,
        "ab_steady_ref_median_ns": median_nat(ab_ref),
        "ab_steady_opt_median_ns": median_nat(ab_opt),
        "ab_gain_permille": gain,
        "ab_wall_ref_median_ns": median_nat(col(ab, "ref", "wall_ns")),
        "ab_wall_opt_median_ns": median_nat(col(ab, "opt", "wall_ns")),
        "ab_startup_ref_median_ns": median_nat(col(ab, "ref", "startup_ns")),
        "ab_startup_opt_median_ns": median_nat(col(ab, "opt", "startup_ns")),
        "gate_passed": passed,
        "gate_reason": reason,
        "raw_samples": {"aa": aa, "ab": ab},
    }


def write_result(doc: dict, path: Path | None) -> Path:
    sha = doc["git_revision"][:8]
    dest = path or (HERE / "results" / f"LN-HOTPOLY-V2-{sha}.json")
    dest.parent.mkdir(parents=True, exist_ok=True)
    dest.write_text(json.dumps(doc, indent=2, sort_keys=True) + "\n")
    return dest


def _fail(msg: str) -> None:
    raise SystemExit(f"self-test failed: {msg}")


def self_test() -> None:
    wu, err, dig, steady, startup = parse_stdout(
        f"{WORK_UNITS} 0 {DIGEST} 2100000 2500000\n"
    )
    if (wu, err, dig, steady, startup) != (WORK_UNITS, 0, DIGEST, 2_100_000, 2_500_000):
        _fail(f"parser happy path {wu, err, dig, steady, startup}")
    # Trailing fields are the v2 extension; a 3-field legacy line is not v2.
    if parse_stdout(f"{WORK_UNITS} 0 {DIGEST}\n")[1] != 1:
        _fail("3-field stdout must fail closed for the v2 parser")
    if parse_stdout("not a number\n")[1] != 1:
        _fail("non-numeric stdout must fail closed")
    if parse_stdout(f"{WORK_UNITS} 0 {DIGEST} -1 2\n")[1] != 1:
        _fail("negative field must fail closed")
    # Five tokens, non-numeric digest: the ValueError arm, not the short-line arm.
    if parse_stdout(f"{WORK_UNITS} 0 abc 1 2\n") != (0, 1, 0, 0, 0):
        _fail("non-numeric third token must fail closed")

    # High A/A spread: gain 10 < 2 * spread 40.
    ok, reason = benchmark_gate(11, 0, True, True, 10, 40)
    if ok or "aa_spread" not in reason:
        _fail(f"high spread must reject, got {(ok, reason)}")
    # Zero gain.
    ok, reason = benchmark_gate(11, 0, True, True, 0, 0)
    if ok or reason != "ab_gain_permille = 0":
        _fail(f"zero gain must reject, got {(ok, reason)}")
    # error_count > 0.
    ok, reason = benchmark_gate(11, 3, True, True, 100, 1)
    if ok or "error_count" not in reason:
        _fail(f"error_count must reject, got {(ok, reason)}")
    # Digest mismatch is a separate predicate from the numeric gain.
    ok, reason = benchmark_gate(11, 0, True, False, 100, 1)
    if ok or reason != "digest mismatch":
        _fail(f"digest mismatch must reject, got {(ok, reason)}")
    # Work-unit mismatch and short N, also never accepted.
    if benchmark_gate(11, 0, False, True, 100, 1)[0]:
        _fail("work_units mismatch must reject")
    if benchmark_gate(10, 0, True, True, 100, 1)[0]:
        _fail("N < 11 must reject")
    # 2x noise multiplier is pinned: 79 < 2 * 40, 80 is the first accept.
    ok, reason = benchmark_gate(11, 0, True, True, 79, 40)
    if ok or "aa_spread" not in reason:
        _fail(f"gain 79 < 2 * spread 40 must reject, got {(ok, reason)}")
    ok, reason = benchmark_gate(11, 0, True, True, 80, 40)
    if not ok or reason != "ok":
        _fail(f"honest win must pass, got {(ok, reason)}")
    # A full `runs` with a short A/A or A/B list fails the third counter.
    if benchmark_gate(11, 0, True, True, 80, 0, aa_pair_count=10, ab_sample_count=11)[0]:
        _fail("aa_pair_count < 11 must reject")
    if benchmark_gate(11, 0, True, True, 80, 0, aa_pair_count=11, ab_sample_count=10)[0]:
        _fail("ab_sample_count < 11 must reject")

    # Median matches Lean `sorted[n / 2]` (upper middle), not statistics.median.
    if median_nat([1, 100, 3]) != 3 or median_nat([4, 1, 9, 2]) != 4:
        _fail(f"median_nat {[median_nat([1, 100, 3]), median_nat([4, 1, 9, 2])]}")
    if aa_spread_permille([1000] * 11, [1028] * 11) != 28:
        _fail("spread formula")
    if ab_gain_permille([1000] * 11, [1000] * 11) != 0:
        _fail("zero gain when opt is not strictly faster")
    if ab_gain_permille([2000] * 11, [1000] * 11) != 500:
        _fail("gain formula")

    doc = {
        "schema": "lean-native.hotpoly_steady_state.v2",
        "identity": "WL-NUM-HOTPOLY-STEADY",
        "raw_samples": {"aa": [{"round": 0}], "ab": [{"round": 0}]},
        "ab_wall_ref_median_ns": 1,
        "ab_startup_ref_median_ns": 1,
        "aa_spread_permille": 1,
        "ab_gain_permille": 1,
        "gate_passed": False,
    }
    missing = [k for k in RESULT_KEYS if k not in {
        *doc,
        "workload", "source", "git_revision", "runs", "warmup_pairs",
        "opt_flag", "lto", "ref_backend", "opt_backend", "flags_matched",
        "cpu_pin", "work_units", "digest", "error_count",
        "work_units_matched", "digests_matched",
        "aa_steady_median_1_ns", "aa_steady_median_2_ns",
        "ab_steady_ref_median_ns", "ab_steady_opt_median_ns",
        "ab_wall_opt_median_ns", "ab_startup_opt_median_ns", "gate_reason",
    } and k not in doc]
    # Schema probe: every required key is named, and a complete synthetic
    # document (the shape write_result emits) round-trips.
    blob = {k: (doc[k] if k in doc else 0) for k in RESULT_KEYS}
    blob["raw_samples"] = doc["raw_samples"]
    blob["schema"] = doc["schema"]
    blob["identity"] = doc["identity"]
    again = json.loads(json.dumps(blob, sort_keys=True))
    if list(again) != sorted(RESULT_KEYS):
        _fail(f"schema keys {list(again)}")
    if "aa" not in again["raw_samples"] or "ab" not in again["raw_samples"]:
        _fail("raw samples dropped")
    if set(RESULT_KEYS) != set(again):
        _fail("schema key set")
    # statistics is imported so a future edit cannot silently switch medians.
    if statistics.median([1, 2, 3, 4]) == median_nat([1, 2, 3, 4]):
        _fail("upper-middle median must differ from statistics.median on even N")
    if missing:
        _fail(f"internal key list {missing}")

    def sample(steady, *, wu=WORK_UNITS, digest=DIGEST, err=0, wall=None, startup=None):
        # `startup` here is the pre-correction placeholder. `run_trial` overwrites
        # it; these synthetic rows are what `_aggregate` stores after that.
        return {
            "wall_ns": 9_000_000 if wall is None else wall,
            "steady_ns": steady,
            "startup_ns": 0 if startup is None else startup,
            "work_units": wu,
            "error_count": err,
            "digest": digest,
            "exit_code": 0,
        }

    def rows(steady_ref, steady_opt, **kw):
        aa, ab = [], []
        for i in range(MIN_RUNS):
            aa.append({
                "round": i,
                "ref_1": sample(1000, **kw),
                "ref_2": sample(1000, **kw),
            })
            ab.append({
                "round": i,
                "order": "ref-opt" if i % 2 == 0 else "opt-ref",
                "ref": sample(steady_ref, wall=5_000_000, startup=99, **kw),
                "opt": sample(steady_opt, wall=4_000_000, startup=77, **kw),
            })
        return aa, ab

    # Gate reads steady_ns only. Wall and the printed startup disagree with it
    # and must not move spread or gain. 1000 -> 500 is 500 permille.
    aa, ab = rows(1000, 500)
    doc = _aggregate(MIN_RUNS, ["taskset", "-c", "0"], aa, ab)
    if doc["ab_gain_permille"] != 500 or doc["aa_spread_permille"] != 0:
        _fail(f"steady gate drifted toward wall/startup {doc['ab_gain_permille']} {doc['aa_spread_permille']}")
    if not doc["gate_passed"]:
        _fail(f"steady win must pass, {doc['gate_reason']}")
    if doc["ab_wall_ref_median_ns"] != 5_000_000 or doc["ab_startup_ref_median_ns"] != 99:
        _fail("wall and startup must be retained separately from the gate")
    if doc["ab_steady_ref_median_ns"] != 1000 or doc["ab_steady_opt_median_ns"] != 500:
        _fail("steady medians")
    # Swapped ref/opt: opt slower, gain clamps to 0, gate rejects.
    aa, ab = rows(500, 1000)
    swapped = _aggregate(MIN_RUNS, [], aa, ab)
    if swapped["ab_gain_permille"] != 0 or swapped["gate_passed"]:
        _fail(f"swapped ref/opt must reject, gain {swapped['ab_gain_permille']}")
    # Wrong work_units and a foreign digest reject, and error_count sums.
    aa, ab = rows(1000, 500, wu=1, digest=1, err=2)
    bad = _aggregate(MIN_RUNS, [], aa, ab)
    if bad["work_units_matched"] or bad["digests_matched"] or bad["gate_passed"]:
        _fail("wrong work_units/digest must reject")
    # `rows(..., err=2)` stamps all 4 samples per round. ref_1 agrees with ref_2,
    # so the A/A mismatch counter adds 0: 11 * 4 * 2 = 88.
    if bad["error_count"] != MIN_RUNS * 4 * 2:
        _fail(f"error_count not aggregated, got {bad['error_count']}")
    # Short A/A list fails even when `runs` says 11.
    short = _aggregate(MIN_RUNS, [], aa[:10], ab)
    if short["gate_passed"] or "aa 10" not in short["gate_reason"]:
        _fail(f"short aa must reject, {short['gate_reason']}")

    dest = write_result(doc, Path(tempfile.mkdtemp(prefix="hotpoly-v2-selftest-")) / "out.json")
    try:
        loaded = json.loads(dest.read_text())
    finally:
        dest.unlink()
        dest.parent.rmdir()
    if loaded["schema"] != "lean-native.hotpoly_steady_state.v2":
        _fail("write_result schema")
    if len(loaded["raw_samples"]["aa"]) != MIN_RUNS or len(loaded["raw_samples"]["ab"]) != MIN_RUNS:
        _fail("write_result dropped raw samples")
    if loaded["ab_gain_permille"] != 500 or loaded["ab_wall_ref_median_ns"] == loaded["ab_steady_ref_median_ns"]:
        _fail("write_result mixed wall into the steady gate")
    print("hotpoly_v2 self-test: ok")


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    parser.add_argument("--self-test", action="store_true")
    parser.add_argument("--runs", type=int, default=MIN_RUNS)
    parser.add_argument("--out-dir", type=Path, default=None)
    parser.add_argument("--result", type=Path, default=None)
    parser.add_argument(
        "--require-pass", action="store_true",
        help="exit 1 unless the steady-state gate passes (default: always record)",
    )
    args = parser.parse_args(argv)
    if args.self_test:
        self_test()
        return 0
    doc = measure(args.runs, args.out_dir)
    dest = write_result(doc, args.result)
    print(
        f"runs={doc['runs']} error_count={doc['error_count']} "
        f"spread={doc['aa_spread_permille']} gain={doc['ab_gain_permille']} "
        f"gate={doc['gate_passed']} ({doc['gate_reason']}) -> {dest}"
    )
    if args.require_pass and not doc["gate_passed"]:
        return 1
    return 0


if __name__ == "__main__":
    sys.exit(main())
