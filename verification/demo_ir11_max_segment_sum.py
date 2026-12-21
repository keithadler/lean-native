#!/usr/bin/env python3
"""Untimed IR-11 ordered chunk composition through production build-exe.

The linked program runs the roadmap definitions, not the Admission client.
IR11Bridge connects their results in Lean, not compiler or linker behavior.
Dataflow counters are module observations, not claims about individual calls.
"""
import argparse
import io
import json
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile
from contextlib import redirect_stdout, redirect_stderr

from demo_ir06_adler32 import (build, callees, disassemble, find_driver,
                               hybrid_off, nat_counter, repo_root, symbol_span)


DRIVER_TAIL = """\
end IR11MaxSegmentSum
open IR11MaxSegmentSum

@[noinline] def mssChunked (xs : List Int) : Int :=
  let rec go : Nat → List Int → MssSummary → Int
    | 0, _, acc => acc.best
    | _ + 1, [], acc => acc.best
    | fuel + 1, ys, acc =>
      let (pre, rest) := ys.splitAt 32
      let part := mssSummarize pre
      go fuel rest (mssJoin acc part)
  go (xs.length / 32 + 2) xs mssEmpty

def main (args : List String) : IO UInt32 := do
  let some xs := args.mapM String.toInt? | return 1
  IO.println (mssChunked xs)
  return 0
"""


def clean_source():
    path = repo_root() / "LeanNative/Roadmap/IR11MaxSegmentSum.lean"
    # Retain proofs required by the dependent monoid record. Exclude the oracle.
    prefix, marker, _ = path.read_text(encoding="utf-8").partition("-- For one starting position,")
    if not marker or not prefix.rstrip().endswith("def mssSummarize := mssMonoid.summarize"):
        raise SystemExit("unexpected IR-11 definition boundary")
    return prefix + DRIVER_TAIL


# Change only the driver. Choosing the better individual chunk drops the
# crossing term without manufacturing a false proof of MssSummary.bounds.
MUTATIONS = {
    "order": ("mssJoin acc part", "mssJoin part acc"),
    "cross": ("mssJoin acc part", "if acc.best > part.best then acc else part"),
    "identity": ("xs mssEmpty", "xs (mssElem 1)"),
}


def sources():
    clean = clean_source()
    result = {"dataflow": clean, "stock": clean}
    for name, (old, new) in MUTATIONS.items():
        if clean.count(old) != 1 or old == new:
            raise SystemExit("invalid source mutation: " + name)
        result[name] = clean.replace(old, new)
    return result


def vectors():
    return {
        "empty": [], "negative": [-9, -1, -3], "positive": [23], "zero": [0],
        "mixed": [-2, 4, -1, 3, -8], "alternating": [5, -4] * 43,
        "exact": [1] * 32, "over": [1] * 33,
        "crossing": [-20] * 31 + [7, 9] + [-20] * 31,
        "threeChunks": [-50] * 30 + [3] * 36 + [-50] * 30,
        "wide": [2**32 - 1, -1, 2**32 - 1],
        "mix1025": [(i * 73 + 19) % 211 - 104 for i in range(1025)],
        "mix4096": [(i * i * 17 + 3) % 101 - 50 for i in range(4096)],
    }


def brute_force(xs):
    best = 0
    for start in range(len(xs)):
        total = 0
        for end in range(start, len(xs)):
            total += xs[end]
            if total > best:
                best = total
    return best


def predictions(xs):
    chunks = [xs[i:i+32] for i in range(0, len(xs), 32)]
    best = brute_force(xs)
    return {"dataflow": best, "stock": best,
            "order": brute_force([x for chunk in reversed(chunks) for x in chunk]),
            "cross": max(map(brute_force, chunks), default=0),
            "identity": brute_force([1] + xs)}


CHUNK = "l_mssChunked"
LOOP = "l_mssChunked_go"
SUMMARY = "l_IR11MaxSegmentSum_OrderedMonoidSummary_summarize___redArg"


def receipt_ok(receipt, enabled):
    compiled = receipt.get("compiled_decls")
    fallback = nat_counter(receipt, "dataflow_fallback")
    return (hybrid_off(receipt) and receipt.get("enable_dataflow") is enabled
            and nat_counter(receipt, "dataflow_rewritten") == 0
            and (not enabled or (fallback is not None and fallback >= 1))
            and isinstance(compiled, list) and CHUNK in compiled and LOOP in compiled
            and SUMMARY in compiled)


def elf_case(binary):
    with binary.open("rb") as f:
        if f.read(4) != b"\x7fELF":
            raise SystemExit("expected an ELF executable")
    path = ["_lean_main", CHUNK, LOOP, SUMMARY]
    calls = {symbol: callees(disassemble(binary, symbol)) for symbol in path}
    for caller, target in zip(path, path[1:]):
        if target not in calls[caller]:
            raise SystemExit(f"missing objdump edge: {caller} -> {target}: {calls[caller]}")
    return {"tool": "objdump -d", "path": path, "callees": calls}


def require_code(binary, offset, expected):
    with binary.open("rb") as f:
        f.seek(offset)
        if f.read(len(expected)) != expected:
            raise ValueError("chunk loop byte mismatch")


def byte_control(binary, span):
    # Same-run pin, not a production loader check. Never execute the altered copy.
    offset, size = span
    expected = binary.read_bytes()[offset:offset + size]
    if not size or len(expected) != size:
        raise SystemExit("invalid loop span")
    mutant = binary.with_suffix(".mutated")
    shutil.copyfile(binary, mutant)
    require_code(mutant, offset, expected)
    with mutant.open("r+b") as f:
        f.seek(offset)
        f.write(bytes([expected[0] ^ 1]))
    try:
        require_code(mutant, offset, expected)
    except ValueError:
        return {"symbol": LOOP, "offset": offset, "size": size, "clean_match": True, "refused": True}
    raise SystemExit("mutated loop accepted")


def run_binary(binary, xs):
    proc = subprocess.run([str(binary), *map(str, xs)], capture_output=True,
                          text=True, timeout=120, check=True)
    if not proc.stdout.strip().isdecimal():
        raise SystemExit(f"unexpected binary output: {proc.stdout!r}")
    return int(proc.stdout)


def status(name, ok, detail):
    print(name, "PASS" if ok else "FAIL", detail, file=sys.stderr)


def run_cases(driver):
    tests = vectors()
    models = {n: predictions(xs) for n, xs in tests.items()}
    cases, elf, mutations = {}, {}, {}
    passed = True
    with tempfile.TemporaryDirectory(prefix="ir11-mss-") as tmp:
        root = Path(tmp)
        for name, source in sources().items():
            src = root / (name.capitalize() + ".lean")
            src.write_text(source, encoding="utf-8")
            binary = root / name
            receipt = build(driver, src, binary, root / (name + ".json"), name != "stock")
            entry = {key: receipt.get(key) for key in (
                "backend", "lto_mode", "enable_dataflow", "dataflow_rewritten", "dataflow_fallback")}
            ok = receipt_ok(receipt, name != "stock")
            rows = []
            for n, xs in tests.items():
                got = run_binary(binary, xs)
                oracle, model = models[n]["dataflow"], models[n][name]
                rows.append(dict(name=n, length=len(xs), stdout=got, oracle=oracle, model=model,
                                 match_oracle=got == oracle, match_model=got == model))
                ok = ok and got == model
            detected = [row["name"] for row in rows if not row["match_oracle"]]
            status_detail = f"{entry} mismatches={detected}"
            entry["vectors"] = rows
            if name in MUTATIONS:
                ok = ok and 0 < len(detected) < len(rows)
                mutations[name] = dict(entry, detected=detected,
                                       matched=[r["name"] for r in rows if r["match_oracle"]])
            else:
                cases[name] = entry
                elf[name] = elf_case(binary)
                if name == "dataflow":
                    table = subprocess.check_output(["objdump", "-ht", str(binary)], text=True)
                    mutations["bytes"] = byte_control(binary, symbol_span(table, LOOP))
                    status("byte mutation", True, mutations["bytes"])
            status(name, ok, status_detail)
            passed = passed and ok
    return dict(passed=passed, backend=cases["dataflow"]["backend"], lto_mode=cases["dataflow"]["lto_mode"],
                driver=str(driver), oracle="O(n^2) exhaustive contiguous sums, empty allowed",
                contract_client_executed=False, multicore=False, cases=cases, elf=elf, mutations=mutations)


def emit(payload):
    print(json.dumps(payload, indent=2, sort_keys=True))


def self_test():
    variants = sources()
    assert len(set(variants.values())) == 4 and variants["dataflow"] == variants["stock"]
    models = {n: predictions(xs) for n, xs in vectors().items()}
    assert models["crossing"] == dict(dataflow=16, stock=16, order=9, cross=9, identity=16)
    assert models["threeChunks"]["dataflow"] == 108
    assert models["negative"]["dataflow"] == models["empty"]["dataflow"] == 0
    assert models["empty"]["identity"] == 1 and models["over"]["cross"] == 32
    good = dict(backend="hybrid", lto_mode="off", enable_dataflow=True, dataflow_rewritten=0,
                dataflow_fallback=1, compiled_decls=[CHUNK, LOOP, SUMMARY])
    assert receipt_ok(good, True) and not receipt_ok(good, False)
    for key, bad in dict(backend="stock", lto_mode="thin", enable_dataflow=1,
                         dataflow_rewritten=False, dataflow_fallback=0, compiled_decls=[]).items():
        assert not receipt_ok(dict(good, **{key: bad}), True)
    with tempfile.TemporaryDirectory() as tmp:
        fixture = Path(tmp) / "fixture"
        fixture.write_bytes(bytes(range(12)))
        table = f" 13 .text 0008 4010 4010 0004 2**4\n4012 g F .text 0003 {LOOP}\n"
        control = byte_control(fixture, symbol_span(table, LOOP))
        assert control["refused"] and control["offset"] == 6
        expected = bytearray(range(12))
        expected[6] ^= 1
        assert fixture.with_suffix(".mutated").read_bytes() == expected
    out, err = io.StringIO(), io.StringIO()
    with redirect_stdout(out), redirect_stderr(err):
        status("probe", True, "not JSON")
        emit({"passed": True})
    assert json.loads(out.getvalue()) == {"passed": True} and "probe" in err.getvalue()
    subprocess.run([sys.executable, "-B", str(Path(__file__).with_name("evidence_report.py")),
                    "--self-test"], check=True, stdout=sys.stderr)
    status("demo_ir11_max_segment_sum self-test", True, "no compiler invoked")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--json", action="store_true")
    parser.add_argument("--self-test", action="store_true")
    parser.add_argument("--driver", "--lean-native")
    args = parser.parse_args()
    if args.self_test:
        self_test()
        if args.json:
            emit({"self_test": True, "passed": True})
        return 0
    payload = run_cases(find_driver(args.driver))
    if args.json:
        emit(payload)
    return 0 if payload["passed"] else 1


if __name__ == "__main__":
    sys.exit(main())
