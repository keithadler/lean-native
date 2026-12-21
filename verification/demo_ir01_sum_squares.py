#!/usr/bin/env python3
"""IR-01 Lane B + Lane F: unchanged Lean sumSquares through production build-exe.

Builds one source three ways with the real lean-native driver and runs the linked
binaries. The digest is read from stdout. It is not written into the Lean source.
Receipts are the JSON files written by --backend-receipt.

  1. --enable-dataflow: enable_dataflow true, dataflow_rewritten >= 1,
     stdout 6148905895144194048 at N = 4194304.
  2. stock path, flag absent: dataflow_rewritten = 0, same stdout.
  3. cube negative control, flag present: dataflow_rewritten = 0,
     dataflow_fallback >= 1, stdout equals the independent stock cube sum.

Default backend is hybrid: build-exe's default lnir mode is fail-closed when the
entry stays on the stock runtime, and lake-llvm never records a dataflow rewrite.
"""
import argparse, ast, json, os, shutil, subprocess, sys, tempfile
from pathlib import Path

N = 4194304
DIGEST = "6148905895144194048"
CUBE_N = 64

SUM_SQUARES = """\
def sumSquares (n : UInt64) : UInt64 :=
  (List.range n.toNat).foldl (fun acc i =>
    let x := UInt64.ofNat i
    acc + x * x) 0

def main (args : List String) : IO UInt32 := do
  let n := (args[0]?.bind String.toNat?).getD %d
  IO.println s!"{sumSquares (UInt64.ofNat n)}"
  return 0
""" % N

SUM_CUBES = """\
def sumCubes (n : UInt64) : UInt64 :=
  (List.range n.toNat).foldl (fun acc i =>
    let x := UInt64.ofNat i
    acc + x * x * x) 0

def main (args : List String) : IO UInt32 := do
  let n := (args[0]?.bind String.toNat?).getD %d
  IO.println s!"{sumCubes (UInt64.ofNat n)}"
  return 0
""" % CUBE_N


def cube_digest(n):
    total = 0
    for i in range(n):
        total = (total + i * i * i) & ((1 << 64) - 1)
    return str(total)


def repo_root():
    return Path(__file__).resolve().parent.parent


def find_driver(explicit):
    if explicit:
        path = Path(explicit)
        if not path.is_file():
            sys.exit("lean-native binary not found: %s" % path)
        return path
    path = repo_root() / ".lake" / "build" / "bin" / "lean-native"
    if not path.is_file():
        sys.exit("lean-native binary not found at %s (pass --lean-native)" % path)
    return path


def load_receipt(path):
    raw = path.read_text(encoding="utf-8").strip()
    try:
        data = json.loads(raw)
    except json.JSONDecodeError as exc:
        raise SystemExit("receipt is not JSON: %s (%s)" % (path, exc))
    if not isinstance(data, dict):
        raise SystemExit("receipt is not an object: %s" % path)
    return data


def build(driver, src, out_bin, receipt, enable):
    argv = [
        str(driver), "build-exe", str(src), "-o", str(out_bin),
        "--backend=hybrid", "--lto=off", "--backend-receipt", str(receipt),
    ]
    if enable:
        argv.append("--enable-dataflow")
    proc = subprocess.run(argv, capture_output=True, text=True)
    if proc.returncode != 0 or not out_bin.is_file() or not receipt.is_file():
        detail = (proc.stderr or proc.stdout or "").strip()
        raise SystemExit("build-exe failed (%s): %s" % (proc.returncode, detail[-2000:]))
    return load_receipt(receipt)


def run_bin(path, arg):
    proc = subprocess.run([str(path), arg], capture_output=True, text=True)
    if proc.returncode != 0:
        raise SystemExit("linked binary failed (%s): %s" % (proc.returncode, (proc.stderr or "").strip()[-500:]))
    lines = [line.strip() for line in proc.stdout.splitlines() if line.strip()]
    if len(lines) != 1:
        raise SystemExit("expected one stdout line from %s, got %r" % (path, proc.stdout))
    return lines[0]


def nat_counter(receipt, key):
    value = receipt.get(key)
    return value if type(value) is int else None


def check(name, ok, detail):
    print("%s: %s %s" % (name, "PASS" if ok else "FAIL", detail))
    return ok


def run_cases(driver):
    results = []
    with tempfile.TemporaryDirectory(prefix="ir01-sum-squares-") as tmp:
        root = Path(tmp)
        squares = root / "SumSquares.lean"
        cubes = root / "SumCubes.lean"
        squares.write_text(SUM_SQUARES, encoding="utf-8")
        cubes.write_text(SUM_CUBES, encoding="utf-8")
        if DIGEST in squares.read_text(encoding="utf-8"):
            raise SystemExit("refusing to run: digest is hard-coded in the candidate")

        with_bin = root / "sum-squares-dataflow"
        without_bin = root / "sum-squares-stock"
        cube_bin = root / "sum-cubes-fallback"
        with_receipt = build(driver, squares, with_bin, root / "with.json", True)
        without_receipt = build(driver, squares, without_bin, root / "without.json", False)
        cube_receipt = build(driver, cubes, cube_bin, root / "cube.json", True)
        with_out = run_bin(with_bin, str(N))
        without_out = run_bin(without_bin, str(N))
        cube_out = run_bin(cube_bin, str(CUBE_N))
        expected_cube = cube_digest(CUBE_N)

        with_rewritten = nat_counter(with_receipt, "dataflow_rewritten")
        without_rewritten = nat_counter(without_receipt, "dataflow_rewritten")
        cube_rewritten = nat_counter(cube_receipt, "dataflow_rewritten")
        cube_fallback = nat_counter(cube_receipt, "dataflow_fallback")
        compiled = with_receipt.get("compiled_decls")
        results.append(check(
            "dataflow",
            with_receipt.get("enable_dataflow") is True
            and with_rewritten is not None and with_rewritten >= 1
            and isinstance(compiled, list) and "l_sumSquares" in compiled
            and with_out == DIGEST,
            "enable_dataflow=%s rewritten=%s compiled_l_sumSquares=%s stdout=%s" % (
                with_receipt.get("enable_dataflow"), with_rewritten,
                isinstance(compiled, list) and "l_sumSquares" in compiled, with_out)))
        results.append(check(
            "stock",
            without_receipt.get("enable_dataflow") is False
            and without_rewritten == 0 and without_out == DIGEST and without_out == with_out,
            "enable_dataflow=%s rewritten=%s stdout=%s" % (
                without_receipt.get("enable_dataflow"), without_rewritten, without_out)))
        results.append(check(
            "fallback",
            cube_receipt.get("enable_dataflow") is True
            and cube_rewritten == 0 and cube_fallback is not None and cube_fallback >= 1
            and cube_out == expected_cube,
            "rewritten=%s fallback=%s stdout=%s expected=%s" % (
                cube_rewritten, cube_fallback, cube_out, expected_cube)))
        payload = {
            "n": N,
            "digest": DIGEST,
            "backend": "hybrid",
            "driver": str(driver),
            "cases": {
                "dataflow": {
                    "enable_dataflow": with_receipt.get("enable_dataflow"),
                    "dataflow_rewritten": with_receipt.get("dataflow_rewritten"),
                    "dataflow_fallback": with_receipt.get("dataflow_fallback"),
                    "stdout": with_out,
                },
                "stock": {
                    "enable_dataflow": without_receipt.get("enable_dataflow"),
                    "dataflow_rewritten": without_receipt.get("dataflow_rewritten"),
                    "dataflow_fallback": without_receipt.get("dataflow_fallback"),
                    "stdout": without_out,
                },
                "fallback": {
                    "enable_dataflow": cube_receipt.get("enable_dataflow"),
                    "dataflow_rewritten": cube_receipt.get("dataflow_rewritten"),
                    "dataflow_fallback": cube_receipt.get("dataflow_fallback"),
                    "stdout": cube_out,
                    "expected": expected_cube,
                    "n": CUBE_N,
                },
            },
            "passed": all(results),
        }
    return payload


def list_literals(fn):
    values = []
    for sub in ast.walk(fn):
        if isinstance(sub, ast.Constant) and isinstance(sub.value, str):
            values.append(sub.value)
        elif isinstance(sub, ast.JoinedStr):
            values.extend(part.value for part in sub.values if isinstance(part, ast.Constant) and isinstance(part.value, str))
        elif isinstance(sub, ast.Name):
            values.append(sub.id)
        elif isinstance(sub, ast.Attribute):
            values.append(sub.attr)
        elif isinstance(sub, ast.keyword) and sub.arg:
            values.append(sub.arg)
    return values


def self_test():
    root = repo_root()
    script = Path(__file__).resolve()
    tree = ast.parse(script.read_text(encoding="utf-8"), filename=str(script))
    problems = []
    build_fn = next((n for n in tree.body if isinstance(n, ast.FunctionDef) and n.name == "build"), None)
    if build_fn is None:
        problems.append("build() is missing")
    else:
        flags = set(list_literals(build_fn))
        lists = [sub for sub in ast.walk(build_fn) if isinstance(sub, ast.List)]
        passed = False
        for node in lists:
            texts = []
            for elt in node.elts:
                if isinstance(elt, ast.Constant) and isinstance(elt.value, str):
                    texts.append(elt.value)
            if "build-exe" in texts and "--backend=hybrid" in texts and "--backend-receipt" in texts:
                passed = True
        if not passed:
            problems.append("build() argv does not pass build-exe, --backend=hybrid and --backend-receipt")
        appended = any(isinstance(sub, ast.Call) and isinstance(sub.func, ast.Attribute) and sub.func.attr == "append"
                       and any(isinstance(a, ast.Constant) and a.value == "--enable-dataflow" for a in sub.args)
                       for sub in ast.walk(build_fn))
        if "--enable-dataflow" not in flags or not appended:
            problems.append("build() does not append --enable-dataflow")
    fns = {n.name: n for n in tree.body if isinstance(n, ast.FunctionDef)}
    others = [n for name, n in fns.items() if name != "self_test"]
    literals = "\n".join(v for n in others for v in list_literals(n))
    if "l_sumSquares" not in literals or "compiled_decls" not in literals:
        problems.append("checks do not require l_sumSquares in compiled_decls")
    checks_flag = any(
        isinstance(sub, ast.Call) and sub.args and isinstance(sub.args[0], ast.Constant)
        and sub.args[0].value == "enable_dataflow"
        for n in others for sub in ast.walk(n))
    if not checks_flag:
        problems.append("checks do not read enable_dataflow")
    strict = False
    for n in others:
        for sub in ast.walk(n):
            if isinstance(sub, ast.Compare) and len(sub.ops) == 1 and isinstance(sub.ops[0], ast.Is):
                names = [getattr(part, "id", None) for part in ast.walk(sub) if isinstance(part, ast.Name)]
                if "type" in names and "int" in names:
                    strict = True
    if not strict:
        problems.append("counter checks do not compare type(value) is int")
    if DIGEST in SUM_SQUARES or DIGEST in SUM_CUBES:
        problems.append("candidate source hard-codes the digest")
    report = root / "verification" / "evidence_report.py"
    probe = subprocess.run([sys.executable, str(report), "--self-test"], capture_output=True, text=True)
    if probe.returncode != 0:
        problems.append("evidence_report.py --self-test failed: %s" % (probe.stderr or probe.stdout).strip())
    if problems:
        raise SystemExit("self-test failed: " + "; ".join(problems))
    print("demo_ir01_sum_squares self-test OK")


def main(argv=None):
    ap = argparse.ArgumentParser(description="IR-01 unchanged sumSquares build-exe demonstration")
    ap.add_argument("--lean-native", help="path to the lean-native driver (default .lake/build/bin/lean-native)")
    ap.add_argument("--json", action="store_true", help="print the case receipt as JSON")
    ap.add_argument("--self-test", action="store_true", help="check the demo wiring without compiling")
    args = ap.parse_args(argv)
    if args.self_test:
        self_test()
        return 0
    if shutil.which("clang") is None:
        sys.exit("clang is required to link the build-exe binaries")
    payload = run_cases(find_driver(args.lean_native))
    if args.json:
        print(json.dumps(payload, indent=2, sort_keys=True))
    return 0 if payload["passed"] else 1


if __name__ == "__main__":
    sys.exit(main())
