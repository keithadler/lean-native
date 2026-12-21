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

ELF symbol verification reads the two linked square binaries with objdump -d
and inspects only the direct call/jmp targets of each symbol:
  - the --enable-dataflow binary's l_sumSquares must not reference l_List_range,
    because the checked rewrite (squareBodyParam) replaced the range foldl with
    a scalar loop that makes no runtime list calls, and clang -O3 reduces that
    loop to a closed form in the linked binary;
  - the stock binary's l_sumSquares must still reference l_List_range;
  - _lean_main must call l_sumSquares in both binaries.

Mutation refusal controls are each built WITH --enable-dataflow at N = 64 and must
record dataflow_rewritten = 0, dataflow_fallback >= 1 and print the independently
computed stock value:
  - range mutation: List.range (n.toNat + 1) instead of List.range n.toNat;
  - body mutation: acc + x * x + 1 instead of acc + x * x;
  - seed mutation: the non-constant seed n instead of the constant 0.

The demo also pins l_sumSquares bytes from the clean ELF, flips one
code byte in a separate copy and requires rejection before execution.

Default backend is hybrid: build-exe's default lnir mode is fail-closed when the
entry stays on the stock runtime, and lake-llvm never records a dataflow rewrite.
"""
import argparse, ast, json, os, re, shutil, subprocess, sys, tempfile
from pathlib import Path

N = 4194304
DIGEST = "6148905895144194048"
CUBE_N = 64
MUT_N = 64
MASK = (1 << 64) - 1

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

MUTATIONS = {
    "range": {
        "note": "range mutation: List.range (n.toNat + 1) instead of List.range n.toNat",
        "range_extra": 1,
        "body_extra": 0,
        "seed": 0,
        "fragment": "(n.toNat + 1)",
        "source": """\
def sumSquares (n : UInt64) : UInt64 :=
  (List.range (n.toNat + 1)).foldl (fun acc i =>
    let x := UInt64.ofNat i
    acc + x * x) 0

def main (args : List String) : IO UInt32 := do
  let n := (args[0]?.bind String.toNat?).getD %d
  IO.println s!"{sumSquares (UInt64.ofNat n)}"
  return 0
""" % MUT_N,
    },
    "body": {
        "note": "body mutation: acc + x * x + 1 instead of acc + x * x",
        "range_extra": 0,
        "body_extra": 1,
        "seed": 0,
        "fragment": "acc + x * x + 1",
        "source": """\
def sumSquares (n : UInt64) : UInt64 :=
  (List.range n.toNat).foldl (fun acc i =>
    let x := UInt64.ofNat i
    acc + x * x + 1) 0

def main (args : List String) : IO UInt32 := do
  let n := (args[0]?.bind String.toNat?).getD %d
  IO.println s!"{sumSquares (UInt64.ofNat n)}"
  return 0
""" % MUT_N,
    },
    "seed": {
        "note": "seed mutation: non-constant seed n instead of the constant 0",
        "range_extra": 0,
        "body_extra": 0,
        "seed": MUT_N,
        "fragment": "acc + x * x) n",
        "source": """\
def sumSquares (n : UInt64) : UInt64 :=
  (List.range n.toNat).foldl (fun acc i =>
    let x := UInt64.ofNat i
    acc + x * x) n

def main (args : List String) : IO UInt32 := do
  let n := (args[0]?.bind String.toNat?).getD %d
  IO.println s!"{sumSquares (UInt64.ofNat n)}"
  return 0
""" % MUT_N,
    },
}

CALL_TARGET = re.compile(r"\b(?:call|jmp)q?\s+[0-9a-f]+\s+<([^>]+)>")


def cube_digest(n):
    total = 0
    for i in range(n):
        total = (total + i * i * i) & MASK
    return str(total)


def fold_model(n, range_extra=0, body_extra=0, seed=0):
    total = seed & MASK
    for i in range(n + range_extra):
        total = (total + i * i + body_extra) & MASK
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
        sys.exit("lean-native binary not found at %s (pass --driver)" % path)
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


def disassemble(binary, symbol):
    argv = ["objdump", "-d", "--disassemble=%s" % symbol, str(binary)]
    proc = subprocess.run(argv, capture_output=True, text=True)
    if proc.returncode != 0:
        raise SystemExit("objdump failed for %s in %s: %s" % (
            symbol, binary, (proc.stderr or proc.stdout or "").strip()[-500:]))
    if not re.search(r"^[0-9a-f]+ <%s>:$" % re.escape(symbol), proc.stdout, re.M):
        raise SystemExit("symbol %s is absent from %s" % (symbol, binary))
    return proc.stdout


def callees(text):
    names = set()
    for raw in CALL_TARGET.findall(text):
        name = raw.split("@")[0].split("+")[0].strip()
        if name:
            names.add(name)
    return sorted(names)


def nat_counter(receipt, key):
    value = receipt.get(key)
    return value if type(value) is int else None


def check(name, ok, detail):
    print("%s: %s %s" % (name, "PASS" if ok else "FAIL", detail))
    return ok


def elf_case(binary, label, expect_range):
    squares = callees(disassemble(binary, "l_sumSquares"))
    entry = callees(disassemble(binary, "_lean_main"))
    calls_range = "l_List_range" in squares
    entry_calls = "l_sumSquares" in entry
    ok = check(
        "elf-" + label,
        calls_range is expect_range and entry_calls is True,
        "l_sumSquares_calls_l_List_range=%s _lean_main_calls_l_sumSquares=%s l_sumSquares_callees=%s" % (
            calls_range, entry_calls, ",".join(squares) or "none"))
    return {
        "tool": "objdump -d",
        "l_sumSquares_callees": squares,
        "_lean_main_callees": entry,
        "l_sumSquares_calls_l_List_range": calls_range,
        "_lean_main_calls_l_sumSquares": entry_calls,
    }, ok


def symbol_span(table):
    # objdump -h prints section size, VMA, LMA and file offset. Symbol values
    # are virtual addresses, not offsets into the ELF file.
    sections = re.findall(r"^\s*\d+\s+\.text\s+([0-9a-f]+)\s+([0-9a-f]+)\s+"
                          r"[0-9a-f]+\s+([0-9a-f]+)\s", table, re.M)
    symbols = re.findall(r"^([0-9a-f]+)\s+[^\n]*?\bF\s+\.text\s+([0-9a-f]+)"
                         r"\s+(?:\.hidden\s+)?l_sumSquares$", table, re.M)
    if len(sections) != 1 or len(symbols) != 1:
        raise SystemExit("expected one .text section and one l_sumSquares function")
    size, base, offset = (int(x, 16) for x in sections[0])
    addr, length = (int(x, 16) for x in symbols[0])
    if not length or addr < base or addr + length > base + size:
        raise SystemExit("invalid l_sumSquares extent")
    return offset + addr - base, length


def symbol_bytes(binary, span):
    start, length = span
    with binary.open("rb") as stream:
        stream.seek(start)
        code = stream.read(length)
    if len(code) != length:
        raise SystemExit("truncated l_sumSquares")
    return code


def require_square_bytes(binary, span, expected):
    if symbol_bytes(binary, span) != expected:
        raise ValueError("l_sumSquares byte mismatch")


def byte_mutation_case(binary, mutant, span, expected):
    """Same-run artifact pin and deliberate 1-byte edit detection in the demo.

    Does not invoke a production loader gate, is not an independent golden pin,
    and does not execute the mutated copy.
    """
    shutil.copyfile(binary, mutant)
    clean_match = symbol_bytes(mutant, span) == expected
    if clean_match:
        require_square_bytes(mutant, span, expected)
    with mutant.open("r+b") as stream:
        stream.seek(span[0])
        stream.write(bytes([expected[0] ^ 1]))
    try:
        require_square_bytes(mutant, span, expected)
    except ValueError as exc:
        refused = str(exc) == "l_sumSquares byte mismatch"
    else:
        refused = False
    ok = check("mutate-bytes", clean_match and refused,
               "symbol=l_sumSquares clean_match=%s refused=%s" % (clean_match, refused))
    return ok, {"symbol": "l_sumSquares", "offset": span[0], "size": span[1],
                "clean_match": clean_match, "refused": refused}


def mutation_case(driver, root, name, spec):
    src = root / ("Mutant%s.lean" % name.capitalize())
    src.write_text(spec["source"], encoding="utf-8")
    if DIGEST in src.read_text(encoding="utf-8"):
        raise SystemExit("refusing to run: digest is hard-coded in the %s mutant" % name)
    out_bin = root / ("sum-squares-mutant-" + name)
    receipt = build(driver, src, out_bin, root / ("mutant-%s.json" % name), True)
    out = run_bin(out_bin, str(MUT_N))
    expected = fold_model(MUT_N, spec["range_extra"], spec["body_extra"], spec["seed"])
    rewritten = nat_counter(receipt, "dataflow_rewritten")
    fallback = nat_counter(receipt, "dataflow_fallback")
    ok = check(
        "mutate-" + name,
        receipt.get("enable_dataflow") is True
        and rewritten is not None and rewritten == 0
        and fallback is not None and fallback >= 1
        and out == expected,
        "enable_dataflow=%s rewritten=%s fallback=%s stdout=%s expected=%s" % (
            receipt.get("enable_dataflow"), rewritten, fallback, out, expected))
    return ok, {
        "mutation": spec["note"],
        "enable_dataflow": receipt.get("enable_dataflow"),
        "dataflow_rewritten": receipt.get("dataflow_rewritten"),
        "dataflow_fallback": receipt.get("dataflow_fallback"),
        "stdout": out,
        "expected": expected,
        "n": MUT_N,
    }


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
        table = subprocess.check_output(["objdump", "-ht", str(with_bin)], text=True)
        span = symbol_span(table)
        expected_code = symbol_bytes(with_bin, span)
        without_receipt = build(driver, squares, without_bin, root / "without.json", False)
        cube_receipt = build(driver, cubes, cube_bin, root / "cube.json", True)
        require_square_bytes(with_bin, span, expected_code)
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

        with_elf, with_elf_ok = elf_case(with_bin, "dataflow", False)
        without_elf, without_elf_ok = elf_case(without_bin, "stock", True)
        results += [with_elf_ok, without_elf_ok]

        byte_ok, byte_entry = byte_mutation_case(
            with_bin, root / "sum-squares-mutant-bytes", span, expected_code)
        results.append(byte_ok)
        mutants = {"bytes": byte_entry}
        for name, spec in MUTATIONS.items():
            ok, entry = mutation_case(driver, root, name, spec)
            results.append(ok)
            mutants[name] = entry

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
            "elf": {"dataflow": with_elf, "stock": without_elf},
            "mutations": mutants,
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


def module_dict(tree, name):
    for node in tree.body:
        if isinstance(node, ast.Assign) and any(
                isinstance(t, ast.Name) and t.id == name for t in node.targets):
            return node.value
    return None


def literal_text(node):
    if isinstance(node, ast.Constant) and isinstance(node.value, str):
        return node.value
    if isinstance(node, ast.BinOp) and isinstance(node.left, ast.Constant) and isinstance(node.left.value, str):
        return node.left.value
    return None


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
    for wanted in ("True", "False"):
        if not any(isinstance(sub, ast.Compare) and len(sub.ops) == 1 and isinstance(sub.ops[0], ast.Is)
                   and any(isinstance(part, ast.Constant) and part.value is (wanted == "True")
                           for part in sub.comparators)
                   for n in others for sub in ast.walk(n)):
            problems.append("checks do not compare a receipt flag is %s" % wanted)
    for wanted in ("objdump", "l_sumSquares", "l_List_range", "_lean_main"):
        if wanted not in literals:
            problems.append("ELF verification does not reference %s" % wanted)
    if "elf_case" not in fns or "disassemble" not in fns or "callees" not in fns:
        problems.append("ELF verification helpers are missing")
    mutants = module_dict(tree, "MUTATIONS")
    if not isinstance(mutants, ast.Dict):
        problems.append("MUTATIONS table is missing")
    else:
        keys = [k.value for k in mutants.keys if isinstance(k, ast.Constant) and isinstance(k.value, str)]
        if keys != ["range", "body", "seed"]:
            problems.append("MUTATIONS must cover exactly range, body and seed, got %r" % (keys,))
        for key, value in zip(keys, mutants.values):
            if not isinstance(value, ast.Dict):
                problems.append("MUTATIONS[%s] is not a table" % key)
                continue
            fields = {}
            for fkey, fval in zip(value.keys, value.values):
                if isinstance(fkey, ast.Constant) and isinstance(fkey.value, str):
                    text = literal_text(fval)
                    if text is not None:
                        fields[fkey.value] = text
            if "source" not in fields or "fragment" not in fields:
                problems.append("MUTATIONS[%s] lacks a source or a fragment" % key)
                continue
            if "def sumSquares" not in fields["source"]:
                problems.append("MUTATIONS[%s] source does not declare sumSquares" % key)
            if fields["fragment"] not in fields["source"]:
                problems.append("MUTATIONS[%s] fragment is absent from its source" % key)
            if fields["source"] == SUM_SQUARES:
                problems.append("MUTATIONS[%s] is not a mutation of the candidate" % key)
            if DIGEST in fields["source"]:
                problems.append("MUTATIONS[%s] hard-codes the digest" % key)
    mutation_fn = fns.get("mutation_case")
    if mutation_fn is None:
        problems.append("mutation_case() is missing")
    else:
        mutation_literals = "\n".join(list_literals(mutation_fn))
        for wanted in ("dataflow_rewritten", "dataflow_fallback", "enable_dataflow"):
            if wanted not in mutation_literals:
                problems.append("mutation_case() does not read %s" % wanted)
        refused = any(isinstance(sub, ast.Compare) and len(sub.ops) == 1 and isinstance(sub.ops[0], ast.Eq)
                      and any(isinstance(part, ast.Name) and part.id == "rewritten" for part in ast.walk(sub))
                      and any(isinstance(part, ast.Constant) and part.value == 0 for part in sub.comparators)
                      for sub in ast.walk(mutation_fn))
        if not refused:
            problems.append("mutation_case() does not require dataflow_rewritten == 0")
        fell_back = any(isinstance(sub, ast.Compare) and len(sub.ops) == 1 and isinstance(sub.ops[0], ast.GtE)
                        and any(isinstance(part, ast.Name) and part.id == "fallback" for part in ast.walk(sub))
                        and any(isinstance(part, ast.Constant) and part.value == 1 for part in sub.comparators)
                        for sub in ast.walk(mutation_fn))
        if not fell_back:
            problems.append("mutation_case() does not require dataflow_fallback >= 1")
        enabled = any(isinstance(sub, ast.Call) and isinstance(sub.func, ast.Name) and sub.func.id == "build"
                      and sub.args and isinstance(sub.args[-1], ast.Constant) and sub.args[-1].value is True
                      for sub in ast.walk(mutation_fn))
        if not enabled:
            problems.append("mutation_case() does not build the mutant with --enable-dataflow")
    if DIGEST in SUM_SQUARES or DIGEST in SUM_CUBES:
        problems.append("candidate source hard-codes the digest")
    if N != 4194304 or DIGEST != str((N * (N - 1) * (2 * N - 1) // 6) & MASK):
        problems.append("clean input or digest changed")
    if not any(isinstance(node, ast.Call) and isinstance(node.func, ast.Name)
               and node.func.id == "byte_mutation_case" for node in ast.walk(fns["run_cases"])):
        problems.append("run_cases() does not exercise the binary mutation")
    table = " 13 .text 0008 4010 4010 0004 2**4\n4012 g F .text 0003 l_sumSquares\n"
    with tempfile.TemporaryDirectory(prefix="ir01-byte-test-") as tmp:
        clean, mutant = Path(tmp) / "clean", Path(tmp) / "mutant"
        clean.write_bytes(bytes(range(12)))
        ok, entry = byte_mutation_case(clean, mutant, symbol_span(table), bytes([6, 7, 8]))
        expected = bytearray(range(12))
        expected[6] ^= 1
        if not ok or entry["size"] != 3 or mutant.read_bytes() != expected:
            problems.append("wrong symbol bytes mutated or accepted")
    report = root / "verification" / "evidence_report.py"
    probe = subprocess.run([sys.executable, str(report), "--self-test"], capture_output=True, text=True)
    if probe.returncode != 0:
        problems.append("evidence_report.py --self-test failed: %s" % (probe.stderr or probe.stdout).strip())
    if problems:
        raise SystemExit("self-test failed: " + "; ".join(problems))
    print("demo_ir01_sum_squares self-test OK")


def main(argv=None):
    ap = argparse.ArgumentParser(description="IR-01 unchanged sumSquares build-exe demonstration")
    ap.add_argument("--lean-native", "--driver", dest="lean_native",
                    help="path to the lean-native driver (default .lake/build/bin/lean-native)")
    ap.add_argument("--json", action="store_true", help="print the case receipt as JSON")
    ap.add_argument("--self-test", action="store_true", help="check the demo wiring without compiling")
    args = ap.parse_args(argv)
    if args.self_test:
        self_test()
        return 0
    if shutil.which("clang") is None:
        sys.exit("clang is required to link the build-exe binaries")
    if shutil.which("objdump") is None:
        sys.exit("objdump is required for the ELF symbol verification")
    payload = run_cases(find_driver(args.lean_native))
    if args.json:
        print(json.dumps(payload, indent=2, sort_keys=True))
    return 0 if payload["passed"] else 1


if __name__ == "__main__":
    sys.exit(main())
