#!/usr/bin/env python3
"""IR-06 sequential and chunked Adler-32 through production build-exe.

The linked source is not a second copy of the audited module. Definitions from
`def MOD` up to the modular-helper section are extracted verbatim from
LeanNative/Roadmap/IR06Adler32.lean, then a fixed chunked driver is appended.
The binary therefore executes IR-06's `join` / `summarize` / `finalize`, not
`adler32Client`. The contract client is connected only by the kernel-checked
bridge in LeanNative/Admission/Adler32Bridge.lean. This demo does not execute
that client and does not claim `row4_gate_holds` or a fully proved closure.

Checks, against Python zlib.adler32:
  1. hybrid build with --enable-dataflow: at module level the pass records
     zero rewrites (dataflow_rewritten == 0) and at least one fallback
     (dataflow_fallback >= 1), and stdout matches;
  2. the same source without the flag: enable_dataflow is false and stdout matches;
  3. ELF objdump of l_adler32Chunked, l_summarize and _lean_main;
  4. a one-byte mutation of the l_adler32Chunked span is refused before execution;
  5. three source mutants (order, modulus, finalize), each built with
     --enable-dataflow. Each records the same module-level observation
     (dataflow_rewritten == 0, dataflow_fallback >= 1) and lists
     l_adler32Chunked in compiled_decls, and each is detected exactly on the
     vectors where that mutation changes the digest;
  6. unless --sequential-only, relink the dataflow objects with a Linux pthread
     driver. Distinct kernel TIDs attest to worker participation, not speedup
     or simultaneous scheduling on different physical cores. The standalone
     self-test uses a C model when the project driver is unavailable.
"""
import argparse, ast, io, json, os, re, shutil, subprocess, sys, tempfile, zlib
from contextlib import redirect_stderr, redirect_stdout
from pathlib import Path

MOD = 65521
NMAX = 5552
WIKIPEDIA = 300286872
CALL_TARGET = re.compile(r"\b(?:call|jmp)q?\s+[0-9a-f]+\s+<([^>]+)>")

DRIVER_TAIL = """\
def splitAt : Nat → List UInt8 → List UInt8 × List UInt8
  | 0, xs => ([], xs)
  | _ + 1, [] => ([], [])
  | n + 1, x :: xs => let (p, r) := splitAt n xs; (x :: p, r)

def adler32Chunked (xs : List UInt8) : UInt32 :=
  let rec go : Nat → List UInt8 → AdlerSummary → UInt32
    | 0, _, acc => finalize acc
    | _ + 1, [], acc => finalize acc
    | fuel + 1, ys, acc =>
      let (pre, rest) := splitAt 5552 ys
      go fuel rest (join acc (summarize pre))
  go (xs.length / 5552 + 2) xs empty

def hexVal (c : Char) : Nat :=
  if '0' ≤ c && c ≤ '9' then c.toNat - '0'.toNat
  else if 'a' ≤ c && c ≤ 'f' then 10 + c.toNat - 'a'.toNat
  else 0

def parseHex (s : String) : List UInt8 :=
  let rec go : List Char → List UInt8
    | [] => []
    | a :: b :: rest => UInt8.ofNat (hexVal a * 16 + hexVal b) :: go rest
    | _ :: rest => go rest
  go s.toList

def main (args : List String) : IO UInt32 := do
  let bs := parseHex (args[0]?.getD "")
  IO.println s!"{adler32Chunked bs}"
  return 0
"""

# Sources are the extracted definitions with one substitution, so a mutant cannot
# drift from IR-06 and cannot embed an expected digest.
MUTATIONS = {
    "order": {
        "note": "chunk order swapped in go: join (summarize pre) acc",
        "fragment": "join (summarize pre) acc",
        "old": "go fuel rest (join acc (summarize pre))",
        "new": "go fuel rest (join (summarize pre) acc)",
        "swap": True,
        "join_mod": MOD,
        "drop_len": False,
        "detected": ["mix11111", "mix16656"],
        "matched": ["empty", "b00", "bff", "wikipedia", "ff5552", "ff5553", "ff12000", "z20000"],
    },
    "modulus": {
        "note": "join modulus 65520 instead of MOD",
        "fragment": "% 65520",
        "old": "(x.a + y.a) % MOD, (x.b + y.b + y.len * x.a) % MOD",
        "new": "(x.a + y.a) % 65520, (x.b + y.b + y.len * x.a) % 65520",
        "swap": False,
        "join_mod": 65520,
        "drop_len": False,
        "detected": ["ff5552", "ff5553", "mix11111", "ff12000", "mix16656"],
        "matched": ["empty", "b00", "bff", "wikipedia", "z20000"],
    },
    "finalize": {
        "note": "finalize drops + s.len; empty still matches because its length is 0",
        "fragment": "((s.b) % MOD)",
        "old": "((s.b + s.len) % MOD)",
        "new": "((s.b) % MOD)",
        "swap": False,
        "join_mod": MOD,
        "drop_len": True,
        "detected": ["b00", "bff", "wikipedia", "ff5552", "ff5553", "mix11111", "ff12000", "z20000", "mix16656"],
        "matched": ["empty"],
    },
}


def vectors():
    return [
        ("empty", b""),
        ("b00", bytes([0x00])),
        ("bff", bytes([0xFF])),
        ("wikipedia", b"Wikipedia"),
        ("ff5552", bytes([0xFF]) * 5552),
        ("ff5553", bytes([0xFF]) * 5553),
        ("mix11111", bytes((i * 7 + 3) % 256 for i in range(11111))),
        ("ff12000", bytes([0xFF]) * 12000),
        ("z20000", bytes(20000)),
        ("mix16656", bytes((i * 13 + 1) % 256 for i in range(16656))),
    ]


def of_byte(x):
    return (1, x % MOD, x % MOD)


def join(x, y, mod):
    xl, xa, xb = x
    yl, ya, yb = y
    return (xl + yl, (xa + ya) % mod, (xb + yb + yl * xa) % mod)


def summarize(bs, mod):
    acc = (0, 0, 0)
    for x in reversed(bs):
        acc = join(of_byte(x), acc, mod)
    return acc


def finalize(summary, drop_len):
    length, a, b = summary
    extra = 0 if drop_len else length
    return (((b + extra) % MOD) * 65536 + (1 + a) % MOD) & 0xFFFFFFFF


def chunked(bs, join_mod, swap, drop_len):
    acc = (0, 0, 0)
    fuel = len(bs) // NMAX + 2
    rest = list(bs)
    while True:
        if fuel == 0 or not rest:
            return finalize(acc, drop_len)
        fuel -= 1
        pre, rest = rest[:NMAX], rest[NMAX:]
        summary = summarize(pre, join_mod)
        acc = join(summary, acc, join_mod) if swap else join(acc, summary, join_mod)


def zlib_digest(bs):
    return zlib.adler32(bs) & 0xFFFFFFFF


def repo_root():
    return Path(__file__).resolve().parent.parent


def ir06_text():
    path = repo_root() / "LeanNative" / "Roadmap" / "IR06Adler32.lean"
    return path.read_text(encoding="utf-8")


def extract_definitions(text):
    lines = text.splitlines(keepends=True)
    start = end = None
    for i, line in enumerate(lines):
        if start is None and line.startswith("def MOD"):
            start = i
        elif start is not None and line.startswith("/-! ## Modular helper"):
            end = i
            break
    if start is None or end is None:
        raise SystemExit("could not extract IR-06 definitions")
    block_lines = lines[start:end]
    block = "".join(block_lines)
    if "theorem" in block:
        raise SystemExit("extracted block contains a theorem")
    if len(block_lines) != 38:
        raise SystemExit("extracted block is %d lines, expected 38" % len(block_lines))
    return block


def clean_source(text=None):
    return extract_definitions(text if text is not None else ir06_text()) + DRIVER_TAIL


def bind_sources(clean):
    bound = {}
    for name, spec in MUTATIONS.items():
        count = clean.count(spec["old"])
        if count != 1:
            raise SystemExit("mutation %s matches %d times" % (name, count))
        source = clean.replace(spec["old"], spec["new"], 1)
        if source == clean or spec["fragment"] not in source or "def adler32Chunked" not in source:
            raise SystemExit("mutation %s did not produce a chunked source" % name)
        if str(WIKIPEDIA) in source:
            raise SystemExit("mutation %s hard-codes the Wikipedia digest" % name)
        bound[name] = dict(spec, source=source)
    return bound


def find_driver(explicit, optional=False):
    if explicit:
        path = Path(explicit)
        if not path.is_file():
            sys.exit("lean-native binary not found: %s" % path)
        return path
    path = repo_root() / ".lake" / "build" / "bin" / "lean-native"
    if not path.is_file():
        if optional:
            return None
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


def build(driver, src, out_bin, receipt, enable, keep=None):
    argv = [
        str(driver), "build-exe", str(src), "-o", str(out_bin),
        "--backend=hybrid", "--lto=off", "--backend-receipt", str(receipt),
    ]
    if enable:
        argv.append("--enable-dataflow")
    env = os.environ.copy()
    if keep is not None:
        env.update(LEAN_NATIVE_KEEP_WORK_DIR=str(keep), LEAN_NATIVE_CACHE_DISABLE="1")
    proc = subprocess.run(argv, capture_output=True, text=True, env=env)
    if proc.returncode != 0 or not out_bin.is_file() or not receipt.is_file():
        detail = (proc.stderr or proc.stdout or "").strip()
        raise SystemExit("build-exe failed (%s): %s" % (proc.returncode, detail[-2000:]))
    return load_receipt(receipt)


def run_bin(path, payload):
    proc = subprocess.run([str(path), payload.hex()], capture_output=True, text=True, timeout=120)
    if proc.returncode != 0:
        raise SystemExit("linked binary failed (%s): %s" % (proc.returncode, (proc.stderr or "").strip()[-500:]))
    lines = [line.strip() for line in proc.stdout.splitlines() if line.strip()]
    if len(lines) != 1 or not lines[0].isdigit():
        raise SystemExit("expected one decimal line from %s, got %r" % (path, proc.stdout))
    return int(lines[0])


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


# When --json is set, status lines must not share stdout with the receipt.
JSON_STDOUT = False


def check(name, ok, detail):
    stream = sys.stderr if JSON_STDOUT else sys.stdout
    print("%s: %s %s" % (name, "PASS" if ok else "FAIL", detail), file=stream)
    return ok


def dump_payload(payload):
    print(json.dumps(payload, indent=2, sort_keys=True))


def hybrid_off(receipt):
    """Backend and LTO as recorded on the receipt, not as flags we passed in."""
    return receipt.get("backend") == "hybrid" and receipt.get("lto_mode") == "off"


def elf_case(binary, label):
    chunk = callees(disassemble(binary, "l_adler32Chunked"))
    entry = callees(disassemble(binary, "_lean_main"))
    summarize = disassemble(binary, "l_summarize")
    via = set(chunk)
    if "l_adler32Chunked_go" in chunk:
        via |= set(callees(disassemble(binary, "l_adler32Chunked_go")))
    sees_summarize = "l_summarize" in via
    entry_calls = "l_adler32Chunked" in entry
    symbol_present = bool(re.search(r"<l_summarize>:", summarize))
    ok = check(
        "elf-" + label,
        sees_summarize and entry_calls and symbol_present,
        "l_adler32Chunked_reaches_l_summarize=%s _lean_main_calls_l_adler32Chunked=%s chunk_callees=%s" % (
            sees_summarize, entry_calls, ",".join(chunk) or "none"))
    return {
        "tool": "objdump -d",
        "l_adler32Chunked_callees": chunk,
        "_lean_main_callees": entry,
        "l_adler32Chunked_reaches_l_summarize": sees_summarize,
        "_lean_main_calls_l_adler32Chunked": entry_calls,
    }, ok


def symbol_span(table, symbol):
    sections = re.findall(r"^\s*\d+\s+\.text\s+([0-9a-f]+)\s+([0-9a-f]+)\s+"
                          r"[0-9a-f]+\s+([0-9a-f]+)\s", table, re.M)
    symbols = re.findall(r"^([0-9a-f]+)\s+[^\n]*?\bF\s+\.text\s+([0-9a-f]+)"
                         r"\s+(?:\.hidden\s+)?%s$" % re.escape(symbol), table, re.M)
    if len(sections) != 1 or len(symbols) != 1:
        raise SystemExit("expected one .text section and one %s function" % symbol)
    size, base, offset = (int(x, 16) for x in sections[0])
    addr, length = (int(x, 16) for x in symbols[0])
    if not length or addr < base or addr + length > base + size:
        raise SystemExit("invalid %s extent" % symbol)
    return offset + addr - base, length


def symbol_bytes(binary, span):
    start, length = span
    with binary.open("rb") as stream:
        stream.seek(start)
        code = stream.read(length)
    if len(code) != length:
        raise SystemExit("truncated l_adler32Chunked")
    return code


def require_symbol_bytes(binary, span, expected):
    if symbol_bytes(binary, span) != expected:
        raise ValueError("l_adler32Chunked byte mismatch")


def byte_mutation_case(binary, mutant, span, expected):
    """Same-run artifact pin and deliberate 1-byte edit detection in the demo.

    Does not invoke a production loader gate, is not an independent golden pin,
    and does not execute the mutated copy.
    """
    shutil.copyfile(binary, mutant)
    clean_match = symbol_bytes(mutant, span) == expected
    if clean_match:
        require_symbol_bytes(mutant, span, expected)
    with mutant.open("r+b") as stream:
        stream.seek(span[0])
        stream.write(bytes([expected[0] ^ 1]))
    try:
        require_symbol_bytes(mutant, span, expected)
    except ValueError as exc:
        refused = str(exc) == "l_adler32Chunked byte mismatch"
    else:
        refused = False
    ok = check("mutate-bytes", clean_match and refused,
               "symbol=l_adler32Chunked clean_match=%s refused=%s" % (clean_match, refused))
    return ok, {"symbol": "l_adler32Chunked", "offset": span[0], "size": span[1],
                "clean_match": clean_match, "refused": refused}


def compare_vectors(binary, predict):
    rows = []
    ok = True
    for name, payload in vectors():
        got = run_bin(binary, payload)
        expect = predict(payload)
        oracle = zlib_digest(payload)
        row_ok = got == expect
        ok = ok and row_ok
        rows.append({"name": name, "length": len(payload), "stdout": got,
                     "model": expect, "zlib": oracle, "match_model": row_ok,
                     "match_zlib": got == oracle})
    return ok, rows


def mutation_case(driver, root, name, spec):
    src = root / ("Mutant%s.lean" % name.capitalize())
    src.write_text(spec["source"], encoding="utf-8")
    if str(WIKIPEDIA) in src.read_text(encoding="utf-8"):
        raise SystemExit("refusing to run: digest is hard-coded in the %s mutant" % name)
    out_bin = root / ("adler32-mutant-" + name)
    receipt = build(driver, src, out_bin, root / ("mutant-%s.json" % name), True)
    model_ok, rows = compare_vectors(
        out_bin, lambda bs: chunked(bs, spec["join_mod"], spec["swap"], spec["drop_len"]))
    detected = sorted(row["name"] for row in rows if not row["match_zlib"])
    matched = sorted(row["name"] for row in rows if row["match_zlib"])
    rewritten = nat_counter(receipt, "dataflow_rewritten")
    fallback = nat_counter(receipt, "dataflow_fallback")
    compiled = receipt.get("compiled_decls")
    ok = check(
        "mutate-" + name,
        hybrid_off(receipt)
        and receipt.get("enable_dataflow") is True
        and rewritten is not None and rewritten == 0
        and fallback is not None and fallback >= 1
        and isinstance(compiled, list) and "l_adler32Chunked" in compiled
        and model_ok
        and detected == sorted(spec["detected"])
        and matched == sorted(spec["matched"]),
        "backend=%s lto_mode=%s enable_dataflow=%s module_rewritten=%s module_fallback=%s compiled_l_adler32Chunked=%s detected=%s" % (
            receipt.get("backend"), receipt.get("lto_mode"), receipt.get("enable_dataflow"),
            rewritten, fallback, isinstance(compiled, list) and "l_adler32Chunked" in compiled,
            ",".join(detected)))
    return ok, {
        "mutation": spec["note"],
        "backend": receipt.get("backend"),
        "lto_mode": receipt.get("lto_mode"),
        "enable_dataflow": receipt.get("enable_dataflow"),
        "dataflow_rewritten": receipt.get("dataflow_rewritten"),
        "dataflow_fallback": receipt.get("dataflow_fallback"),
        "compiled_l_adler32Chunked": isinstance(compiled, list) and "l_adler32Chunked" in compiled,
        "detected": detected,
        "matched": matched,
        "vectors": rows,
    }


PTHREAD_DRIVER = r"""
#define _GNU_SOURCE
#include <pthread.h>
#include <stdint.h>
#include <stdio.h>
#include <sys/syscall.h>
#include <unistd.h>

enum { CAP = 65536, MAX_CHUNKS = (CAP + NMAX - 1) / NMAX, WORKERS = 4 };
typedef struct { uint32_t len, a, b; } Summary;
static uint8_t input[CAP + 1];
static Summary chunks[MAX_CHUNKS];
static long tids[MAX_CHUNKS];
static size_t length, count, workers;
static pthread_barrier_t start;

#ifdef LINKED
#include <lean/lean.h>
extern void lean_initialize_thread(void), lean_finalize_thread(void);
extern lean_object *l_summarize(lean_object *);
extern lean_object *l_join(lean_object *, lean_object *);
extern uint32_t l_finalize(lean_object *);

// Only small Nat values cross threads, never thread-local Lean allocations.
static Summary summarize(const uint8_t *p, size_t n) {
    lean_object *xs = lean_box(0);
    while (n) {
        lean_object *cell = lean_alloc_ctor(1, 2, 0);
        lean_ctor_set(cell, 0, lean_box(p[--n]));
        lean_ctor_set(cell, 1, xs);
        xs = cell;
    }
    lean_object *s = l_summarize(xs);  // borrows xs
    Summary out = {lean_unbox(lean_ctor_get(s, 0)), lean_unbox(lean_ctor_get(s, 1)),
                   lean_unbox(lean_ctor_get(s, 2))};
    lean_dec(s);
    lean_dec(xs);
    return out;
}

static lean_object *box_summary(Summary s) {
    lean_object *obj = lean_alloc_ctor(0, 3, 0);
    lean_ctor_set(obj, 0, lean_box(s.len));
    lean_ctor_set(obj, 1, lean_box(s.a));
    lean_ctor_set(obj, 2, lean_box(s.b));
    return obj;
}

static uint32_t digest(void) {
    lean_object *acc = box_summary((Summary){0});
    for (size_t i = 0; i < count; ++i) {
        lean_object *next = l_join(acc, box_summary(chunks[i])); // consumes rhs
        lean_dec(acc);
        acc = next;
    }
    uint32_t result = l_finalize(acc);
    lean_dec(acc);
    return result;
}
#else
// Standalone self-test model of IR06's zero-based summary and ordered join.
static Summary summarize(const uint8_t *p, size_t n) {
    Summary s = {n, 0, 0};
    for (size_t i = 0; i < n; ++i) {
        s.a = (s.a + p[i]) % MOD;
        s.b = (s.b + s.a) % MOD;
    }
    return s;
}

static uint32_t digest(void) {
    Summary x = {0};
    for (size_t i = 0; i < count; ++i) {
        Summary y = chunks[i];
        x.b = (x.b + y.b + y.len * x.a) % MOD;
        x.a = (x.a + y.a) % MOD;
        x.len += y.len;
    }
    return ((x.b + x.len) % MOD << 16) | ((1 + x.a) % MOD);
}
#endif

static void *worker(void *arg) {
#ifdef LINKED
    lean_initialize_thread();
#endif
    pthread_barrier_wait(&start);
    for (size_t i = *(size_t *)arg; i < count; i += workers) {
        size_t offset = i * NMAX, n = length - offset;
        tids[i] = syscall(SYS_gettid);
        chunks[i] = summarize(input + offset, n < NMAX ? n : NMAX);
    }
#ifdef LINKED
    lean_finalize_thread();
#endif
    return NULL;
}

static int run(void) {
    length = fread(input, 1, sizeof input, stdin);
    if (ferror(stdin) || length > CAP) return 1;
    count = (length + NMAX - 1) / NMAX;
    workers = count < WORKERS ? count : WORKERS;
    if (workers) {
        pthread_t threads[WORKERS];
        size_t indices[WORKERS];
        if (pthread_barrier_init(&start, NULL, workers)) return 2;
        for (size_t i = 0; i < workers; ++i) {
            indices[i] = i;
            if (pthread_create(&threads[i], NULL, worker, &indices[i])) _exit(3);
        }
        for (size_t i = 0; i < workers; ++i)
            if (pthread_join(threads[i], NULL)) _exit(4);
        pthread_barrier_destroy(&start);
    }
    for (size_t i = 0; i < count; ++i)
        printf("%ld %u %u %u\n", tids[i], chunks[i].len, chunks[i].a, chunks[i].b);
    uint32_t ordered = digest();
    if (count > 1) {
        Summary first = chunks[0];
        chunks[0] = chunks[count - 1];
        chunks[count - 1] = first;
    }
    printf("%u %u\n", ordered, digest());
    return 0;
}

#ifdef LINKED
// Keep stock.o's main and module initialization; replace just the CLI callback.
lean_object *__wrap_lean_run_main(lean_object *(*fn)(int, char **), int argc, char **argv) {
    return lean_io_result_mk_ok(lean_box_uint32(run()));
}
#else
int main(void) { return run(); }
#endif
"""


def pthread_binary(root, objects):
    src, binary = root / "pthread.c", root / "pthread-adler32"
    src.write_text(PTHREAD_DRIVER, encoding="utf-8")
    cc = shutil.which("clang") or shutil.which("cc")
    if not cc:
        raise SystemExit("a C compiler is required for the pthread demo")
    argv = [cc, "-O2", "-pthread", f"-DNMAX={NMAX}", f"-DMOD={MOD}", str(src), "-o", str(binary)]
    if objects is not None:
        native = objects / "lnir.o"
        symbols = subprocess.check_output(["nm", "--defined-only", str(native)], text=True)
        for symbol in ("l_summarize", "l_join", "l_finalize"):
            if not re.search(rf" T {symbol}$", symbols, re.M):
                raise SystemExit(f"missing native {symbol} in {native}")
        prefix = Path(subprocess.check_output(["lean", "--print-prefix"], text=True).strip())
        lib = prefix / "lib" / "lean"
        argv += ["-DLINKED", f"-I{prefix}/include", str(native), str(objects / "stock.o"),
                 "-Wl,--wrap=lean_run_main", f"-L{lib}", f"-Wl,-rpath,{lib}", "-lleanshared", "-lm", "-ldl"]
    subprocess.run(argv, check=True)
    return binary


def pthread_case(root, objects):
    mode = "lean-native-linked" if objects is not None else "standalone-C (no Lean compiler)"
    binary = pthread_binary(root, objects)
    rows = []
    rejected = False
    for name, bs in vectors() + [("mix65536", bytes(range(256)) * 256)]:
        lines = subprocess.check_output([str(binary)], input=bs, timeout=120).splitlines()
        got, swapped = map(int, lines.pop().split())
        chunks = [list(map(int, line.split())) for line in lines]
        tids = [tid for tid, length, a, b in chunks]
        distinct_worker_tids = len(set(tids))
        parts = [bs[i:i + NMAX] for i in range(0, len(bs), NMAX)]
        oracle = zlib_digest(bs)
        ok = (got == oracle and len(chunks) == len(parts) and all(t > 0 for t in tids)
              and all(tuple(row[1:]) == summarize(part, MOD) for row, part in zip(chunks, parts))
              and (len(bs) <= NMAX or distinct_worker_tids >= 2))
        check("pthread-" + name, ok, f"length={len(bs)} distinct_worker_tids={distinct_worker_tids} "
              f"digest={got} zlib={oracle}")
        rows.append(dict(name=name, length=len(bs), digest=got, zlib=oracle, worker_tids=tids,
                         distinct_worker_tids=distinct_worker_tids, passed=ok))
        if name == "mix11111":
            reordered = parts[-1] + b"".join(parts[1:-1]) + parts[0]
            rejected = check("swapped-chunks", len(parts[0]) != len(parts[-1])
                             and swapped == zlib_digest(reordered) and swapped != oracle,
                             f"swapped={swapped} expected={oracle} rejected={swapped != oracle}")
    passed = rejected and all(row["passed"] for row in rows)
    check("multicore", passed, f"mode={mode}")
    return {"mode": mode, "vectors": rows, "swapped_rejected": rejected, "passed": passed}


def run_cases(driver, multicore=True):
    results = []
    with tempfile.TemporaryDirectory(prefix="ir06-adler32-") as tmp:
        root = Path(tmp)
        clean = clean_source()
        bound = bind_sources(clean)
        src = root / "Adler32.lean"
        src.write_text(clean, encoding="utf-8")
        if str(WIKIPEDIA) in src.read_text(encoding="utf-8"):
            raise SystemExit("refusing to run: digest is hard-coded in the candidate")
        with_bin = root / "adler32-dataflow"
        without_bin = root / "adler32-stock"
        objects = root / "objects" if multicore else None
        with_receipt = build(driver, src, with_bin, root / "with.json", True, objects)
        table = subprocess.check_output(["objdump", "-ht", str(with_bin)], text=True)
        span = symbol_span(table, "l_adler32Chunked")
        expected_code = symbol_bytes(with_bin, span)
        without_receipt = build(driver, src, without_bin, root / "without.json", False)
        with_ok, with_rows = compare_vectors(with_bin, lambda bs: zlib_digest(bs))
        without_ok, without_rows = compare_vectors(without_bin, lambda bs: zlib_digest(bs))
        wiki = next(row for row in with_rows if row["name"] == "wikipedia")
        rewritten = nat_counter(with_receipt, "dataflow_rewritten")
        fallback = nat_counter(with_receipt, "dataflow_fallback")
        without_rewritten = nat_counter(without_receipt, "dataflow_rewritten")
        compiled = with_receipt.get("compiled_decls")
        results.append(check(
            "dataflow",
            hybrid_off(with_receipt)
            and with_receipt.get("enable_dataflow") is True
            and rewritten is not None and rewritten == 0
            and fallback is not None and fallback >= 1
            and isinstance(compiled, list) and "l_adler32Chunked" in compiled
            and with_ok and wiki["stdout"] == WIKIPEDIA,
            "backend=%s lto_mode=%s enable_dataflow=%s module_rewritten=%s module_fallback=%s compiled_l_adler32Chunked=%s zlib_mismatches=%d" % (
                with_receipt.get("backend"), with_receipt.get("lto_mode"),
                with_receipt.get("enable_dataflow"), rewritten, fallback,
                isinstance(compiled, list) and "l_adler32Chunked" in compiled,
                sum(1 for row in with_rows if not row["match_zlib"]))))
        results.append(check(
            "stock",
            hybrid_off(without_receipt)
            and without_receipt.get("enable_dataflow") is False
            and without_rewritten == 0 and without_ok
            and [row["stdout"] for row in without_rows] == [row["stdout"] for row in with_rows],
            "backend=%s lto_mode=%s enable_dataflow=%s module_rewritten=%s zlib_mismatches=%d" % (
                without_receipt.get("backend"), without_receipt.get("lto_mode"),
                without_receipt.get("enable_dataflow"), without_rewritten,
                sum(1 for row in without_rows if not row["match_zlib"]))))
        with_elf, with_elf_ok = elf_case(with_bin, "dataflow")
        without_elf, without_elf_ok = elf_case(without_bin, "stock")
        results += [with_elf_ok, without_elf_ok]
        byte_ok, byte_entry = byte_mutation_case(
            with_bin, root / "adler32-mutant-bytes", span, expected_code)
        results.append(byte_ok)
        mutants = {"bytes": byte_entry}
        for name, spec in bound.items():
            ok, entry = mutation_case(driver, root, name, spec)
            results.append(ok)
            mutants[name] = entry
        pthread = pthread_case(root, objects) if multicore else None
        if pthread:
            results.append(pthread["passed"])
        payload = {
            "backend": with_receipt.get("backend"),
            "lto_mode": with_receipt.get("lto_mode"),
            "driver": str(driver),
            "oracle": "zlib.adler32",
            "contract_client_executed": False,
            "multicore": multicore and pthread["passed"],
            "pthread": pthread,
            "cases": {
                "dataflow": {
                    "enable_dataflow": with_receipt.get("enable_dataflow"),
                    "dataflow_rewritten": with_receipt.get("dataflow_rewritten"),
                    "dataflow_fallback": with_receipt.get("dataflow_fallback"),
                    "vectors": with_rows,
                },
                "stock": {
                    "enable_dataflow": without_receipt.get("enable_dataflow"),
                    "dataflow_rewritten": without_receipt.get("dataflow_rewritten"),
                    "dataflow_fallback": without_receipt.get("dataflow_fallback"),
                    "vectors": without_rows,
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
    return None


def self_test(driver=None, multicore=True):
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
            texts = [elt.value for elt in node.elts if isinstance(elt, ast.Constant) and isinstance(elt.value, str)]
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
    if "l_adler32Chunked" not in literals or "compiled_decls" not in literals:
        problems.append("checks do not require l_adler32Chunked in compiled_decls")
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
    for wanted in ("objdump", "l_adler32Chunked", "l_summarize", "_lean_main"):
        if wanted not in literals:
            problems.append("ELF verification does not reference %s" % wanted)
    if "elf_case" not in fns or "disassemble" not in fns or "callees" not in fns:
        problems.append("ELF verification helpers are missing")
    if "row4_gate_holds" in literals or "fully_proved_closure" in literals:
        problems.append("demo asserts a receipt field this workload must not claim")
    mutants = module_dict(tree, "MUTATIONS")
    if not isinstance(mutants, ast.Dict):
        problems.append("MUTATIONS table is missing")
    else:
        keys = [k.value for k in mutants.keys if isinstance(k, ast.Constant) and isinstance(k.value, str)]
        if keys != ["order", "modulus", "finalize"]:
            problems.append("MUTATIONS must cover exactly order, modulus and finalize, got %r" % (keys,))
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
            if "fragment" not in fields or "old" not in fields or "new" not in fields:
                problems.append("MUTATIONS[%s] lacks fragment, old or new" % key)
                continue
            if fields["fragment"] not in fields["new"] and fields["fragment"] not in fields["old"]:
                problems.append("MUTATIONS[%s] fragment is absent from its substitution" % key)
            if str(WIKIPEDIA) in fields.get("new", "") or str(WIKIPEDIA) in fields.get("old", ""):
                problems.append("MUTATIONS[%s] hard-codes the digest" % key)
    clean = clean_source()
    try:
        bound = bind_sources(clean)
    except SystemExit as exc:
        problems.append(str(exc))
        bound = {}
    for name, spec in bound.items():
        if "def adler32Chunked" not in spec["source"]:
            problems.append("MUTATIONS[%s] source does not declare adler32Chunked" % name)
        if spec["source"] == clean:
            problems.append("MUTATIONS[%s] is not a mutation of the candidate" % name)
        if "theorem" in spec["source"].split("def splitAt", 1)[0]:
            problems.append("MUTATIONS[%s] extracted prefix contains a theorem" % name)
    if "def MOD" not in clean or "theorem" in extract_definitions(ir06_text()):
        problems.append("extraction did not take the definition block")
    if zlib_digest(b"Wikipedia") != WIKIPEDIA or zlib_digest(b"") != 1:
        problems.append("zlib.adler32 no longer matches the pinned Wikipedia or empty vector")
    names = [name for name, _ in vectors()]
    if len(names) != 10 or len(set(names)) != 10:
        problems.append("expected 10 distinct pinned vectors")
    if names[3] != "wikipedia" or len(vectors()[6][1]) != 11111:
        problems.append("pinned vector table moved the Wikipedia or 11111 discriminating input")
    mutation_fn = fns.get("mutation_case")
    if mutation_fn is None:
        problems.append("mutation_case() is missing")
    else:
        mutation_literals = "\n".join(list_literals(mutation_fn))
        for wanted in ("dataflow_rewritten", "dataflow_fallback", "enable_dataflow",
                       "backend", "lto_mode", "compiled_decls", "l_adler32Chunked"):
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
    if "run_cases" not in fns or not any(isinstance(node, ast.Call) and isinstance(node.func, ast.Name)
                                         and node.func.id == "byte_mutation_case" for node in ast.walk(fns["run_cases"])):
        problems.append("run_cases() does not exercise the binary mutation")
    else:
        for field in ("backend", "lto_mode"):
            reads = any(
                isinstance(sub, ast.Call) and isinstance(sub.func, ast.Attribute) and sub.func.attr == "get"
                and any(isinstance(arg, ast.Constant) and arg.value == field for arg in sub.args)
                for sub in ast.walk(fns["run_cases"]))
            if not reads:
                problems.append("run_cases() does not read receipt %s" % field)
            hardcoded = any(
                isinstance(sub, ast.Dict) and any(
                    isinstance(key, ast.Constant) and key.value == field
                    and isinstance(val, ast.Constant) and isinstance(val.value, str)
                    for key, val in zip(sub.keys, sub.values))
                for sub in ast.walk(fns["run_cases"]))
            if hardcoded:
                problems.append("run_cases() hard-codes %s instead of copying the receipt" % field)
    out_buf, err_buf = io.StringIO(), io.StringIO()
    global JSON_STDOUT
    saved_json = JSON_STDOUT
    JSON_STDOUT = True
    try:
        with redirect_stdout(out_buf), redirect_stderr(err_buf):
            check("json-probe", True, "status stays off stdout")
            dump_payload({"backend": "from-receipt", "lto_mode": "from-receipt", "passed": True})
    finally:
        JSON_STDOUT = saved_json
    raw = out_buf.getvalue()
    try:
        parsed = json.loads(raw)
    except json.JSONDecodeError as exc:
        problems.append("json stdout is not one JSON document: %s" % exc)
    else:
        if parsed.get("passed") is not True or "json-probe:" not in err_buf.getvalue() or "json-probe:" in raw:
            problems.append("json mode mixed a status line into stdout")
    table = " 13 .text 0008 4010 4010 0004 2**4\n4012 g F .text 0003 l_adler32Chunked\n"
    with tempfile.TemporaryDirectory(prefix="ir06-byte-test-") as tmp:
        clean_bin, mutant = Path(tmp) / "clean", Path(tmp) / "mutant"
        clean_bin.write_bytes(bytes(range(12)))
        ok, entry = byte_mutation_case(clean_bin, mutant, symbol_span(table, "l_adler32Chunked"), bytes([6, 7, 8]))
        expected = bytearray(range(12))
        expected[6] ^= 1
        if not ok or entry["size"] != 3 or mutant.read_bytes() != expected:
            problems.append("wrong symbol bytes mutated or accepted")
    report = root / "verification" / "evidence_report.py"
    probe = subprocess.run([sys.executable, "-B", str(report), "--self-test"], capture_output=True, text=True)
    if probe.returncode != 0:
        problems.append("evidence_report.py --self-test failed: %s" % (probe.stderr or probe.stdout).strip())
    if problems:
        raise SystemExit("self-test failed: " + "; ".join(problems))
    pthread = None
    if multicore:
        with tempfile.TemporaryDirectory(prefix="ir06-pthread-test-") as tmp:
            work = Path(tmp)
            objects = None
            if driver is not None:
                src = work / "Adler32.lean"
                src.write_text(clean, encoding="utf-8")
                objects = work / "objects"
                build(driver, src, work / "adler32", work / "with.json", True, objects)
            pthread = pthread_case(work, objects)
            if not pthread["passed"]:
                raise SystemExit("self-test failed: pthread checks")
    if JSON_STDOUT:
        dump_payload({"passed": True, "multicore": pthread is not None, "pthread": pthread})
    print("demo_ir06_adler32 self-test OK", file=sys.stderr if JSON_STDOUT else sys.stdout)


def main(argv=None):
    ap = argparse.ArgumentParser(description="IR-06 Adler-32 linked hybrid build-exe demonstration")
    ap.add_argument("--lean-native", "--driver", dest="lean_native",
                    help="path to the lean-native driver (default .lake/build/bin/lean-native)")
    ap.add_argument("--json", action="store_true", help="print the case receipt as JSON")
    ap.add_argument("--self-test", action="store_true", help="check wiring and pthreads (standalone C if no project driver)")
    modes = ap.add_mutually_exclusive_group()
    modes.add_argument("--multicore", action="store_true", default=True, help="run pthread checks (default)")
    modes.add_argument("--sequential-only", dest="multicore", action="store_false", help="skip pthread checks")
    args = ap.parse_args(argv)
    global JSON_STDOUT
    JSON_STDOUT = bool(args.json)
    if args.self_test:
        self_test(find_driver(args.lean_native, optional=True), args.multicore)
        return 0
    if shutil.which("clang") is None:
        sys.exit("clang is required to link the build-exe binaries")
    if shutil.which("objdump") is None:
        sys.exit("objdump is required for the ELF symbol verification")
    payload = run_cases(find_driver(args.lean_native), args.multicore)
    if args.json:
        dump_payload(payload)
    return 0 if payload["passed"] else 1


if __name__ == "__main__":
    sys.exit(main())
