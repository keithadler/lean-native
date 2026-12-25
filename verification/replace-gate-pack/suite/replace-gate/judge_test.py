"""Tests of the judge alone (A3.5): no Lean and no gate."""
import pathlib, sys, types

sys.path.append(str(pathlib.Path(__file__).resolve().parent))
from suite import judge  # noqa: E402

C = types.SimpleNamespace(fn="f", k="k")
REP = {"k": "{ params := [] }"}
OK = "ACCEPTED f { params := [] }\n"

# (label, expected exit, expected code, exit, stdout, stderr, passes)
TESTS = [
    ("accepted", 0, "ACCEPTED", 0, OK, "", True),
    ("refused", 1, "BASE", 1, "REFUSED BASE Init/Prelude.olean\n", "", True),
    ("first of two codes", 1, "BASE|KERNEL", 1, "REFUSED BASE x\n", "", True),
    ("second of two codes", 1, "BASE|KERNEL", 1, "REFUSED KERNEL x\n", "", True),
    ("third code", 1, "BASE|KERNEL", 1, "REFUSED ATTR x\n", "", False),
    ("usage", 2, "USAGE", 2, "", "usage", True),
    ("ACCEPTED plus a second line", 0, "ACCEPTED", 0, OK + "more\n", "", False),
    ("ACCEPTED twice", 0, "ACCEPTED", 0, OK + OK, "", False),
    ("ACCEPTED plus an empty line", 0, "ACCEPTED", 0, OK + "\n", "", False),
    ("ACCEPTED plus text without newline", 0, "ACCEPTED", 0, OK + "x", "", False),
    ("ACCEPTED without final newline", 0, "ACCEPTED", 0, OK[:-1], "", False),
    ("ACCEPTED after a carriage return", 0, "ACCEPTED", 0, "REFUSED BASE x\r" + OK, "", False),
    ("ACCEPTED for another function", 0, "ACCEPTED", 0, OK.replace(" f ", " g "), "", False),
    ("ACCEPTED with stderr", 0, "ACCEPTED", 0, OK, "warning", False),
    ("REFUSED BASE then ACCEPTED", 1, "BASE", 1, "REFUSED BASE x\n" + OK, "", False),
    ("bare REFUSED BASE then ACCEPTED", 1, "BASE", 1, "REFUSED BASE\n" + OK, "", False),
    ("REFUSED BASE then ACCEPTED, exit 0", 1, "BASE", 0, "REFUSED BASE x\n" + OK, "", False),
    ("REFUSED BASE then ACCEPTED, want ACCEPTED", 0, "ACCEPTED", 0, "REFUSED BASE x\n" + OK, "", False),
    ("no detail", 1, "BASE", 1, "REFUSED BASE\n", "", False),
    ("empty detail", 1, "BASE", 1, "REFUSED BASE \n", "", False),
    ("blank detail", 1, "BASE", 1, "REFUSED BASE    \n", "", False),
    ("REFUSED without newline", 1, "BASE", 1, "REFUSED BASE x", "", False),
    ("nothing on stdout", 1, "BASE", 1, "", "", False),
    ("internal failure", 1, "BASE", 3, "", "boom", False),
    ("internal failure that prints a refusal", 1, "BASE", 3, "REFUSED BASE x\n", "", False),
    ("timeout", 1, "BASE", "timeout", "", "", False),
]

# No status besides the expected one passes, whatever the gate printed before it ended.
for status, ending in ((3, "exit 3"), (134, "exit 134"), (-6, "death by SIGABRT"), (-11, "death by SIGSEGV")):
    TESTS += [(f"{ending}, want ACCEPTED", 0, "ACCEPTED", status, OK, "", False),
              (f"{ending}, want a refusal", 1, "BASE", status, "REFUSED BASE x\n", "", False),
              (f"{ending}, want exit 2", 2, "USAGE", status, "", "usage", False)]

bad = 0
for label, want_exit, want_code, rc, out, err, passes in TESTS:
    _, problem = judge(want_exit, want_code, C, REP, rc, out, err)
    ok = (problem is None) == passes
    bad += not ok
    print(f"{'ok  ' if ok else 'FAIL'}  {label}: {'passes' if problem is None else 'fails (' + problem + ')'}")
print(f"JUDGE {len(TESTS)} tests, {bad} failed")
sys.exit(1 if bad else 0)
