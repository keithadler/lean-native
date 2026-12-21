#!/usr/bin/env python3
"""Lane F developer-evidence report (read-only): for one unchanged Lean definition at a pinned
revision, which implementation actually ran, what is proved about it, what remains assumed, and
what did it cost. Every claim carries revision, command, assumptions, observed outcome, coverage
tier and delivery label; main is kept separate from isolated branches and draft PRs. Reads git
objects only and writes nothing inside the repository."""
import argparse, ast, datetime, hashlib, json, os, re, subprocess, sys

ISOLATED = {
    "ir15/gate0-countdown": ("f65092cf", "diagnostic countdown proofs and reusable AdmissionContract; Gate 0 production and timing held"),
    "pr-300": ("19365599", "Tier-0 green, HotPoly failed; never merge 168949da"),
    "pr-297": ("4ddaae85", "Tier-0 green, HotPoly failed and missed allocation target"),
    "pr-307": ("24e092f5", "Lean 4.37.1 port, Tier-0 failed; 4.36.0 stays pinned"),
    "pr-228": ("9e00ad2e", "open draft PR kept isolated from main"),
    "pr-171": ("c8af18e4", "open draft PR kept isolated from main"),
}
TIERS = {"machine-checked", "modeled", "measured", "assumed", "unknown"}
LABELS = {"integrated", "checked component", "isolated experiment", "research objective"}
ENTRY = r"``([^\s,\]\[]+)"
ASM = ("ASM-01 ISA and relocation correspondence; ASM-02 runtime C ABI and heap laws; ASM-03 source and attribute "
       "closure; ASM-04 pthread pool visibility; ASM-05 fixed constructor count and no extra axioms")
NEEDED = ("lean-toolchain", "LeanNative/IR/LNIR0.lean", "LeanNative/Proofs/AxiomAudit.lean", "README.md")
IR01_DEMO = "verification/demo_ir01_sum_squares.py"
IR06_DEMO = "verification/demo_ir06_adler32.py"
IR11_DEMO = "verification/demo_ir11_max_segment_sum.py"


def git(repo, *args):
    env = dict(os.environ, GIT_OPTIONAL_LOCKS="0", GIT_TERMINAL_PROMPT="0")
    return subprocess.run(["git", "-C", repo, *args], capture_output=True, text=True, env=env)


def repo_roots(path):
    p = git(path, "rev-parse", "--show-toplevel")
    if p.returncode != 0 or not p.stdout.strip():
        sys.exit("not a git repository: %s" % path)
    roots = [os.path.realpath(p.stdout.strip())]
    c = git(path, "rev-parse", "--git-common-dir")
    if c.returncode == 0 and c.stdout.strip():
        cd = c.stdout.strip()
        roots.append(os.path.realpath(cd if os.path.isabs(cd) else os.path.join(path, cd)))
    return roots


def inside_repo(target, roots):
    real = os.path.realpath(target)
    return any(real == r or real.startswith(r + os.sep) for r in roots)


def safe_write(out_dir, name, content, roots):
    dest = os.path.join(out_dir, name)
    if os.path.islink(dest):
        sys.exit("refusing to write through symlink: %s" % dest)
    if os.path.exists(dest) and os.lstat(dest).st_nlink > 1:
        sys.exit("refusing to write through hardlinked file: %s" % dest)
    if inside_repo(dest, roots):
        sys.exit("refusing to write inside the inspected repository: %s" % dest)
    flags = os.O_WRONLY | os.O_CREAT | os.O_TRUNC | getattr(os, "O_NOFOLLOW", 0)
    fd = os.open(dest, flags, 0o644)
    with os.fdopen(fd, "w", encoding="utf-8") as f:
        f.write(content)


def blob(repo, rev, path):
    p = git(repo, "show", "%s:%s" % (rev, path))
    return p.stdout if p.returncode == 0 else None


def resolve(repo, rev):
    p = git(repo, "rev-parse", "--verify", "--quiet", "%s^{commit}" % rev)
    return p.stdout.strip() if p.returncode == 0 else None


def ancestor(repo, a, b):
    return git(repo, "merge-base", "--is-ancestor", a, b).returncode == 0


def parse_ctors(src):
    lines = src.splitlines()
    for i, line in enumerate(lines):
        if re.match(r"^inductive\s+Code\b", line):
            names, j = [], i + 1
            while j < len(lines) and not (re.match(r"^\s*deriving\b", lines[j]) or
                                           (lines[j].strip() and not lines[j].startswith("  "))):
                names += re.findall(r"^\s*\|\s*([A-Za-z_][\w']*)", lines[j])
                j += 1
            return i + 1, names
    return None, []


def parse_theorems(src):
    lines = src.splitlines()
    for i, line in enumerate(lines):
        if re.search(r"def\s+pureKernelTheorems\s*:\s*List\s+Name\s*:=", line):
            for j in range(i + 1, len(lines)):
                if lines[j].strip() == "]":
                    return i + 1, [re.sub(r"--.*$", "", s) for s in lines[i + 1:j]]
    return None, None


def readme_scan(src, pattern):
    return [(n, m.group(1)) for n, line in enumerate(src.splitlines(), 1) for m in re.finditer(pattern, line)]


def valid_run_record(r):
    return (isinstance(r.get("backend"), str) and bool(r["backend"].strip())
            and type(r.get("proved_count")) is int and r["proved_count"] >= 0
            and type(r.get("compiled_count")) is int and r["compiled_count"] >= 0
            and type(r.get("fallback_count")) is int and r["fallback_count"] >= 0
            and type(r.get("exit_code")) is int and r["exit_code"] == 0)


def receipt_facts(path):
    if not path:
        return None
    if not os.path.isfile(path):
        sys.exit("receipt file does not exist: %s" % path)
    raw = open(path, "rb").read()
    text, runs = raw.decode("utf-8", errors="replace"), []
    for line in text.splitlines():
        try:
            d = json.loads(line) if line.strip().startswith("{") else {}
        except ValueError:
            d = {}
        if isinstance(d, dict) and "backend" in d:
            runs.append({k: d.get(k) for k in ("backend", "proved_count", "compiled_count", "fallback_count", "exit_code")})
    head_lines = re.findall(r"^HEAD:(.*)$", text, re.M)
    single_valid = (head_lines[0].strip() if len(head_lines) == 1
                    and re.fullmatch(r"[0-9a-f]{40}", head_lines[0].strip()) else None)
    return {"runs": runs, "head_count": len(head_lines), "head": single_valid,
            "sha256": hashlib.sha256(raw).hexdigest(), "untimed_note": "no timing" in text.lower()}


MUTATING = {
    "commit", "push", "rebase", "reset", "checkout", "switch", "merge", "am", "apply", "clean",
    "stash", "add", "rm", "mv", "restore", "init", "clone", "fetch", "pull", "filter-branch",
}
SHELL_ATTR = {"system", "popen", "check_call", "check_output", "getoutput", "getstatusoutput"}


def call_name(node):
    func = node.func
    if isinstance(func, ast.Attribute):
        return func.attr
    if isinstance(func, ast.Name):
        return func.id
    return ""


def const_str(node):
    return node.value if isinstance(node, ast.Constant) and isinstance(node.value, str) else None


def argv_of(call):
    if not call.args:
        return []
    elt = call.args[0]
    parts = elt.elts if isinstance(elt, (ast.List, ast.Tuple)) else [elt]
    return [const_str(p) for p in parts]


def forbidden_ops(path, skip):
    """Mutating command literals and shell calls outside `skip`. Read-only `git()` is allowed."""
    tree = ast.parse(open(path, encoding="utf-8").read(), filename=path)
    found = []
    for node in tree.body:
        if not isinstance(node, ast.FunctionDef) or node.name in skip:
            continue
        for sub in ast.walk(node):
            if isinstance(sub, ast.Call):
                name = call_name(sub)
                argv = argv_of(sub)
                if name in SHELL_ATTR or name == "Popen":
                    found.append("%s:%s calls %s" % (path, node.name, name))
                elif name in ("run", "call") and argv and argv[0] == "git" and any(a in MUTATING for a in argv[1:] if a):
                    found.append("%s:%s runs mutating git" % (path, node.name))
                elif name in ("run", "call") and any(a == "build-exe" for a in argv if a):
                    found.append("%s:%s runs build-exe" % (path, node.name))
            text = const_str(sub)
            if text and ("build-exe" in text or text.startswith("git commit") or text.startswith("git push")
                         or text.startswith("git rebase") or text.startswith("git reset")
                         or text.startswith("git checkout")):
                found.append("%s:%s mentions a mutating command" % (path, node.name))
    return found


def self_test_report():
    here = os.path.abspath(__file__)
    problems = forbidden_ops(here, {"self_test_report", "forbidden_ops"})
    tree = ast.parse(open(here, encoding="utf-8").read())
    named = {sub.id for node in tree.body if isinstance(node, ast.FunctionDef) and node.name == "main"
             for sub in ast.walk(node) if isinstance(sub, ast.Name)}
    for key, path in [("IR01_DEMO", IR01_DEMO), ("IR06_DEMO", IR06_DEMO), ("IR11_DEMO", IR11_DEMO)]:
        if not os.path.isfile(os.path.join(os.path.dirname(os.path.dirname(here)), path)):
            problems.append("missing " + path)
        if key not in named:
            problems.append("main does not emit a claim naming " + path)
    if problems:
        sys.exit("self-test failed: " + "; ".join(problems))
    print("evidence_report self-test OK (read-only; demos: %s)" % ", ".join([IR01_DEMO, IR06_DEMO, IR11_DEMO]))


def claim(lane, cid, text, source, rev, command, assumptions, outcome, tier, label, drift=None):
    assert tier in TIERS and label in LABELS, (cid, tier, label)
    return {"claim_id": cid, "lane": lane, "claim_text": text, "source": source, "revision": rev, "command": command,
            "assumptions": assumptions, "observed_outcome": outcome, "coverage_tier": tier,
            "delivery_label": label, "drift": drift}


def main():
    ap = argparse.ArgumentParser(description="Lane F evidence report (read-only)")
    ap.add_argument("--self-test", action="store_true",
                    help="check this report stays read-only and names the IR-01, IR-06 and IR-11 demos; compiles nothing")
    ap.add_argument("--repo")
    ap.add_argument("--rev", default="HEAD")
    ap.add_argument("--out-dir", default=".")
    ap.add_argument("--receipt", help="recorded build/run receipt to cite; never executed by this report")
    a = ap.parse_args()
    if a.self_test:
        self_test_report()
        return
    if not a.repo:
        sys.exit("--repo is required unless --self-test is set")
    roots = repo_roots(a.repo)
    root = roots[0]
    out = os.path.realpath(a.out_dir)
    if inside_repo(out, roots):
        sys.exit("refusing to write inside the inspected repository")
    full = resolve(root, a.rev) or sys.exit("revision %r does not resolve in %s" % (a.rev, root))
    short = full[:8]
    srcs = {p: blob(root, full, p) for p in NEEDED}
    if None in srcs.values():
        sys.exit("missing %s at %s" % (", ".join(p for p, v in srcs.items() if v is None), short))
    tc, ir, aa, rm = (srcs[p] for p in NEEDED)
    toolchain, om = tc.strip(), resolve(root, "origin/main")
    is_main = bool(om) and om == full
    rev_lane = "main" if is_main else "inspected"
    rev_label = "integrated" if is_main else "checked component"
    ir_line, ctors = parse_ctors(ir)
    aa_line, body = parse_theorems(aa)
    if body is None:
        thms, unparsed, thm_drift = 0, [], "pureKernelTheorems definition not found"
    else:
        thms = sum(len(re.findall(ENTRY, s)) for s in body)
        unparsed = [s.strip() for s in body if re.sub(ENTRY, "", s).strip(" \t[],")]
        thm_drift = None if not unparsed else "%d unparsed list lines" % len(unparsed)
    pins = []
    for line, sha in readme_scan(rm, r"`([0-9a-f]{7,40})`"):
        res = resolve(root, sha)
        cnt = git(root, "rev-list", "--count", "%s..%s" % (res, full)).stdout.strip() if res else ""
        status = "unresolvable" if not res else "current" if res == full else ("stale" if ancestor(root, res, full)
                                                                                else "not-an-ancestor")
        pins.append({"line": line, "sha": sha, "resolved": res, "status": status,
                     **({"behind": int(cnt)} if status == "stale" and cnt.isdigit() else {})})
    facts = receipt_facts(a.receipt)
    if not facts:
        rec_drift, valid_runs = "no recorded run", False
    elif facts["head_count"] == 0:
        rec_drift, valid_runs = "receipt missing HEAD pin", False
    elif facts["head_count"] > 1:
        rec_drift, valid_runs = "receipt contains multiple HEAD lines", False
    elif not facts["head"]:
        rec_drift, valid_runs = "receipt contains malformed HEAD pin", False
    elif facts["head"] != full:
        rec_drift, valid_runs = "receipt revision %s differs from %s" % (facts["head"][:8], short), False
    elif not facts["runs"]:
        rec_drift, valid_runs = "receipt contains no run records", False
    elif not all(valid_run_record(r) for r in facts["runs"]):
        rec_drift, valid_runs = "receipt contains malformed or failed run record", False
    else:
        rec_drift, valid_runs = None, True
    untimed = bool(facts and facts["untimed_note"] and facts["head"] == full)
    stale = [p for p in pins if p["status"] != "current"]
    tc_ver = toolchain.split(":")[-1]
    tc_found = readme_scan(rm, r"(v\d+\.\d+\.\d+)")
    tc_ok = bool(tc_found) and all(v == tc_ver for _, v in tc_found)
    c = [claim(rev_lane, "MAIN-rev-identity", "Whether the inspected revision matches origin/main", "git refs", short,
               "git rev-parse --verify %s^{commit}; git rev-parse origin/main" % short, [],
               {"status": "observed", "rev": full, "origin_main": om, "match": is_main}, "machine-checked",
               rev_label, None if is_main else "origin/main differs from --rev"),
         claim(rev_lane, "MAIN-toolchain-pin", "The revision declares a Lean toolchain pin", "lean-toolchain@%s" % short,
               short, "git show %s:lean-toolchain" % short,
               ["pin read from the tree; no toolchain was executed or built by this report"],
               {"status": "observed", "toolchain": toolchain, "readme_mentions": [{"line": n, "value": v} for n, v in tc_found]},
               "machine-checked", rev_label, None if tc_ok else "README missing toolchain %s" % tc_ver),
         claim(rev_lane, "MAIN-lnir0-code-constructors", "LNIR0.Code constructor count at the pinned revision",
               "LeanNative/IR/LNIR0.lean:%s" % ir_line, short, "git show %s:LeanNative/IR/LNIR0.lean" % short,
               ["ASM-05 fixed constructor count and no extra axioms"],
               {"status": "observed", "count": len(ctors), "constructors": ctors}, "machine-checked", rev_label,
               None if ctors else "no inductive Code found"),
         claim(rev_lane, "MAIN-purekernel-theorems", "pureKernelTheorems entries registered for the axiom audit",
               "LeanNative/Proofs/AxiomAudit.lean:%s" % aa_line, short,
               "git show %s:LeanNative/Proofs/AxiomAudit.lean" % short,
               ["kernel hygiene only, not a semantic correctness measure", "ASM-05"],
               {"status": "observed", "count": thms, "unparsed_lines": len(unparsed)}, "machine-checked", rev_label,
               thm_drift),
         claim(rev_lane, "README-main-pin-freshness", "README commit pins compared against the inspected revision",
               "README.md@%s" % short, short, "git show %s:README.md; git rev-list --count <pin>..%s" % (short, short),
               [], {"status": "observed", "pins": pins}, "machine-checked", rev_label,
               None if not stale else "stale pin: " + "; ".join("README:%d %s %s" % (p["line"], p["sha"], p["status"])
                                                               for p in stale)),
         claim(rev_lane, "MAIN-native-path", "Which implementation actually ran for the unchanged definition",
               a.receipt if facts else None, short,
                "recorded driver run; not executed by this report" if valid_runs else
               "none - no valid matching run recorded and none executed by this report",
               ["ASM-01", "ASM-02", "ASM-03", "ASM-05"],
               {"status": "recorded", "evidence_ref": a.receipt, "runs": facts["runs"]} if valid_runs else
               {"status": "not-run", **({"evidence_ref": a.receipt} if facts else {})},
                "measured" if valid_runs else "unknown", "checked component", rec_drift)]
    if blob(root, full, IR01_DEMO) is not None:
        c.append(claim(rev_lane, "IR01-sum-squares-demo",
                       "Separate untimed linked-execution demo for unchanged sumSquares; not run by this report",
                       IR01_DEMO, short,
                       "python3 " + IR01_DEMO,
                       ["not executed here", "CheckedSoundness covers tryCheckedDataflow on one declaration only",
                        "WireSoundness covers wireCheckedDataflowModule for a given candidate list",
                        "no theorem covers dataflowCandidates/mangleDeclName pairing, optimizer and LLVM codegen on the rewritten body, or linking",
                        "PLAN IR-01 exit is not closed by naming this demo"],
                       {"status": "not-run", "evidence_ref": IR01_DEMO},
                       "unknown", "checked component", "demo is untimed and does not close the IR-01 exit"))
    if blob(root, full, IR06_DEMO) is not None:
        c.append(claim(rev_lane, "IR06-adler32-demo",
                       "Separate untimed linked-execution demo for IR-06 Adler-32; not run by this report",
                       IR06_DEMO, short,
                       "python3 " + IR06_DEMO,
                       ["not executed here",
                        "the linked binary is IR-06 definitions plus a chunked driver; the Admission contract client is not executed",
                        "multicore Adler-32 is out of scope",
                        "no theorem covers optimizer, LLVM codegen, or linking of this driver",
                        "naming this demo does not close an exit"],
                       {"status": "not-run", "evidence_ref": IR06_DEMO},
                       "unknown", "checked component", "demo is untimed and does not close the exit"))
    if blob(root, full, IR11_DEMO) is not None:
        c.append(claim(rev_lane, "IR11-max-segment-sum-demo",
                       "Separate untimed linked-execution demo for IR-11 maximum segment sum; not run by this report",
                       IR11_DEMO, short,
                       "python3 " + IR11_DEMO,
                       ["not executed here",
                        "the linked binary is IR-11 definitions plus a chunked driver; the Admission contract client is not executed",
                        "multicore maximum segment sum is out of scope",
                        "no theorem covers optimizer, LLVM codegen, or linking of this driver",
                        "naming this demo does not close an exit"],
                       {"status": "not-run", "evidence_ref": IR11_DEMO},
                       "unknown", "checked component", "demo is untimed and does not close the exit"))
    c.append(claim(rev_lane, "COST-authorized-timing", "What the run cost: latency, RSS, allocations, compile overhead",
               a.receipt if untimed else None, short, "none - no authorized measurement at this revision",
               ["timing gates held; no benchmark gate ran"],
               {"status": "recorded" if untimed else "not-run", "evidence_ref": a.receipt if untimed else None,
                "note": "receipt states no timing and no benchmark gate ran" if untimed else None}, "unknown",
                "research objective", rec_drift or "no measurement"))
    for cid, what, pat, derived in (("README-purekernel-count", "pure-kernel theorems",
                                     r"`?([\d][\d,]*)`?\s+(?:`?pureKernelTheorems`?|pure-kernel theorems)", thms),
                                    ("README-lnir0-constructor-count", "LNIR0 constructors",
                                     r"`?(\d+)`?(?:-constructor|\s+`?LNIR0\.Code`?\s+constructors|\s+constructors)", len(ctors))):
        found = [(n, int(v.replace(",", ""))) for n, v in readme_scan(rm, pat)]
        ok = found and all(v == derived for _, v in found)
        c.append(claim(rev_lane, cid, "README states the same %s count this report derived" % what, "README.md@%s" % short,
                       short, "git show %s:README.md" % short, [], {"status": "observed", "derived": derived,
                       "readme": [{"line": n, "value": v} for n, v in found]}, "machine-checked", rev_label,
                       None if ok else "README states %s, tree has %d" % ([v for _, v in found] or "nothing", derived)))
    iso = {}
    ancestry_target = om or full
    ancestry_label = "origin/main" if om else short
    for lane, (sha, note) in ISOLATED.items():
        res = resolve(root, sha)
        on_main = bool(res) and ancestor(root, res, ancestry_target)
        on_rev = bool(res) and ancestor(root, res, full)
        iso[lane] = res
        c.append(claim("isolated", "ISO-%s" % lane.replace("/", "-"), "Kept out of main: %s" % lane, "git refs", sha,
                       "git merge-base --is-ancestor %s %s" % (sha, ancestry_label),
                       ["not part of main; no user-visible change"],
                       {"status": "observed", "resolved": res, "ancestor_of_main": on_main,
                        "ancestor_of_rev": on_rev, "recorded_note": note, "evidence_ref": "git refs"},
                       "machine-checked", "isolated experiment",
                       None if res and not on_main else "claimed isolated but unresolvable or on main"))
    if valid_runs:
        ran = "recorded runs at %s: %s" % (short, ", ".join(
            "%s proved=%s compiled=%s fallback=%s" % (
                r["backend"], r["proved_count"], r["compiled_count"], r["fallback_count"])
            for r in facts["runs"]))
    else:
        ran = "not-run (no valid recorded execution receipt at %s)" % short
    report = {"schema": "lean-native.evidence-report.v1", "claims": c,
              "generated_at": datetime.datetime.now(datetime.timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ"),
              "generator": {"tool": "evidence_report.py", "network": False, "writes": False,
                            "script_sha256": hashlib.sha256(open(os.path.abspath(__file__), "rb").read()).hexdigest()},
              "conventions": {"coverage_tier": sorted(TIERS), "delivery_label": sorted(LABELS),
                              "status": ["observed", "recorded", "not-run"],
                              "note": "machine-checked means a deterministic artifact check at the pinned revision, not a semantic proof; recorded always carries evidence_ref; not-run is never a pass"},
              "question": {"implementation_ran": ran,
                           "proved": "%d registered pure-kernel theorems (kernel hygiene only)" % thms,
                           "assumed": ASM + "; kernel hygiene is not semantic correctness",
                           "cost": "no authorized measurement at this revision; timing gates held"},
              "revisions": {"inspected": full, "origin_main": om, "matches_origin_main": is_main, "isolated": iso},
              "verification": {"lean_toolchain": toolchain, "readme_pins": pins,
                               "lnir0_code_constructors": {"count": len(ctors), "names": ctors, "source": "LeanNative/IR/LNIR0.lean:%s" % ir_line},
                               "pure_kernel_theorems": {"count": thms, "unparsed_lines": len(unparsed), "source": "LeanNative/Proofs/AxiomAudit.lean:%s" % aa_line}}}
    os.makedirs(out, exist_ok=True)
    safe_write(out, "evidence-report.json", json.dumps(report, indent=2) + "\n", roots)
    safe_write(out, "evidence-report.md", render(report, short, rev_lane), roots)
    print("rev=%s lane=%s toolchain=%s ctors=%d theorems=%d pins=%d claims=%d" % (
        short, rev_lane, toolchain, len(ctors), thms, len(pins), len(c)))


def cell(x):
    if isinstance(x, (dict, list)):
        x = json.dumps(x, sort_keys=True)
    return "-" if x is None else str(x).replace("|", "\\|").replace("\n", " ").strip() or "-"


def render(r, short, rev_lane):
    q = r["question"]
    rev_title = "main `%s` (integrated)" % short if rev_lane == "main" else "inspected revision `%s` (not origin/main)" % short
    out = ["# Developer evidence report - %s" % rev_title, "",
           "Generated %s by `%s` (read-only, no network, no repo writes)." % (r["generated_at"], r["generator"]["tool"]), "",
           "**Which implementation actually ran:** %s  " % q["implementation_ran"],
           "**What is proved:** %s  " % q["proved"], "**What remains assumed:** %s  " % q["assumed"],
           "**What it cost:** %s" % q["cost"], ""]
    head = "| claim_id | source | revision | command | assumptions | observed_outcome | coverage_tier | delivery_label | drift |\n|---|---|---|---|---|---|---|---|---|"
    for lane, title in ((rev_lane, "## %s" % rev_title), ("isolated", "## isolated branches and draft PRs (not on main)")):
        out += [title, "", head]
        for cl in [x for x in r["claims"] if x["lane"] == lane]:
            o = cl["observed_outcome"]
            rest = {k: v for k, v in o.items() if k != "status" and v is not None}
            out.append("| %s | %s | `%s` | `%s` | %s | %s | %s | %s | %s |" % (
                cl["claim_id"], cell(cl["source"]), cl["revision"], cell(cl["command"]), cell("; ".join(cl["assumptions"])),
                cell(o["status"] + (": " + json.dumps(rest, sort_keys=True) if rest else "")), cl["coverage_tier"],
                cl["delivery_label"], cell(cl["drift"])))
        out.append("")
    return "\n".join(out)


if __name__ == "__main__":
    main()
