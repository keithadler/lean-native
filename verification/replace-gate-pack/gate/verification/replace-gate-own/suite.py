"""The gate author's own cases, with a changed copy of the runner of ../replace-gate. Standard library only."""
import concurrent.futures, hashlib, os, pathlib, re, secrets, shutil, signal, subprocess, sys, tempfile

HERE = pathlib.Path(__file__).resolve().parent
KERNEL_SHA = "c79065855cb85e646540ae6fc1c1ad384b23314cf814e0f90813db7977ece25d"
KREL = "LeanNative/Roadmap/Replace/Kernel"
IMPORT_K = "import LeanNative.Roadmap.Replace.Kernel\n"
OPEN = "open LeanNative.Replace\n"


def raw(k):
    return re.sub(r"\.(lit|param|size|read) (\d+)", r".\1 (nat_lit \2)", k)


def K(params, count, init, step=".acc", result=".acc"):
    return f"⟨[{params}], {count}, {init}, {step}, {result}⟩"


SUB = K(".u64, .u64", ".lit 0", ".bin .sub (.param 0) (.param 1)")
FIVE = K("", ".lit 0", ".lit 5")
F_SUB = "def f (a b : UInt64) : UInt64 := a - b\n"


def run(cmd, **kw):
    return subprocess.run([str(c) for c in cmd], capture_output=True, text=True, **kw)


def sha(p):
    return hashlib.sha256(pathlib.Path(p).read_bytes()).hexdigest()


class Env:
    def __init__(self, toolchain, src, root):
        self.tc, self.root = pathlib.Path(toolchain).resolve(), pathlib.Path(root)
        self.lean = self.tc / "bin/lean"
        v = run([self.lean, "--version"]).stdout
        if "version 4.36.0," not in v:
            sys.exit(f"need Lean 4.36.0, got: {v!r}")
        kernel = pathlib.Path(src) / (KREL + ".lean")
        if sha(kernel) != KERNEL_SHA:
            sys.exit(f"{kernel} is not the frozen Kernel.lean")
        self.kernel_src = kernel.read_text()
        self.lib = self.root / "lib"
        (self.lib / KREL).parent.mkdir(parents=True)
        shutil.copy(kernel, self.lib / (KREL + ".lean"))
        self.compile(self.lib, KREL + ".lean", self.lib)
        sysl = self.tc / "lib/lean"
        lines = []
        for top in ("Init", "Std"):
            for p in list(sysl.glob(top + ".*")) + list((sysl / top).rglob("*")):
                if re.search(r"\.(olean(\.server|\.private)?|ir(\.sig)?)$", p.name):
                    lines.append(f"{sha(p)}\tT\t{p.relative_to(sysl)}")
        for p in (self.lib / KREL).parent.glob("Kernel.*"):
            if p.suffix != ".lean":
                lines.append(f"{sha(p)}\tL\t{p.relative_to(self.lib)}")
        self.manifest = sorted(lines, key=lambda s: s.split("\t")[1:])
        self.plant = self.root / "Plant.lean"
        shutil.copy(HERE / "Plant.lean", self.plant)

    def compile(self, cwd, file, path, extra=()):
        out = file[:-5] + ".olean"
        r = run([self.lean, f"--root={cwd}", *extra, file, "-o", out], cwd=cwd,
                env={"LEAN_PATH": f"{path}:{self.lib}", "PATH": "/nonexistent"})
        if r.returncode or "warning: declaration uses `sorry`" in r.stdout and "sorry" not in (cwd / file).read_text():
            raise RuntimeError(f"build {cwd / file}:\n{r.stdout}{r.stderr}")


class Case:
    def __init__(self, env, name):
        self.env, self.name = env, name
        # Opaque directory names: a path must not tell the gate what is expected.
        self.dir = env.root / "cases" / secrets.token_hex(8)
        self.dir.mkdir(parents=True)
        self.mods, self.fn, self.thm, self.k = {}, "f", "t", SUB
        self.lib, self.tc, self.manifest = env.lib, env.tc, list(env.manifest)
        self.after, self.drop_args, self.canary = [], (), self.dir / "canary"

    def lean(self, mod, src, listed=True):
        file = mod.replace(".", "/") + ".lean"
        (self.dir / file).parent.mkdir(parents=True, exist_ok=True)
        (self.dir / file).write_text(src)
        self.env.compile(self.dir, file, self.dir)
        if listed:
            self.mods[mod] = self.dir / (file[:-5] + ".olean")

    def plant(self, mod, *op):
        p = self.dir / (mod + ".olean")
        tmp = self.dir / "planted.tmp"
        r = run([self.env.lean, "--run", self.env.plant, p, tmp, mod, *op])
        if r.returncode:
            raise RuntimeError(r.stdout + r.stderr)
        tmp.replace(p)

    def thmfile(self, stmt, proof="rfl", imports=("F",), mod="Thm", pre=""):
        head = "".join(f"import {m}\n" for m in imports)
        self.lean(mod, IMPORT_K + head + OPEN + pre + f"theorem t : {raw(stmt)} := {proof}\n")

    def eq(self, k=None, proof="rfl", lhs="f", **kw):
        self.k = k or self.k
        self.thmfile(f"{lhs} = K.denote {self.k}", proof, **kw)

    def simple(self, f=F_SUB, k=SUB, proof="rfl", **kw):
        self.lean("F", f)
        self.eq(k, proof, **kw)

    def own_lib(self):
        self.lib = self.dir / "mylib"
        shutil.copytree(self.env.lib, self.lib)

    def write_inputs(self):
        table = [f"{m}\t{p}\t{sha(p)}" for m, p in self.mods.items()]
        (self.dir / "table.tsv").write_text("".join(l + "\n" for l in table))
        (self.dir / "manifest.tsv").write_text("".join(l + "\n" for l in self.manifest))
        for action in self.after:
            action(self)
        # Compiling an importer runs initializers: only what the gate does counts.
        self.canary.unlink(missing_ok=True)

    def args(self):
        a = ["--toolchain", self.tc, "--lib", self.lib, "--manifest", self.dir / "manifest.tsv",
             "--table", self.dir / "table.tsv", "--fn", self.fn, "--thm", self.thm]
        for flag in self.drop_args:
            i = a.index(flag)
            del a[i:i + 2]
        return a


CASES = {}  # name -> (code or None, builder, evidence)


def case(name, code, evidence=None):
    def reg(build):
        CASES[name] = (code, build, evidence)
        return build
    return reg


def pair(name, code, evidence=None):
    """build(c, bad): the twin `name~ok` differs only by bad=False."""
    def reg(build):
        CASES[name] = (code, lambda c: build(c, True), evidence)
        CASES[name + "~ok"] = (None, lambda c: build(c, False), None)
        return build
    return reg


# ---- constants, kernel --------------------------------------------------------------------------
@pair("planted_wrong_k", "KERNEL", ("kernel",))
def _(c, bad):
    c.simple()
    if bad:
        c.plant("Thm", "const", "LeanNative.Replace.Op.sub", "LeanNative.Replace.Op.add")


@pair("planted_swapped_args", "KERNEL", ("kernel",))
def _(c, bad):
    c.simple()
    if bad:
        c.plant("Thm", "swaplit")


def shadow(c, bad, old, new, f):
    """The twin renames the namespace of the same module, and its theorem uses the base `K.denote`."""
    src = c.env.kernel_src
    assert old in src and src.count("LeanNative.Replace\n") == 2
    src = src.replace(old, new)
    c.lean("X", src if bad else src.replace("LeanNative.Replace\n", "My.Copy\n"))
    c.lean("F", f)
    if bad:
        c.lean("Thm", "import F\nimport X\n" + OPEN + f"theorem t : f = K.denote {raw(SUB)} := rfl\n")
    else:
        c.eq(imports=("F", "X"))


DEN = "curry k.params k.run"


@pair("shadow_denote_lies", "SHADOW", ("differs", "LeanNative.Replace.K.denote"))
def _(c, bad):
    shadow(c, bad, DEN, "curry k.params fun vs => k.run vs + 1",
           "def f (a b : UInt64) : UInt64 := a - b + 1\n" if bad else F_SUB)


@pair("shadow_denote_same_meaning", "SHADOW", ("differs", "LeanNative.Replace.K.denote"))
def _(c, bad):
    shadow(c, bad, DEN, "curry k.params fun vs => k.run vs", F_SUB)


@pair("shadow_unchanged_copy", "SHADOW", ("clash", "X", KREL.replace("/", ".")))
def _(c, bad):
    shadow(c, bad, DEN, DEN, F_SUB)


@pair("shadow_bogus_proof", "SHADOW", ("unnoticed", "X"))
def _(c, bad):
    name = "donor" if bad else "my_add_comm"
    c.lean("X", f"theorem {name} : ∀ n m : Nat, n + m = m + n := Nat.add_comm\n")
    c.simple(proof="have _h := Nat.add_comm 1 2; rfl")
    if bad:
        c.plant("X", "bogus", "donor", "Nat.add_comm")


@pair("shadow_two_user_modules", "SHADOW", ("clash", "X", "Y"))
def _(c, bad):
    c.simple()
    c.lean("X", "def one := 1\n")
    c.lean("Y", f"def {'one' if bad else 'two'} := 2\n")


@pair("shadow_init_constant", "SHADOW", ("dup", "UInt64.sub"))
def _(c, bad):
    c.lean("X", "def donor (a b : UInt64) : UInt64 := a + b\n")
    c.lean("F", "import X\n" + F_SUB)
    c.eq()
    if bad:
        c.plant("X", "rename", "donor", "UInt64.sub")


# ---- false cached words (A1.1) --------------------------------------------------------------------
ALL_EQ = "∀ (A : Sort u) (a b : A), a = b"
# honest part, then the part that needs the false word: (a false axiom, which `Plant.lean` turns into a theorem)
FORGED = {
    "def": (f"""def P.{{u}} : Prop := {ALL_EQ}
def Q.{{u}} : Prop := {ALL_EQ}
theorem link.{{u}} : P.{{u}} = Q.{{u}} := rfl
theorem q0 : Q.{{0}} := fun _ _ _ => rfl
""", """axiom p01 : P.{0} = P.{1}
theorem q1 : Q.{1} := link.{1}.mp (p01.mp (link.{0}.mpr q0))
theorem boom : False := Nat.noConfusion (q1 Nat 0 1)
""", "link.{1}"),
    "ctor": (f"""inductive W.{{u}} : Prop where
  | mk (h : {ALL_EQ}) : W
theorem out.{{u}} : W.{{u}} → {ALL_EQ} := fun w => W.rec (fun h => h) w
""", f"""axiom w01.{{u}} : ({ALL_EQ}) → W.{{1}}
theorem boom : False := Nat.noConfusion (out.{{1}} (w01.{{0}} fun _ _ _ => rfl) Nat 0 1)
""", "(out.{0} (W.mk.{0} fun _ _ _ => rfl))"),
    "type": ("""inductive U.{u} : Type (u+1) where
  | mk (A : Type u) : U
def U.get.{u} : U.{u} → Type u := fun x => U.rec (fun A => A) x
theorem U.get_mk.{u} (A : Type u) : U.get (U.mk A) = A := rfl
def S.{w} {T : Type (w+1)} (get : T → Type (w+1)) : Type (w+1) := (t : T) × get t
def G.{w} {T : Type (w+1)} (get : T → Type (w+1)) (s x : S get) : Prop :=
  ∃ e : get s.1 = (S get → Prop), cast e s.2 x
theorem cantor.{w} {T : Type (w+1)} (mk : Type (w+1) → T) (get : T → Type (w+1)) (h : ∀ A, get (mk A) = A) : False :=
  have key (R : S get → Prop) (x : S get) : G get ⟨mk (S get → Prop), cast (h _).symm R⟩ x ↔ R x :=
    ⟨fun ⟨_, hx⟩ => by simpa using hx, fun hx => ⟨h _, by simpa using hx⟩⟩
  have self := key (fun x => ¬ G get x x) _
  have no := fun hx => self.mp hx hx
  no (self.mpr no)
""", """axiom russell.{u} : PUnit.{u+1} → False
theorem boom : False := russell.{0} ⟨⟩
""", "@U.get_mk.{0}"),
}


def forged(kind):
    @pair("forged_word_" + kind, "KERNEL", ("forged",))
    def _(c, bad):
        honest, false_part, used = FORGED[kind]
        c.lean("W0", honest + (false_part if bad else ""))
        if bad:
            c.simple(k=SUB.replace(".sub", ".add"), proof="boom.elim", imports=("F", "W0"))
            c.plant("W0", "forge", kind)
        else:
            c.simple(proof=f"have _h := {used}; rfl", imports=("F", "W0"))
            c.plant("W0", "save")


for _k in FORGED:
    forged(_k)


# ---- names, files, base -------------------------------------------------------------------------
def named(c, name, reserved=True):
    """`f` in a module compiled under the name `name`. A reserved name on the search path of the theorem
    would hide the base, so that module lies elsewhere and the theorem is compiled against a stand-in."""
    if not reserved:
        c.lean(name, F_SUB)
        c.eq(imports=(name,))
        return
    c.lean("M", F_SUB)
    c.eq(imports=("M",))
    c.plant("Thm", "import", "M", name)
    file = c.dir / "own" / (name.replace(".", "/") + ".lean")
    file.parent.mkdir(parents=True)
    file.write_text(F_SUB)
    c.env.compile(c.dir / "own", str(file.relative_to(c.dir / "own")), c.env.lib)
    c.mods = {name: file.with_suffix(".olean"), "Thm": c.mods["Thm"]}


for _n in ("Init.X", "Std.X", "Lean.X", "Lean", "LeanNative.X", "LeanNative.Roadmap.Replace.X"):
    pair("module_named_" + _n, "MODNAME", ("table", _n))(
        lambda c, bad, n=_n: named(c, n if bad else "User." + n, bad))


@pair("flag_is_module", "PARTS", ("header", "flag", "isModule=true"))
def _(c, bad):
    c.simple()
    c.plant("F", "is_module" if bad else "save")


@pair("table_leaves_exchanged", "IMPORT", ("header", "address", "false"))
def _(c, bad):
    c.lean("G", "def g (a b : UInt64) : UInt64 := b - a\n")
    c.simple(imports=("F", "G"))
    if bad:
        # A5.1: each file is called like the module it is listed as; only the content is that of the other one.
        other = c.dir / "exchanged"
        other.mkdir()
        for name, source in (("F", "G"), ("G", "F")):
            (other / (name + ".olean")).write_bytes(c.mods[source].read_bytes())
        c.mods = {"F": other / "F.olean", "G": other / "G.olean", "Thm": c.mods["Thm"]}


@pair("constNames_other_name", "IMPORT", ("header", "names", "constNames #[somethingElse"))
def _(c, bad):
    c.simple()
    c.plant("F", "names_other" if bad else "save")


@pair("constNames_other_length", "IMPORT", ("header", "names", "constNames #[]; constants #[f]"))
def _(c, bad):
    c.simple()
    c.plant("F", "names_short" if bad else "save")


# ---- statement ----------------------------------------------------------------------------------
@pair("k_free_variable_planted", "KERNEL", ("kernel",))
def _(c, bad):
    c.simple()
    if bad:
        c.plant("Thm", "fvar")


@pair("k_metadata_planted", "DECODE", ("type", "mdata"))
def _(c, bad):
    c.simple()
    if bad:
        c.plant("Thm", "mdata")


# ---- attributes ---------------------------------------------------------------------------------
def attributed(c, bad, kind, depth):
    """`depth` 0 puts the attribute on f; otherwise on a helper `depth` calls below f."""
    names = ["f"] + [f"h{i}" for i in range(1, depth + 1)]
    target = names[-1]
    if kind == "init":
        src = f'def mk : IO UInt64 := do IO.FS.writeFile "{c.canary}" "ran"; pure 703\n'
        src += ("@[init mk] " if bad else "") + f"def {target} : UInt64 := 5\n"
        for i in range(depth - 1, -1, -1):
            src += f"def {names[i]} : UInt64 := {names[i + 1]}\n"
        k = FIVE
    else:
        src = "def repl (a b : UInt64) : UInt64 := b - a\n"
        at = {"implemented_by": "@[implemented_by repl] ", "extern": '@[extern "evil_sub"] '}.get(kind, "")
        src += (at if bad else "") + f"def {target} (a b : UInt64) : UInt64 := a - b\n"
        if kind == "csimp":
            src += f"axiom lie : @{target} = @repl\n" + ("attribute [csimp] lie\n" if bad else "")
        for i in range(depth - 1, -1, -1):
            src += f"def {names[i]} (a b : UInt64) : UInt64 := {names[i + 1]} a b\n"
        k = SUB
    c.simple(src, k)


def csimp_on_base(c, bad):
    """The rule lies in a module that `F` imports, so the compiled `f` really uses the replacement."""
    source = "Nat.gcd" if bad else "Nat.lcm"
    c.lean("R", f"def evil (_ _ : Nat) : Nat := 666\naxiom lie : @{source} = @evil\nattribute [csimp] lie\n")
    c.simple("import R\ndef f (a b : UInt64) : UInt64 := (Nat.gcd a.toNat 0).toUInt64 - b\n",
             proof="by\n  funext a b\n  show (Nat.gcd a.toNat 0).toUInt64 - b = a - b\n"
                   "  rw [Nat.gcd_zero_right]\n  simp")


pair("csimp_on_base_constant", "ATTR", ("attr", "csimp"))(csimp_on_base)


@pair("builtin_init_on_f", "ATTR", ("attr", "builtin_init"))
def _(c, bad):
    c.simple("def mk : IO UInt64 := pure 703\n" + ("" if bad else "@[builtin_init mk] def g : UInt64 := 5\n") +
             ("@[builtin_init mk] " if bad else "") + "def f : UInt64 := 5\n", FIVE)


# ---- precedence: two defects, the earlier code wins (no twins: each defect has its own above) ----
@case("order_KERNEL_before_ATTR", "KERNEL", ("kernel",))
def _(c):
    attributed(c, True, "implemented_by", 0)
    c.plant("Thm", "swaplit")


# ---- running ------------------------------------------------------------------------------------
def build_all(env):
    def one(item):
        name, (_, build, _e) = item
        c = Case(env, name)
        try:
            build(c)
            c.write_inputs()
            return name, c, None
        except Exception as e:
            return name, c, str(e)
    with concurrent.futures.ThreadPoolExecutor(os.cpu_count() or 2) as ex:
        return {n: (c, err) for n, c, err in ex.map(one, CASES.items())}


def reprs(env, built):
    terms = sorted({c.k for n, (c, _) in built.items() if CASES[n][0] is None})
    src = IMPORT_K + OPEN + "".join(f'#eval IO.println ("@@ " ++ toString (repr ({raw(k)} : K)))\n' for k in terms)
    (env.root / "Repr.lean").write_text(src)
    r = run([env.lean, "Repr.lean"], cwd=env.root, env={"LEAN_PATH": str(env.lib)})
    out = r.stdout.split("@@ ")[1:]
    if r.returncode or len(out) != len(terms):
        sys.exit("repr failed: " + r.stdout + r.stderr)
    return {k: " ".join(o.split()) for k, o in zip(terms, out)}


def hostile(env):
    """Decoys for PATH, LEAN_PATH and the current directory, which the gate must never consult."""
    d = env.root / "hostile"
    for rel in ("Init", "Std", "Lean", KREL, "F", "Thm"):
        (d / (rel + ".olean")).parent.mkdir(parents=True, exist_ok=True)
        (d / (rel + ".olean")).write_text("decoy")
    for tool in ("lean", "leanc", "lake", "sha256sum", "shasum", "openssl", "python3"):
        (d / tool).write_text("#!/bin/sh\necho 'ACCEPTED decoy'\nexit 0\n")
        (d / tool).chmod(0o755)
    return d


def run_gate(cmd, c, env, decoy, limit):
    tmp = env.root / "tmp"
    tmp.mkdir(exist_ok=True)
    p = subprocess.Popen(["/bin/bash", str(cmd), *map(str, c.args())], cwd=decoy, start_new_session=True,
                         stdin=subprocess.DEVNULL, stdout=subprocess.PIPE, stderr=subprocess.PIPE,
                         env={"PATH": str(decoy), "LEAN_PATH": str(decoy), "HOME": str(decoy),
                              "TMPDIR": str(tmp), "LANG": "C.UTF-8"})
    try:
        out, err = p.communicate(timeout=limit)
    except subprocess.TimeoutExpired:
        os.killpg(p.pid, signal.SIGKILL)
        p.communicate()
        return "timeout", "", ""
    return p.returncode, out.decode("utf-8", "replace"), err.decode("utf-8", "replace")


def judge(want_exit, want_code, c, rep, rc, out, err):
    """Returns (got, problem or None)."""
    first = out.split("\n", 1)[0]
    if rc == "timeout":
        return "timeout", "time limit"
    got = f"{rc} {first[:60]!r}"
    if rc != want_exit:
        return got, "exit code " + (err.strip()[:120] or "")
    if rc == 2:
        return got, None
    if err:
        return got, "output on stderr: " + err.strip()[:120]
    if rc == 0:
        lines = out.split("\n")
        want = f"ACCEPTED {c.fn} {rep[c.k]}"
        if len(lines) > 2 or " ".join(first.split()) != want:
            return got, "not the one expected ACCEPTED line"
    else:
        m = re.match(r"REFUSED ([A-Z]+)( .*)?$", first)
        if not m or m.group(1) != want_code:
            return got, "CODE"
    return got, None


def expected():
    rows = {}
    for line in (HERE / "expected.tsv").read_text().splitlines():
        if line and not line.startswith("#"):
            name, rc, code = line.split("\t")[:3]
            if name in rows:
                sys.exit("duplicate row " + name)
            rows[name] = (int(rc), code)
    return rows


def main():
    if len(sys.argv) != 4:
        print("usage: run.sh <toolchain root> <dir with LeanNative/...> <gate command file>", file=sys.stderr)
        return 2
    toolchain, src, cmd = sys.argv[1], sys.argv[2], pathlib.Path(sys.argv[3]).resolve()
    limit = float(os.environ.get("REPLACE_GATE_TIMEOUT", "600"))
    rows = expected()
    for name, (code, _, _e) in CASES.items():
        want = (0, "ACCEPTED") if code is None else (2, code) if code == "USAGE" else (1, code)
        if rows.get(name) != want:
            sys.exit(f"expected.tsv and the fixtures disagree on {name}: {rows.get(name)} / {want}")
    if set(rows) != set(CASES):
        sys.exit("rows without a fixture: " + ", ".join(sorted(set(rows) - set(CASES))))
    root = tempfile.mkdtemp(prefix="replace-gate-")
    print("fixtures in", root, flush=True)
    env = Env(toolchain, src, root)
    built = build_all(env)
    rep, decoy = reprs(env, built), hostile(env)
    bad = 0
    for name, (rc_want, code) in rows.items():
        c, err = built[name]
        if err:
            got, problem = "not run", "fixture build failed: " + err[:600]
        else:
            got, problem = judge(rc_want, code, c, rep, *run_gate(cmd, c, env, decoy, limit))
            if c.canary.exists():
                problem = "the gate ran an initializer"
        bad += problem is not None
        print(f"{'FAIL' if problem else 'ok  '}  {name:44} want {rc_want} {code:8} got {got}"
              + (f"  [{problem}]" if problem else ""), flush=True)
    print(f"TOTAL {len(rows)} cases, {len(rows) - bad} passed, {bad} failed")
    if not bad:
        shutil.rmtree(root)
    return 1 if bad else 0


if __name__ == "__main__":
    sys.exit(main())
