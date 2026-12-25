"""Fixtures and runner of the replacement-gate suite. Standard library only."""
import concurrent.futures, hashlib, os, pathlib, re, secrets, shutil, signal, subprocess, sys, tempfile

HERE = pathlib.Path(__file__).resolve().parent
sys.path.append(str(HERE))  # `python3 -I` leaves the script's folder out
from swap import CannotWatch, Swap  # noqa: E402
KERNEL_SHA = "c79065855cb85e646540ae6fc1c1ad384b23314cf814e0f90813db7977ece25d"
KREL = "LeanNative/Roadmap/Replace/Kernel"
IMPORT_K = "import LeanNative.Roadmap.Replace.Kernel\n"
OPEN = "open LeanNative.Replace\n"
KMOD = "LeanNative.Roadmap.Replace.Kernel"
JOBS = int(os.environ.get("REPLACE_GATE_JOBS", 0)) or min(3, os.cpu_count() or 2)


def raw(k):
    return re.sub(r"\.(lit|param|size|read) (\d+)", r".\1 (nat_lit \2)", k)


def K(params, count, init, step=".acc", result=".acc"):
    return f"⟨[{params}], {count}, {init}, {step}, {result}⟩"


SUB = K(".u64, .u64", ".lit 0", ".bin .sub (.param 0) (.param 1)")
ZERO1 = K(".u64", ".lit 0", ".lit 0")
FIVE = K("", ".lit 0", ".lit 5")
DIV = K(".u64", ".param 0", ".lit 0", ".ite .eq (.bin .mod (.param 0) (.bin .add .idx (.lit 1))) (.lit 0) "
        "(.bin .add .acc (.bin .add .idx (.lit 1))) .acc")
SUM = K(".arr64", ".size 0", ".lit 0", ".bin .add .acc (.read 0 .idx)")
F_SUB = "def f (a b : UInt64) : UInt64 := a - b\n"
F_REV = "def f (a b : UInt64) : UInt64 := b - a\n"


def modfile(mod):
    """`A.«x.y»` -> `A/x.y`: the path Lean writes. «» is notation and not part of the component."""
    return "/".join(a or b for a, b in re.findall(r"«([^»]*)»|([^.«»]+)", mod))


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

    def compile(self, cwd, file, path, extra=(), out=None):
        out = out or file[:-5] + ".olean"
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
        self.tm, self.extra = "Thm", []  # module that holds `t`; table lines beyond one per module
        self.lib, self.tc, self.manifest = env.lib, env.tc, list(env.manifest)
        self.after, self.drop_args, self.canary = [], (), self.dir / "canary"
        self.swap = None
        self.panic = "1"  # LEAN_ABORT_ON_PANIC of the gate (A3.6); None leaves it unset
        self.spell, self.column = {}, {}  # module -> path text, module text of its table line, if not the usual
        self.locked = []  # directories made unreadable (A7.6)
        self.below_root = []  # names of files that exist directly below / for the gate alone (A7.5)

    def lean(self, mod, src, listed=True, path=()):
        if len(os.fsencode(modfile(mod))) > 200:
            return self.lean_long(mod, src)
        file = modfile(mod) + ".lean"
        (self.dir / file).parent.mkdir(parents=True, exist_ok=True)
        (self.dir / file).write_text(src)
        self.env.compile(self.dir, file, ":".join(map(str, (self.dir, *path))))
        if listed:
            self.mods[mod] = self.dir / (file[:-5] + ".olean")

    def lean_long(self, mod, src):
        """A module whose file names are near the limit: written under a short name, since lean adds to it."""
        file = modfile(mod) + ".lean"
        (self.dir / file).write_text(src)
        self.env.compile(self.dir, file, str(self.dir), out="short.olean")
        self.mods[mod] = self.dir / (file[:-5] + ".olean")
        (self.dir / "short.olean").rename(self.mods[mod])

    def plant(self, mod, *op, name=None):
        """Rewrite the file of `mod`, saved under `name` (default `mod`): a file records that name."""
        p = self.dir / (mod.replace(".", "/") + ".olean")
        tmp = self.dir / "planted.tmp"
        r = run([self.env.lean, "--run", self.env.plant, p, tmp, name or mod, *op])
        if r.returncode:
            raise RuntimeError(r.stdout + r.stderr)
        tmp.replace(p)

    def thmfile(self, stmt, proof="rfl", imports=("F",), mod="Thm", pre="", path=()):
        head = "".join(f"import {m}\n" for m in imports)
        self.lean(mod, IMPORT_K + head + OPEN + pre + f"theorem t : {raw(stmt)} := {proof}\n", path=path)

    def eq(self, k=None, proof="rfl", lhs="f", **kw):
        self.k = k or self.k
        self.thmfile(f"{lhs} = K.denote {self.k}", proof, **kw)

    def simple(self, f=F_SUB, k=SUB, proof="rfl"):
        self.lean("F", f)
        self.eq(k, proof)

    def own_lib(self):
        self.lib = self.dir / "mylib"
        shutil.copytree(self.env.lib, self.lib)

    def own_tc(self):
        """A toolchain of links, so that a case can change or add files below lib/lean."""
        self.tc = self.dir / "toolchain"
        self.tc.mkdir()
        for p in self.env.tc.iterdir():
            if p.name != "lib":
                (self.tc / p.name).symlink_to(p)
        shutil.copytree(self.env.tc / "lib", self.tc / "lib", copy_function=os.symlink)

    def write_inputs(self):
        rows = [*self.mods.items(), *self.extra]  # an extra row may bring its own digest
        table = [f"{self.column.get(m, m)}\t{self.spell.get(m, p)}\t{d[0] if d else sha(p)}" for m, p, *d in rows]
        (self.dir / "table.tsv").write_text("".join(l + "\n" for l in table))
        (self.dir / "manifest.tsv").write_text("".join(l + "\n" for l in self.manifest))
        for action in self.after:
            action(self)
        # Compiling an importer runs initializers: only what the gate does counts.
        self.canary.unlink(missing_ok=True)

    def lock(self, path, mode=0):
        """Takes the right to list `path` away, after everything else is built."""
        def action(c):
            c.locked.append(path)
            os.chmod(path, mode)
            if os.access(path, os.R_OK):
                raise RuntimeError(f"cannot be built here: {path} stays readable; run as an ordinary user")
        self.after.append(action)

    def unlock(self):
        for path in self.locked:
            os.chmod(path, 0o755)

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


# ---- accepted -----------------------------------------------------------------------------------
@case("ok_sub", None)
def _(c):
    c.simple()


@case("ok_divisorSum", None)
def _(c):
    c.fn = "divisorSum"
    c.lean("F", """abbrev Input := UInt64
def divisorSum (n : UInt64) : UInt64 :=
  n.toNat.fold (fun i _ acc =>
    let d := i.toUInt64 + 1
    if n % d == 0 then acc + d else acc) 0
""")
    c.eq(DIV, lhs="divisorSum")


@case("ok_array_sum", None)
def _(c):
    c.lean("F", """def go (a : Array UInt64) : Nat → UInt64
  | 0 => 0
  | i + 1 => go a i + a[i]?.getD 0
def f (a : Array UInt64) : UInt64 := go a a.size.toUInt64.toNat
""")
    pre = """theorem go_fold (a : Array UInt64) : ∀ n, n ≤ 2 ^ 64 →
    n.fold (fun i _ s => s + a.getD (UInt64.ofNat i).toNat 0) 0 = go a n
  | 0, _ => rfl
  | n + 1, h => by
    have e : (UInt64.ofNat n).toNat = n := by simp; omega
    rw [Nat.fold_succ, go_fold a n (by omega), go, e, Array.getD_eq_getD_getElem?]
"""
    c.eq(SUM, "funext fun a => (go_fold a _ (Nat.le_of_lt (UInt64.ofNat a.size).toNat_lt)).symm", pre=pre)


@case("ok_split_proof", None)
def _(c):
    c.lean("F", F_SUB)
    c.lean("L", "import F\ntheorem half (a : UInt64) : f a = fun b => a - b := rfl\n")
    c.eq(proof="funext fun a => half a", imports=("F", "L"))


@case("ok_std", None)
def _(c):
    c.lean("F", "import Std.Data.HashMap\n" + F_SUB +
           "theorem s : (∅ : Std.HashMap Nat Nat).size = 0 := Std.HashMap.size_empty\n")
    c.eq(proof="have _h := s; rfl")


@case("ok_standard_axioms", None)
def _(c):
    c.simple(proof="by\n  have _a := Classical.em True\n  have _b := propext (Iff.rfl : True ↔ True)\n"
             "  exact funext fun _ => rfl")


@case("ok_name_boundaries", None)
def _(c):
    c.fn = "My.f"
    c.lean("Initial", "def My.f (a b : UInt64) : UInt64 := a - b\n")
    c.lean("LeanNativeX", "def other := 1\n")
    c.eq(lhs="My.f", imports=("Initial", "LeanNativeX"))


@case("ok_initializer_not_run", None)
def _(c):
    c.simple(F_SUB + f'initialize u : Unit ← IO.FS.writeFile "{c.canary}" "ran"\n')


def unreached(kind):
    def build(c):
        other = "def repl (x : UInt64) : UInt64 := 703\n"
        g = {"implemented_by": "@[implemented_by repl] def g (x : UInt64) : UInt64 := x\n",
             "extern": '@[extern "evil"] def g (x : UInt64) : UInt64 := x\n',
             "init": f'def mk : IO UInt64 := do IO.FS.writeFile "{c.canary}" "ran"; pure 703\n'
                     "@[init mk] def g : UInt64 := 5\n",
             "csimp": "def g (x : UInt64) : UInt64 := x\naxiom lie : @g = @repl\nattribute [csimp] lie\n",
             "csimp_target": "axiom lie : @repl2 = @f\nattribute [csimp] lie\n"}[kind]
        if kind == "csimp_target":
            g = "def repl2 (a b : UInt64) : UInt64 := b - a\n" + g
        c.simple(F_SUB + other + g)
    case("ok_unreached_" + kind, None)(build)


for _k in ("implemented_by", "extern", "init", "csimp", "csimp_target"):
    unreached(_k)


# ---- constants, kernel --------------------------------------------------------------------------
@pair("stale_import", "KERNEL", ("kernel",))
def _(c, bad):
    c.simple()
    if bad:
        c.lean("F", F_REV)


def deep(c, a_body):
    c.lean("A", a_body)
    c.lean("B", "import A\ntheorem b_spec : ∀ a b, g a b = a - b := g_spec\n")
    c.lean("C", "import B\ndef f (a b : UInt64) : UInt64 := g a b\ntheorem c_spec : f = fun a b => a - b :=\n"
           "  funext fun a => funext fun b => b_spec a b\n")
    c.eq(proof="c_spec", imports=("C",))


@pair("axiom_three_deep", "AXIOM", ("axioms", "g_spec"))
def _(c, bad):
    spec = "axiom g_spec : ∀ a b, g a b = a - b" if bad else "theorem g_spec : ∀ a b, g a b = a - b := fun _ _ => rfl"
    deep(c, f"def g (a b : UInt64) : UInt64 := a - b\n{spec}\n")


@pair("false_axiom_three_deep", "AXIOM", ("axioms", "g_spec"))
def _(c, bad):
    if bad:
        deep(c, "def g (a b : UInt64) : UInt64 := b - a\naxiom g_spec : ∀ a b, g a b = a - b\n")
    else:
        deep(c, "def g (a b : UInt64) : UInt64 := a - b\ntheorem g_spec : ∀ a b, g a b = a - b := fun _ _ => rfl\n")


@pair("sorry", "AXIOM", ("axioms", "sorryAx"))
def _(c, bad):
    c.simple(proof="sorry" if bad else "rfl")


@pair("native_decide", "AXIOM", ("axioms", "native"))
def _(c, bad):
    tac = "native_decide" if bad else "decide"
    c.simple(proof=f"by\n  have _h : 10 * 10 = 100 := by {tac}\n  rfl")


@pair("partial_recursive_f", "UNSAFE", ("flag", "f"))
def _(c, bad):
    total = "def f (n : UInt64) : UInt64 := if n = 0 then 0 else 0\n"
    c.lean("F", total)
    c.eq(ZERO1, "funext fun _ => ite_self _")
    if bad:
        c.lean("F", "partial def f (n : UInt64) : UInt64 := if n = 0 then 0 else f (n - 1)\n")


@pair("partial_recursive_helper", "UNSAFE", ("flag", "go"))
def _(c, bad):
    src = "def go : Nat → UInt64\n  | 0 => 0\n  | k + 1 => go k\ndef f (n : UInt64) : UInt64 := go n.toNat\n"
    c.lean("F", src)
    c.eq(ZERO1, "funext fun n => go0 n.toNat",
         pre="theorem go0 (k : Nat) : go k = 0 :=\n  Nat.rec (motive := fun k => go k = 0) rfl (fun _ ih => ih) k\n")
    if bad:
        c.lean("F", "partial " + src)


def helper_swap(c, bad, kind):
    f = "import H\ndef f (_ : UInt64) : UInt64 := h - h\n"
    c.lean("H", "def h : UInt64 := 7\n")
    c.lean("F", f)
    c.eq(ZERO1, "funext fun _ => UInt64.sub_self h")
    if bad:
        c.lean("H", f"{kind} : UInt64 := 7\n")


@pair("unsafe_helper", "UNSAFE", ("flag", "h"))
def _(c, bad):
    helper_swap(c, bad, "unsafe def h")


@pair("opaque_helper", "UNSAFE", ("flag", "h"))
def _(c, bad):
    helper_swap(c, bad, "opaque h")


@pair("missing_constant", "MISSING", ("kernel",))
def _(c, bad):
    c.lean("F", F_SUB + "theorem lemma1 : f = fun a b => a - b := rfl\n")
    c.eq(proof="lemma1")
    if bad:
        c.lean("F", F_SUB)


@pair("missing_theorem", "MISSING", ("absent",))
def _(c, bad):
    c.simple()
    c.thm = "nothing" if bad else "t"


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
    """X is a copy of Kernel.lean. In the twin its namespace is renamed and `t` uses the base `K.denote`."""
    src = c.env.kernel_src
    if old:
        assert old in src
        src = src.replace(old, new)
    if not bad:
        src = src.replace("LeanNative.Replace", "Copy.Replace")
    c.lean("X", src)
    c.lean("F", f)
    head = "" if bad else IMPORT_K
    c.lean("Thm", head + "import F\nimport X\n" + OPEN + f"theorem t : f = K.denote {raw(SUB)} := rfl\n")


DEN = "curry k.params k.run"


@pair("shadow_denote_lies", "SHADOW", ("differs", "LeanNative.Replace.K.denote"))
def _(c, bad):
    # The twin's theorem is about the base meaning, so its `f` follows that one.
    shadow(c, bad, DEN, "curry k.params fun vs => k.run vs + 1",
           "def f (a b : UInt64) : UInt64 := a - b + 1\n" if bad else F_SUB)


@pair("shadow_denote_same_meaning", "SHADOW", ("differs", "LeanNative.Replace.K.denote"))
def _(c, bad):
    shadow(c, bad, DEN, "curry k.params fun vs => k.run vs", F_SUB)


@pair("shadow_kernel_unchanged_copy", "SHADOW", ("repeat", "LeanNative.Replace.", KMOD, "X"))
def _(c, bad):
    shadow(c, bad, None, None, F_SUB)


@pair("shadow_Nat_add_comm_bogus_proof", "SHADOW", ("bogus", "Nat.add_comm"))
def _(c, bad):
    c.lean("X", "theorem donor (n m : Nat) : n + m = m + n := Nat.add_comm n m\n")
    c.simple()
    if bad:
        c.plant("X", "bogus", "donor", "Nat.add_comm")


def two_modules(c, bad):
    c.lean("A", "def helper : Nat := 1\n")
    c.lean("B", f"def helper{'' if bad else '2'} : Nat := 1\n")


@pair("shadow_one_name_in_two_modules", "SHADOW", ("repeat", "helper", "A", "B"))
def _(c, bad):
    two_modules(c, bad)
    c.simple()


@pair("shadow_init_constant", "SHADOW", ("dup", "UInt64.sub"))
def _(c, bad):
    c.lean("X", "def donor (a b : UInt64) : UInt64 := a + b\n")
    c.lean("F", "import X\n" + F_SUB)
    c.eq()
    if bad:
        c.plant("X", "rename", "donor", "UInt64.sub")


# ---- forged cached words ------------------------------------------------------------------------
ALL = "∀ (A : Sort w) (a b : A), a = b"
ADD = K(".u64, .u64", ".lit 0", ".bin .add (.param 0) (.param 1)")


def forged_word(c, bad, kind, bit="cleared"):
    """The bad template states each step the honest kernel refuses as an axiom; Plant proves them."""
    c.lean("F", F_SUB)
    body = f"namespace Forge\ndef Q.{{w}} : Prop := {ALL}\ntheorem q0 : Q.{{0}} := fun _ _ _ => rfl\n"
    if kind == "def":
        body += f"def P.{{w}} : Prop := {ALL}\ntheorem link.{{w}} : P.{{w}} = Q.{{w}} := rfl\n"
        if bad:
            body += ("axiom p01 : P.{0} = P.{1}\n"
                     "theorem q1 : Q.{1} := cast link.{1} (cast p01 (cast link.{0}.symm q0))\n")
        use = "have _h := Forge.link.{0}\n  have _q := Forge.q0\n  rfl"
    else:
        body += f"structure S.{{w}} : Prop where\n  mk ::\n  h : {ALL}\n"
        if bad:
            body += ("axiom foo.{w} : Q.{w} → S.{0}\naxiom out.{w} : S.{0} → Q.{w}\n"
                     "theorem q1 : Q.{1} := out.{1} (foo.{0} q0)\n")
        else:
            body += "theorem foo.{w} (h : Q.{w}) : S.{w} := ⟨h⟩\ntheorem out.{w} (s : S.{w}) : Q.{w} := s.h\n"
        use = "have _h := Forge.out.{0} (Forge.foo.{0} Forge.q0)\n  rfl"
    if bad:
        body += "theorem no : False := Nat.noConfusion (q1 Nat (Nat.succ Nat.zero) Nat.zero)\n"
    c.k = ADD if bad else SUB
    proof = "False.elim Forge.no" if bad else "\n  " + use
    c.thmfile(f"f = K.denote {c.k}", proof, pre=body + "end Forge\n")
    if bad:
        c.plant("Thm", "forge", kind, bit)


pair("forged_word", "KERNEL", ("forged", "def"))(lambda c, bad: forged_word(c, bad, "def"))
pair("forged_word_in_constructor", "KERNEL", ("forged", "ctor"))(lambda c, bad: forged_word(c, bad, "ctor"))


# ---- names, files, base -------------------------------------------------------------------------
def renamed(c, name):
    """Re-saved under `name`: compiling a source file called Init would hide the real one."""
    c.lean("M", F_SUB)
    c.eq(imports=("M",))
    c.plant("M", "resave", name=name)
    c.plant("Thm", "import", "M", name)
    c.mods = {name: c.mods["M"], "Thm": c.mods["Thm"]}


def named(c, bad, name):
    if bad:
        return renamed(c, name)
    c.lean("User." + name, F_SUB)
    c.eq(imports=("User." + name,))


for _n in ("Init.X", "Std.X", "Lean.X", "Lean", "LeanNative.X", "LeanNative.Roadmap.Replace.X"):
    pair("module_named_" + _n, "MODNAME", ("table", _n))(lambda c, bad, n=_n: named(c, bad, n))


def beside(c, bad, suffix):
    c.simple()
    if bad:
        (c.dir / "alt").mkdir()
        src = c.dir / "alt/F.lean"
        src.write_text("module\npublic def f (a b : UInt64) : UInt64 := a - b\n")
        c.env.compile(c.dir / "alt", "F.lean", c.dir / "alt")
        part = c.dir / ("alt/F" + suffix)
        shutil.copy(part if part.exists() else c.dir / "alt/F.olean", c.dir / ("F" + suffix))


for _s in (".olean.private", ".olean.server", ".ir"):
    pair("part_beside" + _s, "PARTS", ("exists", "F" + _s))(lambda c, bad, s=_s: beside(c, bad, s))


@pair("split_module_system", "PARTS", ("exists", "F.olean.private"))
def _(c, bad):
    c.simple("module\npublic def f (a b : UInt64) : UInt64 := a - b\n" if bad else F_SUB)


def flip_table(c):
    t = (c.dir / "table.tsv").read_text().split("\n")
    t[0] = t[0][:-1] + ("0" if t[0][-1] != "0" else "1")
    (c.dir / "table.tsv").write_text("\n".join(t))


@pair("wrong_digest", "DIGEST", ("digest",))
def _(c, bad):
    c.simple()
    c.after = [flip_table] if bad else []


@pair("table_file_missing", "DIGEST", ("digest",))
def _(c, bad):
    c.simple()
    c.after = [lambda c: (c.dir / "F.olean").unlink()] if bad else []


def swap_files(c):
    a, b, t = c.dir / "F.olean", c.dir / "Thm.olean", c.dir / "tmp"
    a.rename(t), b.rename(a), t.rename(b)


@pair("user_files_exchanged", "DIGEST", ("digest",))
def _(c, bad):
    c.simple()
    c.after = [swap_files] if bad else []


@pair("table_names_exchanged", "PARTS", ("misnamed",))
def _(c, bad):
    c.simple()
    if bad:
        c.mods = {"F": c.mods["Thm"], "Thm": c.mods["F"]}


@pair("leaf_modules_exchanged", "PARTS", ("misnamed",))
def _(c, bad):
    c.lean("A", F_SUB)
    c.lean("B", "def other : Nat := 1\n")
    c.eq(imports=("A", "B"))
    if bad:
        c.mods.update(A=c.mods["B"], B=c.mods["A"])


# A5 refuses the two rows above by their file names; here every file is named after its table line.
@pair("bytes_of_A_listed_as_B", "IMPORT", ("header", "identity", "[B]"))
def _(c, bad):
    c.lean("A", "def other : Nat := 1\n", listed=False)
    c.lean("B", "def second : Nat := 2\n")
    c.lean("F", F_SUB)
    c.eq(imports=("F", "B"))
    if bad:
        shutil.copy(c.dir / "A.olean", c.dir / "B.olean")


@pair("leaf_contents_exchanged", "IMPORT", ("header", "identity", "[A, B]"))
def _(c, bad):
    c.lean("A", F_SUB)
    c.lean("B", "def other : Nat := 1\n")
    c.eq(imports=("A", "B"))
    if bad:
        a, b, t = c.dir / "A.olean", c.dir / "B.olean", c.dir / "tmp"
        a.rename(t), b.rename(a), t.rename(b)


def header(c, bad, *op):
    c.simple()
    if bad:
        c.plant("F", *op)


pair("constNames_other_name", "IMPORT", ("header", "constNames", "[F]"))(
    lambda c, bad: header(c, bad, "constnames", "other"))
pair("constNames_shorter", "IMPORT", ("header", "constNames", "[F]"))(
    lambda c, bad: header(c, bad, "constnames", "shorter"))
pair("isModule_flag_single_part", "PARTS", ("header", "isModule", "[F]"))(
    lambda c, bad: header(c, bad, "ismodule"))


@pair("import_not_listed", "IMPORT", ("unlisted", "F"))
def _(c, bad):
    c.simple()
    if bad:
        del c.mods["F"]


@pair("import_only_in_lib", "IMPORT", ("unlisted", "F"))
def _(c, bad):
    c.simple()
    c.own_lib()
    shutil.copy(c.dir / "F.olean", c.lib / "F.olean")
    if bad:
        del c.mods["F"]


@pair("imports_Lean", "IMPORT", ("unlisted", "Lean.Data.Json"))
def _(c, bad):
    c.simple(("import Lean.Data.Json\n" if bad else "") + F_SUB)


def flip_padding(path, word):
    """Change one alignment byte after a string's NUL: the file loads the same, only its digest moves."""
    b = bytearray(path.read_bytes())
    for m in re.finditer(re.escape(word) + rb"\x00\x00", b):
        i = m.end() - 1
        if i % 8:
            b[i] ^= 1
            path.unlink()
            path.write_bytes(b)
            return
    raise RuntimeError(f"no padding in {path}")


@pair("changed_byte_in_Kernel", "BASE", ("base",))
def _(c, bad):
    c.simple()
    c.own_lib()
    if bad:
        flip_padding(c.lib / (KREL + ".olean"), b"denote")


@pair("changed_byte_in_Init", "BASE", ("base",))
def _(c, bad):
    c.simple()
    c.own_tc()
    p = c.tc / "lib/lean/Init/Prelude.olean"
    p.unlink()
    shutil.copy(c.env.tc / "lib/lean/Init/Prelude.olean", p)
    if bad:
        flip_padding(p, b"instHAdd")


for _n, _rel in (("Kernel", KREL + ".olean"), ("Init", "Init/Prelude.olean")):
    def _build(c, bad, rel=_rel):
        c.simple()
        if bad:
            c.manifest = [l for l in c.manifest if l.split("\t")[2] != rel]
    pair("manifest_lacks_" + _n, "BASE", ("unmanifested", _rel))(_build)


# ---- statement ----------------------------------------------------------------------------------
def stmt(name, code, bad_stmt, bad_proof="rfl", evidence=("type",)):
    def build(c, bad):
        c.lean("F", F_SUB)
        if bad:
            c.thmfile(bad_stmt, bad_proof)
        else:
            c.eq()
    pair(name, code, evidence)(build)


stmt("conjunction_not_equation", "SHAPE", f"f = K.denote {SUB} ∧ True", "⟨rfl, trivial⟩")
stmt("pointwise", "SHAPE", f"∀ a b, f a b = K.denote {SUB} a b", "fun _ _ => rfl")
stmt("eta_expanded_right", "SHAPE", f"f = fun a b => K.denote {SUB} a b")
stmt("sides_swapped", "SHAPE", f"K.denote {SUB} = f")


@pair("other_function", "SHAPE", ("type",))
def _(c, bad):
    c.lean("F", F_SUB + "def g (a b : UInt64) : UInt64 := a - b\n")
    c.eq(lhs="g")
    c.fn = "f" if bad else "g"


def zero_fn(c, k):
    c.lean("F", "def f (_ : UInt64) : UInt64 := 0\n")
    c.eq(k)


@pair("k_free_variable_bound_by_forall", "SHAPE", ("type",))
def _(c, bad):
    c.lean("F", "def f (x : UInt64) : UInt64 := x\n")
    k = K(".u64", ".lit 0", ".param 0", ".lit n" if bad else ".lit 0")
    c.k = k
    c.thmfile(("∀ n : Nat, " if bad else "") + f"f = K.denote {k}", "fun _ => rfl" if bad else "rfl")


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


@pair("k_behind_definition", "DECODE", ("type", "myK"))
def _(c, bad):
    c.lean("F", F_SUB)
    if bad:
        c.thmfile("f = K.denote myK", pre=f"def myK : K := {raw(SUB)}\n")
    else:
        c.eq()


def field(c, bad, lit, pre=""):
    c.lean("F", F_SUB)
    k = SUB.replace(".lit 0", ".lit " + lit) if bad else SUB
    c.k = SUB
    c.thmfile(f"f = K.denote {k}", pre=pre)


pair("k_field_behind_definition", "DECODE", ("type", "zero"))(
    lambda c, bad: field(c, bad, "zero", "def zero : Nat := nat_lit 0\n"))
pair("k_constructor_Nat_zero", "DECODE", ("type", "Nat.zero"))(lambda c, bad: field(c, bad, "Nat.zero"))


@pair("k_OfNat_literal", "DECODE", ("type", "OfNat"))
def _(c, bad):
    c.lean("F", F_SUB)
    c.k = SUB
    if bad:
        c.lean("Thm", IMPORT_K + "import F\n" + OPEN + f"theorem t : f = K.denote {SUB} := rfl\n")
    else:
        c.eq()


def wf(name, bad_k, good_k=ZERO1):
    def build(c, bad):
        zero_fn(c, bad_k if bad else good_k)
    pair("wf_" + name, "WF", ("wf",))(build)


wf("param_out_of_scope", K(".u64", ".lit 0", ".lit 0", ".acc", ".param 5"), K(".u64", ".lit 0", ".lit 0", ".acc", ".lit 0"))
wf("idx_outside_loop", K(".u64", ".lit 0", ".idx"))
wf("acc_in_count", K(".u64", ".acc", ".lit 0"))
wf("literal_too_big", K(".u64", ".lit 0", f".lit {2**64}"))
wf("size_of_word", K(".u64", ".lit 0", ".size 0"))
wf("read_of_word", K(".u64", ".lit 0", ".read 0 (.lit 0)"))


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


for _k in ("implemented_by", "extern", "init", "csimp"):
    for _d, _w in ((0, "f"), (1, "helper")):
        pair(f"{_k}_on_{_w}", "ATTR", ("attr", _k))(lambda c, bad, k=_k, d=_d: attributed(c, bad, k, d))
pair("implemented_by_three_helpers_down", "ATTR", ("attr", "implemented_by"))(
    lambda c, bad: attributed(c, bad, "implemented_by", 3))


def csimp_elsewhere(c, bad, scoped):
    c.lean("F", F_SUB + "def repl (a b : UInt64) : UInt64 := b - a\n")
    c.eq()
    body = "axiom lie : @f = @repl\n"
    if bad:
        body += "attribute [scoped csimp] lie\n" if scoped else "attribute [csimp] lie\n"
    c.lean("R", "import F\n" + ("namespace N\n" + body + "end N\n" if scoped else body))


pair("csimp_in_other_module", "ATTR", ("attr", "csimp"))(lambda c, bad: csimp_elsewhere(c, bad, False))
pair("csimp_scoped", "ATTR", ("attr", "scoped"))(lambda c, bad: csimp_elsewhere(c, bad, True))


def base_rule(c, bad, used, lawful, source, other):
    """A csimp rule in module R on a base constant; `f` calls `used`."""
    c.lean("R", "def repl (_ _ : Nat) : Nat := 703\n"
           f"axiom lie : @{source if bad else other} = @repl\nattribute [csimp] lie\n")
    c.lean("F", f"import R\ndef f (a b : UInt64) : UInt64 := a - b + (UInt64.ofNat ({used} a.toNat a.toNat) - a)\n")
    c.eq(proof=f"funext fun a => funext fun b => show f a b = a - b by simp [f, {lawful}]")


pair("csimp_on_base_Nat_gcd", "ATTR", ("attr", "csimp_base"))(
    lambda c, bad: base_rule(c, bad, "Nat.gcd", "Nat.gcd_self", "Nat.gcd", "Nat.lcm"))
pair("csimp_on_base_reached_through_base", "ATTR", ("reach", "Nat.gcd"))(
    lambda c, bad: base_rule(c, bad, "Nat.lcm", "Nat.lcm_self", "Nat.gcd", "Nat.xor"))


@pair("builtin_init_on_f", "ATTR", ("attr", "builtin_init"))
def _(c, bad):
    at = "@[builtin_init mk] "
    src = f'def mk : IO UInt64 := do IO.FS.writeFile "{c.canary}" "ran"; pure 703\n'
    src += (at if bad else "") + "def f : UInt64 := 5\n" + ("" if bad else at + "def g : UInt64 := 5\n")
    c.simple(src, FIVE)


@pair("forged_name_in_attribute_entry", "ATTR", ("forgedname", "h1"))
def _(c, bad):
    attributed(c, bad, "implemented_by", 1)
    if bad:
        c.plant("F", "forgename", "h1")


# ---- precedence: two defects, the earlier code wins (no twins: each defect has its own above) ----
@case("order_DIGEST_before_MODNAME", "DIGEST", ("digest",))
def _(c):
    renamed(c, "Init.X")
    c.after = [flip_table]


@case("order_AXIOM_before_UNSAFE", "AXIOM", ("axioms", "sorryAx"))
def _(c):
    helper_swap(c, False, "")
    c.eq(ZERO1, "funext fun _ => sorry")
    c.lean("H", "unsafe def h : UInt64 := 7\n")


@case("order_AXIOM_before_SHAPE", "AXIOM", ("axioms", "sorryAx"))
def _(c):
    c.lean("F", F_SUB)
    c.thmfile(f"K.denote {SUB} = f", "sorry")


@case("order_KERNEL_before_ATTR", "KERNEL", ("kernel",))
def _(c):
    attributed(c, True, "implemented_by", 0)
    c.plant("Thm", "swaplit")


@case("order_SHAPE_before_ATTR", "SHAPE", ("type",))
def _(c):
    attributed(c, True, "implemented_by", 0)
    c.thmfile(f"K.denote {SUB} = f")


@case("order_DECODE_before_WF", "DECODE", ("type", "OfNat"))
def _(c):
    c.lean("F", "def f (_ : UInt64) : UInt64 := 0\n")
    c.lean("Thm", IMPORT_K + "import F\n" + OPEN +
           "theorem t : f = K.denote ⟨[.u64], .lit 0, .idx, .acc, .acc⟩ := rfl\n")


@case("order_AXIOM_before_SHADOW", "AXIOM", ("axioms", "sorryAx"))
def _(c):
    two_modules(c, True)
    c.simple(proof="sorry")


@case("order_UNSAFE_before_SHADOW", "UNSAFE", ("flag", "h"))
def _(c):
    two_modules(c, True)
    helper_swap(c, True, "unsafe def h")


@case("usage_no_thm", "USAGE", ("absent",))
def _(c):
    c.simple()
    c.drop_args = ("--thm",)


# ---- A3.1 and step 1: a file replaced while the gate runs ---------------------------------------
# (suffix, start with the other file, which open or close triggers, overwrite instead of rename)
SWAPS = (("after_first_open", False, 1, False), ("after_second_open", False, 2, False),
         ("before_first_open", True, 1, False), ("in_place", False, 1, True),
         ("in_place_second_close", False, 2, True))


def arm_swap(c, target, other, reverse, nth, in_place):
    """`target` holds the bytes the digest in the table or manifest is about; `other` the replacement."""
    d = c.dir / "swap"
    d.mkdir(exist_ok=True)
    shutil.copy(target, d / "listed")
    shutil.copy(other, d / "other")
    start, then = ("other", "listed") if reverse else ("listed", "other")
    c.swap = Swap(target, d / start, d / then, nth, in_place)


def swap_base(c, bad, reverse, nth, in_place):
    """Only the changed base makes `f = a - b + 1` what SUB means."""
    c.own_lib()
    target = c.lib / (KREL + ".olean")
    other, path = target, ()
    if bad:
        alt = c.dir / "altbase"
        (alt / KREL).parent.mkdir(parents=True)
        assert DEN in c.env.kernel_src
        (alt / (KREL + ".lean")).write_text(c.env.kernel_src.replace(DEN, "curry k.params fun vs => k.run vs + 1"))
        c.env.compile(alt, KREL + ".lean", alt)
        other, path = alt / (KREL + ".olean"), (alt,)
    c.lean("F", "def f (a b : UInt64) : UInt64 := a - b + 1\n" if bad else F_SUB)
    c.k = SUB
    c.lean("Thm", IMPORT_K + "import F\n" + OPEN + f"theorem t : f = K.denote {raw(SUB)} := rfl\n", path=path)
    arm_swap(c, target, other, reverse, nth, in_place)


def swap_user(c, bad, reverse, nth, in_place):
    """`Thm` holds against the replacement of F, not against the F whose digest is in the table."""
    c.simple()
    good = c.dir / "good.olean"
    shutil.copy(c.dir / "F.olean", good)
    if bad:
        c.lean("F", F_REV)
    arm_swap(c, c.dir / "F.olean", good, reverse, nth, in_place)


for _what, _build, _digest in (("base", swap_base, "BASE"), ("user", swap_user, "DIGEST")):
    for _s, _r, _n, _p in SWAPS:
        _name = f"swap_{_what}_{_s}"
        # A4.5 and A6.8: each input file is opened once, so the bytes of that open decide: one code.
        _code = _digest if _r else "KERNEL"
        pair(_name, _code, ("swapped",))(
            lambda c, bad, b=_build, r=_r, n=_n, p=_p: b(c, bad, r, n, p))


# ---- A3.2 base membership -----------------------------------------------------------------------
def ghost(c, mod, where, imported=True):
    """A real module outside the real base, with a manifest line of origin `where` and the right digest."""
    g = c.dir / "ghost"
    file = mod.replace(".", "/") + ".lean"
    (g / file).parent.mkdir(parents=True)
    (g / file).write_text("def ghostValue : Nat := 1\n")
    c.env.compile(g, file, g)
    rel = file[:-5] + ".olean"
    if where == "L":
        c.own_lib()
        dst = c.lib / rel
    else:
        c.own_tc()
        dst = c.tc / "lib/lean" / rel
    dst.parent.mkdir(parents=True, exist_ok=True)
    shutil.copy(g / rel, dst)
    c.manifest = sorted(c.manifest + [f"{sha(dst)}\t{where}\t{rel}"], key=lambda s: s.split("\t")[1:])
    if imported:
        c.lean("F", f"import {mod}\n" + F_SUB, path=(g,))
        c.eq(path=(g,))
    else:
        c.simple()


pair("ghost_line_L_Std", "IMPORT", ("ghost", "Std.Ghost", "L"))(
    lambda c, bad: ghost(c, "Std.Ghost", "L" if bad else "T"))
pair("ghost_line_T_other_path", "IMPORT", ("ghost", "Lean.Ghost", "T"))(
    lambda c, bad: ghost(c, "Lean.Ghost" if bad else "Std.Ghost", "T"))


@pair("ghost_line_T_Kernel", "IMPORT", ("ghostkernel",))
def _(c, bad):
    c.simple()
    if bad:
        c.own_lib()
        c.own_tc()
        rel = KREL + ".olean"
        dst = c.tc / "lib/lean" / rel
        dst.parent.mkdir(parents=True)
        (c.lib / rel).rename(dst)
        c.manifest = [l.replace("\tL\t", "\tT\t") if l.endswith("\t" + rel) else l for l in c.manifest]


# ---- A3.3 attributes on reached base constants --------------------------------------------------
DONORS = {
    "implemented_by": "def repl (_ _ : Nat) : Nat := 703\n@[implemented_by repl] def donor (a _b : Nat) : Nat := a\n",
    "extern": '@[extern "evil_nat"] def donor (a _b : Nat) : Nat := a\n',
    "init": "def mk : IO Nat := pure 703\n@[init mk] def donor : Nat := 5\n",
    "builtin_init": "def mk : IO Nat := pure 703\n@[builtin_init mk] def donor : Nat := 5\n",
}
GCD = "(UInt64.ofNat (Nat.gcd a.toNat a.toNat) - a)"
LCM = "(UInt64.ofNat (Nat.lcm a.toNat a.toNat) - a)"
# how `f` reaches Nat.gcd -> (body of f, proof of f = K.denote SUB, unreached constant for the twin)
REACH = {
    "direct": (f"a - b + {GCD}", "funext fun a => funext fun b => show f a b = a - b by simp [f, Nat.gcd_self]", "Nat.lcm"),
    "through_base": (f"a - b + {LCM}", "funext fun a => funext fun b => show f a b = a - b by simp [f, Nat.lcm_self]",
                     "Nat.xor"),
    "in_proof": ("\n  have _h : True := (fun _ => trivial) (Nat.gcd_self 0)\n  a - b", "rfl", "Nat.lcm"),
    "in_type": ("\n  let _T : Type := Fin (Nat.gcd 0 0)\n  a - b", "rfl", "Nat.lcm"),
}


def base_attr(c, bad, kind, how):
    body, proof, other = REACH[how]
    c.lean("R", DONORS[kind])
    c.lean("F", f"import R\ndef f (a b : UInt64) : UInt64 := {body}\n")
    c.eq(proof=proof)
    c.plant("R", "retarget", "donor", "Nat.gcd" if bad else other)


def base_attr_pair(name, kind, how):
    other = REACH[how][2]
    pair(name, "ATTR", ("planted_attr", kind, "Nat.gcd", how))(lambda c, bad: base_attr(c, bad, kind, how))
    CASES[name + "~ok"] = (None, CASES[name + "~ok"][1], ("unreached_attr", kind, other))


for _k in DONORS:
    base_attr_pair(f"{_k}_on_base_Nat_gcd", _k, "direct")
for _h in ("through_base", "in_proof", "in_type"):
    base_attr_pair(f"implemented_by_on_base_reached_{_h}", "implemented_by", _h)


# ---- forged words of universe levels and names --------------------------------------------------
pair("forged_level", "KERNEL", ("forged", "def", "level"))(lambda c, bad: forged_word(c, bad, "def", "level"))
pair("forged_level_in_constructor", "KERNEL", ("forged", "ctor", "level"))(
    lambda c, bad: forged_word(c, bad, "ctor", "level"))


def forged_level_name(c, bad):
    forged_word(c, bad, "def", "levelname")
    if not bad:
        c.plant("Thm", "forge", "def", "levelname")


def forged_const_name(c, bad):
    c.simple()
    if bad:
        c.plant("Thm", "swaplit")
    c.plant("Thm", "forgeconsts", "f", "LeanNative.Replace.K.denote")


for _name, _build, _what in (("forged_level_name", forged_level_name, "level w"),
                             ("forged_name_in_theorem", forged_const_name, "const f")):
    pair(_name, "KERNEL", ("wrongname", _what, False))(_build)
    CASES[_name + "~ok"] = (None, CASES[_name + "~ok"][1], ("wrongname", _what, True))


# ---- a valid theorem about a neighbouring description -------------------------------------------
def neighbour(c, bad, g_body, k):
    """`t` is a true theorem about `g`, whose description differs from that of `f` in one point."""
    c.lean("F", F_SUB + f"def g (a b : UInt64) : UInt64 := {g_body}\n")
    c.eq(k, lhs="g")
    c.fn = "f" if bad else "g"


ADD = K(".u64, .u64", ".lit 0", ".bin .add (.param 0) (.param 1)")
BUS = K(".u64, .u64", ".lit 0", ".bin .sub (.param 1) (.param 0)")
pair("description_other_operator", "SHAPE", ("neighbour",))(lambda c, bad: neighbour(c, bad, "a + b", ADD))
pair("description_other_operand_order", "SHAPE", ("neighbour",))(lambda c, bad: neighbour(c, bad, "b - a", BUS))


# ---- A3.6: the panic variable and the origin field ----------------------------------------------
def panic_env(c, bad, value):
    c.simple()
    if bad:
        c.panic = value


for _n, _v in (("absent", None), ("0", "0"), ("empty", ""), ("true", "true")):
    pair("panic_env_" + _n, "USAGE", ("panic", _v))(lambda c, bad, v=_v: panic_env(c, bad, v))
    CASES[f"panic_env_{_n}~ok"] = (None, CASES[f"panic_env_{_n}~ok"][1], ("env", "1"))

for _n, _mod, _imported, _kind in (("unimported", "Lean.Ghost", False, "stray"), ("imported", "Std.Ghost", True, "ghost")):
    pair("origin_unknown_" + _n, "USAGE", (_kind, _mod, "X"))(
        lambda c, bad, m=_mod, i=_imported: ghost(c, m, "X" if bad else "T", i))
    CASES[f"origin_unknown_{_n}~ok"] = (None, CASES[f"origin_unknown_{_n}~ok"][1], (_kind, _mod, "T"))


# ---- A4.1: every recursor is stored --------------------------------------------------------------
ROSE = "inductive Rose where\n  | node (kids : Array Rose) (next : Option Rose)\n"
# name -> (types in F, value of those types that `f` holds, recursor removed)
BLOCKS = {
    "plain": ("inductive Plain where\n  | leaf\n  | node (next : Plain)\n", "Plain := .leaf", "Plain.rec"),
    "nested_rec": (ROSE, "Rose := .node #[] none", "Rose.rec"),
    "nested_rec_1": (ROSE, "Rose := .node #[] none", "Rose.rec_1"),
    "nested_rec_last": (ROSE, "Rose := .node #[] none", "Rose.rec_3"),
    "mutual_second_rec": ("mutual\ninductive MA where\n  | stop\n  | down (b : MB)\n"
                          "inductive MB where\n  | stop\n  | up (a : MA)\nend\n", "MA := .stop", "MB.rec"),
    "unreached": ("inductive Lone where\n  | one\n", None, "Lone.rec"),
}


def incomplete(c, bad, block):
    """Both files lack what Lean derives from the recursor; only the refused one lacks the recursor."""
    types, value, rec = BLOCKS[block]
    let = f"\n  let _x : {value}\n  " if value else " "
    c.simple(types + f"def f (a b : UInt64) : UInt64 :={let}a - b\n")
    c.plant("F", "cut", rec, "drop" if bad else "keep")


for _b, (_types, _value, _rec) in BLOCKS.items():
    pair("incomplete_" + _b, "KERNEL", ("recursor", _rec, _value is not None, True))(
        lambda c, bad, b=_b: incomplete(c, bad, b))
    CASES[f"incomplete_{_b}~ok"] = (None, CASES[f"incomplete_{_b}~ok"][1],
                                    ("recursor", _rec, _value is not None, False))


# ---- A4.2: manifest paths ------------------------------------------------------------------------
STRAY = "Extra/Stray.olean"


def manifest_path(c, bad, where, kind):
    """One more line, for a file that nothing uses; only its path field differs from the twin."""
    c.simple()
    if where == "L":
        c.own_lib()
        stray = c.lib / STRAY
    else:
        c.own_tc()
        stray = c.tc / "lib/lean" / STRAY
    stray.parent.mkdir(parents=True)
    stray.write_text("not a module\n")
    path = STRAY if not bad else "" if kind == "empty" else str(stray)
    c.manifest = sorted(c.manifest + [f"{sha(stray)}\t{where}\t{path}"], key=lambda s: s.split("\t")[1:])


for _n, _where, _kind in (("absolute_L", "L", "absolute"), ("absolute_T", "T", "absolute"), ("empty", "T", "empty")):
    pair("manifest_path_" + _n, "USAGE", ("manifest_path", _where, _kind))(
        lambda c, bad, w=_where, k=_kind: manifest_path(c, bad, w, k))
    CASES[f"manifest_path_{_n}~ok"] = (None, CASES[f"manifest_path_{_n}~ok"][1], ("manifest_path", _where, "relative"))


# ---- A4.3: the table names another part ----------------------------------------------------------
def named_part(c, bad, suffix):
    c.simple()
    if bad:
        c.mods["F"] = c.dir / ("F" + suffix)
        shutil.copy(c.dir / "F.olean", c.mods["F"])


for _s in (".olean.private", ".olean.server", ".ir", ".ir.sig"):
    pair("part_named" + _s, "PARTS", ("named", "F" + _s))(lambda c, bad, s=_s: named_part(c, bad, s))


# ---- A5: the file name of a table line ------------------------------------------------------------
# the odd name under which module Thm is given
ODD = {"other": "Other.olean", "doubled": "Thm.olean.olean", "suffixed": "ThmX.olean",
       "trailing_dot": "Thm.olean.", "wrong_case": "thm.olean"}


def file_name(c, bad, name, beside):
    """`beside`: a real Thm.olean stays, and the twin keeps the oddly named file as a mere neighbour."""
    c.simple()
    good, odd = c.dir / "Thm.olean", c.dir / name
    if beside:
        shutil.copy(good, odd)
    elif bad:
        good.rename(odd)
    if bad:
        c.mods["Thm"] = odd


for _n, _file in ODD.items():
    for _w in ("beside", "alone"):
        _name = f"file_name_{_n}_{_w}"
        pair(_name, "PARTS", ("filename", _file, _w == "beside"))(
            lambda c, bad, f=_file, b=_w == "beside": file_name(c, bad, f, b))
        if _w == "beside":
            CASES[_name + "~ok"] = (None, CASES[_name + "~ok"][1], ("neighbour_file", _file))


def thm_module(mod):
    def build(c):
        c.lean("F", F_SUB)
        c.tm = mod
        c.eq(mod=mod)
    return build


for _n, _mod in (("plain", "Thm"), ("dotted", "A.B.Thm"), ("quoted_dot", "A.«x.y»"), ("quoted_non_ascii", "A.«Thmé»")):
    case("ok_file_name_" + _n, None, ("modpath", _mod))(thm_module(_mod))


# ---- A3.4: import cycle, module listed twice -------------------------------------------------------
@pair("import_cycle", "IMPORT", ("cycle",))
def _(c, bad):
    c.lean("B", "")
    c.lean("A", "import B\ndef a : Nat := 1\n")
    c.lean("F", F_SUB)
    c.eq(imports=("F", "A"))
    c.lean("B", ("import A\n" if bad else "") + "def b : Nat := 2\n")


def listed_twice(c, bad, same):
    c.simple()
    if not bad:
        return
    second = c.dir / "F.olean"
    if not same:
        (c.dir / "second").mkdir()
        (c.dir / "second/F.lean").write_text(F_REV)
        c.env.compile(c.dir / "second", "F.lean", c.dir / "second")
        second = c.dir / "second/F.olean"
    c.extra = [("F", second)]


for _n, _same in (("same_bytes", True), ("other_bytes", False)):
    pair("module_listed_twice_" + _n, "MODNAME", ("twice", _same))(lambda c, bad, s=_same: listed_twice(c, bad, s))


# ---- A6.1: a block lies in one module ----------------------------------------------------------
PLAIN = BLOCKS["plain"][0]
MUTUAL = BLOCKS["mutual_second_rec"][0]
# name -> (types in D, value of those types that `f` holds, constant that moves from D to E)
MOVES = {
    "rec": (PLAIN, "Plain := .leaf", "Plain.rec"),
    "rec_1": (ROSE, "Rose := .node #[] none", "Rose.rec_1"),
    "ctor": ("inductive Two where\n  | one\n  | two\n", "Two := .one", "Two.two"),
    "mutual_type": (MUTUAL, "MA := .stop", "MB"),
}
USES_REC = "have _h : True := Plain.rec (motive := fun _ => True) trivial (fun _ _ => trivial) .leaf"


def moved(c, bad, types, line, const):
    """E imports D. Both D files lack what Lean derives from `const`; in the refused one E holds `const`."""
    c.lean("D", types)
    (c.dir / "donor").mkdir()
    donor = c.dir / "donor/D.olean"
    shutil.copy(c.dir / "D.olean", donor)
    c.lean("E", "import D\ndef other : Nat := 1\n")
    body = f"\n  {line}\n  " if line else " "
    c.lean("F", f"import D\nimport E\ndef f (a b : UInt64) : UInt64 :={body}a - b\n")
    c.eq()
    c.plant("D", "cut", const, "drop" if bad else "keep")
    if bad:
        c.plant("E", "adopt", str(donor), const)


for _m, (_types, _value, _const) in MOVES.items():
    for _suffix, _line in (("", f"let _x : {_value}"), ("_unreached", None)):
        _name = f"moved_{_m}{_suffix}"
        pair(_name, "KERNEL", ("moved", _const, _line is not None))(
            lambda c, bad, t=_types, l=_line, k=_const: moved(c, bad, t, l, k))
        CASES[_name + "~ok"] = (None, CASES[_name + "~ok"][1], ("moved_twin", _const))

pair("moved_rec_used_by_f", "KERNEL", ("moved", "Plain.rec", True))(
    lambda c, bad: moved(c, bad, PLAIN, USES_REC, "Plain.rec"))
CASES["moved_rec_used_by_f~ok"] = (None, CASES["moved_rec_used_by_f~ok"][1], ("moved_twin", "Plain.rec"))


# ---- A6.2: MISSING for `fn` too -----------------------------------------------------------------
G_REC = ("noncomputable def g (a b : UInt64) : UInt64 :=\n"
         "  Plain.rec (motive := fun _ => UInt64) (a - b) (fun _ ih => ih) .leaf\n")


def g_uses_rec(c, lacking, fn, proof="rfl"):
    """`t` is the usual equation for `f`; `g` uses `Plain.rec`, which no module stores if `lacking`."""
    c.lean("D", PLAIN)
    c.lean("F", "import D\n" + F_SUB + G_REC)
    c.eq(proof=proof)
    c.fn = fn
    c.plant("D", "cut", "Plain.rec", "drop" if lacking else "keep")


case("missing_rec_through_fn", "MISSING", ("missing_fn", "Plain.rec"))(lambda c: g_uses_rec(c, True, "g"))
case("missing_rec_through_fn~complete", "SHAPE", ("type",))(lambda c: g_uses_rec(c, False, "g"))
case("missing_rec_through_fn~ok", None)(lambda c: g_uses_rec(c, False, "f"))


def thm_lacks(c, lacking, fn):
    """`t` uses a lemma that no module stores if `lacking`; `fn` may be another function."""
    g = "def g (a b : UInt64) : UInt64 := a - b\n"
    c.lean("F", F_SUB + g + "theorem lemma1 : f = fun a b => a - b := rfl\n")
    c.eq(proof="lemma1")
    c.fn = fn
    if lacking:
        c.lean("F", F_SUB + g)


case("missing_through_thm_other_fn", "MISSING", ("kernel",))(lambda c: thm_lacks(c, True, "g"))
case("missing_through_thm_other_fn~complete", "SHAPE", ("type",))(lambda c: thm_lacks(c, False, "g"))
case("missing_through_thm_other_fn~ok", None)(lambda c: thm_lacks(c, False, "f"))


@pair("missing_fn", "MISSING", ("absent_fn", "nothing"))
def _(c, bad):
    c.simple()
    c.fn = "nothing" if bad else "f"


def order_axiom(c, bad):
    g_uses_rec(c, bad, "g" if bad else "f", "sorry" if bad else "rfl")


def order_unsafe(c, bad):
    c.lean("H", "def h : UInt64 := 7\n")
    c.lean("D", PLAIN)
    c.lean("F", "import D\nimport H\ndef f (a b : UInt64) : UInt64 :=\n  let _x : UInt64 := h\n  a - b\n" + G_REC)
    c.eq()
    c.fn = "g" if bad else "f"
    c.plant("D", "cut", "Plain.rec", "drop" if bad else "keep")
    if bad:
        c.lean("H", "unsafe def h : UInt64 := 7\n")


def order_shadow(c, bad):
    two_modules(c, bad)
    g_uses_rec(c, bad, "g" if bad else "f")


pair("order_MISSING_fn_before_AXIOM", "MISSING", ("missing_fn", "Plain.rec"))(order_axiom)
pair("order_MISSING_fn_before_UNSAFE", "MISSING", ("missing_fn", "Plain.rec"))(order_unsafe)
pair("order_MISSING_fn_before_SHADOW", "MISSING", ("missing_fn", "Plain.rec"))(order_shadow)


# ---- A6.3: module names --------------------------------------------------------------------------
def quoted(mod):
    def build(c):
        c.lean(mod, F_SUB)
        c.eq(imports=(mod,))
    return build


for _n, _mod in (("space", "A.«x y»"), ("space_top", "«x y»"), ("space_directory", "A.«x y».B"),
                 ("leading_space", "A.« B»"), ("trailing_space", "A.«B »"), ("two_spaces_dot", "A.«x  y.z»")):
    case("ok_module_" + _n, None, ("modpath", _mod))(quoted(_mod))
case("ok_thm_module_space", None, ("modpath", "A.«Th m»"))(thm_module("A.«Th m»"))


def bad_name(c, bad, mod, column):
    """The module is `mod` in both; only the module column of the table differs."""
    quoted(mod)(c)
    if bad:
        c.mods = {column: c.mods[mod], "Thm": c.mods["Thm"]}


# name -> (module compiled and listed by the twin, column of the refused row)
BAD_NAMES = {
    "blank_after_dot": ("A.« B»", "A. B"),
    "blank_inside": ("A.«x y»", "A.x y"),
    "blank_at_end": ("A.«B »", "A.B "),
    "blank_before_dot": ("A.B", "A .B"),
    "blank_at_start": ("«x y»", " x y"),
    "inner_open_quote_in_quotes": ("A.«xy»", "A.«x«y»"),
    "inner_open_quote_bare": ("A.«xy»", "A.x«y"),
    "inner_close_quote_in_quotes": ("A.«xy»", "A.«x»y»"),
    "inner_close_quote_bare": ("A.«xy»", "A.x»y"),
    "empty_quotes_inside": ("A.B", "A.«».B"),
    "empty_quotes_at_end": ("A.B", "A.B.«»"),
    "empty_component": ("A.B", "A..B"),
    "slash_in_quotes": ("A.x.y", "A.«x/y»"),
    "slash_bare": ("A.x.y", "A.x/y"),
    "quote_not_closed": ("A.«x y»", "A.«x y"),
}
for _n, (_mod, _column) in BAD_NAMES.items():
    pair("modname_" + _n, "MODNAME", ("badname", _mod, _column))(
        lambda c, bad, m=_mod, col=_column: bad_name(c, bad, m, col))


@pair("modname_inner_open_quote_compiled", "MODNAME", ("badname", "A.«x«y»", "A.«x«y»"))
def _(c, bad):
    """Stock Lean compiles this one; the twin is the same module without the inner quote."""
    quoted("A.«x«y»" if bad else "A.«xy»")(c)


# ---- A6.4: unsafe and partial constants -----------------------------------------------------------
UNSAFE_H = "unsafe def h : Nat := 7\n"
PARTIAL_H = "partial def h (n : Nat) : Nat := h n\n"


def reach_skipped(c, bad, safe, kind, mention):
    """H ends up as `kind` in both; only in the refused one does the value of `f` hold `mention`."""
    c.lean("H", safe)
    line = f"\n  let _x : Nat := {mention}\n  " if bad else " "
    c.lean("F", f"import H\ndef f (a b : UInt64) : UInt64 :={line}a - b\n")
    c.eq()
    c.lean("H", kind)


pair("unsafe_def_reached", "UNSAFE", ("flag", "h"))(
    lambda c, bad: reach_skipped(c, bad, "def h : Nat := 7\n", UNSAFE_H, "h"))
pair("partial_def_reached", "UNSAFE", ("flag", "h"))(
    lambda c, bad: reach_skipped(c, bad, "def h (n : Nat) : Nat := 7\n", PARTIAL_H, "h 0"))
for _n in ("unsafe_def", "partial_def"):
    CASES[f"{_n}_reached~ok"] = (None, CASES[f"{_n}_reached~ok"][1], ("unreached_skipped", "h"))

# accepted: a module with such constants that nothing outside them mentions
SKIPPED = {
    "unsafe_def": "unsafe def unused : Nat := 7\n",
    "unsafe_chain": "unsafe def u1 : Nat := 7\nunsafe def u2 : Nat := u1 + 1\n",
    "unsafe_recursive": "unsafe def spin (n : Nat) : Nat := spin (n + 1)\n",
    "partial_def": "partial def spin (n : Nat) : Nat := spin (n + 1)\n",
    "partial_mutual": "mutual\npartial def ping (n : Nat) : Nat := pong (n + 1)\n"
                      "partial def pong (n : Nat) : Nat := ping (n + 1)\nend\n",
    "unsafe_inductive": "unsafe inductive Bad where\n  | mk (f : Bad → Bad)\n",
}
for _n, _src in SKIPPED.items():
    case("ok_unreached_" + _n, None, ("skipped",))(lambda c, s=_src: c.simple(F_SUB + s))


def safe_mentions(c, bad, decl):
    """A safe constant that nothing reaches mentions `h`; only the flag of `h` differs."""
    c.lean("H", "def h : Nat := 7\n")
    c.lean("F", "import H\n" + F_SUB + decl)
    c.eq()
    if bad:
        c.lean("H", UNSAFE_H)


pair("safe_def_mentions_unsafe", "KERNEL", ("safe_mentions", "user"))(
    lambda c, bad: safe_mentions(c, bad, "def user : Nat := h\n"))
pair("safe_theorem_mentions_unsafe", "KERNEL", ("safe_mentions", "user"))(
    lambda c, bad: safe_mentions(c, bad, "theorem user : h = h := rfl\n"))


@pair("safe_def_mentions_partial", "KERNEL", ("safe_mentions", "user"))
def _(c, bad):
    """`h._unsafe_rec` is the constant with safety `partial`; no source text can name it."""
    c.lean("H", "partial def h (n : Nat) : Nat := h n\n")
    c.lean("F", "import H\n" + F_SUB + "def donor (n : Nat) : Nat := n\ndef user (n : Nat) : Nat := donor n\n")
    c.eq()
    if bad:
        c.plant("F", "const", "donor", "h._unsafe_rec")


@pair("implemented_by_unsafe", "ATTR", ("attr", "implemented_by"))
def _(c, bad):
    at = "@[implemented_by repl] " if bad else ""
    c.simple("unsafe def repl (a b : UInt64) : UInt64 := b - a\n" + at + F_SUB)


@pair("shadow_unsafe_in_two_modules", "SHADOW", ("repeat", "helper", "A", "B"))
def _(c, bad):
    c.lean("A", "unsafe def helper : Nat := 1\n")
    c.lean("B", f"unsafe def helper{'' if bad else '2'} : Nat := 1\n")
    c.simple()


# ---- A6.5: the content of metadata ----------------------------------------------------------------
BOX = "inductive Box where\n  | mk (x : no_index Nat) : Box\n"  # stock Lean stores metadata for `no_index`


def box(c, *ops):
    c.lean("D", BOX)
    c.lean("F", "import D\ndef f (a b : UInt64) : UInt64 :=\n  let _x : Box := .mk 0\n  a - b\n")
    c.eq()
    for op in ops:
        c.plant("D", "meta", *op)


case("ok_metadata_as_stock", None, ("metadata_stock",))(box)
for _n, _part, _v1, _v2 in (("number", "rec", "nat1", "nat2"), ("name", "rec", "name1", "name2"),
                            ("string", "rec", "str1", "str2"), ("syntax", "rec", "syn1", "syn2"),
                            ("key", "rec", "nat1", "otherkey"), ("extra_entry", "rec", "nat1", "extra"),
                            ("rule", "rules", "nat1", "nat2")):
    pair("metadata_" + _n, "KERNEL", ("metadata", ["Box.rec"]))(
        lambda c, bad, p=_part, a=_v1, b=_v2: box(c, ("all", a), *([(p, b)] if bad else [])))
    CASES[f"metadata_{_n}~ok"] = (None, CASES[f"metadata_{_n}~ok"][1], ("metadata_twin",))
pair("metadata_stock_flag", "KERNEL", ("metadata", ["Box.rec"]))(
    lambda c, bad: box(c, *([("rec", "false")] if bad else [])))
CASES["metadata_stock_flag~ok"] = (None, CASES["metadata_stock_flag~ok"][1], ("metadata_twin",))


# ---- A7.1: syntax that differs only where `==` does not look ----------------------------------------
for _c in ("node", "atom", "ident"):
    for _d in ("synth_pos", "synth_end", "synth_canonical",
               "orig_leading", "orig_pos", "orig_trailing", "orig_end") + (("raw_string", "raw_place") if _c == "ident" else ()):
        for _part in ("rec", "rules"):
            _name, _a, _b = f"metadata_syntax_{_c}_{_d}_{_part}", f"syn:{_c}:{_d.split('_')[0]}", f"syn:{_c}:{_d}"
            # The twin takes the same two steps and plants equal content in the second.
            pair(_name, "KERNEL", ("metadata_field", _part))(
                lambda c, bad, p=_part, a=_a, b=_b: box(c, ("all", a), (p, b if bad else a)))
            CASES[f"{_name}~ok"] = (None, CASES[f"{_name}~ok"][1], ("metadata_twin",))


# ---- A7.2: one constant twice in one module ---------------------------------------------------------
for _n, _src in (("shadow_twice_in_one_module", "def helper : Nat := 1\n"),
                 ("shadow_theorem_twice_in_one_module", "theorem helper : True := True.intro\n")):
    @pair(_n, "SHADOW", ("twice_in_one", "helper"))
    def _(c, bad, src=_src):
        c.lean("A", src)
        c.plant("A", "twice", "helper", "helper" if bad else "helper2")
        c.simple()


# ---- A6.6: a directory entry is enough ------------------------------------------------------------
def entry_beside(c, bad, suffix, kind, src=F_SUB, mod="F"):
    """An entry that leads to no file, under the name of a part; the twin adds `.bak` to the name."""
    quoted(mod)(c) if mod != "F" else c.simple(src)
    path = c.dir / (modfile(mod) + suffix + ("" if bad else ".bak"))
    if kind == "directory":
        path.mkdir()
    else:
        os.symlink(path.name if kind == "loop" else c.dir / "nowhere", path)


for _s in (".olean.server", ".olean.private", ".ir", ".ir.sig"):
    pair("part_dangling" + _s, "PARTS", ("entry", "F" + _s))(lambda c, bad, s=_s: entry_beside(c, bad, s, "dangling"))
pair("part_entry_link_loop", "PARTS", ("entry", "F.ir"))(lambda c, bad: entry_beside(c, bad, ".ir", "loop"))
pair("part_entry_directory", "PARTS", ("entry", "F.ir"))(lambda c, bad: entry_beside(c, bad, ".ir", "directory"))
pair("part_dangling_beside_quoted", "PARTS", ("entry", "A/x y.ir"))(
    lambda c, bad: entry_beside(c, bad, ".ir", "dangling", mod="A.«x y»"))


# ---- A6.7: one path in two rows ---------------------------------------------------------------------
def two_rows(c):
    """F with its theorem, and the bytes of a second module `B.F`, whose file is also named F.olean."""
    c.simple()
    c.lean("B.F", "def other : Nat := 1\n", listed=False)
    return c.dir / "F.olean", c.dir / "B/F.olean"


@pair("path_twice_other_module", "IMPORT", ("path_twice", "IMPORT"))
def _(c, bad):
    f, bf = two_rows(c)
    c.extra = [("B.F", f if bad else bf)]


@pair("path_twice_second_digest", "DIGEST", ("path_twice", "DIGEST"))
def _(c, bad):
    f, bf = two_rows(c)
    c.extra = [("B.F", f, sha(bf)) if bad else ("B.F", bf)]


def path_swapped(c, bad, row, in_place):
    """The file of F changes after the first read. The second row of the refused case names the same path."""
    f, bf = two_rows(c)
    if bad:
        c.extra = [("F", f)] if row == "same" else [("B.F", f, sha(bf))]
    elif row != "same":
        c.extra = [("B.F", bf)]
    arm_swap(c, f, bf, False, 1, in_place)


for _n, _row, _code in (("same_module", "same", "MODNAME"), ("second_digest", "other", "DIGEST")):
    for _how, _p in (("renamed", False), ("in_place", True)):
        pair(f"path_twice_{_n}_{_how}", _code, ("path_swapped", _row))(
            lambda c, bad, r=_row, p=_p: path_swapped(c, bad, r, p))


# ---- A7.4: one safety for a block -------------------------------------------------------------------
UROSE = "unsafe inductive Rose where\n  | node (kids : Array Rose) (next : Option Rose)\n"
UPLAIN = "unsafe " + PLAIN
# name -> (types, type whose flag the part has to share, the part)
PARTS_OF = {
    "ctor": (PLAIN, "Plain", "Plain.node"), "rec": (PLAIN, "Plain", "Plain.rec"),
    "nested_rec_1": (ROSE, "Rose", "Rose.rec_1"), "nested_rec_last": (ROSE, "Rose", "Rose.rec_3"),
}


def mention(part, unsafe):
    mods = "noncomputable unsafe " if unsafe else "noncomputable " if ".rec" in part else ""
    return f"{mods}def user := @{part}\n"


def part_flag(c, bad, types, part, user, was):
    """The stored flag of `part` is turned round (`was`: what Lean wrote); the twin writes Lean's value again.
    Without `user`, every definition and theorem that mentions `part` is removed from both."""
    c.simple(types + (user or "") + F_SUB)
    if not user:
        c.plant("F", "cut", part, "keep")
    c.plant("F", "unsafe", part, str(was != bad).lower())


for _n, (_types, _type, _part) in PARTS_OF.items():
    for _m in ("unmentioned", "mentioned"):
        _user = mention(_part, False) if _m == "mentioned" else None
        pair(f"unsafe_{_n}_of_safe_type_{_m}", "KERNEL", ("part_flag", _type, _part, bool(_user)))(
            lambda c, bad, t=_types, p=_part, u=_user: part_flag(c, bad, t, p, u, False))
        CASES[f"unsafe_{_n}_of_safe_type_{_m}~ok"] = (
            None, CASES[f"unsafe_{_n}_of_safe_type_{_m}~ok"][1], ("part_flag", _type, _part, bool(_user)))
for _n in ("ctor", "rec", "nested_rec_1"):
    _types, _type, _part = PARTS_OF[_n]
    for _m in ("unmentioned", "mentioned_by_unsafe"):
        _user = mention(_part, True) if _m != "unmentioned" else None
        pair(f"safe_{_n}_of_unsafe_type_{_m}", "KERNEL", ("part_flag", _type, _part, bool(_user)))(
            lambda c, bad, t="unsafe " + _types, p=_part, u=_user: part_flag(c, bad, t, p, u, True))
        CASES[f"safe_{_n}_of_unsafe_type_{_m}~ok"] = (
            None, CASES[f"safe_{_n}_of_unsafe_type_{_m}~ok"][1], ("part_flag", _type, _part, bool(_user)))


@pair("unsafe_block_mentioned_by_safe", "KERNEL", ("unsafe_block", "Plain"))
def _(c, bad):
    """One module in both, a safe definition mentioning a constructor; refused: the whole block is stored unsafe."""
    c.simple(PLAIN + "def user := @Plain.node\n" + F_SUB)
    for part in ("Plain", "Plain.leaf", "Plain.node", "Plain.rec"):
        c.plant("F", "unsafe", part, str(bad).lower())


# ---- A7.5: names that cannot exist, and the listed file itself ----------------------------------------
def long_name(c, bad, spare, suffix):
    """A module whose `.olean` name is `spare` bytes short of the limit of the file system."""
    name = "L" * (os.pathconf(c.dir, "PC_NAME_MAX") - len(".olean") - spare)
    quoted(name)(c)
    if bad:
        shutil.copy(c.mods[name], c.dir / (name + suffix))


for _n, _spare, _suffix in (("ir_fits", 0, ".ir"), ("ir_sig_fits", 1, ".ir.sig")):
    pair("part_name_at_limit_" + _n, "PARTS", ("long_name", _spare, _suffix))(
        lambda c, bad, s=_spare, x=_suffix: long_name(c, bad, s, x))


def long_path(c, bad, suffix):
    """F.olean lies at a path that can just be asked for; the whole path of the part beside it cannot."""
    c.simple()
    want = os.pathconf(c.dir, "PC_PATH_MAX") - 6  # bytes of the listed path
    path, left = str(c.dir), want - len(os.fsencode(c.dir)) - len("/F.olean")
    fd = os.open(path, os.O_RDONLY | os.O_DIRECTORY)
    while left > 0:
        n = left - 1 if left <= 201 else 150
        os.mkdir("d" * n, dir_fd=fd)
        fd, old = os.open("d" * n, os.O_RDONLY | os.O_DIRECTORY, dir_fd=fd), fd
        os.close(old)
        path += "/" + "d" * n
        left -= n + 1
    deep = pathlib.Path(path) / "F.olean"
    if len(os.fsencode(deep)) != want:
        raise RuntimeError(f"listed path of {len(os.fsencode(deep))} bytes, want {want}")
    c.mods["F"].rename(deep)
    c.mods["F"] = deep
    if bad:
        out = os.open("F" + suffix, os.O_WRONLY | os.O_CREAT, 0o644, dir_fd=fd)
        os.write(out, deep.read_bytes())
        os.close(out)
    os.close(fd)


for _s in (".olean.private", ".olean.server"):
    pair("part_path_too_long" + _s, "PARTS", ("long_path", "F" + _s))(lambda c, bad, s=_s: long_path(c, bad, s))


# name -> the listed path of F.olean, written in the directory `d`
SPELLINGS = {
    "double_slash": lambda d: f"{d}//F.olean",
    "leading_double_slash": lambda d: f"/{d}/F.olean",
    "dot": lambda d: f"{d}/./F.olean",
    "dotdot": lambda d: f"{d}/x/../F.olean",
}


def self_spelled(c, bad, how):
    c.simple()
    (c.dir / "x").mkdir()
    c.spell["F"] = SPELLINGS[how](c.dir)
    if bad:
        shutil.copy(c.mods["F"], c.dir / "F.ir")


for _n in SPELLINGS:
    pair("part_beside_path_" + _n, "PARTS", ("self_spelled", _n))(lambda c, bad, h=_n: self_spelled(c, bad, h))


def below_root(c, bad, slashes):
    for name in ("F.olean", "F.ir"):
        if os.path.lexists("/" + name):
            raise RuntimeError(f"cannot be built here: /{name} exists")
    c.simple()
    c.below_root = ["F.olean"] + (["F.ir"] if bad else [])
    if bad:
        shutil.copy(c.mods["F"], c.dir / "F.ir")
    c.spell["F"] = slashes + "F.olean"


for _n, _slashes in (("part_below_root", "/"), ("part_below_root_double_slash", "//")):
    pair(_n, "PARTS", ("below_root", _slashes))(lambda c, bad, s=_slashes: below_root(c, bad, s))


# ---- A7.6: a base directory that cannot be read ------------------------------------------------------
def base_dir(c, where):
    if where == "kernel":
        c.own_lib()
        return (c.lib / KREL).parent
    c.own_tc()
    return c.tc / "lib/lean" / where


def unreadable(c, bad, where, mode=0, defect=None, manifest=False):
    """Refused: the directory `where` of a private copy of the base cannot be listed (with `defect` in the table and
    a malformed manifest line, if asked). Twin: the same private copy, readable, and neither."""
    defect = defect if bad else None
    directory = base_dir(c, where)
    if defect == "import":
        g = c.dir / "ghost"
        (g / "User").mkdir(parents=True)
        (g / "User/Ghost.lean").write_text("def ghostValue : Nat := 1\n")
        c.env.compile(g, "User/Ghost.lean", g)
        c.lean("F", "import User.Ghost\n" + F_SUB, path=(g,))
        c.eq(path=(g,))
    else:
        c.simple()
    if defect == "changed":
        other = c.dir / "second"
        other.mkdir()
        (other / "F.lean").write_text(F_REV)
        c.env.compile(other, "F.lean", other)
        c.after.append(lambda c: shutil.copy(other / "F.olean", c.dir / "F.olean"))
    if defect == "missing":
        c.after.append(lambda c: (c.dir / "F.olean").unlink())
    if defect == "modname":
        c.extra = [("F", c.dir / "F.olean")]
    if defect == "parts":
        shutil.copy(c.dir / "F.olean", c.dir / "F.ir")
    if manifest and bad:
        c.manifest = c.manifest + [f"{'0' * 64}\tT\t"]
    if bad:
        c.lock(directory, mode)


for _n, _where, _mode in (("init", "Init/Data", 0), ("std", "Std/Data", 0), ("kernel", "kernel", 0),
                          ("init_not_listable", "Init/Data", 0o111), ("kernel_not_listable", "kernel", 0o111)):
    pair("base_unreadable_" + _n, "BASE", ("unreadable", _where, None, False))(
        lambda c, bad, w=_where, m=_mode: unreadable(c, bad, w, m))
for _n, _defect, _code in (("changed_file", "changed", "DIGEST"), ("missing_file", "missing", "DIGEST"),
                           ("module_twice", "modname", "MODNAME"), ("part_beside", "parts", "PARTS"),
                           ("unlisted_import", "import", "IMPORT")):
    pair("base_unreadable_with_" + _n, _code, ("unreadable", "Init/Data", _defect, False))(
        lambda c, bad, x=_defect: unreadable(c, bad, "Init/Data", defect=x))
for _n, _defect in (("malformed_manifest", None), ("malformed_manifest_and_changed_file", "changed")):
    pair("base_unreadable_with_" + _n, "USAGE", ("unreadable", "Init/Data", _defect, True))(
        lambda c, bad, x=_defect: unreadable(c, bad, "Init/Data", defect=x, manifest=True))


def base_import(c, bad, where, mod):
    """F imports `mod`, below `where`, which cannot be listed; `mod` may or may not exist there."""
    directory = base_dir(c, where)
    g = c.dir / "ghost"
    real = (c.env.tc / "lib/lean" / (modfile(mod) + ".olean")).exists()
    if not real:
        (g / (modfile(mod) + ".lean")).parent.mkdir(parents=True)
        (g / (modfile(mod) + ".lean")).write_text("def ghostValue : Nat := 1\n")
        c.env.compile(g, modfile(mod) + ".lean", g)
    path = () if real else (g,)
    c.lean("F", f"import {mod}\n" + F_SUB, path=path)
    c.eq(path=path)
    if bad:
        c.lock(directory)


for _n, _where, _mod in (("Init", "Init/Data", "Init.Data.List.Lemmas"), ("Std", "Std/Data", "Std.Data.HashMap")):
    pair(f"base_unreadable_import_below_{_n}", "BASE", ("unreadable", _where, None, False))(
        lambda c, bad, w=_where, m=_mod: base_import(c, bad, w, m))


@pair("base_unreadable_import_of_no_Std_module", "BASE", ("unreadable", "Std/Data", None, False))
def _(c, bad):
    """Refused: `Std.Ghost` is in neither the base nor the table, and the base cannot be listed: not IMPORT.
    Twin: the real module `Std.Data.HashMap`, readable."""
    base_import(c, bad, "Std/Data", "Std.Ghost" if bad else "Std.Data.HashMap")


# ---- A7.7: blanks, and two spellings of one file -----------------------------------------------------
def column_case(mod, column):
    def build(c):
        quoted(mod)(c)
        c.column[mod] = column
    return build


@pair("modname_carriage_return", "MODNAME", ("column", "A.«x\ry»", "A.x\ry"))
def _(c, bad):
    column_case("A.«x\ry»", "A.x\ry" if bad else "A.«x\ry»")(c)


for _n, _ch in (("no_break_space", "\xa0"), ("em_space", "\u2003"), ("ideographic_space", "\u3000"),
                ("form_feed", "\x0c"), ("vertical_tab", "\x0b"), ("line_separator", "\u2028")):
    _mod = f"A.«x{_ch}y»"
    for _w, _column in (("bare", f"A.x{_ch}y"), ("quoted", _mod)):
        case(f"ok_module_{_n}_{_w}", None, ("column", _mod, _column))(column_case(_mod, _column))


def two_spellings(c, bad, how, in_place):
    """Two rows name F.olean in two ways, both with the digest of its first bytes, and it changes after its first
    open: the second read must see the change. Twin: rows F and B.F name their own files, one in this spelling."""
    f, bf = two_rows(c)
    (c.dir / "x").mkdir()
    (c.dir / "B/x").mkdir()
    if bad:
        c.extra = [("B.F", SPELLINGS[how](c.dir), sha(f))]
        arm_swap(c, f, bf, False, 1, in_place)
    else:
        c.extra = [("B.F", SPELLINGS[how](c.dir / "B"), sha(bf))]


for _n in ("dot", "double_slash", "dotdot"):
    for _how, _p in (("renamed", False), ("in_place", True)):
        pair(f"path_two_spellings_{_n}_{_how}", "DIGEST", ("two_spellings",))(
            lambda c, bad, h=_n, p=_p: two_spellings(c, bad, h, p))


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
    with concurrent.futures.ThreadPoolExecutor(JOBS) as ex:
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
    environ = {"PATH": str(decoy), "LEAN_PATH": str(decoy), "HOME": str(decoy), "TMPDIR": str(tmp), "LANG": "C.UTF-8"}
    if c.panic is not None:
        environ["LEAN_ABORT_ON_PANIC"] = c.panic
    argv = ["/bin/bash", str(cmd), *map(str, c.args())]
    if c.below_root:
        (c.dir / "root").mkdir(exist_ok=True)
        argv = [sys.executable, "-I", "-B", str(HERE / "rootns.py"), str(c.dir / "root"),
                *(f"{n}={c.dir / n}" for n in c.below_root), "--", *argv]
    if c.swap:
        argv = c.swap.wrap(argv, environ)  # the gate gets the same environment and is again a session leader
    p = subprocess.Popen(argv, cwd=decoy, start_new_session=True,
                         stdin=subprocess.DEVNULL, stdout=subprocess.PIPE, stderr=subprocess.PIPE, env=environ)
    try:
        out, err = p.communicate(timeout=limit)
    except subprocess.TimeoutExpired:
        os.killpg(p.pid, signal.SIGKILL)
        p.communicate()
        return "timeout", "", ""
    return p.returncode, out.decode("utf-8", "replace"), err.decode("utf-8", "replace")


class stranger:
    """With REPLACE_GATE_STRANGER=1 another process reads the file of a swap case all the time (swapcheck.sh)."""

    def __init__(self, c):
        self.target = c.swap.target if c.swap and os.environ.get("REPLACE_GATE_STRANGER") == "1" else None
        self.problem = None

    def __enter__(self):
        if self.target:
            self.p = subprocess.Popen([sys.executable, "-I", "-B", str(HERE / "stranger.py"), str(self.target)],
                                      stdin=subprocess.PIPE, stdout=subprocess.PIPE)
            if self.p.stdout.readline() != b"reading\n":
                self.problem = "the stranger did not start"
        return self

    def __exit__(self, *exc):
        if self.target:
            out = self.p.communicate()[0].split()
            if self.p.returncode or not out or int(out[-1]) < 100:
                self.problem = f"the stranger did not read enough: {out}"


def judge(want_exit, want_code, c, rep, rc, out, err):
    """Returns (got, problem or None). `want_code` may list alternatives as `A|B`."""
    if rc == "timeout":
        return "timeout", "time limit"
    got = f"{rc} {out.split(chr(10), 1)[0][:60]!r}"
    if rc != want_exit:
        return got, "exit code " + (err.strip()[:120] or "")
    if rc == 2:
        return got, None
    if err:
        return got, "output on stderr: " + err.strip()[:120]
    if not out.endswith("\n") or out.count("\n") != 1 or "\r" in out:
        return got, "stdout is not exactly one line with one final newline"
    line = out[:-1]
    if rc == 0:
        if " ".join(line.split()) != f"ACCEPTED {c.fn} {rep[c.k]}":
            return got, "not the one expected ACCEPTED line"
    else:
        m = re.fullmatch(r"REFUSED ([A-Z]+) (.*\S.*)", line)
        if not m:
            return got, "not `REFUSED <CODE> <detail>` with a non-empty detail"
        if m.group(1) not in want_code.split("|"):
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
    only = None
    if len(sys.argv) == 6 and sys.argv[4] == "--only":
        only = re.compile(sys.argv.pop())
        sys.argv.pop()
    if len(sys.argv) != 4:
        print("usage: run.sh <toolchain root> <dir with LeanNative/...> <gate command file> [--only <regex>]",
              file=sys.stderr)
        return 2
    toolchain, src, cmd = sys.argv[1], sys.argv[2], pathlib.Path(sys.argv[3]).resolve()
    limit = float(os.environ.get("REPLACE_GATE_TIMEOUT", "600"))
    rows = expected()
    if any("|" in code for _, code in rows.values()):
        sys.exit("A6.8: a row allows two codes")
    if only and not any(only.fullmatch(n) for n in CASES):
        print(f"run.sh: --only {only.pattern!r} matches no case (the pattern must match a whole case name); "
              "nothing was run", file=sys.stderr)
        return 2
    for name, (code, _, _e) in CASES.items():
        want = (0, "ACCEPTED") if code is None else (2, code) if code == "USAGE" else (1, code)
        if rows.get(name) != want:
            sys.exit(f"expected.tsv and the fixtures disagree on {name}: {rows.get(name)} / {want}")
    if set(rows) != set(CASES):
        sys.exit("rows without a fixture: " + ", ".join(sorted(set(rows) - set(CASES))))
    if only:
        for name in [n for n in CASES if not only.fullmatch(n)]:
            del CASES[name], rows[name]
    runs = max(1, int(os.environ.get("REPLACE_GATE_SWAP_RUNS", "3")))
    root = tempfile.mkdtemp(prefix="replace-gate-")
    print("fixtures in", root, flush=True)
    env = Env(toolchain, src, root)
    built = build_all(env)
    rep, decoy = reprs(env, built), hostile(env)
    bad = errors = 0
    for name, (rc_want, code) in rows.items():
        c, err = built[name]
        error = False
        if err:
            got, problem = "not run", "fixture build failed: " + err[:600]
            error = "cannot be built here" in err
        else:
            for _ in range(runs if c.swap else 1):
                if c.swap:
                    c.swap.arm()
                with stranger(c) as alone:
                    result = run_gate(cmd, c, env, decoy, limit)
                try:
                    fired = c.swap.disarm() if c.swap and result[0] != "timeout" else True
                except CannotWatch as e:
                    got, problem = "not judged", f"cannot tell whose open it was (A7.3): {e}"
                    error = True
                    break
                if c.below_root and result[0] == 97 and result[2].startswith("rootns: cannot"):
                    got, problem, error = "not run", result[2].strip(), True
                    break
                got, problem = judge(rc_want, code, c, rep, *result)
                if c.canary.exists():
                    problem = "the gate ran an initializer"
                if not problem and not fired and c.swap.nth == 1:
                    problem = "the file was never swapped: the gate did not open it, so nothing is shown"
                if not problem:
                    problem = alone.problem
                if problem:
                    break
        bad += problem is not None
        errors += error
        print(f"{'ERROR' if error else 'FAIL ' if problem else 'ok   '} {name:44} want {rc_want} {code:8} got {got}"
              + (f"  [{problem}]" if problem else ""), flush=True)
    for c, _ in built.values():
        c.unlock()
    partial = " (PARTIAL RUN, --only)" if only else ""
    print(f"TOTAL {len(rows)} cases, {len(rows) - bad} passed, {bad} failed{partial}" + (f"; {errors} of the failed are errors of the run" if errors else ""))
    if not bad:
        shutil.rmtree(root)
    return 1 if bad else 0


if __name__ == "__main__":
    sys.exit(main())
