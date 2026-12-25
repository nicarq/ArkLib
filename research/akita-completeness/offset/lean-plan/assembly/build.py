"""Compiles the slices as Lean modules on top of ModelExact.lean, each importing the one before.

A slice file restates the model and other slices' text. Here every declaration whose name an
earlier module already declares is blanked out (the line count is kept), so each slice's own proofs
are checked against the single copy of the model in ModelExact.lean. The blanked ranges are
recorded in strips/<Module>.json.

  python3 -I build.py discover   find the ranges to blank (compiles, reads Lean's
                                 "has already been declared" errors, repeats until none is left)
  python3 -I build.py check      compile every module with the recorded ranges; any error fails
  python3 -I build.py report     say, for each blanked declaration, whether an earlier module has
                                 a declaration of that name with the same text
Options: --from <Module> starts at that module (earlier ones must be built); --to <Module> stops
after that module; --incremental (check only) reuses a compiled module when its rendered text, the
Lean version and the keys of its imports are unchanged, and replays its saved output.

The two expensive modules, AxPi3Rows and AxL5RangeAB, import only Mathlib, so no edit elsewhere
changes their key. Their declarations live in `namespace Pi3` and `namespace L5Range`.
"""
import hashlib
import json
import os
import re
import subprocess
import sys
import time

HERE = os.path.dirname(os.path.abspath(__file__))
PLAN = os.path.dirname(HERE)
BUILD = os.environ.get("AX_BUILD", os.path.join(HERE, "build"))
STRIPS = os.path.join(HERE, "strips")
PACKAGES = os.environ.get(
    "MATHLIB_PACKAGES",
    "/Users/nicostudio/develop/Nightstream/external/arklib-handoff/ArkLib/.lake/packages")
LEAN = os.environ.get(
    "LEAN_EXE", os.path.expanduser("~/.elan/toolchains/leanprover--lean4---v4.36.0/bin/lean"))

# name, source, declarations dropped by name (they state the sandwich-filter assembly)
# RENAMES: a name that an earlier module also declares in a namespace that takes priority is
# replaced throughout that slice. L5Link opens `L5Range` inside `AkitaOffset.C1` and means
# `L5Range.sg`; `AkitaOffset.C1.sg` of L4Attempt would be picked instead.
RENAMES = {"AxL5Link": {"sg": "L5Range.sg"}}
# QUALIFY: (source line, name, qualified name). On that line the name is ambiguous in the chain
# because an earlier module declares it in `AkitaOffset.C1` too; the slice alone can only mean
# the qualified one. `C1.card_colexSet` has the same statement; `C1.topE` is L3Norm's.
QUALIFY = {"AxL3Row": [(7932, "card_colexSet", "ColexLaw.card_colexSet"),
                       (7933, "topE", "TopRows.topE")]}
# IMPORTS: the modules a module imports; a module not listed imports the one before it.
IMPORTS = {
    "ModelExact": [],
    "AxL5RangeAB": [],
    "AxL5Rows": ["AxL4Attempt", "AxL5RangeAB"],
    "AxL3Norm": ["AxL5Rows"],
    "AxPi3Rows": [],
    "AxL3Row": ["AxL5Link", "AxPi3Rows"],
}
# HEAD: only the lines up to the first line with this text are compiled, with the later
# `#print axioms` lines that start with the given prefix.
HEAD = {"AxL5RangeAB": ("end L5Range", "#print axioms L5Range.")}
MODULES = [
    ("ModelExact", os.path.join(HERE, "ModelExact.lean"), []),
    ("AxSmallTerms", os.path.join(PLAN, "SmallTerms.lean"), ["abortBoundIdeal_of_eleven_rows"]),
    ("AxEarlyRows", os.path.join(PLAN, "EarlyRows.lean"), []),
    ("AxTerminal", os.path.join(PLAN, "Terminal.lean"), []),
    ("AxMaskLawExact", os.path.join(PLAN, "MaskLawExact.lean"), []),
    ("AxL4Attempt", os.path.join(PLAN, "L4Attempt.lean"), []),
    ("AxL5RangeAB", os.path.join(PLAN, "L5Range.lean"), []),
    ("AxL5Rows", os.path.join(PLAN, "l5range", "partC.lean"), []),
    ("AxL3Norm", os.path.join(PLAN, "L3Norm.lean"), []),
    ("AxL5Link", os.path.join(PLAN, "L5Link.lean"), []),
    ("AxPi3Rows", os.path.join(PLAN, "Pi3Rows.lean"), []),
    ("AxL3Row", os.path.join(PLAN, "L3Row.lean"), []),
    ("AxResponseDerivation", os.path.join(PLAN, "ResponseDerivation.lean"), []),
    ("Theorem81", os.path.join(PLAN, "Theorem81.lean"), []),
]
NAMES = [m[0] for m in MODULES]


def imports_of(index):
    name = NAMES[index]
    if name in IMPORTS:
        return IMPORTS[name]
    return [NAMES[index - 1]]


def l5range_tail_is_restated(lines, cut):
    """The lines of L5Range.lean after `end L5Range` are MaskLawExact.lean's body, partC.lean and
    partZ.lean, as l5range/build.sh writes them."""
    mask = read(os.path.join(PLAN, "MaskLawExact.lean")).split("\n")
    first_print = next(i for i, l in enumerate(mask) if l.startswith("#print axioms"))
    tail = ("\n/-! # Restated: `MaskLawExact.lean` -/\n" + "\n".join(mask[1:first_print]) + "\n"
            + read(os.path.join(PLAN, "l5range", "partC.lean"))
            + read(os.path.join(PLAN, "l5range", "partZ.lean")))
    return "\n".join(lines[cut + 1:]) == tail

MOD = r"(?:(?:private|protected|noncomputable|unsafe|partial|nonrec)\s+)*"
DECL = re.compile(r"^(?:@\[[^\]]*\]\s*)?" + MOD
                  + r"(theorem|lemma|def|abbrev|structure|inductive|instance|class|opaque)\b")
COMMAND = re.compile(
    r"^(?:/-|--|@\[|#|theorem\b|lemma\b|def\b|abbrev\b|structure\b|inductive\b|instance\b|"
    r"class\b|opaque\b|example\b|private\b|protected\b|noncomputable\b|omit\b|set_option\b|"
    r"open\b|variable\b|section\b|namespace\b|end\b|attribute\b|local\b|scoped\b|notation\b|"
    r"macro\b|syntax\b|universe\b|include\b|export\b|mutual\b|deriving\b|elab\b|infix|prefix\b|"
    r"postfix\b)")
PREFIX_LINE = re.compile(r"^(?:@\[[^\]]*\]|(?:omit|include|set_option|open)\b.*\bin)\s*$")
EXTRA = []
DUP = re.compile(r"^(.*?):(\d+):(\d+): error: .*has already been declared", re.M)


def read(path):
    with open(path, encoding="utf-8") as f:
        return f.read()


def block_of(lines, idx):
    """The 0-based half-open line range of the declaration that contains line `idx`."""
    start = idx
    while start > 0 and not DECL.match(lines[start]):
        start -= 1
    decl = start
    while start > 0:
        above = lines[start - 1]
        if PREFIX_LINE.match(above):
            start -= 1
        elif above.rstrip().endswith("-/"):
            top = start - 1
            while top > 0 and not lines[top].startswith("/-"):
                top -= 1
            if not lines[top].startswith("/--"):
                break
            start = top
        else:
            break
    end = decl + 1
    while end < len(lines) and not (lines[end][:1] not in ("", " ", "\t") and COMMAND.match(lines[end])):
        end += 1
    while end > decl + 1 and lines[end - 1].strip() == "":
        end -= 1
    return start, decl, end


def decl_name(line):
    m = re.match(r"^(?:@\[[^\]]*\]\s*)?" + MOD + r"\w+\s+(\S+)", line)
    return m.group(1) if m else "?"


def strip_path(name):
    return os.path.join(STRIPS, name + ".json")


def load_strips(name):
    return json.load(open(strip_path(name))) if os.path.exists(strip_path(name)) else []


def render(index, strips):
    name, src, drops = MODULES[index]
    source = read(src)
    for a, b in RENAMES.get(name, {}).items():
        source, n = re.subn(r"(?<![\w'])%s(?![\w'])" % re.escape(a), b, source)
        if n == 0:
            sys.exit("%s: rename %s matches nothing" % (name, a))
    lines = source.split("\n")
    for n, short, full in QUALIFY.get(name, []):
        lines[n - 1], count = re.subn(r"(?<![\w'.])%s(?![\w'])" % re.escape(short), full, lines[n - 1])
        if count != 1:
            sys.exit("%s: line %d does not use %s once" % (name, n, short))
    offset = 0
    if name in HEAD:
        last, keep = HEAD[name]
        cut = lines.index(last)
        if not l5range_tail_is_restated(lines, cut):
            sys.exit("%s: the lines after `%s` are not the restated sources" % (name, last))
        lines = lines[:cut + 1] + [l if l.startswith(keep) else "" for l in lines[cut + 1:]]
    imports = " ".join("import " + m for m in imports_of(index))
    if imports:
        if lines[0] == "import Mathlib":
            lines[0] = imports
        else:
            lines.insert(0, imports)
            offset = 1
    elif lines[0] != "import Mathlib":
        sys.exit("%s: a module without imports must start with `import Mathlib`" % name)
    for s in strips:
        for i in range(s["start"] - 1 + offset, s["end"] + offset):
            lines[i] = ""
    for d in drops:
        hits = [i for i, l in enumerate(lines) if DECL.match(l) and decl_name(l) == d]
        if len(hits) != 1:
            sys.exit("%s: drop %s matches %d declarations" % (name, d, len(hits)))
        a, _, b = block_of(lines, hits[0])
        for i in range(a, b):
            lines[i] = ""
        lines = ["" if re.match(r"^#print axioms \S*\.%s$" % re.escape(d), l) else l for l in lines]
    return "\n".join(lines), offset


def compile_module(index, text):
    name = MODULES[index][0]
    os.makedirs(BUILD, exist_ok=True)
    path = os.path.join(BUILD, name + ".lean")
    with open(path, "w", encoding="utf-8") as f:
        f.write(text)
    lean_path = [BUILD, os.path.join(PACKAGES, "mathlib/.lake/build/lib/lean")]
    for d in sorted(os.listdir(PACKAGES)):
        p = os.path.join(PACKAGES, d, ".lake/build/lib/lean")
        if os.path.isdir(p) and p not in lean_path:
            lean_path.append(p)
    env = dict(os.environ, LEAN_PATH=":".join(lean_path))
    t0 = time.time()
    r = subprocess.run(["/usr/bin/time", "-l", LEAN, "-j2", "-DwarningAsError=true"] + EXTRA
                       + ["-o", os.path.join(BUILD, name + ".olean"), path],
                       env=env, stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True)
    m = re.search(r"^\s*(\d+)\s+maximum resident set size", r.stderr, re.M)
    PEAK[name] = int(m.group(1)) if m else 0
    err = re.split(r"^\s+[\d.]+ real\s", r.stderr, maxsplit=1, flags=re.M)[0]
    return r.returncode, r.stdout + err, time.time() - t0


PEAK = {}
KEYS = {}


def module_key(index, text):
    """What a compiled module depends on: its text, the Lean binary and its imports' keys."""
    name = NAMES[index]
    if "version" not in KEYS:
        KEYS["version"] = subprocess.run([LEAN, "--version"], stdout=subprocess.PIPE,
                                         text=True).stdout.strip()
    h = hashlib.sha256((KEYS["version"] + "\n" + PACKAGES + "\n" + text).encode())
    for m in imports_of(index):
        if m not in KEYS:
            path = os.path.join(BUILD, m + ".key")
            if not os.path.exists(path):
                sys.exit("%s: import %s is not built" % (name, m))
            KEYS[m] = read(path).split("\n")[0]
        h.update(KEYS[m].encode())
    KEYS[name] = h.hexdigest()
    return KEYS[name]


def discover(index):
    name, src, _ = MODULES[index]
    strips = load_strips(name)
    src_lines = read(src).split("\n")
    while True:
        text, offset = render(index, strips)
        code, out, dt = compile_module(index, text)
        lines = text.split("\n")
        new = []
        for m in DUP.finditer(out):
            a, d, b = block_of(lines, int(m.group(2)) - 1)
            rng = {"start": a + 1 - offset, "end": b - offset, "name": decl_name(lines[d])}
            if rng not in new:
                new.append(rng)
        print("%s: exit %d, %.0f s, %d new duplicates, %d blanked so far"
              % (name, code, dt, len(new), len(strips)), flush=True)
        if not new:
            return code, out
        strips = sorted(strips + new, key=lambda s: s["start"])
        for s in strips:
            s["sha256"] = hashlib.sha256(
                "\n".join(src_lines[s["start"] - 1:s["end"]]).encode()).hexdigest()[:16]
        os.makedirs(STRIPS, exist_ok=True)
        with open(strip_path(name), "w") as f:
            json.dump(strips, f, indent=0)


def check(index):
    name, src, _ = MODULES[index]
    strips = load_strips(name)
    src_lines = read(src).split("\n")
    for s in strips:
        h = hashlib.sha256("\n".join(src_lines[s["start"] - 1:s["end"]]).encode()).hexdigest()[:16]
        if h != s["sha256"]:
            sys.exit("%s: the source changed under blanked range %d-%d (%s); rerun discover"
                     % (name, s["start"], s["end"], s["name"]))
    text, _ = render(index, strips)
    key = module_key(index, text)
    key_path = os.path.join(BUILD, name + ".key")
    out_path = os.path.join(BUILD, name + ".out")
    sha = hashlib.sha256(read(src).encode()).hexdigest()
    if (INCREMENTAL and os.path.exists(key_path) and os.path.exists(out_path)
            and os.path.exists(os.path.join(BUILD, name + ".olean"))):
        saved = read(key_path).split("\n")
        if saved[0] == key:
            print("== %s: reused, compiled earlier in %s s, peak %s MiB, %d declarations blanked, "
                  "source sha256 %s" % (name, saved[1], saved[2], len(strips), sha), flush=True)
            out = read(out_path)
            print(out, flush=True)
            return 0, out
    if os.path.exists(key_path):
        os.remove(key_path)
    code, out, dt = compile_module(index, text)
    print("== %s: exit %d, %.0f s, peak %d MiB, %d declarations blanked, source sha256 %s"
          % (name, code, dt, PEAK[name] >> 20, len(strips), sha), flush=True)
    print(out, flush=True)
    if code == 0:
        with open(out_path, "w", encoding="utf-8") as f:
            f.write(out)
        with open(key_path, "w") as f:
            f.write("%s\n%.0f\n%d\n" % (key, dt, PEAK[name] >> 20))
    return code, out


def norm(lines, decl, end):
    return " ".join(" ".join(lines[decl:end]).split())


def report():
    seen = {}
    for index, (name, src, _) in enumerate(MODULES):
        strips = load_strips(name)
        text, offset = render(index, strips)
        src_lines = read(src).split("\n")
        same, differ = 0, []
        for s in strips:
            i = next(j for j in range(s["start"] - 1, s["end"]) if DECL.match(src_lines[j]))
            body = norm(src_lines, i, s["end"])
            if body in seen.get(s["name"], ()):
                same += 1
            else:
                differ.append(s["name"])
        print("%s: %d blanked, %d with the text of an earlier declaration of that name, "
              "%d without: %s" % (name, len(strips), same, len(differ), " ".join(differ)))
        lines = text.split("\n")
        for i, l in enumerate(lines):
            if DECL.match(l):
                _, d, e = block_of(lines, i)
                seen.setdefault(decl_name(l), set()).add(norm(lines, d, e))


INCREMENTAL = "--incremental" in sys.argv


def main():
    mode = sys.argv[1]
    if mode == "discover":
        EXTRA.append("-DmaxErrors=1000000")
    if mode == "report":
        report()
        return
    first = 0
    if "--from" in sys.argv:
        first = [m[0] for m in MODULES].index(sys.argv[sys.argv.index("--from") + 1])
    last = len(MODULES)
    if "--to" in sys.argv:
        last = [m[0] for m in MODULES].index(sys.argv[sys.argv.index("--to") + 1]) + 1
    for index in range(first, last):
        code, out = (discover if mode == "discover" else check)(index)
        if code != 0:
            if mode == "discover":
                print(out)
            sys.exit("%s failed" % MODULES[index][0])
    if mode == "check" and PEAK:
        top = max(PEAK, key=PEAK.get)
        print("peak memory of the modules compiled in this run: %d MiB (%s)"
              % (PEAK[top] >> 20, top), flush=True)


main()
