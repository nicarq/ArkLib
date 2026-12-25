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
Options: --from <Module> starts at that module (earlier ones must be built).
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
BUILD = os.path.join(HERE, "build")
STRIPS = os.path.join(HERE, "strips")
PACKAGES = os.environ.get(
    "MATHLIB_PACKAGES",
    "/Users/nicostudio/develop/Nightstream/external/arklib-handoff/ArkLib/.lake/packages")
LEAN = os.environ.get(
    "LEAN_EXE", os.path.expanduser("~/.elan/toolchains/leanprover--lean4---v4.36.0/bin/lean"))

# name, source, declarations dropped by name (they state the sandwich-filter assembly)
# RENAMES: a slice's own declaration whose name an earlier module uses for a different statement
# gets a new name throughout that slice.
RENAMES = {}
MODULES = [
    ("ModelExact", os.path.join(HERE, "ModelExact.lean"), []),
    ("AxSmallTerms", os.path.join(PLAN, "SmallTerms.lean"), ["abortBoundIdeal_of_eleven_rows"]),
    ("AxEarlyRows", os.path.join(PLAN, "EarlyRows.lean"), []),
    ("AxTerminal", os.path.join(PLAN, "Terminal.lean"), []),
    ("AxMaskLawExact", os.path.join(PLAN, "MaskLawExact.lean"), []),
    ("AxL4Attempt", os.path.join(PLAN, "L4Attempt.lean"), []),
    ("AxL5Rows", os.path.join(PLAN, "l5range", "partC.lean"), []),
    ("AxL3Norm", os.path.join(PLAN, "L3Norm.lean"), []),
    ("AxResponseDerivation", os.path.join(PLAN, "ResponseDerivation.lean"), []),
    ("Theorem81", os.path.join(PLAN, "Theorem81.lean"), []),
]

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
    offset = 0
    if index > 0:
        prev = MODULES[index - 1][0]
        if lines[0] == "import Mathlib":
            lines[0] = "import " + prev
        else:
            lines.insert(0, "import " + prev)
            offset = 1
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
    r = subprocess.run([LEAN, "-j2", "-DwarningAsError=true"] + EXTRA + ["-o",
                        os.path.join(BUILD, name + ".olean"), path],
                       env=env, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
    return r.returncode, r.stdout, time.time() - t0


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
    code, out, dt = compile_module(index, text)
    print("== %s: exit %d, %.0f s, %d declarations blanked, source sha256 %s"
          % (name, code, dt, len(strips), hashlib.sha256(read(src).encode()).hexdigest()), flush=True)
    print(out, flush=True)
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


main()
