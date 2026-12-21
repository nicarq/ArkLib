import argparse
import fcntl
import hashlib
import json
import os
import re
import subprocess
import sys
import tempfile
from datetime import UTC, datetime
from pathlib import Path

HERE = Path(__file__).resolve().parent
ROOT = Path(os.environ.get("ARKLIB_ROOT", HERE.parents[2])).resolve()
POOL = HERE / "pool"
MODULES = POOL / "modules"
BUILD = POOL / "build"
INDEX = POOL / "INDEX.tsv"
PIN = "299fcd4a47438b99a7d6848716511c43468ca9672cb3069da86f5aeec6cd772f"
TARGETS = {
    "exception_mass": "count exceptional = 4153344",
    "marked_cap": "count marked ≤ 186253312",
    "few_cap": "count few ≤ 1404928",
    "split_mass": "count PairedLanes.split = 944111616",
    "total_mass": "count (fun _ _ _ _ => true) = 224 ^ 4",
    "bound_4000000": "Goal 4000000",
}
FINAL = {
    "Referee.threshold": "∀ (n : ℕ), Goal n ↔ 2908398 ≤ n",
    "Counter.exact_allowance": (
        "allowance (count exceptional) (count marked) (count few) (count PairedLanes.split) "
        "= (8219454142397 : ℚ) / 2826111456000000"
    ),
    "Referee.response_ceiling": (
        "613231 < Pricing.quote Pricing.response Pricing.quartic ∧ "
        "Pricing.quote Pricing.response Pricing.quartic ≤ 613232"
    ),
    "Referee.direct_ceiling": (
        "3080827 < Pricing.quote Pricing.direct Pricing.quartic ∧ "
        "Pricing.quote Pricing.direct Pricing.quartic ≤ 3080828"
    ),
    "Referee.rounded_input": (
        "Pricing.quote Pricing.response (2908398 / 10^9) ≤ 613232 ∧ "
        "Pricing.quote Pricing.direct (2908398 / 10^9) ≤ 3080828"
    ),
    "Referee.case_average": (
        "(∑ a, ∑ b, ∑ c, ∑ d, Comparison.mass a b c d * "
        "caseRate (exceptional a b c d) (marked a b c d) (few a b c d) "
        "(PairedLanes.split a b c d)) / 224^4 ≤ (2908398 : ℚ) / 10^9"
    ),
    "Pricing.old_quotes": (
        "625403 < Pricing.quote Pricing.response (4 / 1000) ∧ "
        "Pricing.quote Pricing.response (4 / 1000) ≤ 625404 ∧ "
        "3092804 < Pricing.quote Pricing.direct (4 / 1000) ∧ "
        "Pricing.quote Pricing.direct (4 / 1000) ≤ 3092805"
    ),
    "Pricing.response_fees": "Pricing.response = (580798978459636021, 11151249603000)",
    "Pricing.direct_fees": "Pricing.direct = (3048916352939759021, 10972106340000)",
    "ClimbA.few_mass": "count few = 1226560",
    "ClimbB.marked_mass": "count marked = 151623424",
    "Counter.impossible_2908397": "¬ Goal 2908397",
    "ClimbA.bound_2908398": "Goal 2908398",
}
EXACT = {
    **FINAL,
    "exception_alt": "count exceptional = 4153344",
    "few_alt": "count few ≤ 1404928",
    "marked_alt": "count marked ≤ 186253312",
    "FewAlt.union_bound": "count few ≤ 1235968",
    "MarkAlt.marked_union": "count marked ≤ 171114496",
    "weight_sum": "(∑ x, weight x) = 224",
}
BANNED = re.compile(
    r"\b(sorry|sorryAx|admit|axiom|axioms|native_decide|macro|macro_rules|unsafe|"
    r"syntax|elab|elab_rules|run_tac|run_cmd|initialize|implemented_by|extern)\b"
    r"|#(eval|exit|guard_msgs|reduce)\b|[\u00ab\u00bb\x60]"
    r"|\bset_option\b(?![ \t]+(?:maxHeartbeats|maxRecDepth)[ \t]+[1-9][0-9]*\b)"
)


def digest(data):
    return hashlib.sha256(data).hexdigest()


def read_sources(candidate=None, note=None):
    statement = (HERE / "Statement.lean").read_bytes()
    if (
        digest(statement) != PIN
        or (HERE / "Statement.sha256").read_text() != f"{PIN}  Statement.lean\n"
    ):
        raise ValueError("Statement lock mismatch")
    sources = {"Statement": statement}
    notes = {}
    index = INDEX.read_text()
    if index and not index.endswith("\n"):
        raise ValueError("Missing newline after final index entry")
    for line in index.splitlines():
        time, module, expected, text = line.split("\t")
        datetime.strptime(time, "%Y-%m-%dT%H:%M:%SZ")
        if not re.fullmatch(r"Pool\.[A-Z][A-Za-z0-9]*", module) or module in sources:
            raise ValueError(f"Invalid or duplicate module {module}")
        file = MODULES / f"{module[5:]}.lean"
        data = file.read_bytes()
        if file.is_symlink() or digest(data) != expected:
            raise ValueError(f"Unmatched digest for {module}")
        sources[module] = data
        notes[module] = text
    if {p.name for p in MODULES.iterdir()} != {n[5:] + ".lean" for n in notes}:
        raise ValueError("Pool files and index disagree")
    if candidate:
        if not re.fullmatch(r"[A-Z][A-Za-z0-9]*\.lean", candidate.name):
            raise ValueError("Expected an uppercase Lean module filename")
        module = f"Pool.{candidate.stem}"
        if module in sources or (MODULES / candidate.name).exists():
            raise ValueError(f"Duplicate module {module}")
        if not note or not note.isprintable() or not note.strip():
            raise ValueError(
                "Expected a single-line result with a qualified theorem name"
            )
        sources[module] = candidate.read_bytes()
        notes[module] = note.strip()
    for module, data in sources.items():
        source = data.decode()
        token = BANNED.search(source)
        if token:
            raise ValueError(f"{module}: forbidden {token[0]}")
        for dep in re.findall(r"\bimport\s+([^\s]+)", source):
            if not re.fullmatch(
                r"Mathlib(?:\.\w+)*|Statement|Pool\.[A-Z][A-Za-z0-9]*", dep
            ):
                raise ValueError(f"{module}: forbidden import {dep}")
    return sources, notes


def environment(directory):
    toolchain = (
        (ROOT / "lean-toolchain")
        .read_text()
        .strip()
        .replace("/", "--")
        .replace(":", "---")
    )
    binary = Path.home() / ".elan/toolchains" / toolchain / "bin"
    libs = sorted((ROOT / ".lake/packages").glob("*/.lake/build/lib/lean"))
    return dict(
        os.environ,
        PATH=f"{binary}:{os.environ['PATH']}",
        LEAN_PATH=os.pathsep.join(map(str, [directory, *libs])),
    )


def claims(names):
    typed = {k: v for k, v in (TARGETS | EXACT).items() if k in names}
    for name in names:
        if not re.fullmatch(r"[A-Za-z0-9_]+(?:\.[A-Za-z0-9_]+)*", name):
            continue
        leaf = name.rsplit(".", 1)[-1]
        if m := re.fullmatch(r"(bound|impossible)_(0|[1-9][0-9]*)", leaf):
            typed[name] = ("¬ " if m[1] == "impossible" else "") + "Goal " + m[2]
        if leaf == "marked_mass":
            typed[name] = FINAL["ClimbB.marked_mass"]
        if leaf == "few_mass":
            typed[name] = FINAL["ClimbA.few_mass"]
    return typed


def check_headers(typed):
    lines = [
        """open Lean PairedLanes

run_cmd do
  let header := (← getEnv).header
  let mut owners : NameMap Name := {}
  let mut checked := 0
  for (mod, data) in header.moduleNames.zip header.moduleData do
    if mod == `Statement || (`Pool).isPrefixOf mod then
      for imp in data.imports do
        unless imp.module == `Init || imp.module == `Statement || (`Pool).isPrefixOf imp.module ||
            (`Mathlib).isPrefixOf imp.module do
          throwError "forbidden import {imp.module} in {mod}"
      for n in data.constNames do
        let found ← collectAxioms n
        for ax in found do
          unless #[``propext, ``Quot.sound, ``Classical.choice].contains ax do
            throwError "unexpected dependency {ax} in {n}"
        checked := checked + 1
        if n.isInternalDetail || n.hasMacroScopes then continue
        if let some other := owners.find? n then
          throwError "{n} already declared in {other}, repeated in {mod}"
        owners := owners.insert n mod
  IO.println s!"Axiom closures checked {checked}"
"""
    ]
    for i, (name, goal) in enumerate(sorted(typed.items())):
        full = f"PairedLanes.{name}"
        lines.extend(
            [
                f"private def wanted{i} : Prop := {goal}",
                "run_cmd do",
                f'  let .thmInfo t ← getConstInfo `{full} | throwError "expected theorem {full}"',
                f'  let .defnInfo p ← getConstInfo ``wanted{i} | throwError "no expected type"',
                f'  unless t.type == p.value do throwError "wrong type for {full}"',
                f"#check @{full}",
                f"#print axioms {full}",
            ]
        )
    return "\n".join(lines) + "\n"


def object_file(folder, name):
    return folder / (name.replace(".", "/") + ".olean")


def build_key(folder, sources):
    key = hashlib.sha256()
    for name in ("lean-toolchain", "lake-manifest.json"):
        key.update((ROOT / name).read_bytes())
    for name, data in sources.items():
        key.update(name.encode())
        key.update(hashlib.sha256(data).digest())
        key.update(hashlib.sha256(object_file(folder, name).read_bytes()).digest())
    return key.hexdigest()


def reuse(directory, sources):
    try:
        if (BUILD / "key").read_text() != build_key(BUILD, sources):
            return False
    except FileNotFoundError:
        return False
    for name in sources:
        os.link(object_file(BUILD, name), object_file(directory, name))
    return True


def build(directory, sources, notes, submitting=False, kernel=False):
    env = environment(directory)

    def run(*cmd):
        result = subprocess.run(
            cmd,
            cwd=directory,
            env=env,
            text=True,
            check=False,
            stdout=subprocess.PIPE,
            stderr=subprocess.STDOUT,
        )
        if result.returncode:
            raise ValueError(
                result.stdout or f"Failed with exit {result.returncode}: {cmd[0]}"
            )
        return result.stdout

    def lean(*args):
        return run(
            "lean", "-j2", "-DautoImplicit=false", "-DwarningAsError=true", *args
        )

    print(run("lean", "--version").strip())
    (directory / "Pool").mkdir()
    remaining = sources
    if submitting:
        last = next(reversed(sources))
        if reuse(directory, {n: d for n, d in sources.items() if n != last}):
            remaining = {last: sources[last]}
    for name, data in remaining.items():
        filename = name.replace(".", "/")
        (directory / f"{filename}.lean").write_bytes(data)
        lean("-o", f"{filename}.olean", f"{filename}.lean")
    sweep = ROOT / ".lake/build/bin/axiomsweep"
    roots = [part for name in sources for part in ("--root", name)]
    output = run(sweep, "--check", "--out", "sweep.json", *roots)
    declarations = json.loads((directory / "sweep.json").read_text())["declarations"]
    exports = {name: [] for name in sources}
    names = set()
    for d in declarations:
        if d["kind"] == "theorem":
            name = d["name"].removeprefix("PairedLanes.")
            exports[d["module"]].append(d["name"])
            if d["name"] == f"PairedLanes.{name}":
                names.add(name)
    typed = claims(names)
    imports = "".join(f"import {name}\n" for name in sources)
    (directory / "Referee.lean").write_text(
        "import Lean\n" + imports + check_headers(typed)
    )
    print(lean("Referee.lean"), end="")
    print(output.splitlines()[0])
    pending = sorted(TARGETS.keys() - typed.keys())
    for module, note in notes.items():
        words = {w.rstrip(".") for w in re.findall(r"[\w'.]+", note)}
        if not any(n in words for n in exports[module]):
            raise ValueError(
                f"{module}: note must name a proved theorem from {exports[module]}"
            )
    if kernel:
        (directory / "Aggregate.lean").write_text(imports)
        lean("-o", "Aggregate.olean", "Aggregate.lean")
        env["LEAN_NUM_THREADS"] = "2"
        print(
            "Replaying aggregate and dependencies in an empty environment", flush=True
        )
        run("leanchecker", "--fresh", "Aggregate")
        print("Kernel replay passed")
    print("Exact theorem types checked", len(typed))
    leaves = {name.rsplit(".", 1)[-1] for name in typed}
    bounds = [int(n[6:]) for n in leaves if re.fullmatch(r"bound_[0-9]+", n)]
    print("Open:", ", ".join(pending) or "none")
    print("Best bound (ppb):", min(bounds) if bounds else "unproved")
    return pending, bounds, typed


def publish(work, sources, notes, submitting):
    cache = work / "build"
    (cache / "Pool").mkdir(parents=True)
    for name in sources:
        src = object_file(work, name)
        src.chmod(0o444)
        os.link(src, object_file(cache, name))
    (cache / "key").write_text(build_key(cache, sources))
    previous = work / "previous"
    if submitting:
        name = next(reversed(sources))
        stamp = datetime.now(UTC).strftime("%Y-%m-%dT%H:%M:%SZ")
        row = f"{stamp}\t{name}\t{digest(sources[name])}\t{notes[name]}\n"
        next_index = work / "INDEX.tsv"
        next_index.write_text(INDEX.read_text() + row)
        source = work / "candidate.lean"
        source.write_bytes(sources[name])
        source.chmod(0o444)
        target = MODULES / (name[5:] + ".lean")
        os.link(source, target)
    try:
        if BUILD.exists():
            BUILD.rename(previous)
        cache.rename(BUILD)
        if submitting:
            next_index.replace(INDEX)
    except BaseException:
        if submitting:
            target.unlink()
        if not cache.exists():
            BUILD.rename(cache)
        if previous.exists():
            previous.rename(BUILD)
        raise
    if submitting:
        print("ACCEPTED", name)
    else:
        for path in MODULES.glob("*.lean"):
            path.chmod(0o444)


def verify(
    candidate=None, note=None, partial=False, optimal=False, prepare=False, kernel=False
):
    with (HERE / "Statement.sha256").open("rb") as lock:
        fcntl.flock(lock, fcntl.LOCK_EX if candidate or prepare else fcntl.LOCK_SH)
        sources, notes = read_sources(candidate, note)
        with tempfile.TemporaryDirectory(
            dir=HERE if candidate or prepare else None
        ) as temp:
            work = Path(temp)
            pending, bounds, typed = build(
                work, sources, notes, candidate is not None, kernel
            )
            if not candidate and not partial and pending:
                raise ValueError("Incomplete pool")
            if optimal:
                missing = FINAL.keys() - typed.keys()
                if missing:
                    raise ValueError(f"Missing final theorems: {sorted(missing)}")
                if not bounds or min(bounds) != 2908398:
                    raise ValueError("Missing sharp bound")
            if candidate or prepare:
                publish(work, sources, notes, candidate is not None)


def main(submit=False):
    parser = argparse.ArgumentParser()
    if submit:
        parser.add_argument("candidate", type=Path)
        parser.add_argument("note")
    else:
        parser.add_argument("--partial", action="store_true")
        parser.add_argument("--optimal", action="store_true")
        parser.add_argument("--kernel", action="store_true")
        parser.add_argument("--prepare", action="store_true")
    try:
        verify(**vars(parser.parse_args()))
    except (ValueError, OSError) as e:
        sys.exit(f"REJECT {e}")


if __name__ == "__main__":
    main()
