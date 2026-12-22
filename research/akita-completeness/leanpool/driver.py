import argparse
import fcntl
import hashlib
import json
import os
import re
import subprocess
import sys
import tempfile
from dataclasses import dataclass, field
from datetime import UTC, datetime
from pathlib import Path

from . import catalog
from .catalog import digest

BANNED = re.compile(
    r"\b(sorry|sorryAx|admit|axiom|axioms|native_decide|macro|macro_rules|unsafe|"
    r"syntax|elab|elab_rules|run_tac|run_cmd|initialize|implemented_by|extern)\b"
    r"|#(eval|exit|guard_msgs|reduce)\b|[\u00ab\u00bb\x60]"
    r"|\bset_option\b(?![ \t]+(?:maxHeartbeats|maxRecDepth)[ \t]+[1-9][0-9]*\b)"
)


@dataclass
class Judge:
    here: Path
    namespace: str
    pin: str
    targets: dict[str, str]
    final: dict[str, str]
    metric: str
    optimum: int | None = None
    exact: dict[str, str] = field(default_factory=dict)
    aliases: dict[str, str] = field(default_factory=dict)

    def __post_init__(self):
        self.root = Path(os.environ.get("ARKLIB_ROOT", self.here.parents[2])).resolve()
        self.pool = self.here / "pool"
        self.modules = self.pool / "modules"
        self.index = self.pool / "INDEX.tsv"
        self.build_dir = self.pool / "build"

    def read_sources(self, candidate=None, note=None):
        statement = (self.here / "Statement.lean").read_bytes()
        if (
            digest(statement) != self.pin
            or (self.here / "Statement.sha256").read_text()
            != f"{self.pin}  Statement.lean\n"
        ):
            raise ValueError("Statement lock mismatch")
        sources = {"Statement": statement}
        notes = {}
        index = self.index.read_text()
        if index and not index.endswith("\n"):
            raise ValueError("Missing newline after final index entry")
        for line in index.splitlines():
            time, module, expected, text = line.split("\t")
            datetime.strptime(time, "%Y-%m-%dT%H:%M:%SZ")
            if (
                not re.fullmatch(r"Pool\.[A-Z][A-Za-z0-9]*", module)
                or module in sources
            ):
                raise ValueError(f"Invalid or duplicate module {module}")
            file = self.modules / f"{module[5:]}.lean"
            data = file.read_bytes()
            if file.is_symlink() or digest(data) != expected:
                raise ValueError(f"Unmatched digest for {module}")
            sources[module] = data
            notes[module] = text
        if {p.name for p in self.modules.iterdir()} != {n[5:] + ".lean" for n in notes}:
            raise ValueError("Pool files and index disagree")
        if candidate:
            if not re.fullmatch(r"[A-Z][A-Za-z0-9]*\.lean", candidate.name):
                raise ValueError("Expected an uppercase Lean module filename")
            module = f"Pool.{candidate.stem}"
            if module in sources or (self.modules / candidate.name).exists():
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

    def environment(self, directory):
        toolchain = (
            (self.root / "lean-toolchain")
            .read_text()
            .strip()
            .replace("/", "--")
            .replace(":", "---")
        )
        binary = Path.home() / ".elan/toolchains" / toolchain / "bin"
        libs = sorted((self.root / ".lake/packages").glob("*/.lake/build/lib/lean"))
        return dict(
            os.environ,
            PATH=f"{binary}:{os.environ['PATH']}",
            LEAN_PATH=os.pathsep.join(map(str, [directory, *libs])),
        )

    def claims(self, names):
        typed = {
            k: v
            for k, v in (self.targets | self.exact | self.final).items()
            if k in names
        }
        for name in names:
            leaf = name.rsplit(".", 1)[-1]
            if m := re.fullmatch(r"(bound|impossible)_(0|[1-9][0-9]*)", leaf):
                typed[name] = ("¬ " if m[1] == "impossible" else "") + "Goal " + m[2]
            if leaf in self.aliases:
                typed[name] = self.aliases[leaf]
        for name in typed:
            if not re.fullmatch(r"[A-Za-z0-9_']+(?:\.[A-Za-z0-9_']+)*", name):
                raise ValueError(f"Unsupported name for checked theorem {name}")
        return typed

    def check_headers(self, typed):
        inspect = Path(__file__).with_name("Inspect.lean").read_text()
        lines = [inspect, f"open {self.namespace}"]
        for i, (name, goal) in enumerate(sorted(typed.items())):
            full = f"{self.namespace}.{name}"
            lines.extend(
                [
                    f"private theorem wanted{i} : {goal} := @{full}",
                    "run_cmd do",
                    f'  let .thmInfo t ← getConstInfo `{full} | throwError "expected theorem {full}"',
                    f'  let .thmInfo p ← getConstInfo ``wanted{i} | throwError "no expected type"',
                    f'  unless t.type == p.type do throwError "wrong type for {full}"',
                    f"#check @{full}",
                    f"#print axioms {full}",
                ]
            )
        return "\n".join(lines) + "\n"

    def object_file(self, folder, name):
        return folder / (name.replace(".", "/") + ".olean")

    def build_key(self, folder, sources):
        key = hashlib.sha256(Path(__file__).read_bytes())
        for name in ("lean-toolchain", "lake-manifest.json"):
            key.update((self.root / name).read_bytes())
        for name, data in sources.items():
            key.update(name.encode())
            key.update(hashlib.sha256(data).digest())
            key.update(
                hashlib.sha256(self.object_file(folder, name).read_bytes()).digest()
            )
        return key.hexdigest()

    def reuse(self, directory, sources):
        try:
            if (self.build_dir / "key").read_text() != self.build_key(
                self.build_dir, sources
            ):
                return False
        except FileNotFoundError:
            return False
        for name in sources:
            os.link(
                self.object_file(self.build_dir, name),
                self.object_file(directory, name),
            )
        return True

    def build(self, directory, sources, notes, submitting=False, kernel=False):
        env = self.environment(directory)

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
            output = run(
                "lean", "-j2", "-DautoImplicit=false", "-DwarningAsError=true", *args
            )
            if re.search(r"(?m)^(?:.*?:\d+:\d+:\s*)?warning:", output):
                raise ValueError(f"Lean warning in {args[-1]}\n{output}")
            return output

        print(run("lean", "--version").strip())
        (directory / "Pool").mkdir()
        remaining = sources
        if submitting:
            last = next(reversed(sources))
            if self.reuse(directory, {n: d for n, d in sources.items() if n != last}):
                remaining = {last: sources[last]}
        for name, data in remaining.items():
            filename = name.replace(".", "/")
            (directory / f"{filename}.lean").write_bytes(data)
            lean("-o", f"{filename}.olean", f"{filename}.lean")
        sweep = self.root / ".lake/build/bin/axiomsweep"
        roots = [part for name in sources for part in ("--root", name)]
        output = run(sweep, "--check", "--out", "sweep.json", *roots)
        declarations = json.loads((directory / "sweep.json").read_text())[
            "declarations"
        ]
        exports = {name: [] for name in sources}
        names = set()
        for d in declarations:
            if d["kind"] == "theorem":
                name = d["name"].removeprefix(self.namespace + ".")
                exports[d["module"]].append(d["name"])
                if d["name"] == f"{self.namespace}.{name}":
                    names.add(name)
        typed = self.claims(names)
        imports = "".join(f"import {name}\n" for name in sources)
        (directory / "Referee.lean").write_text(
            "import Lean\n" + imports + self.check_headers(typed)
        )
        print(lean("Referee.lean"), end="")
        index = catalog.extract(directory, declarations, sources, notes)
        (directory / "THEOREMS.jsonl").write_text(index)
        print(output.splitlines()[0])
        pending = sorted(self.targets.keys() - typed.keys())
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
                "Replaying aggregate and dependencies in an empty environment",
                flush=True,
            )
            run("leanchecker", "--fresh", "Aggregate")
            print("Kernel replay passed")
        print("Exact theorem types checked", len(typed))
        leaves = {name.rsplit(".", 1)[-1] for name in typed}
        bounds = [int(n[6:]) for n in leaves if re.fullmatch(r"bound_[0-9]+", n)]
        print("Open:", ", ".join(pending) or "none")
        print(self.metric, min(bounds) if bounds else "unproved")
        return pending, bounds, typed

    def publish(self, work, sources, notes, submitting):
        cache = work / "build"
        (cache / "Pool").mkdir(parents=True)
        for name in sources:
            src = self.object_file(work, name)
            src.chmod(0o444)
            os.link(src, self.object_file(cache, name))
        (cache / "key").write_text(self.build_key(cache, sources))
        previous = work / "previous"
        if submitting:
            name = next(reversed(sources))
            stamp = datetime.now(UTC).strftime("%Y-%m-%dT%H:%M:%SZ")
            row = f"{stamp}\t{name}\t{digest(sources[name])}\t{notes[name]}\n"
            next_index = work / "INDEX.tsv"
            next_index.write_text(self.index.read_text() + row)
            source = work / "candidate.lean"
            source.write_bytes(sources[name])
            source.chmod(0o444)
            target = self.modules / (name[5:] + ".lean")
            os.link(source, target)
        old_terms = work / "prior.jsonl"
        terms = self.pool / "THEOREMS.jsonl"
        swapped = False
        try:
            if terms.exists():
                os.link(terms, old_terms)
            if self.build_dir.exists():
                self.build_dir.rename(previous)
            cache.rename(self.build_dir)
            (work / "THEOREMS.jsonl").replace(terms)
            swapped = True
            if submitting:
                next_index.replace(self.index)
        except BaseException:
            if swapped:
                if old_terms.exists():
                    old_terms.replace(terms)
                else:
                    terms.unlink()
            if submitting:
                target.unlink()
            if not cache.exists():
                self.build_dir.rename(cache)
            if previous.exists():
                previous.rename(self.build_dir)
            raise
        if submitting:
            print("ACCEPTED", name)
        else:
            for path in self.modules.glob("*.lean"):
                path.chmod(0o444)

    def verify(
        self,
        candidate=None,
        note=None,
        partial=False,
        optimal=False,
        prepare=False,
        kernel=False,
    ):
        with (self.here / "Statement.sha256").open("rb") as lock:
            fcntl.flock(lock, fcntl.LOCK_EX if candidate or prepare else fcntl.LOCK_SH)
            sources, notes = self.read_sources(candidate, note)
            with tempfile.TemporaryDirectory(
                dir=self.here if candidate or prepare else None
            ) as temp:
                work = Path(temp)
                pending, bounds, typed = self.build(
                    work, sources, notes, candidate is not None, kernel
                )
                if not candidate and not partial and pending:
                    raise ValueError("Incomplete pool")
                if optimal:
                    missing = self.final.keys() - typed.keys()
                    if missing:
                        raise ValueError(f"Missing final theorems: {sorted(missing)}")
                    if (
                        self.optimum is None
                        or not bounds
                        or min(bounds) != self.optimum
                    ):
                        raise ValueError("Missing sharp bound")
                if candidate or prepare:
                    self.publish(work, sources, notes, candidate is not None)
                elif (not partial or (self.pool / "THEOREMS.jsonl").exists()) and (
                    work / "THEOREMS.jsonl"
                ).read_bytes() != (self.pool / "THEOREMS.jsonl").read_bytes():
                    raise ValueError("Stored theorem index disagrees with clean build")

    def search(self, argv):
        with (self.here / "Statement.sha256").open("rb") as lock:
            fcntl.flock(lock, fcntl.LOCK_SH)
            sources, notes = self.read_sources()
            items = catalog.read(self.pool / "THEOREMS.jsonl", sources, notes)
        catalog.search(items, argv)

    def main(self, submit=False):
        if not submit and sys.argv[1:2] == ["search"]:
            try:
                self.search(sys.argv[2:])
            except (ValueError, OSError) as e:
                sys.exit(f"REJECT {e}")
            return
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
            self.verify(**vars(parser.parse_args()))
        except (ValueError, OSError) as e:
            sys.exit(f"REJECT {e}")
