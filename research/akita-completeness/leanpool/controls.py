import hashlib
import json
import os
import shutil
import subprocess
import sys
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent


def run(folder, *args, reject=None):
    result = subprocess.run(
        args,
        cwd=folder,
        env=dict(os.environ, ARKLIB_ROOT=str(HERE.parents[2])),
        text=True,
        check=False,
        stdout=subprocess.PIPE,
        stderr=subprocess.STDOUT,
        timeout=180,
    )
    if reject is None:
        if result.returncode or (
            args[0] == "pool/submit.sh" and "ACCEPTED" not in result.stdout
        ):
            raise RuntimeError(f"{args} failed\n{result.stdout}")
    elif (
        not result.returncode
        or "REJECT" not in result.stdout
        or reject not in result.stdout
    ):
        raise RuntimeError(f"{args}, expected rejection for {reject}\n{result.stdout}")
    return result.stdout


def fingerprint(pool):
    return {
        p.relative_to(pool): (p.stat().st_mode, hashlib.sha256(p.read_bytes()).digest())
        for p in pool.rglob("*")
        if p.is_file()
    }


def check(folder, original, namespace):
    for name in ("Statement.lean", "Statement.sha256", "judge.py"):
        shutil.copy(original / name, folder)
    pool = folder / "pool"
    modules = pool / "modules"
    modules.mkdir(parents=True)
    shutil.copy(original / "pool/submit.sh", pool)
    shutil.copy(original / "pool/search.sh", pool)
    (folder / "Statement.lean").chmod(0o600)
    index = pool / "INDEX.tsv"
    index.touch()
    submit = "pool/submit.sh"
    judge = (sys.executable, "-B", "judge.py")
    good = "theorem Control.first : True := by trivial"
    note = "True by Control.first."

    def fixture(name, body):
        file = folder / f"{name}.lean"
        file.write_text(f"import Statement\n{body}\n")
        return file

    valid = fixture("TrueLemma", good)
    run(folder, submit, valid, note)
    run(folder, *judge, "--partial")
    run(folder, *judge, reject="Incomplete pool")
    run(folder, *judge, "--partial", "--optimal", reject="Missing")
    run(folder, submit, valid, note, reject="Duplicate module")
    if (modules / valid.name).stat().st_mode & 0o222:
        raise RuntimeError("Accepted source writable")
    print(
        "True lemma accepted by both. Source read-only. Incomplete pool and duplicate module rejected.",
        flush=True,
    )

    def results(*args):
        return json.loads(run(folder, "pool/search.sh", "--json", *args))

    def names(*args):
        return {i["name"] for i in results(*args)}

    (first,) = results("--type", "True", "--module", "TrueLemma")
    if (
        first["name"] != "Control.first"
        or first["line"] != 2
        or first["type"] != "True"
    ):
        raise RuntimeError("Wrong Lean theorem type, name or source line")
    if names("--name", "cOnTrOl", "first", "TrueLemma") != {"Control.first"}:
        raise RuntimeError("Case-insensitive search lost a term")
    if results("first", "unrelated") or results("--type", "False"):
        raise RuntimeError("Search ignored a filter")
    saved = pool / "THEOREMS.jsonl"
    content = saved.read_bytes()
    saved.write_bytes(content.replace(b"Control.first", b"Control.furst"))
    run(folder, "pool/search.sh", "first", reject="corrupt theorem index")
    run(folder, *judge, "--partial", reject="Stored theorem index disagrees")
    saved.write_bytes(content)
    print(
        "Type, name and source filters passed. Corrupt theorem index rejected.",
        flush=True,
    )
    original = index.read_text()
    index.write_text(original.rstrip("\n"))
    for cmd in ((*judge, "--partial"), (submit, valid, note)):
        run(folder, *cmd, reject="Missing newline")
    index.write_text(original)
    print("Truncated last index row rejected by both", flush=True)

    def reject(name, body, reason):
        candidate = fixture(name, body)
        before = fingerprint(pool)
        run(folder, submit, candidate, note, reject=reason)
        if fingerprint(pool) != before:
            raise RuntimeError("A rejected submission changed the pool")
        dest = modules / candidate.name
        shutil.copy(candidate, dest)
        sha = hashlib.sha256(dest.read_bytes()).hexdigest()
        index.write_text(
            original + f"2026-01-01T00:00:00Z\tPool.{name}\t{sha}\t{note}\n"
        )
        run(folder, *judge, "--partial", reject=reason)
        dest.unlink()
        index.write_text(original)
        print(f"{name} rejected by both with {reason}", flush=True)

    reject(
        "Placeholder", "theorem Control.unpaid : True := by sorry", "forbidden sorry"
    )
    reject(
        "FalseClaim", "theorem Control.wrong : (2 : Nat) = 3 := by decide", "is false"
    )
    reject("Duplicate", good, "already")
    reject(
        "Warning",
        "theorem Control.unused (x : Nat) : True := by trivial",
        "not explicitly referenced",
    )
    reject(
        "DeprecatedImport",
        "import Mathlib.Data.Real.Basic\ntheorem Control.oldImport : True := trivial",
        "has been deprecated",
    )
    reject(
        "Disguised",
        f"theorem {namespace}.Fake.bound_1 : True := by trivial",
        "wrong type",
    )
    reject(
        "Primed",
        f"theorem {namespace}.Price'.bound_1 : True := by trivial",
        "wrong type",
    )
    reject(
        "UnicodeName",
        f"theorem {namespace}.Priceα.impossible_0 : True := by trivial",
        "Unsupported name for checked theorem",
    )
    reject(
        "Foreign",
        "import Lean\ntheorem Control.x : True := trivial",
        "forbidden import",
    )
    reject(
        "Mislabelled",
        "theorem Control.different : True := by trivial",
        "note must name",
    )
    for name, token in (
        ("Assumption", "axiom"),
        ("Compute", "native_decide"),
        ("Syntax", "macro"),
        ("Extension", "elab"),
        ("Code", "unsafe"),
        ("Option", "set_option"),
        ("Hidden", "admit"),
    ):
        reject(name, token + " arbitrary", "forbidden " + token)
    reject(
        "Suppression",
        "set_option warningAsError false\n" + good,
        "forbidden set_option",
    )
    compiled = pool / "build" / "Pool" / "TrueLemma.olean"
    compiled.unlink()
    compiled.write_text("deliberately invalid cached proof")
    run(folder, *judge, "--partial")
    print("Clean judge ignored a damaged cache", flush=True)
    submissions = ("SecondTrue", "ThirdTrue")
    with ThreadPoolExecutor(max_workers=2) as workers:
        futures = [
            workers.submit(
                run,
                folder,
                submit,
                fixture(
                    n,
                    f"import Pool.TrueLemma\ntheorem Control.{n} : True := Control.first",
                ),
                f"True by Control.{n}",
            )
            for n in submissions
        ]
        for future in futures:
            future.result()
    run(folder, *judge, "--partial")
    if {row.split("\t")[1] for row in index.read_text().splitlines()} != {
        "Pool.TrueLemma",
        "Pool.SecondTrue",
        "Pool.ThirdTrue",
    } or not (pool / "build" / "Statement.olean").exists():
        raise RuntimeError("Concurrent admissions lost a module or build")
    print("Cache rebuilt. Both simultaneous submissions retained.", flush=True)
    if names("--uses", "first") != {"Control.SecondTrue", "Control.ThirdTrue"}:
        raise RuntimeError("Users missing after concurrent admission")
    if names("--used-by", "SecondTrue") != {"Control.first"}:
        raise RuntimeError("Proof inputs missing")
    leaf = fixture(
        "Leaf",
        "import Pool.SecondTrue\ntheorem Control.leaf : True := Control.SecondTrue",
    )
    run(folder, submit, leaf, "True by Control.leaf")
    if names("--used-by", "leaf", "--transitive") != {
        "Control.first",
        "Control.SecondTrue",
    }:
        raise RuntimeError("Wrong transitive dependency traversal")
    if names("--uses", "first", "--transitive", "--name", "leaf") != {"Control.leaf"}:
        raise RuntimeError("Wrong transitive user traversal")
    run(
        folder, "pool/search.sh", "--uses", "unknown", reject="Expected one declaration"
    )
    print("Forward and reverse search matched direct and transitive use.", flush=True)
    path = modules / valid.name
    path.chmod(0o600)
    path.write_text(path.read_text() + "\n")
    for cmd in ((*judge, "--partial"), (submit, valid, note)):
        run(folder, *cmd, reject="Unmatched digest")
    shutil.copyfile(valid, path)
    with (folder / "Statement.lean").open("a") as out:
        out.write("\n")
    for cmd in ((*judge, "--partial"), (submit, valid, note)):
        run(folder, *cmd, reject="Statement lock mismatch")
    print("Changed pool file and changed statement rejected by both", flush=True)


def exercise(original, namespace):
    with TemporaryDirectory() as tmp:
        check(Path(tmp), original, namespace)
