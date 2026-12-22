import argparse
import os
import shutil
import subprocess
import sys
from concurrent.futures import ThreadPoolExecutor
from difflib import unified_diff
from pathlib import Path
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
COST = HERE.parent
SRC = COST.parent
PROFILES = (
    ("dense", "dense_profiles"),
    ("last", "last_column"),
    ("sparse", "sparse_profiles"),
    ("marginal", "marginal_profiles"),
    ("uneven", "uneven"),
    ("concentrated", "concentrated"),
    ("farther", "farther"),
    ("farther29", "ordinary40_last"),
    ("endpoint", "endpoint"),
    ("beyond", "beyond"),
    ("cliff", "cliff"),
    ("cliff29", "cliff"),
    ("larger", "larger"),
    ("larger29", "larger"),
    ("edges47", "edges47"),
    ("narrow47", "narrow47"),
    ("dual", "dual"),
    ("dual29", "dual"),
    ("dual45", "dual"),
    ("dual47dead", "dual"),
    ("extinguished", "dual"),
)
DIRECT = {"last", "farther29", "cliff29", "larger29", "dual29", "extinguished"}
WIDE = {
    "larger",
    "larger29",
    "edges47",
    "narrow47",
    "dual",
    "dual29",
    "dual45",
    "dual47dead",
    "extinguished",
}


def environment(work):
    paths = (
        work,
        COST / "separate",
        COST / "priced",
        COST / "sixth",
        COST / "spread",
        SRC / "sparsecost",
        COST / "basis",
        SRC,
    )
    env = dict(os.environ)
    for key in ("EXTRA29", "LIMIT47", "PAIR_PROFILE", "PYTHONOPTIMIZE"):
        env.pop(key, None)
    return {
        **env,
        "TMPDIR": str(work),
        "SRC": str(SRC),
        "TARIFF": str(work / "prices.json"),
        "COST": str(COST),
        "SEPARATE": str(work),
        "CLANG_MODULE_CACHE_PATH": str(work / "modules"),
        "PYTHONDONTWRITEBYTECODE": "1",
        "PYTHONPATH": os.pathsep.join(map(str, paths)),
    }


def verify(work, args, expected, env):
    got = subprocess.check_output(args, cwd=work, env=env)
    if expected.read_bytes() != got:
        delta = unified_diff(
            expected.read_text().splitlines(), got.decode().splitlines(), lineterm=""
        )
        raise RuntimeError(f"{expected.name}\n" + "\n".join(delta)[:1500])
    print(f"Matched {expected.name}", flush=True)


def replay(root, profiles, jobs):
    work = root / "cert"
    shutil.copy(HERE / "README.md", root)
    shutil.copytree(HERE / "cert", work)
    env = environment(work)
    py = [sys.executable, "-B"]
    verify(
        SRC / "columnlaw/sparse",
        [*py, SRC / "lowcost/tariffs.py", env["TARIFF"]],
        SRC / "lowcost/tariffs.log",
        env,
    )

    def table(pair):
        label, source = pair
        local = dict(env)
        if label in WIDE:
            local["LIMIT47"] = "1"
        if label in DIRECT:
            local["EXTRA29"] = "1"
        if label in ("dual45", "dual47dead", "extinguished"):
            local["PAIR_PROFILE"] = label
        verify(work, [*py, source + ".py"], work / (label + ".log"), local)

    table(("dependencies", "evidence"))
    for name in ("quartet", "return_counts", "twoloss"):
        subprocess.run(
            [
                os.environ.get("CXX", "c++"),
                "-std=c++17",
                "-O3",
                "-Wall",
                "-Wextra",
                "-Werror",
                f"{name}.cpp",
                "-o",
                name,
            ],
            cwd=work,
            env=env,
            check=True,
        )
    verify(work, ["./return_counts"], work / "returns.log", env)
    for pair in (
        ("layout", "support_layout"),
        ("arithmetic", "arithmetic"),
        ("surcharge", "surcharge"),
    ):
        table(pair)
    if profiles:
        with ThreadPoolExecutor(max_workers=jobs) as pool:
            list(pool.map(table, PROFILES))
    for pair in (
        ("summary", "aggregate"),
        ("joint", "joint"),
        ("reportcheck", "reportcheck"),
        ("interpolation", "interpolation"),
    ):
        table(pair)
    print("Checked all 21 profiles" if profiles else "Used 21 saved profiles")


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--profiles", action="store_true")
    parser.add_argument("--jobs", type=int, default=1)
    args = parser.parse_args()
    if args.jobs < 1 or not __debug__:
        raise ValueError("Use at least one worker with assertions enabled")
    with TemporaryDirectory() as directory:
        replay(Path(directory), args.profiles, args.jobs)


if __name__ == "__main__":
    main()
