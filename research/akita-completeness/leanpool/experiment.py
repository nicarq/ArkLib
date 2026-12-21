import os
import subprocess
import sys
from pathlib import Path
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parents[1]
SPARSE = HERE / "columnlaw/sparse"
REFERENCE = HERE / "reference"
COST = HERE / "pooledcost"
FOUR = HERE / "fourword"
PYTHON = sys.executable


def run(folder, *args, output=None, expected=None, env=None):
    data = subprocess.check_output(args, cwd=folder, env=env)
    if expected is not None and data != expected.read_bytes():
        raise RuntimeError(f"Output disagrees with {expected}\n{data.decode()[:1800]}")
    if output is not None:
        output.write_bytes(data)
    else:
        sys.stdout.buffer.write(data)
        sys.stdout.flush()


def build(work, main, output):
    run(
        work,
        os.environ.get("CXX", "c++"),
        "-std=c++17",
        "-O3",
        "-Wall",
        "-Wextra",
        "-Werror",
        "-I.",
        f"-I{HERE / 'pivots'}",
        main,
        "-o",
        output,
    )


def sample(work):
    run(HERE, "shasum", "-a", "256", "-c", "refs/sha256.txt")
    run(work, PYTHON, "-B", REFERENCE / "stage.py", expected=REFERENCE / "stage.log")
    build(work, REFERENCE / "profiles.cpp", "profiles")
    run(
        work,
        PYTHON,
        "-B",
        COST / "fresh.py",
        output=work / "fresh.log",
        expected=COST / "samples.log",
    )
    run(
        SPARSE,
        PYTHON,
        "-B",
        HERE / "lowcost/tariffs.py",
        work / "prices.json",
        expected=HERE / "lowcost/tariffs.log",
    )


def run_lean(folder, work, data, **kwargs):
    sys.path.insert(0, str(folder))
    from judge import judge

    env = judge.environment(work)
    flags = ["lean", "-j2", "-DautoImplicit=false", "-DwarningAsError=true"]
    run(folder, *flags, "-o", work / "Statement.olean", "Statement.lean", env=env)
    run(folder, *flags, "--run", "Replay.lean", work / data, env=env, **kwargs)


def direct(work):
    run(COST, PYTHON, "-B", "falsify.py", expected=COST / "falsify.log")
    run(COST, PYTHON, "-B", "averages.py", expected=COST / "averages.log")
    inputs = [PYTHON, "-B", COST / "replay.py", work, work / "prices.json"]
    run(SPARSE, *inputs)
    run_lean(COST, work, "readings.json", output=work / "observed")
    run(SPARSE, *inputs, work / "observed", expected=COST / "replay.log")
    run(
        work,
        PYTHON,
        "-B",
        COST / "layout.py",
        HERE / "witness/input/fp32_dense.aks",
        expected=COST / "layout.log",
    )
    for name, args in (
        ("support", []),
        ("control", [HERE]),
        ("slope", []),
        ("check_slope", []),
    ):
        run(
            work,
            PYTHON,
            "-B",
            COST / f"{name}.py",
            work / "prices.json",
            *args,
            expected=COST / f"{name}.log",
        )
    if (
        not (COST / "support.log")
        .read_bytes()
        .startswith((COST / "activation.log").read_bytes())
    ):
        raise RuntimeError("Activation log differs from the support calculation")


def opening(work):
    build(work, FOUR / "capture.cpp", "capture")
    path = work / "prices.json"
    run(work, PYTHON, "-B", FOUR / "probe.py", "--fresh", expected=FOUR / "probe.log")
    run_lean(FOUR, work, "deck", expected=FOUR / "lean.log")
    run(
        work,
        PYTHON,
        "-B",
        FOUR / "quotes.py",
        work,
        path,
        "--fresh",
        expected=FOUR / "quotes.log",
    )
    run(
        work,
        PYTHON,
        "-B",
        FOUR / "thresholds.py",
        path,
        expected=FOUR / "thresholds.log",
    )
    run(work, PYTHON, "-B", FOUR / "tails.py", path, expected=FOUR / "tails.log")
    run(work, PYTHON, "-B", FOUR / "trace_check.py", work, expected=FOUR / "trace.log")
    run(
        work,
        PYTHON,
        "-B",
        FOUR / "independent.py",
        path,
        HERE / "refs/schedule-catalog.tsv",
        work,
        FOUR / "quotes.log",
        FOUR / "thresholds.log",
        output=work / "verify.log",
    )
    run(work, PYTHON, "-B", FOUR / "verify_grid.py", expected=FOUR / "verify_grid.log")
    residual = FOUR / "residual"
    tables = work / "certificate.log"
    run(
        work,
        PYTHON,
        "-B",
        residual / "certificate.py",
        path,
        output=tables,
        expected=residual / "certificate.log",
    )
    run(
        work,
        PYTHON,
        "-B",
        residual / "checks.py",
        path,
        tables,
        expected=residual / "checks.log",
    )
    run(
        work,
        PYTHON,
        "-B",
        residual / "referee.py",
        path,
        tables,
        expected=residual / "referee.log",
    )
    run(
        work,
        PYTHON,
        "-B",
        residual / "examples.py",
        path,
        work,
        tables,
        COST / "samples.log",
        expected=residual / "examples.log",
    )
    for source, log in (
        ("envelope", "envelope"),
        ("check_envelope", "check_envelope"),
        ("capture_check", "capture"),
    ):
        run(
            work,
            PYTHON,
            "-B",
            residual / f"{source}.py",
            path,
            expected=residual / f"{log}.log",
        )


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    experiment = {COST: direct, FOUR: opening}[Path.cwd()]
    with TemporaryDirectory(prefix="akita-opening-") as root:
        folder = Path(root).resolve()
        sample(folder)
        experiment(folder)
