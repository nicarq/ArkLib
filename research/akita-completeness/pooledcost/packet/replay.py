import os
import subprocess
import sys
from pathlib import Path
from shutil import copy, copyfile

from experiment import COST, HERE, PYTHON, build, run

SOURCE = COST / "packet"
CAP = COST / "capped"
CARRY = COST / "carried"


def environment(work, folder):
    modules = (
        SOURCE / "certificate",
        CAP,
        COST / "coupled",
        CARRY,
        COST / "separate",
        COST / "priced",
        COST / "sixth",
        COST / "spread",
        HERE / "sparsecost",
        COST / "basis",
        HERE,
        HERE / "lowcost",
        COST / "lowmarks",
    )
    return {
        **os.environ,
        "TMPDIR": str(folder),
        "SRC": str(HERE),
        "TARIFF": str(work / "prices.json"),
        "COST": str(COST),
        "CARRY": str(CARRY),
        "PYTHONPATH": os.pathsep.join(map(str, modules)),
    }


def script(folder, name, output, *args):
    env = environment(folder.parents[1], folder)
    src = SOURCE / folder.name
    run(
        folder, PYTHON, "-B", src / f"{name}.py", *args, output=folder / output, env=env
    )


def tool(folder, name, output, *args, data=None):
    with (folder / output).open("wb") as out:
        subprocess.run(
            [f"./{name}", *args], cwd=folder, stdout=out, input=data, check=True
        )


def tables(work, folder):
    src = SOURCE / "certificate"
    for name in ("counts", "opposite", "bands", "pairbands"):
        copyfile(work / "carried" / f"{name}.json", folder / f"{name}.json")
    copyfile(src / "witnesses.txt", folder / "witnesses.txt")
    for name in ("phasegrid", "angular", "combine", "scalar"):
        build(folder, src / f"{name}.cpp", name)
    script(folder, "phasegrid", "phase.log", "128", "2")
    grid = "phase-128-2.txt"
    tool(folder, "phasegrid", grid, data=(folder / "phase-128-2.in").read_bytes())
    tool(
        folder,
        "angular",
        "angles.log",
        grid,
        data=(folder / "witnesses.txt").read_bytes(),
    )
    tool(folder, "combine", "pack.txt", grid, "witnesses.txt", "angles.log")
    script(folder, "scalar", "scalar.log")
    script(folder, "conepack", "knots.log", "pack.txt")
    script(folder, "audit", "audit.log")
    script(folder, "phase_audit", "phase-audit.log")
    script(folder, "classes", "classes.log", "6")


def prices(work, folder):
    src = SOURCE / "billing"
    env = environment(work, folder)
    for name in ("counts", "opposite", "bands", "fine", "sectors", "pilot"):
        copyfile(work / "capped" / f"{name}.json", folder / f"{name}.json")
    copyfile(work / "capped/hist.out", folder / "hist.out")
    copy(work / "capped/candidate", folder / "candidate")
    copyfile(work / "carried/pairbands.json", folder / "pairbands.json")
    copyfile(
        folder.parent / "certificate/class-table.json", folder / "class-table.json"
    )
    copyfile(src / "low-witnesses.txt", folder / "low-witnesses.txt")
    for name in ("quartic", "certify_low", "hull", "score"):
        build(folder, src / f"{name}.cpp", name)
    run(
        folder,
        os.environ.get("CXX", "c++"),
        "-std=c++17",
        "-O3",
        "-Wall",
        "-Wextra",
        "-Werror",
        "-shared",
        "-fPIC",
        src / "lp.cpp",
        "-o",
        "liblp.so",
    )
    run(
        folder,
        PYTHON,
        "-B",
        CAP / "auditspan.py",
        output=folder / "audit-span.log",
        env=env,
    )
    run(
        folder,
        PYTHON,
        "-B",
        "-c",
        "from verify_angles import audit_angular, audit_scalar; audit_angular(); audit_scalar()",
        output=folder / "audit-angles.log",
        env=env,
    )
    run(
        folder,
        PYTHON,
        "-B",
        COST / "quotient/slice_check.py",
        output=folder / "slice-gains.log",
        expected=COST / "quotient/slice_check.log",
        env=env,
    )
    for name, out in (
        ("quartic", "moments"),
        ("multi", "exact"),
        ("cosine_rates", "rates"),
        ("packet_cost", "checked-low"),
        ("audit_projection", "projection"),
        ("audit_windows", "window-check"),
        ("audit_low", "orient"),
        ("audit_hull", "audit-hull"),
        ("levels", "levels"),
        ("place_budget", "place"),
        ("edge_priors", "edge-grid"),
        ("mean_offer", "mean"),
        ("mean_scan", "mean-scan"),
        ("audit_layout", "audit-layout"),
        ("audit_means", "audit-means"),
        ("event_prices", "event-prices"),
        ("mark_prices", "mark-prices"),
        ("aggregate_events", "events"),
    ):
        script(folder, name, out + ".log")
    script(folder, "settle", "sweep.log", "49")
    script(folder, "packfit", "charge.log", "49", "1", "36")
    script(folder, "assemble", "final.log", "49")
    script(folder, "audit_prices", "audit-prices.log", "49")


def check(folder):
    src = SOURCE / folder.name
    for file in sorted(src.iterdir()):
        if (
            file.suffix in (".log", ".json")
            and (folder / file.name).read_bytes() != file.read_bytes()
        ):
            raise RuntimeError(f"Output disagrees with {file}")
    print(f"Replayed packet/{folder.name}", flush=True)


def replay(work):
    base = work / "packet"
    certificate = base / "certificate"
    billing = base / "billing"
    comparison = base / "comparison"
    packed = base / "packed"
    base.mkdir()
    for folder in (certificate, billing, comparison, packed):
        folder.mkdir()
    tables(work, certificate)
    check(certificate)
    prices(work, billing)
    check(billing)
    script(comparison, "check", "check.log")
    script(comparison, "hybrid", "hybrid.log")
    check(comparison)
    build(packed, SOURCE / "packed/walk.cpp", "walk")
    script(packed, "weights", "walk.in")
    tool(packed, "walk", "walk.out", data=(packed / "walk.in").read_bytes())
    script(packed, "check", "check.log")
    script(packed, "audit", "audit.log")
    check(packed)
    run(base, PYTHON, "-B", SOURCE / "verify.py", expected=SOURCE / "verified.log")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    replay(Path(sys.argv[1]).resolve())
