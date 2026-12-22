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
    probability(work)
    common(work)
    coupled(work)
    ballot(work)
    narrow(work)
    spread(work)
    sides(work)
    higher_moments(work)
    carried(work)
    capped(work)
    run(
        work,
        PYTHON,
        "-B",
        COST / "packet/replay.py",
        work,
        env={**os.environ, "PYTHONPATH": str(HERE / "leanpool")},
    )
    local_prices(work)
    windows(work)
    balanced(work)
    separate(work)
    highpair(work)
    strips(work)
    centered(work)
    bridge(work)
    lowmarks(work)
    opening_images(work)
    run(work, PYTHON, "-B", COST / "activity/replay.py")


def balanced(work):
    trial = work / "balanced"
    source = COST / "balanced"
    trial.mkdir()
    build(trial, HERE / "columns/signs.cpp", trial / "baseline")
    run(trial, trial / "baseline", output=trial / "baseline.txt")
    build(trial, source / "steps.cpp", trial / "steps")
    for p in (2, 4, 6, 8, 10, 13):
        run(trial, trial / "steps", str(p), output=trial / f"s{p}.dat")
    env = {**os.environ, "SRC": str(HERE), "TARIFF": str(work / "prices.json")}
    for name in ("reprice", "opening", "audit", "thresholds"):
        run(
            trial,
            PYTHON,
            "-B",
            source / f"{name}.py",
            expected=source / f"{name}.log",
            env=env,
        )
    print("Replayed the direct retry bound and raw tests", flush=True)


def separate(work):
    trial = work / "balanced"
    source = COST / "separate"
    paths = [
        COST / "priced",
        COST / "sixth",
        COST / "spread",
        HERE / "sparsecost",
        COST / "basis",
        HERE,
    ]
    env = {
        **os.environ,
        "PYTHONPATH": os.pathsep.join(map(str, paths)),
        "TMPDIR": str(work / "moments"),
        "TARIFF": str(work / "prices.json"),
        "SRC": str(HERE),
        "SEPARATE": str(trial),
    }
    for name in ("offers", "profiles", "eight", "separation"):
        run(
            trial,
            PYTHON,
            "-B",
            source / f"{name}.py",
            expected=source / f"{name}.log",
            env=env,
        )
    print("Replayed the response and image calculations", flush=True)


def lowmarks(work):
    trial = work / "lowmarks"
    trial.mkdir()
    source = COST / "lowmarks"
    env = {
        **os.environ,
        "SRC": str(HERE),
        "PYTHONPATH": os.pathsep.join(map(str, [COST / "quotient", HERE / "lowcost"])),
    }
    build(trial, source / "rank23.cpp", "rank23")
    run(
        trial,
        trial / "rank23",
        expected=source / "rank23.log",
        output=trial / "rank23.log",
    )
    for name in (
        "parity",
        "periodic",
        "credit",
        "rates",
        "consistency",
        "high",
        "finalscan",
        "rescan",
        "binary",
        "signeddefect",
        "peak",
        "multiwindow",
        "aggregate",
    ):
        run(
            trial,
            PYTHON,
            "-B",
            source / f"{name}.py",
            expected=source / f"{name}.log",
            output=trial / f"{name}.log",
            env=env,
        )
    print("Replayed the parity split, low energy mean and upper tails", flush=True)


def opening_images(work):
    trial = work / "balanced"
    folders = (
        "switching",
        "thirdloss",
        "directscore",
        "fewrows",
        "taper",
        "maskrank",
        "jointten",
        "partials",
        "fullgroups",
        "pairgrid",
        "upperdigits",
        "oneequation",
        "freeprefix",
        "localsteps",
        "grouped",
        "eightrows",
        "overlap",
        "activity",
        "envelopes",
        "affine",
        "combined",
        "proposal",
        "population",
        "coverage",
        "rotations",
        "../selection",
        "lanes",
        "shifted",
        "deficit",
        "box",
        "openings",
        "residues",
        "bridge",
        "centered",
        "strips",
        "separate",
        "balanced",
    )
    env = {
        **os.environ,
        "SRC": str(HERE),
        "PYTHONPATH": os.pathsep.join(str(COST / name) for name in folders),
        "TARIFF": str(work / "prices.json"),
    }
    run(
        trial,
        PYTHON,
        "-B",
        COST / "pairgrid/sparse_orders.py",
        expected=COST / "pairgrid/sparse_orders.log",
        env={
            **env,
            "PYTHONPATH": os.pathsep.join(
                str(COST / name) for name in ("dependent", "eightrows")
            ),
        },
    )
    run(
        trial,
        PYTHON,
        "-B",
        COST / "fewrows/short_spectrum.py",
        expected=COST / "fewrows/short_spectrum.log",
        env={
            **env,
            "PYTHONPATH": os.pathsep.join(
                str(COST / name) for name in ("pairgrid", "dependent", "eightrows")
            ),
        },
    )
    run(
        trial,
        PYTHON,
        "-B",
        COST / "thirdloss/third_spectrum.py",
        expected=COST / "thirdloss/third_spectrum.log",
        env={
            **env,
            "PYTHONPATH": os.pathsep.join(
                str(COST / name) for name in ("pairgrid", "dependent", "eightrows")
            ),
        },
    )
    build(trial, HERE / "frequencies/mass.cpp", "mass")
    for folder, script in (
        (HERE / "frequencies", "spectrum"),
        (COST / "partials", "linear"),
    ):
        run(
            trial,
            PYTHON,
            "-B",
            folder / f"{script}.py",
            expected=folder / f"{script}.log",
            env={**env, "PYTHONPATH": str(HERE / "frequencies")},
        )
    build(trial, COST / "grouped/corners.cpp", "corners")
    run(trial, "./corners", output=trial / "corners.dat")
    build(trial, COST / "upperdigits/topdigits.cpp", "topdigits")
    run(trial, "./topdigits", output=trial / "topdigits.dat")
    for folder, names in (
        ("residues", ("shift", "ledger", "expanded")),
        ("openings", ("multipliers", "transfer", "pricing")),
        ("box", ("layout", "cubes", "rows", "complete")),
        ("deficit", ("pairs", "capacity", "powers", "halves")),
        ("shifted", ("rotation", "prefixes", "assignment")),
        ("lanes", ("intervals", "widths")),
        ("rotations", ("columns", "discount")),
        ("coverage", ("erased", "partners")),
        ("population", ("finite", "coefficients", "choices")),
        ("proposal", ("cutoffs",)),
        ("combined", ("columns_paid", "prior")),
        ("affine", ("wraps", "capacities", "edge_shift", "exhaustive", "tariff")),
        ("envelopes", ("direct", "fractional", "weighted")),
        ("activity", ("limits",)),
        ("overlap", ("subset", "guarded", "payments")),
        (
            "eightrows",
            (
                "rowwidths",
                "rowbounds",
                "gridtail",
                "onetest",
                "basket",
                "menu",
                "weighted_tail",
            ),
        ),
        ("grouped", ("cube_law", "group_ranks", "directions", "circle")),
        ("localsteps", ("local_words", "row_rates", "common_steps", "placement")),
        ("freeprefix", ("prefix_layout", "prefix_cost")),
        ("oneequation", ("single_count",)),
        ("upperdigits", ("top_rates", "lane_rates", "common_lanes", "plane_prices")),
        ("pairgrid", ("window_rank", "window_prices")),
        ("fullgroups", ("address_cost",)),
        ("partials", ("phase_cost", "partial_rank", "partial_price", "opening_cases")),
        ("jointten", ("bit_rank", "joint_price", "budget")),
        ("maskrank", ("mask_atoms", "response_rank")),
        ("taper", ("soft_planes", "column_curve", "all_readouts")),
        ("fewrows", ("live_labels", "few_prices")),
        ("directscore", ("score_prices", "before_point")),
        ("switching", ("switch_prices", "mass_limits")),
        (
            "thirdloss",
            (
                "third_addresses",
                "price_windows",
                "weighted_list",
                "band_charges",
                "third_price",
            ),
        ),
    ):
        source = COST / folder
        for name in names:
            run(
                trial,
                PYTHON,
                "-B",
                source / f"{name}.py",
                expected=source / f"{name}.log",
                env=env,
            )
        print(f"Replayed {folder} and the expanded image fee", flush=True)


def bridge(work):
    trial = work / "balanced"
    source = COST / "bridge"
    paths = [source, COST / "centered", COST / "strips", COST / "separate"]
    env = {
        **os.environ,
        "PYTHONPATH": os.pathsep.join(map(str, paths)),
        "TARIFF": str(work / "prices.json"),
    }
    for name in ("schedule", "groups", "allowance"):
        run(
            trial,
            PYTHON,
            "-B",
            source / f"{name}.py",
            expected=source / f"{name}.log",
            env=env,
        )
    print("Replayed the price of 198 images for all 36 schedules", flush=True)


def centered(work):
    trial = work / "centered"
    source = COST / "centered"
    trial.mkdir()
    env = {**os.environ, "TARIFF": str(work / "prices.json")}
    build(trial, source / "kernel.cpp", "frequency")
    run(trial, trial / "frequency", expected=source / "kernel.log")
    for name in (
        "geometry",
        "classcount",
        "tariffs",
        "multiplier",
        "shifted",
        "reference",
        "reduction",
        "cubic",
        "hinge",
        "suffix",
        "repair",
        "seven",
        "refined",
        "second",
        "covered_tail",
        "controls",
    ):
        run(
            trial,
            PYTHON,
            "-B",
            source / f"{name}.py",
            HERE,
            expected=source / f"{name}.log",
            env=env,
        )
    print("Replayed centered image bounds, moments and residual tests", flush=True)


def strips(work):
    trial = work / "balanced"
    source = COST / "strips"
    env = {**os.environ, "PYTHONPATH": str(COST / "separate")}
    for name in ("repair", "weights"):
        run(
            trial,
            PYTHON,
            "-B",
            source / f"{name}.py",
            expected=source / f"{name}.log",
            env=env,
        )
    print("Replayed the individual image comparisons and reached fees", flush=True)


def highpair(work):
    trial = work / "balanced"
    source = COST / "highpair"
    paths = [source, COST / "balanced", HERE]
    env = {
        **os.environ,
        "PYTHONPATH": os.pathsep.join(map(str, paths)),
        "SRC": str(HERE),
    }
    for name in ("certify", "phases", "profiles", "charge", "audit", "retune", "gates"):
        run(
            trial,
            PYTHON,
            "-B",
            source / f"{name}.py",
            expected=source / f"{name}.log",
            output=trial / f"{name}.log",
            env=env,
        )
    if (trial / "curve.csv").read_bytes() != (source / "curve.csv").read_bytes():
        raise RuntimeError("High pair table differs from the fourth moment bounds")
    print("Replayed the high pair bound and the five energy tests", flush=True)


def capped(work):
    trial = work / "capped"
    source = COST / "capped"
    trial.mkdir()
    modules = (
        source,
        COST / "coupled",
        COST / "carried",
        COST / "separate",
        COST / "priced",
        COST / "sixth",
        COST / "spread",
        HERE / "sparsecost",
        COST / "basis",
        HERE,
    )
    env = {
        **os.environ,
        "TMPDIR": str(trial),
        "SRC": str(HERE),
        "TARIFF": str(work / "prices.json"),
        "PYTHONPATH": os.pathsep.join(map(str, modules)),
    }
    for name in ("endpoint", "hist", "candidate"):
        build(trial, source / f"{name}.cpp", name)
    for name in ("bands.json", "counts.json", "opposite.json"):
        (trial / name).write_bytes((work / "carried" / name).read_bytes())
    (trial / "pilot.json").write_bytes((source / "pilot.json").read_bytes())
    for name in ("count", "span", "endpoints", "certify", "capped_menu", "anglescan"):
        run(
            trial,
            PYTHON,
            "-B",
            source / f"{name}.py",
            output=trial / f"{name}.log",
            env=env,
        )
    for name in (
        "activity_price",
        "verify_prices",
        "verify_angles",
        "auditspan",
        "obstruction",
    ):
        run(
            trial,
            PYTHON,
            "-B",
            source / f"{name}.py",
            expected=source / f"{name}.log",
            env=env,
        )
    print(
        "Replayed the all-input response charge and the synthetic comparison",
        flush=True,
    )


def carried(work):
    trial = work / "carried"
    source = COST / "carried"
    trial.mkdir()
    env = {
        **os.environ,
        "TMPDIR": str(trial),
        "SRC": str(HERE),
        "TARIFF": str(work / "prices.json"),
    }

    def execute(*args, data=None):
        return subprocess.check_output(args, input=data, cwd=trial, env=env)

    def script(name, *args):
        return execute(PYTHON, "-B", source / f"{name}.py", *args)

    def save(name, data):
        (trial / name).write_bytes(data)

    for name in ("signed", "profiles", "exact", "sweep", "scan", "missing"):
        build(trial, source / f"{name}.cpp", trial / name)
    save("signed.log", execute("./signed"))
    for name in ("analytic", "matrix", "projection", "chunks", "opposite"):
        save(f"{name}.log", script(name))
    save("profile-mu.log", execute("./profiles", data=script("profile_cos")))
    script("bands")
    certificates = []
    for limit in ("32000", "28000", "22000", "16000"):
        name = f"range{limit}"
        save(f"{name}.txt", (source / f"{name}.txt").read_bytes())
        certificates.append(script("certify", name, limit))
    save("refined.log", b"".join(certificates))
    save("four.log", script("pack_bounds"))
    script("universal", "emit")
    script("universal", "lines")
    script("tensor", "emit")
    script("tensor", "solve")
    save("mesh.log", script("mesh"))
    script("ratebook", "make")
    script("ratebook", "bind")
    script("layout")
    layouts = ("selector.lay", "whole.lay")
    save(
        "verified.log",
        b"".join(
            execute("./scan", layout, f"cert{slope}.txt")
            for layout in layouts
            for slope in range(3, 9)
        ),
    )
    save(
        "missing.log",
        b"".join(
            execute("./missing", layout, flag)
            for layout, flag in zip(layouts, ("1", "0"), strict=True)
        ),
    )
    for name in ("audit", "finish"):
        save(f"{name}.log", script(name))
    for pattern in ("*.log", "*.json", "shift.txt"):
        for file in source.glob(pattern):
            if (trial / file.name).read_bytes() != file.read_bytes():
                raise RuntimeError(f"Output disagrees with {file}")
    print("Replayed the carried energy and response estimates", flush=True)


def local_prices(work):
    trial = work / "moments"
    source = COST / "priced"
    paths = (COST / "sixth", COST / "spread", HERE / "sparsecost", COST / "basis", HERE)
    env = {
        **os.environ,
        "TMPDIR": str(trial),
        "PYTHONPATH": os.pathsep.join(map(str, paths)),
        "SRC": str(HERE),
        "TARIFF": str(work / "prices.json"),
    }
    for name in ("event_lists", "activity", "price_tables", "dual", "check_dual"):
        run(
            trial,
            PYTHON,
            "-B",
            source / f"{name}.py",
            expected=source / f"{name}.log",
            output=trial / f"{name}.log",
            env=env,
        )
    print("Replayed the original cap against local column prices", flush=True)


def windows(work):
    trial = work / "spread"
    env = {
        **os.environ,
        "TMPDIR": str(trial),
        "PYTHONPATH": os.pathsep.join(map(str, (COST / "spread", HERE / "sparsecost"))),
        "SRC": str(HERE),
        "TARIFF": str(work / "prices.json"),
    }
    for name in (
        "families",
        "cyclic",
        "tailfree",
        "crossing",
        "grouped",
        "verify_groups",
    ):
        source = COST / "windows"
        log = f"{name}.log"
        run(
            trial,
            PYTHON,
            "-B",
            source / f"{name}.py",
            expected=source / log,
            output=trial / log,
            env=env,
        )
    print(
        "Replayed projected groups and the local tests without tail repair", flush=True
    )


def higher_moments(work):
    trial = work / "moments"
    trial.mkdir()
    env = {
        **os.environ,
        "TMPDIR": str(trial),
        "PYTHONPATH": os.pathsep.join(
            map(str, (COST / "spread", HERE / "sparsecost", COST / "basis"))
        ),
        "SRC": str(HERE),
        "TARIFF": str(work / "prices.json"),
    }
    for folder, scripts in (
        (
            "quotient",
            (
                "lift b0mid counts hinges verify_signs corner quotient total layout_check "
                "slice_check stronger assembly crosscheck fixed_price direct verify_price"
            ),
        ),
        ("edge", "colex cycles controls calibration prices threshold check_prices"),
        ("basis", "observations four_cells carry_grid aggregate"),
        ("tape", "check rank_control conditional obstruction directions local_changes"),
        ("sixth", "tariff two_blocks shifts charge verify"),
    ):
        source = COST / folder
        for name in scripts.split():
            log = f"{name}.log"
            run(
                trial,
                PYTHON,
                "-B",
                source / f"{name}.py",
                expected=None if name == "prices" else source / log,
                output=trial / log,
                env=env,
            )
        print(f"Replayed {folder} from source", flush=True)


def sides(work):
    for subdir, scripts in [
        (
            "twosides",
            "gains support bit_gain extension a1 last extra aggregate controls direct direct_controls",
        ),
        ("lastrow", "rank price"),
    ]:
        source = COST / subdir
        for name in scripts.split():
            args = (
                [work / "prices.json"]
                if name in ("price", "direct", "direct_controls")
                else []
            )
            run(
                work,
                PYTHON,
                "-B",
                source / f"{name}.py",
                *args,
                expected=source / f"{name}.log",
            )


def narrow(work):
    source = COST / "narrow"
    env = {**os.environ, "R": str(HERE), "TARIFF": str(work / "prices.json")}
    for name in [
        "reserved",
        "rank",
        "duplicate",
        "paired",
        "two_digits",
        "cut",
        "obstruction",
        "sharp_base",
        "sharp",
        "check_sharp",
    ]:
        log = {"sharp_base": "prior", "check_sharp": "independent"}.get(name, name)
        run(
            work,
            PYTHON,
            "-B",
            source / f"{name}.py",
            expected=source / f"{log}.log",
            env=env,
        )


def spread(work):
    source = COST / "spread"
    trial = work / "spread"
    trial.mkdir()
    env = {
        **os.environ,
        "TMPDIR": str(trial),
        "PYTHONPATH": str(HERE / "sparsecost"),
        "SRC": str(HERE),
        "TARIFF": str(work / "prices.json"),
    }
    for name in ["families", "weak", "spread", "bound", "verify_prices"]:
        log = f"{name}.log"
        run(
            trial,
            PYTHON,
            "-B",
            source / f"{name}.py",
            expected=source / log,
            output=trial / log,
            env=env,
        )
    print("Replayed all 60 omissions, exact prices and input counts")


def ballot(work):
    trial = work / "walk"
    trial.mkdir()
    source = COST / "walk"
    env = {**os.environ, "SRC": str(HERE), "TARIFF": str(work / "prices.json")}
    for name in [
        "degree",
        "coefficients",
        "comparison",
        "signed",
        "levels",
        "multilevel",
        "survival",
        "walk",
    ]:
        run(
            trial,
            PYTHON,
            "-B",
            source / f"{name}.py",
            expected=source / f"{name}.log",
            env=env,
        )


def coupled(work):
    folder = COST / "coupled"
    for source, names in [
        (COST, ["slot_bound"]),
        (COST / "slice", ["hankel", "channel"]),
        (COST / "dependent", ["cells", "resources", "colex", "powers", "recount"]),
        (folder / "middle", ["verify", "check"]),
        (folder / "side", ["coverage", "conditional_check", "overlap", "mixture"]),
        (folder, ["profile_check", "quote"]),
    ]:
        for name in names:
            log = "slots" if name == "slot_bound" else name
            args = [work / "prices.json"] if source == folder else []
            run(
                source,
                PYTHON,
                "-B",
                f"{name}.py",
                *args,
                expected=source / f"{log}.log",
            )


def probability(work):
    trial = work / "periodic"
    trial.mkdir()
    tariff = work / "prices.json"
    env = {**os.environ, "SRC": str(HERE), "TARIFF": str(tariff)}
    periodic = COST / "periodic"
    weighted = COST / "weighted"

    def check(folder, name):
        run(
            trial,
            PYTHON,
            "-B",
            folder / f"{name}.py",
            tariff,
            expected=folder / f"{name}.log",
            env=env,
        )

    run(trial, PYTHON, "-B", periodic / "generate.py", env=env)
    run(
        trial,
        os.environ.get("CXX", "c++"),
        "-std=c++17",
        "-O3",
        "-Wall",
        "-Wextra",
        "-Werror",
        f"-I{HERE}",
        "sample.cpp",
        "-o",
        "sample",
    )
    for name in (
        "simulate",
        "evaluator",
        "controls",
        "scores",
        "hinges",
        "probability",
        "weighted",
        "constant_checks",
        "constant_price",
    ):
        check(periodic, name)
    for name in (
        "moments",
        "first_moment",
        "lower_bound",
        "remainder",
        "variable",
        "scalar",
        "constant_mean",
        "grouped",
    ):
        check(weighted, name)


def common(work):
    build(work, FOUR / "capture.cpp", "capture")
    path = work / "prices.json"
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
    for name in ("verify", "baseline", "local_cost", "stress", "histogram", "boxes"):
        run(
            work,
            PYTHON,
            "-B",
            COST / "common" / f"{name}.py",
            path,
            expected=COST / "common" / f"{name}.log",
            env={**os.environ, "SRC": str(HERE)},
        )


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
