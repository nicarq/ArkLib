import argparse
import collections
import concurrent.futures
import graphlib
import hashlib
import json
import os
import shutil
import subprocess
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
ARK = HERE.parents[2]
MATHLIB = "fc4f59e577feb1a4956671bc04ac18aaaf8cd842"
SOURCES = {
    "PaperLib": (
        "google-deepmind/formal-papers",
        "73c76b4ba5589d4214cc55baeacc7d3984d29c86",
    ),
    "TauCeti": ("TauCetiProject/TauCeti", "d91980bdc255e6e50506be147ad9bcb88eb9fcc0"),
    "OAI": ("openai/math", "0364b3e06d1c3b91010358658966a9ae79491f15"),
    "FormalConjecturesForMathlib": (
        "google-deepmind/formal-conjectures",
        "d3dbc6f0a6e87ee69238d653b045db30ca5a6c63",
    ),
}
LOCAL = {
    "Influence": ["PaperLib.Probability.Concentration.ProductEfronStein"],
    "Readout": ["Influence"],
    "Roots": [],
    "Correction": ["PaperLib.Combinatorics.Matroid.Intersection"],
    "MaskPacking": ["PaperLib.Combinatorics.Matroid.Intersection"],
    "MiddleTail": [],
    "Avoidance": [],
    "PrefixRatio": ["Avoidance"],
    "Shear": [],
    "AxisAverage": [],
    "StockSource": [],
    "StockFold": ["StockSource"],
    "ColumnLayout": ["StockFold"],
    "CellOrigin": ["ColumnLayout"],
    "StockSampler": ["StockSource", "Roots"],
    "Challenge": ["StockFold", "StockSampler"],
    "First": ["Challenge"],
    "StockPayload": ["First"],
    "Initial": ["First"],
    "SignedLag": ["PaperLib.Combinatorics.Additive.Kneser"],
    "Retry": ["First"],
    "Adapted": ["Readout", "Retry"],
    "Replica": ["Adapted"],
    "Marginals": ["First"],
    "Normalized": ["Marginals"],
    "Omission": ["Normalized"],
    "PairedRotation": ["Normalized"],
    "PairedTilt": ["Normalized"],
    "Principal": ["Normalized"],
    "Radial": ["Principal"],
    "Bernstein": [
        "OAI.Combinatorics.EditApproximation.Probability.BernsteinFinite",
        "OAI.Combinatorics.BalancedRyser.Probability.WithoutReplacementCoupling",
    ],
    "Quadratic": ["PaperLib.Probability.Concentration.SubgaussianQuadraticForm"],
    "Shift": ["Quadratic"],
    "Prefix": [],
    "Cubic": ["PaperLib.Probability.Concentration.RademacherComparison"],
    "Fourth": ["First"],
    "Moments": ["First"],
    "Exceptional": ["Moments"],
    "Uniform": ["Fourth", "Exceptional", "StockPayload"],
    "EarlyRows": [],
    "EarlyCells": ["StockFold"],
    "EarlyColex": ["StockSampler", "EarlyRows"],
    "EarlyRoot": ["EarlyColex"],
    "EarlyFold": ["EarlyRows", "EarlyCells", "First"],
    "EarlyPack": ["EarlyFold"],
    "EarlyTail": ["EarlyRows"],
    "EarlyAdmission": ["EarlyRoot", "EarlyPack", "EarlyTail"],
    "EarlyNative": ["EarlyRoot", "EarlyFold"],
    "EarlyStock": ["EarlyAdmission", "EarlyNative", "Exceptional"],
    "OutputLaw": ["EarlyStock"],
    "EndpointLaw": ["OutputLaw"],
    "DrawLaw": ["EndpointLaw"],
    "FourDrawLaw": ["DrawLaw"],
    "ShortProductLaw": ["OrderLaw"],
    "SplitMomentLaw": ["ActivityLaw"],
    "SevenLaw": ["OutputLaw"],
    "RetainedLaw": ["OutputLaw"],
    "PolicyLaw": ["RetainedLaw"],
    "LedgerLaw": ["RetainedLaw"],
    "RetainedBudget": ["LedgerLaw", "PolicyLaw"],
    "OverflowLaw": ["RetainedBudget"],
    "EntropyLaw": ["OverflowLaw"],
    "SurvivalLaw": ["RetainedBudget", "SevenLaw"],
    "ThirdDeficitLaw": ["OutputLaw"],
    "ThirdFloorLaw": ["TwoTailLaw"],
    "ProductFloorLaw": ["ThirdFloorLaw"],
    "CoupledFloorLaw": ["SplitMomentLaw"],
    "TwoTailLaw": ["ColumnLayout", "ActivityLaw", "OrderLaw"],
    "ActivityLaw": ["DrawLaw"],
    "ThresholdLaw": ["ActivityLaw"],
    "MomentLaw": ["DrawLaw"],
    "MatchLaw": ["MomentLaw", "Replica"],
    "JointLaw": ["MomentLaw"],
    "OrderLaw": ["JointLaw"],
    "StockBudget": ["EarlyStock", "Uniform"],
    "TierBudget": ["StockBudget"],
    "ExactShell": [],
    "CandidatePool": [],
    "PoolBijection": ["CandidatePool"],
    "PoolBridge": ["PoolBijection", "ExactShell"],
    "RootTable": ["Roots"],
    "StockRounded": ["RootTable", "StockSampler", "ExactShell"],
    "PoolMasks": ["PoolBridge", "StockRounded", "EarlyColex", "First"],
    "PoolPrices": ["PoolMasks", "Uniform"],
    "ShellCyclo": ["ExactShell"],
    "ShellPacking": ["ShellCyclo"],
    "ShellArcs": ["ShellPacking"],
    "ShellRows": ["ExactShell"],
    "ShellMoments": ["ShellRows"],
    "ShellCharge": ["ShellArcs", "ShellMoments"],
    "ShellAverage": ["ShellCharge"],
    "ShellSplit": ["ShellAverage"],
    "ShellBlocks": ["ShellSplit"],
    "ShellSchedule": ["ShellBlocks"],
    "ShellProfile": ["ShellSchedule"],
    "ShellBand": ["ShellProfile"],
    "ShellReps": ["RootTable"],
    "ShellCheck": ["ShellReps", "ExactShell"],
    "ShellGrid": ["ShellCheck"],
    "ShellTruth": ["ShellGrid"],
    "ShellPoint": ["ShellCheck", "ShellAverage"],
    "ShellGeom": ["ShellPoint"],
    "ShellRadius": ["ShellGeom"],
    "ShellPrice": ["ShellTruth", "ShellRadius"],
    "ShellChord": ["ShellPrice"],
    "ShellAngle": ["ShellChord"],
    "ShellGap": ["ShellAngle"],
    "ShellBins": ["ShellGap"],
    "ShellPairs": ["ShellBins"],
    "ShellSum": ["ShellPairs"],
    "ShellRealize": ["ShellSum"],
    "ShellAnnulus": ["ShellRealize", "ShellBand"],
    "PoolTransfer": ["PoolPrices", "ShellAnnulus"],
    "PoolMean": ["PoolTransfer", "EarlyFold"],
    "PoolEnergy": ["PoolMean"],
    "PoolAdmission": ["PoolEnergy", "EarlyStock"],
    "ShellData": ["ExactShell"],
    "ShellChecks": ["ShellData"],
    "ShellBound": ["ShellChecks"],
    "PoolSupport": ["PoolAdmission"],
    "PoolDigits": ["PoolAdmission"],
    "PoolSecant": ["PoolDigits", "PoolSupport"],
    "PoolTail": ["PoolSecant"],
    "PoolFourth": ["PoolTail", "ShellBound"],
    "Zero": ["PoolPrices"],
}


def frozen():
    pinned = json.loads((HERE / "comparator.json").read_text())
    for name, expected in pinned["sources"].items():
        if hashlib.sha256((HERE / name).read_bytes()).hexdigest() != expected:
            raise ValueError(f"changed statement input {name}")
    return pinned


def compare(lean, directory, env, pinned, solution):
    def elaborate(name, content):
        (directory / source(name)).write_text(content)
        return subprocess.run(
            [
                lean,
                "-j2",
                "-DautoImplicit=false",
                "-DwarningAsError=true",
                "-o",
                name + ".olean",
                source(name),
            ],
            cwd=directory,
            check=False,
            env=env,
            stdout=subprocess.PIPE,
            stderr=subprocess.STDOUT,
            text=True,
        )

    ns = pinned["namespace"]
    expected = pinned["goal"]
    intro = f"import Challenge\nnamespace {ns}\n"
    pos = elaborate("Positive", intro + f"example (h : {expected}) : {expected} := h\n")
    if pos.returncode:
        raise RuntimeError(pos.stdout)

    def application(module):
        return (
            f"import {module}\nnamespace {ns}\n"
            f"theorem checked : {expected} := {pinned['proof']}\n"
        )

    weak = elaborate(
        "Weak",
        f"""import First
namespace {ns}
theorem solution : ResponseBound (fun _ => 1) := by
  intro f r h
  change exhaustion f r h ≤ 1
  unfold exhaustion
  conv_rhs => rw [← mean_const (α := Coins) (1 : ℝ)]
  apply mean_mono
  intro ω
  obtain ⟨hl, hu⟩ := score_bounds f r h ω
  exact pow_le_one₀ (sub_nonneg.mpr hu) (sub_le_self _ hl)
""",
    )
    if weak.returncode:
        raise RuntimeError(weak.stdout)
    neg = elaborate("Negative", application("Weak"))
    if neg.returncode == 0 or "Type mismatch" not in neg.stdout:
        raise RuntimeError("negative comparator control failed\n" + neg.stdout)
    if not solution:
        print("The target is open. Comparator controls passed.", flush=True)
        return []
    candidate = elaborate("Solution", solution.read_text())
    if candidate.returncode:
        raise RuntimeError(candidate.stdout)
    result = elaborate("Compare", application("Solution"))
    if result.returncode:
        raise RuntimeError(result.stdout)
    return ["Solution", "Compare"]


def source(module):
    return module.replace(".", "/") + ".lean"


def output(args, cwd):
    return subprocess.check_output(args, cwd=cwd, text=True).strip()


def fetch(repo, destination, modules, hashes, mirror):
    origin, pin = SOURCES[repo]
    paths = {("lean/" if repo == "OAI" else "") + source(m): m for m in modules}
    if not mirror:
        scratch = destination.parent / repo
        subprocess.run(["git", "init", "-q", scratch], check=True)

        def git(*args, **options):
            return subprocess.run(
                ["git", *args], cwd=scratch, check=True, text=True, **options
            )

        git("remote", "add", "origin", f"https://github.com/{origin}.git")
        git("config", "remote.origin.promisor", "true")
        git("config", "remote.origin.partialclonefilter", "blob:none")
        git(
            "fetch", "-q", "--no-tags", "--depth=1", "--filter=blob:none", "origin", pin
        )
        tree = git("ls-tree", "-r", pin, capture_output=True).stdout
        blobs = {row.split("\t", 1)[1]: row.split()[2] for row in tree.splitlines()}
        git(
            "-c",
            "fetch.negotiationAlgorithm=noop",
            "fetch",
            "-q",
            "--no-tags",
            "--no-write-fetch-head",
            "--refetch",
            "--filter=blob:none",
            "--stdin",
            "origin",
            input="".join(blobs[p] + "\n" for p in paths),
        )
        git(
            "restore",
            f"--source={pin}",
            "--worktree",
            "--pathspec-from-file=-",
            input="\n".join(paths) + "\n",
            env={**os.environ, "GIT_NO_LAZY_FETCH": "1"},
        )
    for path, module in paths.items():
        data = ((mirror / source(module)) if mirror else scratch / path).read_bytes()
        if hashlib.sha256(data).hexdigest() != hashes[module]:
            raise ValueError(f"unexpected content in {module}")
        dest = destination / source(module)
        dest.parent.mkdir(exist_ok=True, parents=True)
        dest.write_bytes(data)
    print(f"Verified {len(paths)} files from {origin} at {pin}", flush=True)


def pool_bijection(plan):
    source = (plan / "MaskLawExact.lean").read_text()
    colex = (plan / "masklawexact/part1_colex.lean").read_text()
    begin = source.index(
        "section Cylinders\n\nvariable {n : ℕ}\n\ntheorem card_colexSets"
    )
    begin = source.rindex("section Order\n", 0, begin)
    bounds = source[begin : source.index("end Cylinders", begin)]
    support = colex[
        colex.index("section MaskBij") : colex.index("/-- **The colex layout.")
    ]
    bijection = colex[colex.index("theorem maskBij :") : colex.index("end MaskBij")]
    return (
        "import CandidatePool\n\nopen Finset\nopen scoped Classical\n"
        "noncomputable section\nnamespace AkitaAnnulus\n\n"
        + bounds
        + "end Cylinders\n\n"
        + support
        + bijection
        + "end MaskBij\n\nend AkitaAnnulus\n"
    )


def prepare_local(name, directory):
    plan = HERE.parent / "offset/lean-plan"
    target = directory / source(name)
    if name == "PoolBijection":
        target.write_text(pool_bijection(plan))
        return
    minimal = plan.parent / "minimal"
    if name in {"ShellRows", "ShellGrid", "ShellReps"}:
        subprocess.run(
            [sys.executable, "-I", "-B", HERE / "shell_tables.py", target], check=True
        )
        return
    if name == "ShellData":
        subprocess.run(
            [sys.executable, "-I", "-B", minimal / "shell.py", target, "ExactShell"],
            check=True,
        )
        return
    if name in {"ShellChecks", "ShellBound"}:
        shutil.copyfile(minimal / source(name), target)
        return
    archived = {
        "EarlyRows": "EarlyRows.lean",
        "ExactShell": "Filter.lean",
        "CandidatePool": "Annulus.lean",
    }
    origin = plan / archived[name] if name in archived else HERE / source(name)
    shutil.copyfile(origin, target)


def dependencies(full):
    deps, hashes, roots = {}, {}, []
    for row in (HERE / "imports.lock").read_text().splitlines():
        kind, digest, name, *parents = row.split()
        hashes[name] = digest
        deps[name] = parents
        if kind == "root":
            roots.append(name)
    deps.update(LOCAL)
    selected = {}

    def include(module):
        if module not in selected:
            selected[module] = deps[module]
            for m in selected[module]:
                include(m)

    for m in list(LOCAL) + (roots if full else []):
        include(m)
    return selected, hashes, [m for m in roots if m in selected]


def build(lean, directory, env, deps, jobs):
    def compile_one(module):
        path = source(module)
        cmd = [lean, "-j2"]
        if module.startswith(("PaperLib.", "OAI.")) or module in LOCAL:
            cmd.append("-DautoImplicit=false")
        if module.startswith("PaperLib."):
            cmd.extend(["-DrelaxedAutoImplicit=false", "-DmaxSynthPendingDepth=3"])
        if module in LOCAL:
            cmd.append("-DwarningAsError=true")
        log = (directory / path).with_suffix(".log")
        with log.open("w") as file:
            result = subprocess.run(
                [*cmd, "-o", path[:-5] + ".olean", path],
                env=env,
                cwd=directory,
                check=False,
                stdout=file,
                stderr=subprocess.STDOUT,
            )
        if result.returncode:
            raise RuntimeError(log.read_text()[:3000] + f"\nSee {log}")
        return module

    graph = graphlib.TopologicalSorter(deps)
    graph.prepare()
    pending = set()
    with concurrent.futures.ThreadPoolExecutor(max_workers=jobs) as pool:
        while graph.is_active():
            pending.update(pool.submit(compile_one, m) for m in graph.get_ready())
            done, pending = concurrent.futures.wait(
                pending, return_when=concurrent.futures.FIRST_COMPLETED
            )
            for future in done:
                graph.done(future.result())
    print(f"Built {len(deps)} modules", flush=True)


def extract_moments(directory):
    def read(name):
        return (directory / source("OAI.Analysis." + name)).read_text().splitlines(True)

    signs = read("KadisonKastler.FiniteSignFourthMoment")
    hilbert = read("KadisonKastler.HilbertSignMoments")
    (directory / "ExtractedSigns.lean").write_text(
        "import Mathlib\n"
        + "".join(signs[2:138])
        + "end\nend KadisonKastler\nend OAI\n"
        + "".join(hilbert[1:])
    )
    (directory / "ExtractedFibers.lean").write_text(
        "import Mathlib\n"
        + "".join(
            "".join(read("Littlewood." + module)[1:]) + "\n"
            for module in ["Averages", "FiniteRank", "Chunks", "DependentMoments"]
        )
    )
    return ["ExtractedSigns", "ExtractedFibers"]


def _check_entropy_scope(lean, directory, env):
    scope = directory / "EntropyScope.lean"
    stock = (directory / source("OverflowLaw")).read_text()
    analysis = (directory / source("EntropyLaw")).read_text()
    bridge = (HERE / "diagnostics/EntropyScope.lean.in").read_text()
    bridge += (HERE / "diagnostics/BandScope.lean.in").read_text()
    bridge += (HERE / "diagnostics/JointBlockScope.lean.in").read_text()
    bridge += (HERE / "diagnostics/JointMaskScope.lean.in").read_text()
    bridge += (HERE / "diagnostics/JointRawScope.lean.in").read_text()
    bridge += (HERE / "diagnostics/JointGateScope.lean.in").read_text()
    bridge += (HERE / "diagnostics/JointParityScope.lean.in").read_text()
    bridge += (HERE / "diagnostics/JointLoadScope.lean.in").read_text()
    bridge += (HERE / "diagnostics/MaskCreditScope.lean.in").read_text()
    bridge += (HERE / "diagnostics/MaskMiddleScope.lean.in").read_text()
    bridge += (HERE / "diagnostics/WindowScope.lean.in").read_text()
    bridge += (HERE / "diagnostics/OffsetTileScope.lean.in").read_text()
    bridge += (HERE / "diagnostics/SignCarryScope.lean.in").read_text()
    bridge += (HERE / "diagnostics/JointDriftScope.lean.in").read_text()
    scope.write_text(stock + analysis.removeprefix("import OverflowLaw\n") + bridge)
    subprocess.run(
        [lean, "-j2", "-DautoImplicit=false", "-DwarningAsError=true", scope.name],
        cwd=directory,
        env=env,
        check=True,
    )


def check(out, jobs, full, mirror, solution):
    pinned = frozen()
    packages = ARK / ".lake/packages"
    if output(["git", "rev-parse", "HEAD"], packages / "mathlib") != MATHLIB:
        raise RuntimeError(f"expected ArkLib Mathlib at {MATHLIB}")
    lean = Path(output(["elan", "which", "lean"], ARK))
    if "version 4.36.0," not in output([lean, "--version"], ARK):
        raise RuntimeError("expected Lean 4.36.0")
    sweep = ARK / ".lake/build/bin/axiomsweep"
    if not sweep.is_file():
        raise RuntimeError("run lake build axiomsweep at the ArkLib root")
    out.mkdir(parents=True, exist_ok=False)
    directory = out / "lean"
    directory.mkdir()
    deps, hashes, roots = dependencies(full)
    groups = collections.defaultdict(list)
    for name in deps:
        if name in LOCAL:
            prepare_local(name, directory)
        else:
            groups[name.split(".")[0]].append(name)
    if full:
        for row in (HERE / "imports.lock").read_text().splitlines():
            kind, _, name, *_ = row.split()
            if kind == "source":
                groups["OAI"].append(name)
    for repo, modules in groups.items():
        fetch(repo, directory, modules, hashes, mirror)
    if full:
        for name in extract_moments(directory):
            roots.append(name)
            deps[name] = []
    leanpath = os.pathsep.join(
        map(str, [directory, *packages.glob("*/.lake/build/lib/lean")])
    )
    env = dict(
        os.environ,
        LEAN_PATH=leanpath,
        LEAN_NUM_THREADS="2",
        LEAN_SYSROOT=str(lean.parents[1]),
        PATH=str(lean.parent) + os.pathsep + os.environ["PATH"],
    )
    build(lean, directory, env, deps, jobs)
    candidate = compare(lean, directory, env, pinned, solution)
    _check_entropy_scope(lean, directory, env)
    for label, targets in [("external", roots), ("original", list(LOCAL) + candidate)]:
        report = out / (label + ".json")
        flags = [v for target in targets for v in ("--root", target)]
        subprocess.run(
            [sweep, *flags, "--check", "--out", report],
            cwd=directory,
            env=env,
            check=True,
        )
        data = json.loads(report.read_text())
        if {row["module"] for row in data["declarations"]} != set(targets):
            raise RuntimeError(f"incomplete sweep of {label}")
        print(
            label,
            len(targets),
            "modules",
            data["declarationCount"],
            "declarations",
            flush=True,
        )


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("out", type=Path)
    parser.add_argument("--jobs", type=int, default=4)
    parser.add_argument("--all", action="store_true")
    parser.add_argument("--mirror", type=Path)
    parser.add_argument("--solution", type=Path)
    options = parser.parse_args()
    check(
        options.out.resolve(),
        options.jobs,
        options.all,
        options.mirror,
        options.solution,
    )
