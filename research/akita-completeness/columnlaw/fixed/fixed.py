"""Split each L3 column into fixed and available T2 image cells and reprice it.

Run in a directory made by stage.sh. Needs numpy. Floating point, as in
columnlaw/coupling.py: a measurement, not a certificate.
"""
import csv
import json
import sys
from collections import Counter
from hashlib import sha256
from pathlib import Path
from runpy import run_path

import numpy as np

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
sys.path[:0] = [str(HERE.parent), str(ROOT / "slices")]
from coupling import BASES, buffered_lines, cell_law, charge, charge_curve  # noqa: E402
from direct import N, certificates  # noqa: E402
from marginal import allowance  # noqa: E402

NAMES = ("signed", "dense", "single", "left", "right", "zero", "scatter6", "scatter56",
         "constant", "alternating", "field", "scatterRankOne", "scatterEdge")
VARIANTS = ("actual", "a_fixed_actual", "b_fixed_independent", "c_fixed_comonotone",
            "all_comonotone")


def available_images(name, digests):
    assert sha256(Path(name + ".free").read_bytes()).hexdigest() == digests[name], name
    images = set()
    for line in Path(name + ".free").read_text().splitlines():
        b, a, _ = map(int, line.split())
        images.add(10 * b + a)
    return images


def cell_kinds(name, free):
    """Kind of each of the 2400 cells: available, fixed, or zero when its S2 block is zero."""
    source = np.frombuffer(Path(name + ".source").read_bytes(), dtype=np.int8)
    assert source.size == 30 * 1024 * 128
    zero = {b for b in range(30) if not source[131072 * b:131072 * (b + 1)].any()}
    assert not any(u // 10 in zero for u in free)
    return ["available" if c // 8 in free else "zero" if c // 80 in zero else "fixed"
            for c in range(2400)]


def image_cells(name):
    data = np.frombuffer(Path(name + ".bin").read_bytes(), dtype=np.int8).astype(np.int64)
    assert data.size == 12 * 512 * 128
    return [int(x) for x in (data.reshape(-1, 128) ** 2).sum(axis=1)[3312:5712]]


def column_cells(j):
    return list(range((j - 3312) % 512, 2400, 512))


class Laws:
    def __init__(self):
        self.cell = cell_law()
        self.sums = {0: np.ones(1)}
        self.comonotone = {}

    def independent(self, n):
        if n not in self.sums:
            self.sums[n] = np.convolve(self.independent(n - 1), self.cell)
        return self.sums[n]

    def mixed(self, shared, free):
        """Law of shared * Y plus free independent cells, Y one reference cell."""
        key = shared, free
        if key not in self.comonotone:
            spread = np.zeros(shared * (len(self.cell) - 1) + 1)
            spread[::shared] = self.cell
            self.comonotone[key] = np.convolve(spread, self.independent(free))
        return self.comonotone[key]


def column_charges(laws, curve, base, shift, cells, fixed, free, zero):
    def mean(law, offset):
        return float(law @ charge(curve, base, shift + offset + np.arange(len(law))))
    fixed_sum = sum(cells[c] for c in fixed + zero)
    total = fixed_sum + sum(cells[c] for c in free)
    n, m = len(fixed) + len(free), len(fixed)
    return (charge(curve, base, np.array([shift + total]))[0],
            mean(laws.independent(len(free)), fixed_sum),
            mean(laws.independent(n), 0),
            mean(laws.mixed(m, len(free)), 0) if m > 1 else mean(laws.independent(n), 0),
            mean(laws.mixed(n, 0), 0))


def concave_steps(laws, curve, base, shift, free):
    """Negative second differences of s -> E charge(shift + s + free cells), s on a 50 grid.

    Where this is convex, the comonotone pair is the worst coupling of two
    reference cells (convex order), so variant c is then the worst case.
    """
    law = laws.independent(free)
    g = np.array([law @ charge(curve, base, shift + s + np.arange(len(law)))
                  for s in range(5000, 14501, 50)])
    return int((g[2:] - 2 * g[1:-1] + g[:-2] < 0).sum())


def failed_checks(name, cells, rows):
    """Columns failing each premise that direct.certificates asserts."""
    def records(ext):
        return [tuple(map(int, line.split())) for line in Path(name + ext).read_text().splitlines()]
    second, parity = records(".second"), records(".min")
    failures = Counter()
    for j, u, v, w in rows:
        _, p, t, low = second[171 * (j - 1) % 512]
        failures["transitions<500"] += min(parity[171 * j % 512][1:]) < 500
        failures["second_harmonic"] += not (low >= 0 and 0 <= p <= 10**6 and 0 <= t <= 16 * 10**9)
        failures["v>31617"] += v > 31617
        failures["width"] += w + 199 > (1419 if j < 240 else 1299)
        failures["center>54000"] += u - 224 + sum(cells[(j - 3312) % 512::512]) > 54000
    return " ".join(f"{k}:{c}" for k, c in failures.items() if c)


def stats(values):
    v = np.array(values, dtype=float)
    return f"n {v.size} mean {v.mean():.1f} sd {v.std():.1f} max {int(v.max())}" if v.size else "n 0"


def main(names):
    stored = json.loads(Path("inputs.json").read_text())
    bounds = run_path(str(ROOT / "slices/examples.py"))["bounds"]
    with open(ROOT / "variance/results.tsv") as f:
        digests = {r["case"]: r["free_sha256"] for r in csv.DictReader(f, delimiter="\t")}
    laws = Laws()
    lines = {base: buffered_lines(base) for base in BASES}
    reference = laws.cell
    support = np.arange(len(reference))
    mu = float(reference @ support)
    print(f"reference cell mean {mu:.1f} sd {float(np.sqrt(reference @ (support - mu) ** 2)):.1f}")
    print("charges are buffered means in ppb of the price unit; limits 1498000 (D_2) and 1492000 (D_init)")
    for name in names:
        free = available_images(name, digests)
        cells = image_cells(name)
        kind = cell_kinds(name, free)
        split = [(j, *([c for c in column_cells(j) if kind[c] == k]
                       for k in ("fixed", "available", "zero"))) for j in range(N)]
        print(f"{name} available_images {len(free)}, .free digest as in variance/results.tsv")
        for label, count in (("unavailable", lambda f, z: len(f) + len(z)),
                             ("fixed_nonzero", lambda f, z: len(f))):
            tally = Counter(count(f, z) for _, f, _, z in split)
            print(f"{name} columns by {label} cells", " ".join(f"{m}:{tally[m]}" for m in range(6)))
        for k in ("fixed", "available", "zero"):
            print(f"{name} energy {k}", stats([cells[c] for c in range(2400) if kind[c] == k]))
        rows = [list(r) for r in bounds(name)]
        if name in stored:
            assert stored[name] == [cells, rows], name
            print(f"{name} cells and rows equal inputs.json")
        try:
            widths = {j: w for j, _, w in certificates(name, cells, rows)}
        except AssertionError:
            print(f"{name} direct.certificates fails, no charge; failing columns",
                  failed_checks(name, cells, rows))
            continue
        totals = np.zeros(len(VARIANTS))
        concave = 0
        for (j, fixed, avail, zero), (_, u, _v, _w) in zip(split, rows):
            base = allowance(j)
            curve = charge_curve(lines[base], base, widths[j], True)
            totals += column_charges(laws, curve, base, u - 224, cells, fixed, avail, zero)
            if len(fixed) == 2:
                concave += concave_steps(laws, curve, base, u - 224 + sum(cells[c] for c in zero),
                                         len(avail)) > 0
        print(f"{name} columns with two fixed cells whose charge, averaged over the available"
              f" cells, is not convex for fixed sums 5000..14500: {concave}")
        print(f"{name} charge", " ".join(f"{v} {int(round(t / N * 1e9))}"
                                         for v, t in zip(VARIANTS, totals)))


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("assertions required")
    main(sys.argv[1:] or NAMES)
