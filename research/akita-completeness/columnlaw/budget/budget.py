"""Price one L3 column when some T2 image cells have no law.

Run in a directory staged by slices/reconstruct.sh that also holds inputs.json
and the six .second files, as for columnlaw/coupling.py. Needs numpy.
Floating point: a measurement, not a certificate.

Cell classes follow columnlaw/images/uncovered.md section 1: F blocks 12, 13, 16-22,
N blocks 6-9, 14, 15, 29, P the rest. F cells are always independent reference cells.
"""
import json
import sys
from collections import defaultdict
from itertools import product
from pathlib import Path

import numpy as np

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
sys.path[:0] = [str(HERE.parent), str(ROOT / "directl3")]
import coupling  # noqa: E402
from direct import N, UNIT, certificates  # noqa: E402
from marginal import allowance  # noqa: E402

coupling.CENTERS = np.arange(38000, 100001, 50)
C0 = int(coupling.CENTERS[0])
CELL_MAX = 14336
F_BLOCKS = {12, 13, *range(16, 23)}
N_BLOCKS = {6, 7, 8, 9, 14, 15, 29}
TYPE_COUNTS = {(4, 1, 3, 0): 96, (4, 2, 1, 1): 32, (4, 2, 2, 0): 32, (5, 1, 2, 2): 160,
               (5, 1, 3, 1): 48, (5, 2, 1, 2): 16, (5, 2, 2, 1): 128}
LIMITS = {"D2 exhaustion": 1498000, "Dinit exhaustion": 1492000,
          "D2 .98 test": 1419000, "Dinit .98 test": 1413000}
TWO_CONSTRAINT_PREFIXES = ("separate", "two", "repeat", "constant", "alternating", "field")


def column_type(j):
    blocks = [c // 80 for c in range((j - 3312) % 512, 2400, 512)]
    f = sum(b in F_BLOCKS for b in blocks)
    n = sum(b in N_BLOCKS for b in blocks)
    return len(blocks), f, len(blocks) - f - n, n


def digit_laws():
    digit = np.zeros(65)
    for d in range(-8, 8):
        digit[d * d] += 1 / 16
    return digit


def scaled(law, w):
    out = np.zeros(w * (len(law) - 1) + 1)
    out[::w] = law
    return out


def power(p, n):
    out = np.array([1.0])
    for _ in range(n):
        out = np.convolve(out, p)
    return out


def shifted(law, s):
    return np.concatenate([np.zeros(s), law])


def comonotone_sum(p, q):
    """Law of X+Y for X~p, Y~q coupled through one uniform variable.

    Survival sums run from the top, so the upper tail keeps full resolution.
    """
    sp, sq = np.cumsum(p[::-1]), np.cumsum(q[::-1])
    sp[-1] = sq[-1] = 1.0
    cuts = np.union1d(sp, sq)
    mass = np.diff(np.concatenate([[0.0], cuts]))
    i = np.searchsorted(sp, cuts, side="left").clip(max=len(p) - 1)
    j = np.searchsorted(sq, cuts, side="left").clip(max=len(q) - 1)
    out = np.bincount((len(p) - 1 - i) + (len(q) - 1 - j), weights=mass,
                      minlength=len(p) + len(q) - 1)
    assert abs(out.sum() - 1) < 1e-12
    return out


def central(law, p, mean=None):
    x = np.arange(len(law), dtype=float)
    m = law @ x if mean is None else mean
    return float(law @ np.abs(x - m) ** p)


class Laws:
    def __init__(self):
        digit = digit_laws()
        self.cell = coupling.cell_law()
        self.ind = {0: np.ones(1)}
        for m in range(1, 6):
            self.ind[m] = np.convolve(self.ind[m - 1], self.cell)
        # uncovered.md section 4: one small CRT factor tied, weights merged in pairs.
        self.tied = np.convolve(power(scaled(digit, 2), 16), power(scaled(digit, 4), 48))
        # c dependent weight-two words merged onto one weight-two word, or held at 128 each.
        self.pile = {c: np.convolve(np.convolve(power(digit, 32), power(scaled(digit, 2), 95 - c)),
                                    scaled(digit, 2 + 2 * c)) for c in (1, 8, 64)}
        self.const = {c: shifted(np.convolve(power(digit, 32), power(scaled(digit, 2), 96 - c)),
                                 128 * c) for c in (1, 8, 64)}
        x = np.arange(len(self.cell), dtype=float)
        self.mu = float(self.cell @ x)
        self.raw = {p: float(self.cell @ x ** p) for p in (2, 4)}
        self.cen = {p: central(self.cell, p) for p in (2, 4, 8)}
        for law, mean, sd in ((self.cell, 4816, 396.7), (self.tied, 4816, 561.0)):
            assert abs(law.sum() - 1) < 1e-12
            assert abs(law @ np.arange(len(law)) - mean) < 1e-6
            assert abs(central(law, 2) ** .5 - sd) < .05

    def variants(self, n, free):
        """Named column-sum laws for a column of n cells of which `free` are P or N cells."""
        out = {"independent": self.ind[n]}
        for k in range(1, free + 1):
            rest = self.ind[n - k]
            block = scaled(self.cell, k)
            out[f"A{k}"] = comonotone_sum(block, rest)
            out[f"B{k}"] = np.convolve(block, rest)
            out[f"zero{k}"] = rest
            out[f"max{k}"] = shifted(rest, CELL_MAX * k)
            out[f"tied{k}"] = np.convolve(power(self.tied, k), rest)
        for c in (1, 8, 64):
            out[f"pile{c}"] = np.convolve(self.pile[c], self.ind[n - 1])
            out[f"const{c}"] = np.convolve(self.const[c], self.ind[n - 1])
        size = CELL_MAX * n + 1
        names = list(out)
        matrix = np.zeros((len(names), size))
        for r, name in enumerate(names):
            assert len(out[name]) <= size and abs(out[name].sum() - 1) < 1e-9, name
            matrix[r, :len(out[name])] = out[name]
        return names, matrix


def convex_majorant(curve):
    g = curve.copy()
    for i in range(2, len(g)):
        g[i] = max(g[i], 2 * g[i - 1] - g[i - 2])
    assert (g >= curve).all() and (np.diff(g, 2) >= -1e-9).all()
    return g


def step_cost(curve, base, shift, size):
    return coupling.charge(curve, base, shift + np.arange(size))


def upper_cost(major, shift, size):
    """A convex nondecreasing function of the sum that dominates the step cost."""
    position = (shift + np.arange(size) - C0) / 50 + 1
    assert position.max() <= len(major) - 1
    return np.interp(position, np.arange(len(major)), major)


GOLDEN = (5 ** .5 - 1) / 2


def moment_sup(h, constraints, steps=28):
    """sup E h(X) over laws on the grid with E f(X) <= c for each (f, c, scale).

    Dual: min over multipliers lam >= 0 of sum lam*c + max(h - sum lam*f), by nested
    golden-section search on log lam. Every value the search visits is an upper bound.
    """
    if not constraints:
        return float(h.max())
    f, c, scale = constraints[0]
    rest = constraints[1:]
    top = float(h.max() - h.min()) or 1.0

    def value(t):
        lam = np.exp(t)
        return lam * c + moment_sup(h - lam * f, rest, steps)

    a, b = np.log(top / scale) - 21, np.log(top / scale) + 7
    x1, x2 = b - GOLDEN * (b - a), a + GOLDEN * (b - a)
    v1, v2 = value(x1), value(x2)
    best = min(moment_sup(h, rest, steps), v1, v2)
    for _ in range(steps):
        if v1 <= v2:
            b, x2, v2 = x2, x1, v1
            x1 = b - GOLDEN * (b - a)
            v1 = value(x1)
            best = min(best, v1)
        else:
            a, x1, v1 = x1, x2, v2
            x2 = a + GOLDEN * (b - a)
            v2 = value(x2)
            best = min(best, v2)
    return float(best)


def golden_batch(value, low, steps):
    """Minimise value(t) over t in [low, low+28] for a batch; returns the least value seen."""
    a, b = low, low + 28
    x1, x2 = b - GOLDEN * (b - a), a + GOLDEN * (b - a)
    v1, v2 = value(x1), value(x2)
    best = np.minimum(v1, v2)
    for _ in range(steps):
        left = v1 <= v2
        a, b = np.where(left, a, x1), np.where(left, x2, b)
        new = np.where(left, b - GOLDEN * (b - a), a + GOLDEN * (b - a))
        fresh = value(new)
        x1, x2, v1, v2 = (np.where(left, new, x2), np.where(left, x1, new),
                          np.where(left, fresh, v2), np.where(left, v1, fresh))
        best = np.minimum(best, fresh)
    return best


def conditional_step(table, dev, fourth, steps=22):
    """For each row w of table: sup E w(X) over laws with E dev(X) <= 0 and E dev(X)^4 <= fourth."""
    top = np.ptp(table, axis=1)
    top[top == 0] = 1.0
    width = fourth ** .25

    def inner(g):
        return np.minimum(g.max(axis=1), golden_batch(
            lambda t: (g - np.exp(t)[:, None] * dev[None, :]).max(axis=1), np.log(top / width) - 21, steps))

    def outer(t):
        lam = np.exp(t)
        return lam * fourth + inner(table - lam[:, None] * dev[None, :] ** 4)

    return np.minimum(inner(table), golden_batch(outer, np.log(top / fourth) - 21, steps))


def sequential(h, k, laws):
    """k cells in turn, each with conditional mean and central fourth moment at most the reference."""
    reach = CELL_MAX // 50
    dev = 50.0 * np.arange(reach + 1) - laws.mu
    for _ in range(k):
        h = conditional_step(np.lib.stride_tricks.sliding_window_view(h, reach + 1), dev, laws.cen[4])
    return float(h[0])


def moment_models(laws, curve, base, shift, n, free, both, sampled):
    """Worst charges when the P and N cells are known only through moments."""
    out = {}
    full = (N * UNIT - base) / UNIT
    first = int(np.ceil((shift - C0) / 50))

    def cur(indices):
        return np.where(indices < len(curve), curve[indices.clip(0, len(curve) - 1)], full)

    for k in range(1, free + 1):
        rest = laws.ind[n - k]
        bins = np.ceil((shift + np.arange(len(rest)) - C0) / 50).astype(int) - first
        mass = np.bincount(bins, weights=rest)
        steps = CELL_MAX * k // 50
        h = np.correlate(cur(first + np.arange(len(mass) + steps)), mass, "valid")
        x = 50.0 * np.arange(steps + 1)
        dev = x - k * laws.mu
        sd, w4, w8 = (k * laws.cen[p] ** (1 / p) for p in (2, 4, 8))
        mean = (dev, 0.0, sd)
        var1, var2 = (dev ** 2, sd ** 2, sd ** 2), (dev ** 2, 2 * sd ** 2, sd ** 2)
        cen4, cen8 = (dev ** 4, w4 ** 4, w4 ** 4), (dev ** 8, w8 ** 8, w8 ** 8)
        cases = {
            "raw2": [(x ** 2, k ** 2 * laws.raw[2], k ** 2 * laws.raw[2])],
            "raw4": [(x ** 4, k ** 4 * laws.raw[4], k ** 4 * laws.raw[4])],
            "var1": [var1], "var2": [var2], "cen4": [cen4], "cen8": [cen8],
            "mean+var1": [var1, mean], "mean+var2": [var2, mean], "mean+cen4": [cen4, mean],
            "var1+cen4": [cen4, var1],
        }
        if both:
            cases["mean+var1+cen4"] = [cen4, var1, mean]
        for name, cons in cases.items():
            out[f"B{k}:{name}"] = moment_sup(h, cons)
        if both:
            out[f"B{k}:seq-mean+cen4"] = sequential(h, k, laws)
            if k == 1:
                assert abs(out["B1:seq-mean+cen4"] / out["B1:mean+cen4"] - 1) < 2e-3
        # Arbitrary coupling with the rest: Minkowski bound on the whole column sum.
        steps = CELL_MAX * n // 50
        total = 50.0 * np.arange(steps + 1) - n * laws.mu
        cost = cur(first + np.arange(steps + 1))
        for p in (2, 4, 8):
            norm = k * laws.cen[p] ** (1 / p) + central(rest, p) ** (1 / p)
            bound = (np.abs(total) ** p, norm ** p, norm ** p)
            out[f"A{k}:norm{p}"] = moment_sup(cost, [bound])
            if p < 8:
                out[f"A{k}:mean+norm{p}"] = moment_sup(cost, [bound, (total, 0.0, norm)])
    if both and sampled:
        # The other order: the cell is bounded given the lawful cells of its column.
        rest = laws.ind[n - 1]
        bins = np.ceil((shift + np.arange(len(rest)) - C0) / 50).astype(int) - first
        mass = np.bincount(bins, weights=rest)
        reach = CELL_MAX // 50
        table = np.lib.stride_tricks.sliding_window_view(cur(first + np.arange(len(mass) + reach)), reach + 1)
        out["reverse1:mean+cen4"] = float(mass @ conditional_step(table, 50.0 * np.arange(reach + 1) - laws.mu,
                                                                  laws.cen[4]))
    return out


def ppb(x):
    return int(round(x * 1e9))


def pareto(assignments):
    return [a for a in assignments
            if not any(b != a and all(y >= x for x, y in zip(a, b)) for b in assignments)]


def budget(name, model, mean, cost):
    """mean: independent mean charge. cost[type][k]: added mean charge, already weighted by count/512."""
    types = sorted(TYPE_COUNTS)
    ranges = [range(t[0] - t[1] + 1) for t in types]
    everything = sum(cost[t][t[0] - t[1]] for t in types)
    print(f"{name} {model} independent {ppb(mean)} all_P_and_N_arbitrary {ppb(mean + everything)}")
    feasible = {}
    for label, limit in LIMITS.items():
        room = limit / 1e9 - mean
        ok = [a for a in product(*ranges) if sum(cost[t][k] for t, k in zip(types, a)) <= room]
        cells = max((sum(TYPE_COUNTS[t] * k for t, k in zip(types, a)) for a in ok), default=-1)
        print(f"{name} {model} limit {label} {limit} room {ppb(room)} feasible_assignments {len(ok)}"
              f" max_arbitrary_cells {cells} min_cells_needing_law {1680 - cells}")
        feasible[label] = set(ok)
    return feasible


def main(couplings_only=False):
    if not __debug__:
        raise RuntimeError("assertions required")
    types = sorted(TYPE_COUNTS)
    tally = defaultdict(int)
    for j in range(N):
        tally[column_type(j)] += 1
    assert dict(tally) == TYPE_COUNTS
    assert sum(c * (t[2] + t[3]) for t, c in TYPE_COUNTS.items()) == 1680
    laws = Laws()
    print(f"reference cell mean {laws.mu:.1f} sd {laws.cen[2] ** .5:.1f} fourth-moment width"
          f" {laws.cen[4] ** .25:.1f} eighth {laws.cen[8] ** .125:.1f}; tied-factor sd"
          f" {central(laws.tied, 2) ** .5:.1f}")
    for c in (1, 8, 64):
        print(f"pile{c} cell mean {laws.pile[c] @ np.arange(len(laws.pile[c])):.1f} sd"
              f" {central(laws.pile[c], 2) ** .5:.1f}; const{c} cell mean"
              f" {laws.const[c] @ np.arange(len(laws.const[c])):.1f} sd {central(laws.const[c], 2) ** .5:.1f}")
    tables = {n: laws.variants(n, n - 1) for n in (4, 5)}
    lines = {base: coupling.buffered_lines(base) for base in coupling.BASES}
    data = json.loads(Path("inputs.json").read_text())
    print("types are cells:F:P:N. Charges are means in ppb of the price unit.")
    print("step = cost as in coupling.py; upper = convex cost that dominates it (one grid step later).")
    common = {}
    summary = {}
    for name, (cells, rows) in data.items():
        widths = {j: w for j, _, w in certificates(name, cells, rows)}
        both = name in TWO_CONSTRAINT_PREFIXES
        sums = defaultdict(lambda: defaultdict(lambda: np.zeros(2)))
        moments = defaultdict(lambda: defaultdict(float))
        worst_gap = reverse = 0.0
        for j, u, _v, _w in rows:
            kind = column_type(j)
            n, free = kind[0], kind[0] - kind[1]
            base = allowance(j)
            curve = coupling.charge_curve(lines[base], base, widths[j], True)
            assert (np.diff(curve) >= 0).all()
            major = convex_majorant(curve)
            worst_gap = max(worst_gap, float((major / curve).max()))
            names, matrix = tables[n]
            size = matrix.shape[1]
            step = step_cost(curve, base, u - 224, size)
            upper = upper_cost(major, u - 224, size)
            assert (upper >= step - 1e-12).all()
            values = np.stack([matrix @ step, matrix @ upper], axis=1)
            for vname, value in zip(names, values):
                if vname[-1].isdigit() and vname.rstrip("0123456789") in ("A", "B", "zero", "max", "tied") \
                        and int(vname.lstrip("ABzeromaxtid")) > free:
                    continue
                sums[kind][vname] += value
            if couplings_only:
                continue
            for mname, value in moment_models(laws, curve, base, u - 224, n, free, both, j % 8 == 0).items():
                if mname.startswith("reverse"):
                    reverse += value
                else:
                    moments[kind][mname] += value
        print(f"{name} largest ratio of convex majorant to charge curve on the grid {worst_gap:.4f}")
        for kind in types:
            count = TYPE_COUNTS[kind]
            label = ":".join(map(str, kind))
            for vname, value in sums[kind].items():
                print(f"{name} type {label} columns {count} {vname} step {ppb(value[0] / count)}"
                      f" upper {ppb(value[1] / count)}")
            for mname, value in moments[kind].items():
                print(f"{name} type {label} columns {count} {mname} {ppb(value / count)}")
        mean = sum(sums[t]["independent"] for t in types) / N
        print(f"{name} all columns independent step {ppb(mean[0])} upper {ppb(mean[1])}")
        summary[name] = {"independent": mean[0], "independent:upper": mean[1]}

        def everywhere(pick):
            return sum(pick(t) for t in types) / N

        for prefix in ("A", "B", "zero", "max", "tied"):
            for depth in ("one", "all"):
                def pick(t, prefix=prefix, depth=depth):
                    return sums[t][f"{prefix}{1 if depth == 'one' else t[0] - t[1]}"]
                total = everywhere(pick)
                print(f"{name} every column, {depth} P/N cell(s) {prefix} step {ppb(total[0])}"
                      f" upper {ppb(total[1])}")
                summary[name][f"{prefix}:{depth}"] = total[0]
                summary[name][f"{prefix}:{depth}:upper"] = total[1]
        for vname in ("pile1", "pile8", "pile64", "const1", "const8", "const64"):
            total = everywhere(lambda t, vname=vname: sums[t][vname])
            print(f"{name} every column, one cell {vname} step {ppb(total[0])} upper {ppb(total[1])}")
            summary[name][f"{vname}:one"] = total[0]
        for letter in "AB":
            for label, pick in (("all P cells", lambda t: t[2]), ("all N cells", lambda t: t[3])):
                total = everywhere(lambda t: sums[t][f"{letter}{pick(t)}" if pick(t) else "independent"])
                print(f"{name} every column, {label} {letter} step {ppb(total[0])} upper {ppb(total[1])}")
                summary[name][f"{letter}:{label}"] = total[0]
                summary[name][f"{letter}:{label}:upper"] = total[1]
        if both and not couplings_only:
            total = 8 * reverse / N
            print(f"{name} every column, one P/N cell moment mean+cen4 given the lawful cells,"
                  f" from the 64 columns with j%8=0: {ppb(total)}")
        suffixes = sorted({m.split(":")[1] for t in types for m in moments[t]})
        for suffix in suffixes:
            model = "A" if "norm" in suffix else "B"
            for depth in ("one", "all"):
                total = everywhere(lambda t: moments[t][f"{model}{1 if depth == 'one' else t[0] - t[1]}:{suffix}"])
                print(f"{name} every column, {depth} P/N cell(s) moment {model}:{suffix} {ppb(total)}")
                summary[name][f"{model}:{suffix}:{depth}"] = total
        for model, column in (("A", 0), ("B", 0), ("A-upper", 1), ("B-upper", 1)):
            letter = model[0]
            base_mean = float(mean[column])
            cost = {t: [0.0] + [float(sums[t][f"{letter}{k}"][column] - sums[t]["independent"][column]) / N
                                for k in range(1, t[0] - t[1] + 1)] for t in types}
            for t in types:
                print(f"{name} {model} type {':'.join(map(str, t))} added mean charge by k",
                      *(ppb(c) for c in cost[t][1:]), "multiplier of the type's charge",
                      *(f"{float(sums[t][f'{letter}{k}'][column] / sums[t]['independent'][column]):.2f}"
                        for k in range(1, t[0] - t[1] + 1)))
            for label, ok in budget(name, model, base_mean, cost).items():
                key = model, label
                common[key] = ok if key not in common else common[key] & ok
    print("assignments (k per type, types in the order", " ".join(":".join(map(str, t)) for t in types),
          ") feasible on all six prefixes; maximal ones listed")
    for (model, label), ok in common.items():
        best = pareto(sorted(ok))
        cells = max((sum(TYPE_COUNTS[t] * k for t, k in zip(types, a)) for a in ok), default=-1)
        print(f"{model} {label}: feasible {len(ok)} max_arbitrary_cells {cells}"
              f" min_cells_needing_law {1680 - cells} maximal", *("".join(map(str, a)) for a in best))
    print("summary: mean charge in ppb, minimum and maximum over the prefixes; ratio to the"
          " independent charge of the same prefix; then for each limit the largest share of"
          " columns, in percent, that may carry the assumption on every prefix (independent"
          " charge on the others)")
    for key in summary["field"]:
        names = [name for name in summary if key in summary[name]]
        reference = "independent:upper" if key.endswith(":upper") else "independent"
        values = [summary[name][key] for name in names]
        ratios = [summary[name][key] / summary[name][reference] for name in names]
        shares = []
        for limit in LIMITS.values():
            share = min((limit / 1e9 - summary[name][reference]) / (summary[name][key] - summary[name][reference])
                        if summary[name][key] > summary[name][reference] else 1.0 for name in names)
            shares.append(f"{100 * min(1.0, max(0.0, share)):.1f}")
        print(f"summary {key} {ppb(min(values))} {ppb(max(values))} ratio {min(ratios):.3f} {max(ratios):.3f}"
              f" prefixes {len(names)} shares", *shares)


if __name__ == "__main__":
    if sys.argv[1:] not in ([], ["--couplings-only"]):
        raise SystemExit("usage: budget.py [--couplings-only]")
    main(bool(sys.argv[1:]))
