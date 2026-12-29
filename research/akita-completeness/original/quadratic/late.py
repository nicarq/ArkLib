"""Prove sufficient cutoffs with rational arithmetic. Optionally test recorded inputs."""

import argparse
import csv
import hashlib
import sys
from fractions import Fraction as Q
from math import comb, isqrt, prod
from pathlib import Path

sys.dont_write_bytecode = True
sys.path.insert(0, str(Path(__file__).resolve().parent))
from history import BASE, correlations, decode, encode

D = 128
W = 31
P = Q(W, D)
A = P * 30 / 127
A3 = A * 29 / 126
A4 = A3 * 28 / 125
ALPHA = Q(13, 20)
POOL = Q(9927, 10000)
MAX_Z = 210000
GRID = 10**12
LIMITS = {
    4: (8, 256, 776026197, 30, 12, 40, 50, 17),
    5: (7, 128, 1457283367, 25, 10, 35, 5, Q(13, 2)),
    6: (5, 128, 1135350370, 50, 28, 65, 10, 11),
}


BROAD = {
    4: (40, 15, 50, 50, Q(35, 2)),
    5: (30, 15, 45, 10, Q(13, 2)),
    6: (60, 40, 70, 20, 15),
}
SHIFTED = {
    4: (Q("14.5"), Q(".05"), Q("3.21")),
    5: (Q("4.75"), Q(".16"), Q("1.92")),
    6: (Q("8.9"), Q(".16"), Q("2.68")),
}


def upper_sqrt(x):
    s = isqrt(int(x * GRID**2))
    return Q(s + 1, GRID)


def gram_bound(r, h, g, t, rows=None):
    b = P - 3 * A
    assert b >= 0 and A3 >= 3 * A4 and A - 6 * A3 + 9 * A4 >= 0
    m = (
        12 * A4 * (1 + 4 * t) + (48 * (A3 - 3 * A4) + 8 * (A - 6 * A3 + 9 * A4)) / D
    ) / (4 * A**2)
    u = 1 + 2 * A * (t - Q(1, D)) / P**2
    j = (3 * A * u / P**2 + b / (P**3 * D)) / ALPHA**2
    ell = 3 * max(u / ALPHA, 1 + 4 * t)
    q = 2 * A * upper_sqrt(t / 2) / (ALPHA * P**2)
    aa = (
        ell
        + max(0, j - ell) * h
        + m * r**2 / ALPHA
        + 6 * upper_sqrt((u - 1) * m) * r * g / ALPHA
    )
    bb = 6 * (1 + q * g)
    cc2 = 16 * 2 * A / ALPHA * t * upper_sqrt(t / 2) * 24 / P**2
    if rows:
        v = (u - 1) / ALPHA
        jj = 3 * A * (1 + v) / (ALPHA * P**2) + b / (ALPHA**2 * P**3 * D)
        assert 3 * v - 12 * t < 0
        f = (
            3
            + 12 * t
            + max(0, jj - 3 - 6 * v + 12 * t) * h
            + (3 * v - 12 * t) * 4 / rows
        )
        aa = f + m * r**2 / ALPHA + 6 * upper_sqrt(v * m / ALPHA) * r * g
        ell = min(g, Q(1, 2))
        cc2 = 144 * 2 * A / ALPHA * t * upper_sqrt(t / 2) * 4 * ell * (1 - ell) / P**2
    return aa, bb, cc2


def l4_range(energy):
    t = Q(1021, 1000)
    top = (7 * 16**2 + 1) * 224
    c = ((t**32 + t**-32) / 2 - 1) / (32**2 * 8 * D)
    secant = 256 + ((1 + c * top) ** (8 * W) - 1) * energy / top
    return D * (t**-2016 + t**-2081) * secant / ALPHA**8


def taylor(x, n):
    term = total = Q(1)
    for k in range(1, n + 1):
        term *= x / k
        total += term
    return total, term


def l5_range(z):
    v, t, c = 150000, 1800, 300
    lam = Q(7, 2 * v) + Q(t**2 - c**2, 2 * v**2)
    assert lam == Q(7, 75000)
    exponent = Q(t * t - c * c, 2 * v) + lam * v
    assert exponent == Q(49, 2)
    low, _ = taylor(exponent, 120)
    prefactor = 6 * v**3 * upper_sqrt(Q(v, 2 * Q(314, 100))) / (t + c) ** 4 / low
    return (
        D**2
        * (Q(1, (2016 - t) ** 3) + Q(1, (2081 - t) ** 3))
        * prefactor
        * z
        / ALPHA**7
    )


def exponential(a):
    x = Q(7 * a * a, 75000)
    assert x < Q(2, 5)
    total, term = taylor(x, 18)
    upper = total + term * x / 19 / (1 - x / 20)
    return -(-upper * GRID // 1)


def selected_test(src):
    weights = [exponential(a) for a in range(65)]
    cells = [
        sum(weights[abs(v)] for v in src[k : k + D]) for k in range(0, len(src), D)
    ]
    assert len(cells) == 7 * D
    return Q(sum(prod(cells[j::D]) ** W for j in range(D)), D * (D * GRID) ** (7 * W))


def power(c):
    assert D * max(map(abs, c)) ** 2 < BASE // 2
    poly = decode(encode(c) * encode(c[::-1]))
    auto = [poly[D - 1]] + [poly[D - 1 + k] - poly[k - 1] for k in range(1, D)]
    f = D * auto[0]
    return f, Q(D * sum(x * x for x in auto), f * f) if f else 0


def metrics(stage, src):
    n, cols, _, *_ = LIMITS[stage]
    blocks = correlations(n, cols, src)
    degree = [0] * n
    t = diag = edges = largest = 0
    for (i, j), c in blocks.items():
        if i == j:
            c[0] = 0
        f, tk = power(c)
        t = max(t, tk)
        if i == j:
            diag += f
        else:
            degree[i] += f
            degree[j] += f
            edges += f
            largest = max(largest, f)
    assert edges > 0
    r = 2 * A * diag / (4 * P**2 * edges)
    return (
        sum(x * x for x in src),
        r,
        Q(largest, edges),
        Q(max(degree), edges),
        t,
        selected_test(src) if stage == 5 else 0,
    )


def standard_limits(stage, broad):
    _, _, cap, *tail = LIMITS[stage]
    if broad:
        tail = list(BROAD[stage])
    z = 250000 if broad else MAX_Z
    return (cap // W, *(Q(i, 100) for i in tail[:-1]), z)


def test_recordings(runs, stage, output):
    files = sorted(runs.glob(f"iid*/L{stage}_n0_input.i8"))
    assert len(files) == 48
    values = []
    for path in files:
        blob = path.read_bytes()
        src = list(memoryview(blob).cast("b"))
        assert len(src) == {4: 252416, 5: 114688, 6: 81152}[stage]
        assert max(map(abs, src)) <= (32 if stage == 4 else 64)
        row = [-(-x * GRID // 1) for x in metrics(stage, src)]
        values.append(row)
        output.append([stage, path.parent.name, hashlib.sha256(blob).hexdigest(), *row])
    summarize(stage, values)


def summarize(stage, rows):
    assert len(rows) == 48
    counts = []
    for broad in (False, True):
        bounds = standard_limits(stage, broad)
        counts.append(
            sum(
                all(v <= b * GRID for v, b in zip(row, bounds, strict=True))
                for row in rows
            )
        )
    print(
        f"  48 sources, initial {counts[0]}, broad {counts[1]}. Maxima (E, r, h, g, t, Z or 0):",
        " ".join(f"{x / GRID:.8f}" for x in map(max, zip(*rows, strict=True))),
    )


def pool(n, draws):
    p = Q(comb(D, W) * 2**W, 2**130) * ALPHA
    miss = sum(comb(draws, i) * p**i * (1 - p) ** (draws - i) for i in range(n))
    annulus = 64 * Q(6773, 10**9) / ALPHA
    assert miss < Q(1, 2**79) and annulus < Q(91, 100000)
    assert (1 - miss) * (1 - annulus) ** n >= POOL


def certify(stage, mode):
    n, _, cap, *tail = LIMITS[stage]
    if mode == "broad":
        tail = list(BROAD[stage])
    k = tail.pop()
    energy, *limits, z = standard_limits(stage, mode == "broad")
    if mode == "shifted":
        k, delta, j = SHIFTED[stage]
        if stage == 4:
            assert cap < 28_000_000 * W * (1 - 2 * delta)
            energy = 28_000_000
    aa, bb, cc2 = gram_bound(*limits, rows=None if mode == "initial" else n)
    disc = 4 * (k - aa) * (2 * k - bb) - cc2
    assert k >= max(aa, bb / 2, 3) and disc > 0
    if mode == "shifted":
        assert 0 <= delta < j
        lower = (3 * j * j - k - (1 + j * j) * delta * (2 * j - delta)) / (
            Q("4.849") * j * j * (j - delta) ** 2
        )
    else:
        lower = Q(9, 4) / (Q("4.85") * k)
    cost = l4_range(energy) if stage == 4 else l5_range(z) if stage == 5 else Q(0)
    prob = POOL * (lower - cost)
    assert prob >= Q(1, 40)
    print(
        f"L{stage} {mode:7} K={float(k):.2f} slack={float(disc):.6f} "
        f"range={float(cost):.9f} p>={float(prob * 10**8 // 1) / 10**8:.8f}"
    )


def main(args):
    if not __debug__:
        raise ValueError("run with assertions enabled")
    assert Q(39, 40) ** 4096 < Q(1, 2**149)
    assert 9 + 6 * upper_sqrt(Q(3)) < 4 * Q("4.849")
    assert 5 * W * 64 < 32768
    assert ((1135350370 + 16384 * 98304) // 81920 + 9 * 16384 + 7) // 8 <= 22622
    assert l4_range(LIMITS[4][2] // W) < Q(237, 10**6) and l4_range(28_000_000) < Q(
        265, 10**6
    )
    assert l5_range(MAX_Z) < Q(38, 1000)
    for stage, draws in zip(LIMITS, (172, 165, 151), strict=True):
        pool(LIMITS[stage][0], draws)
        for mode in ("initial", "broad", "shifted"):
            certify(stage, mode)
    if args.export and not args.runs:
        raise ValueError("--export requires --runs")
    for path in args.replay:
        print(path.name)
        with path.open() as data:
            entries = list(csv.reader(data))
        assert len(entries) == 144 and len({(r[0], r[1]) for r in entries}) == 144
        for stage in LIMITS:
            summarize(
                stage,
                [list(map(int, row[3:])) for row in entries if int(row[0]) == stage],
            )
    if args.runs:
        rows = []
        for stage in LIMITS:
            test_recordings(args.runs, stage, rows)
        if args.export:
            with args.export.open("x", newline="") as out:
                csv.writer(out, lineterminator="\n").writerows(rows)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--runs", type=Path)
    parser.add_argument("--export", type=Path)
    parser.add_argument("--replay", nargs="*", default=[], type=Path)
    main(parser.parse_args())
