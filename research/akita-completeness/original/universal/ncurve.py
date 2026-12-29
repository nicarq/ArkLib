import sys
from pathlib import Path

sys.path.extend(
    str(Path(__file__).resolve().parents[1] / s) for s in ("terminal", "l3")
)
from collections import Counter
from fractions import Fraction as F
from functools import cache
from math import ceil, comb, factorial

from nfixed import affected, energyT
from nmom import num
from nquant import cuts, probs
from nshift import LN, D, central, exp, grid, log, mid, weight

KNOTS = (4, 9, 16, 25, 32, 36, 40, 44, 49, 52, 55, 56, 57, 58, 59, 60, 62, 64)
V = F(21, 80)


def ratios():
    parts = []
    y = 2**98
    for k in range(31, 0, -1):
        if y:
            n = max(i for i in range(k, 129) if comb(i, k) <= y)
            parts.append((n, k))
            y -= comb(n, k)
    assert y == 0
    a = [
        F(sum(comb(n - i, k - i) for n, k in parts if k >= i), 2**98) for i in range(32)
    ]
    yield 1, D(1)
    for p, w in [(230, 2505), (210, 2374), (190, 2248), (170, 2125), (150, 2005)]:
        rho, v = F(p, 1000), F(w, 10000)
        b = [(v / 2) ** i / factorial(i) - rho / factorial(2 * i) for i in range(1, 13)]
        assert b[-1] > 0 and 25 * v >= 1
        for j in range(121):
            y = F(j, 2)
            coeff = [
                sum(b[t] * comb(t, i) * y ** (t - i) for t in range(i, len(b)))
                for i in range(len(b))
            ]
            assert coeff[0] + sum(min(0, z / 2**i) for i, z in enumerate(coeff)) >= 0
        assert min(coeff) >= 0
        k = max(x / rho**i for i, x in enumerate(a))
        yield v / V, D(k.numerator) / k.denominator


def layout(k):
    p = [k + 512 * i for i in range(60)]
    bad = [j // 16 % 3 for j in p[:24] if 129 <= j // 48 < 141]
    assert len(set(bad)) == len(bad)
    r = sum(12288 <= j < 14368 for j in p)
    h = sum(
        14368 <= j < 14400
        or 15776 <= j < 15808
        or 30448 <= j < 30464
        or 30528 <= j < 30536
        for j in p
    )
    cons = 192 <= k < 224
    f = sum(15808 <= j < 24128 for j in p)
    g = sum(
        14400 <= j < 15776
        or 24128 <= j < 24576
        or 29696 <= j < 29888
        or 29920 <= j < 30128
        for j in p
    )
    binary = sum(30128 <= j < 30448 or 30464 <= j < 30528 for j in p)
    assert f <= 17 and g <= 5 and binary <= 2 and h <= 1 and r in [4, 5]
    assert f + g + binary + 10 + cons + h + r + 24 == sum(j < 30536 for j in p)
    return (sum(1 << x for x in bad), f, g, cons, r, h)


groups = Counter(layout(k) for k in range(512))


@cache
def centered(c, g, m):
    u, v = {2: (".876", 16564), 4: ("1.026", 48009)}[g]
    return min(central(c, g, m), log(D(c) / (c - v)) + (m + 114 * D(u)) ** 2 / (c - v))


@cache
def clean(c, g, m, mode, n, cons):
    return (
        (8 - bool(mode & 1)) * grid(c, m, 1)
        + n * grid(c, m + 1, 1)
        + (grid(22000, 53, 1) + D(340**2) / (c - 22000) if cons else 0)
        + (8 - bool(mode & 2)) * centered(c, g, m)
        + D(".004")
    )


@cache
def phased(c, a, C, V):
    b = c - a
    return min(
        D(b)
        / c
        * (
            (log(D(t) / (t - V)) + 15 * log(D(t) / (t - 1592))) / 2
            + D(15410 if C else 2291) / (b - t)
        )
        + log(D((t - V) * c) / ((t - V) * c - 102296 * b)) / 2
        for t in range(V + 102296 * b // c + 1, b, 2000)
    )


@cache
def both(c, g, m, key):
    mode, f, n, cons = key
    ab = mode & 3
    V = 4248 if g == 2 else 6904
    return (
        grid(c, m, f)
        + D(11 * m * m) / c
        + min(
            phased(c, a, bool(mode & 4), V)
            + (
                (
                    -D(0 if g == 2 else 22) * D(".6931471805599453")
                    + clean(c - a, g, m, mode, n, cons)
                )
                * (c - a)
                + (
                    a * grid(a, m, 1)
                    if ab == 1
                    else a * mid(a, m, 8, "1.51")
                    if ab == 2
                    else a * affected(a, m)
                    if ab == 3
                    else 0
                )
            )
            / c
            for a in (range(6000 if ab == 1 else 45000, c - 55000, 5000) if ab else [0])
            if (c - a) * (c - 102296) > V * c
        )
    )


@cache
def prices(g, key):
    return [
        (
            c,
            exp(both(c, 2, 57, key)) + exp(both(c, 4, 57, key)),
            exp(both(c, 2, 17, key)) + exp(both(c, 4, 17, key)),
        )
        for c in range([115000, 115000, 120000, 120000][key[0] & 3], 330000, 5000)
    ]


@cache
def terms(g, key, b, r):
    a = min(1432804 * r, 112 * 224 * r * b)
    return [
        (c, 2 * c * log(v + weight(c, a, b, r) * z) + a, 2 * c * log(v + 63 * z))
        for c, v, z in prices(g, key)
    ]


@cache
def line(k, b, N, op=(8, 5)):
    r = k[-2]
    c0, c1, c2 = cuts(op)
    q = D(max(2, (N - 10500) // 400)) * LN
    options = terms(2, k[:4], b, r)
    v, w = min(energyT(), key=lambda row: row[0] + row[1] * (q + c0))
    c, _, l = min(options, key=lambda row: 2 * row[0] * (q + c1) + row[2])
    d, x, _ = min(options, key=lambda row: 2 * row[0] * (q + c2) + row[1])
    return v + w * c0, w, l + 2 * c * c1, 2 * c, x + 2 * d * c2, 2 * d


@cache
def prof(i, b, k, N):
    cons, r, h = k[-3:]
    v, w, p, c, y, d = line(k, b, N)
    q = D(i) * LN / 4 if i >= 0 else D(i) * D(".6931471805599453") / 4
    l = ceil(p + c * q)
    x = ceil(y + d * q)
    t = ceil(v + w * q + D("1e-12"))
    if min(l, t, x) <= 0:
        return None
    return (
        224 * t + 110000 + 224 * 3840 * cons,
        224**2 * r * b + 3211264 * (r - 4 + 2 * h),
        l + 58000,
        max(l + 1, x + 1432804 * h) + 58000,
    )


@cache
def choices(m):
    return [(d, c**m) for d, c in ratios()]


def cost(n, t, s, l, x, m):
    return min(
        c * num(t, ceil(s * d), l, l + ceil((x - l) * d), n) for d, c in choices(m)
    )


def profile(n, k, b):
    r, h = k[-2:]

    @cache
    def point(i):
        a = prof(i, b, k, n)
        return D(0) if a is None else min(1, cost(n, *a, r - 2 + h))

    cap = D(1) / 2**162

    def check(lo, hi):
        nonlocal cap
        v = point(hi) * probs(lo) / 2**256
        if v <= cap:
            return
        if hi <= lo + 1:
            cap = v
            return
        m = (lo + hi) // 2
        check(lo, m)
        check(m, hi)

    check(-21, 648)
    point.cache_clear()
    return cap


def mass(n, k, b):
    return D("1.04") * profile(n, k, b)


def envelope(m):
    q = 2**32 - 99

    def val(z, d):
        return max(m[b] * (z + d - a) / z for a, b in zip((0,) + KNOTS, KNOTS))

    return min(
        max(
            val(z, 16),
            sum(val(z, d * d) for d in range(-8, 8)) * 2**32 / (16 * q)
            + 12 * val(z, 64) / q**4,
        )
        for z in range(2, 55)
    )


def whole(n, k):
    return D("1.10") * envelope({b: mass(n, k, b) for b in KNOTS}) + D(1) / 2**168


def run():
    print(groups, flush=True)
    for n in (15000, 20000, 12000, 16000, 10000, 24000, 11000, 13000):
        res = {k: whole(n, k) for k in groups}

        def bits(p):
            return int(-100 * log(p) / LN) - 1

        if n in (10000, 11000, 12000, 13000):
            d = {10000: 11, 11000: 18, 12000: 26, 13000: 33}[n]
            assert bits(sum(res[k] * groups[k] for k in groups)) >= 100 * d
        print(
            n,
            *map(bits, res.values()),
            "max",
            bits(sum(v * groups[k] for k, v in res.items())),
            "80",
            bits(sum(res[layout((171 * (j - 2)) % 512)] for j in range(80))),
            flush=True,
        )


if __name__ == "__main__":
    run()
