from collections import Counter
from fractions import Fraction as F
from functools import cache
from math import ceil

from ncurve import KNOTS, centered, cost, envelope
from ncurve import layout as original
from nfixed import energy
from nquant import cuts, probs
from nshift import LN, D, exp, grid, log, mid, weight

assert __debug__


def layout(k):
    omitted = set(range(129, 141)) | {151, 152} | (set(range(184, 195)) - {191})
    addresses = range(k, k + 24 * 512, 512)
    bad = [j // 16 % 3 for j in addresses if j // 48 in omitted]
    modes = tuple(bad.count(i) for i in range(3))
    assert max(modes) <= 2 and sum(modes) <= 4
    assert len({j // 48 for j in addresses}) == 24
    return modes, *original(k)[1:]


groups = Counter(layout(k) for k in range(512))


@cache
def energyT():
    out = []
    for i in range(50, 465, 25):
        s = D(i) / 10**6

        def high(a, s=s):
            return (log(D(a) / (a - 1038)) + 1023 * log(D(a) / (a - D("3.1")))) / 2 + D(
                2 * 25**2
            ) * s / (1 - 2 * a * s)

        h = min(high(a) for a in range(1040, 500000 // i, 25))
        z = (
            energy(s, 18)
            + 12 * energy(s, 1)
            + 6 * energy(s, 8, ".525") / 8
            + h
            + 616 * s
            + D(".003")
        )
        for a in [1, 2, 4, 8, 16]:
            r = energy(a * s, 8, ".63") + energy(a * s, 8, ".001")
            out.append(((z + 2 * r / 8 / a) / s, (1 + D(1) / a) / s))
    return out


@cache
def clean(c, g, m, mode, n, cons):
    return (
        (8 - mode[0]) * grid(c, m, 1)
        + n * grid(c, m + 1, 1)
        + (grid(22000, 53, 1) + D(340**2) / (c - 22000) if cons else 0)
        + (8 - mode[1]) * centered(c, g, m)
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
            + D((2291, 15410, 28530)[C]) / (b - t)
        )
        + log(D((t - V) * c) / ((t - V) * c - 102296 * b)) / 2
        for t in range(V + 102296 * b // c + 1, b, 2000)
    )


@cache
def both(c, g, m, key):
    mode, f, n, cons = key
    ab = sum(mode[:2])
    V = 4248 if g == 2 else 6904
    return (
        grid(c, m, f)
        + D(11 * m * m) / c
        + min(
            phased(c, a, mode[2], V)
            + (
                (
                    -D(0 if g == 2 else 22) * D(".6931471805599453")
                    + clean(c - a, g, m, mode, n, cons)
                )
                * (c - a)
                + (
                    a
                    * (
                        mode[0] * (grid(a, m, 8) + D(".01"))
                        + mode[1] * mid(a, m, 8, "1.51")
                    )
                    if ab
                    else 0
                )
            )
            / c
            for a in (range(45000, c - 55000, 5000) if ab else [0])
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
        for c in range(120000, 330000, 5000)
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


def whole(n, k):
    return D("1.10") * envelope({b: mass(n, k, b) for b in KNOTS}) + D(1) / 2**168


def run():
    q = 2**32 - 99
    assert 21 * 2048 - 2558 >= 158 * 256
    assert sum(F(q ** (d - 1), 2 ** (4 * 158 * d)) for d in range(1, 256)) < F(
        1, 2**631
    )
    for u, b in enumerate((2291, 15410, 28530)):
        assert ((8 - u) * 38**2 + u * 260**2) * 114**2 <= b * 256**2
        assert ((8 - u) * 136**2 + u * 260**2) * 128 <= 25**2 * 256**2
    for n, x in [(10000, 1100), (11000, 1775), (12000, 2400), (13000, 3100)]:
        v = sum(whole(n, k) * groups[k] for k in groups)
        print(n, float(-log(v) / LN), flush=True)
        assert F(v) ** 100 < F(1, 2**x)
    for e, n, x in [(146, 20, 0), (137, 20, 1100), (129, 25, 1775), (123, 25, 2400)]:
        assert F(e) + F((n - 1) * x, 100 * n) >= 146
    assert F(754 + 221, 1000) + F(105, 100 * 2**10) + F(1, 2 ** (1290 - 136)) < F(
        999, 1000
    )


if __name__ == "__main__":
    run()
