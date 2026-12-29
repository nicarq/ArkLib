import sys
from fractions import Fraction as Q
from functools import cache
from math import ceil, comb
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "l3"))
from certificate import CYL, MASS, P, cos_range, exp_up
from valuation import bound

assert __debug__

TESTS = {
    6: ((184, 883), (212, 939)),
    8: ((222, 851), (218, 937)),
    10: ((256, 838), (211, 937)),
    12: ((281, 834), (212, 939)),
}


@cache
def prior(a):
    return bound(a, 128 if a < 2 else 32)


def rate(h, t, a):
    v = [
        Q(exp_up(t * (Q(cos_range(h * 128 * a * j)[1], P) - 1)), P)
        for j in range(8 // a)
    ]
    if a == 8:
        return Q(1)
    x = sum(v) / len(v)
    y = sum((2 * sum(r) / len(v)) ** 2 for r in (v[0::2], v[1::2])) / 2
    return x**32 * y**48


def mgf(m, h, t, w):
    ps = [Q(1), 128 * prior(0)[m], 128 * prior(1)[m], prior(2)[m]]
    r = sum(v * rate(h, t, 1 << i) for i, v in enumerate(ps))
    return 2**165 * r * Q(exp_up(t * (1 - w)), P) ** 128


def contour(n, k, x):
    u = min(Q(1), (128 * x + 128 - n) / (n + n % 2))
    r = Q(42, 100) - Q(8, 100) * u
    b = (n + 1) // 2
    y = sum(
        comb(b, 2 * j)
        * comb(2 * j, j)
        * (r * u) ** (2 * j)
        * (1 + r * r) ** (b - 2 * j)
        for j in range(b // 2 + 1)
    )
    return min(Q(1), y / (comb(n, k) * r**k))


def contour_average(x):
    return sum(w * contour(n, k, x) / MASS for n, k, f, w in CYL)


def layout():
    excluded = {
        (256 * t + c - 16768) // 11 for t in range(71, 104, 8) for c in range(256)
    }
    assert 1024 - len(excluded) == 904
    for c in range(256):
        cells = [
            divmod(256 * b + c - 16768, 11)
            for b in range(65, 110)
            if 16768 <= 256 * b + c < 28032
        ]
        assert len(cells) == 44
        hits = [g for g, j in cells if 8 * j % 11 <= 2]
        assert len(hits) == 12 and sum(g not in excluded for g in hits) >= 9
    for i in range(64):
        cols = [(i + 64 * a) // 3 for a in range(12) if (i + 64 * a) % 3 == 0]
        assert cols == list(range((43 * i) % 64, 256, 64))


def verify():
    layout()
    ceilings = {6: [6833, 5378], 8: [6071, 5105], 10: [5868, 5056], 12: [5824, 5050]}
    assert Q(2**32, 2**32 - 99) ** 256 < Q(101, 100)
    assert 4096 * 6 * 101 < 2**16 * 100
    for m, tests in TESTS.items():
        for h, (t, w) in enumerate(tests, 1):
            v = mgf(m, h, Q(t, 100), Q(w, 1000))
            print("cost", m, h, float(v), flush=True)
            assert v < 1
        a, b = (Q(w, 1000) for t, w in tests)
        r = Q(comb(128, 31), MASS) * ((1 + a) / 2) ** 31
        A, B = contour_average(a), contour_average(b)
        for n in (2, 4):
            q = 224 * (22 + 32 * r ** (n // 2) + 8 * A**n + 2 * B**n)
            assert ceil(q) == ceilings[m][n // 2 - 1]
            print("ceiling", m, n, float(q), flush=True)


if __name__ == "__main__":
    verify()
