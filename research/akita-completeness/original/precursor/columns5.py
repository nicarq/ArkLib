import sys
from functools import cache
from itertools import combinations
from math import comb, factorial, log2
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "terminal"))
from law import F, Q, p, rr
from narrowgrid import rectangle
from projective import root

L = 2**129
E = 32 * 2**16
J = F(4001, 100)
MISSING = F(600, 99 * 2**128)
AVERAGE = F(54, 100 * 2**186)
REMOVED_ERROR = F(1, 2**38)
assert __debug__
R = (0, 2, 3, 4, 5, 7, 8, 9, 10, 12, 13, 14, 15, 16, 17, 18, 19)
RAW = (16, 17, 18, 20, 21, 22)


def singular_count(lanes, already):
    return F(2 * comb(64 * lanes + 3, 3) * 9 ** (4 * already + 3), L**lanes)


def split(r):
    tests = (
        (range(8), range(8, 16), (2, 3, 10, 11)),
        (range(2, 12),),
        (range(6, 16),),
        (range(10),),
    )[r]
    sets = [tuple(8 * t + i for t in u for i in range(8)) for u in tests]
    masks = [tuple(divmod(64 * 9 + 16 * r + t - 414, 10) for t in u) for u in tests]
    for products in masks:
        assert all(r in RAW for r, _ in products)
        assert len({b for r, b in products}) == len(products)
        assert len({r for r, b in products if b < 4}) <= 1
    assert (
        min(
            max(sum((j >> k) & 1 == bit for j in a) for a in sets)
            for k in range(7)
            for bit in (0, 1)
        )
        >= 16
    )
    return J * sum(
        singular_count(1, 2) + root(min(rectangle(r, s, j) for j in sets), 4)
        for n in (1, 2, 3)
        for s in combinations(range(7), n)
    )


def constant(r):
    s = (10, 8, 8, 8)[r]
    u = (range(4), range(6, 12), range(6, 10), range(14, 16))[r]
    products = [divmod(64 * b + 16 * r + t - 414, 10) for t in u for b in (9, s)]
    assert all(a in RAW or a in (12, 13) for a, b in products)
    for opening in (True, False):
        sub = [(a, b) for a, b in products if (a < 16) == opening]
        assert len({b for a, b in sub}) == len(sub)
        assert len({a for a, b in sub if b < 4}) <= 1
    extra = 12 * J / Q * (F(1, L) + root(F(1, 16 ** (4 * 63)), 2)) if r in (1, 2) else 0
    d = 5 if r == 3 else 3
    return extra + J * (
        singular_count(2, d - 2) + root(F(1, 16 ** (4 * (d - 1) * (8 * len(u) - 1))), d)
    )


def windows():
    assert comb(64, 31) * comb(33, 10) >= 2**87
    assert comb(128, 31) >= 2**98
    starts = []
    for a in RAW:
        x = 4 + 8 * (a - 16)
        first = (x * 256 + 5) // 6
        last = min((x + 9) * 256 // 6, 2560)
        assert x + 9 <= 65
        assert 15808 + 128 * x + 64 == 1024 * a
        assert first < last
        if a in (16, 22):
            assert x // 32 == (x + 8) // 32
        starts.append((first, last))
    assert starts == [
        (171, 554),
        (512, 896),
        (854, 1237),
        (1536, 1920),
        (1878, 2261),
        (2219, 2560),
    ]
    print("native column intervals", starts)
    assert F(E, Q) * ((64 + 4) * F(1, 2**71)) < REMOVED_ERROR * F(1, 2**133)
    assert 3 * (19 - 11) > 19
    face = J * (F(1, L) + root(F(15, 16 ** (4 * 10)), 2))
    assert 4 * face + F(4 * 8, Q) < F(1, 2**48)


def price():
    windows()
    assert 40 * rr ** (12 * 128) < J
    assert p % 8 == 5 and pow(p, 64, 256) == 1 and pow(p, 32, 256) != 1
    assert pow(p, 16, 64) == 1 and pow(p, 8, 64) != 1
    rank = 0
    for m, n in enumerate(R[1:], 1):
        h = 4 * m - 3 * (n - 1)
        t = 63 - 3 * (n - 1)
        w = 4 if m == 1 else 1
        b = singular_count(1, 1) * 2 if m == 1 else F(2 * 9**16, L)
        v = J * (b + root(F(comb(63, t), 16 ** (w * h * t)), 3))
        assert v < F(1, 2**71)
        rank += v
        print(m, h, t, -log2(v))
        assert 4 * n >= 5 * m - 4
    costs = []
    for r in range(4):
        c = constant(r)
        s = split(r)
        b = F(2, Q * p**2) + F(10**6 + 6 * E, Q**2) + 7 * s / Q + c + rank / Q
        costs.append(b)
        print(r, -log2(c), -log2(s), -log2(b))
    print("bias", -log2(sum(costs) / 4))
    assert sum(costs) / 4 < AVERAGE


def slice_moments(prices, unit):
    m = len(prices) - 1

    @cache
    def collect(i, s, n, k):
        if not k:
            return ((0, 1, 1),)
        if i == 16 or k > n * (16 - i):
            return ()
        dest = {}
        for b in range(-(-k // (16 - i)), min(k, n) + 1):
            for g in range(1, min(k // b, 16 - i) + 1):
                charge = factorial(k) // (factorial(k - b * g) * factorial(b) ** g)
                w = prices[b] ** (R[i + g] - R[max(i, 1)])
                for l in range(max(0, g - (12 - i + s)), min(g, 4 - s) + 1):
                    q = (
                        charge
                        * comb(4 - s, l)
                        * comb(12 - i + s, g - l)
                        * 2 ** (b * (g - l))
                    )
                    for t, u, v in collect(i + g, s + l, b - 1, k - b * g):
                        x, y = dest.get(t + g, (0, 0))
                        dest[t + g] = x + u * q, y + v * q * w
        return tuple((t, u, v) for t, (u, v) in dest.items())

    out = []
    for k in range(m + 1):
        a = collect(0, 0, k, k)
        assert sum(u for t, u, v in a) == 28**k
        y = (
            sum(
                min(u * unit ** (R[t] - R[1]), (1 + t * t) * v) * unit ** (R[-1] - R[t])
                for t, u, v in a
            )
            if k
            else 1
        )
        out.append(F(y, 28**k * unit ** (R[-1] - R[1])) if k else F(1))
    return out
