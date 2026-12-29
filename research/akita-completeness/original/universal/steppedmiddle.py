import sys
from fractions import Fraction as Q
from functools import cache
from math import comb
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "l3"))

import dual
from certificate import CYL, MASS, P, cos_range, up
from dual import SLOPE, A, dot, letters, multiply, raised, root, scale
from earlier import abs_hat
from valuation import bound

assert __debug__

GP = Q(9937, 10000)
COS32 = [cos_range(32 * j) for j in range(32)]
MISSING = sum(a * (128 - n) for n, k, f, a in CYL[:4])
REST = sum(a for n, k, f, a in CYL[4:])


def ceiling(x):
    return up(x.numerator, x.denominator)


@cache
def lazy_cylinder(m, n, k, f):
    s = 0
    for a in range(n + 1):
        for b in range(n - a + 1):
            v = sum((comb(a, i) * comb(b, k - i)) << i for i in range(k + 1))
            s += (comb(n, a) * comb(n - a, b) << b) * v**m
    optional = Q(s, (comb(n, k) ** m) << (2 * n + k * m))
    return optional * Q(2**m + 2, 4 * 2**m) ** f


@cache
def lazy(m):
    z = sum(w * P for n, k, f, w in CYL[6:])
    for n, k, f, w in CYL[:6]:
        v = lazy_cylinder(m, n, k, len(f))
        z += w * root(v.numerator * P**m, v.denominator, m)
    return Q(z, P * MASS) ** m


@cache
def pull_weights():
    f = [abs_hat([1] * 16, i) for i in range(256)]
    return [
        max(sum(f[(i + 16 * j) % 256] for j in range(0, 16, k)) for i in range(256))
        for k in [1, 2, 4]
    ]


@cache
def error(m, t):
    assert m % 2 == 0 and m >= 12
    prices = [lazy(m // 2) * 2**16, Q(1, 2**220), Q(1, 2**98)]
    return sum(b * x ** (8 * t) for b, x in zip(prices, pull_weights(), strict=True))


@cache
def majorant(m, n, k):
    a = Q(m * k, 4 * n)
    req = Q(0)
    for i in range(1, 65):
        lo, hi = cos_range(4 * i)
        x = 1 - Q(k * (P - hi), n * P)
        z = 2 * (1 - Q(max(0, lo), P) ** 2)
        req = max(req, (x**m - 1 + a * z) / z**2)
    b = Q(ceiling(req * 10**10), 10**10)
    assert 4 * b <= a and 1 - 2 * a + 4 * b >= 0
    return a, b


@cache
def step(m, r, n, k, sampled):
    a, b = majorant(m, n, k)
    out = []
    for _, u in COS32 if sampled else dual.COS:
        z = 1 - Q(u, P)
        w = (1 - a * z + b * z * z) ** ((16 if sampled else 1) * r)
        out.append(ceiling(P * w))
    return out


@cache
def parity_spectrum(q):
    a = GP ** (48 * q)
    lower, upper = [], []
    for h, (l, u) in enumerate(COS32):
        d = min(h, 32 - h)
        fl = GP ** (min(4 * d * d, 48) * q)
        if q < 11:

            def curve(s):
                v = 1 - Q(98 * (SLOPE + (8000,))[q] * (P - s), 8000000 * P)
                return a + (1 - a) * v**128

            assert curve(l) >= fl
            y, z = curve(u), curve(l)
        else:
            y = z = fl
        lower.append(P * z.numerator // z.denominator)
        upper.append(ceiling(P * y))
    price = []
    for j in range(32):
        a = b = 0
        for h, x in enumerate(upper):
            l, u = COS32[(j * h) % 32]
            z = lower[h]
            b += max(x * u, z * u)
            a += min(x * l, z * l)
        if q >= 11:
            assert a >= 0
        price.append(up(max(0, b), 32 * P))
    return price


@cache
def tap_prices(m, r, q, n, k, sampled):
    v = parity_spectrum(q) if sampled else dual.spectral(q)
    table = step(m, r, n, k, sampled)
    return [
        min(P, up(sum(x * table[(h * j) % len(v)] for j, x in enumerate(v)), P))
        for h in range(33)
    ]


@cache
def direct(m, r, t):
    values = [P * sum(a for _, _, _, a in CYL[6:])] * 33
    for n, k, _, w in CYL[:6]:
        a = tap_prices(m, r, t, n, k, False)
        b = tap_prices(m, r, 2 * t, n, k, False)
        for h, (x, y) in enumerate(zip(a, b, strict=True)):
            p = max(x, y) ** 32 * y ** (n - 32)
            values[h] += w * root(p * P ** (m * r), P**n, m * r)
    return [root(x**m * P**t, (P * MASS) ** m, t) for x in values]


@cache
def sampled(r, t, miss):
    a = tap_prices(4, r, t, 121, 29, True)
    b = tap_prices(4, r, 2 * t, 121, 29, True)
    out = []
    for x, y in zip(a, b, strict=True):
        s = max(x, y) ** 2 * y ** (6 - miss)
        out.append(root(s * P ** (r * t), P ** (8 - miss), r * t))
    return out


@cache
def prices(ms, r, t, j, miss):
    v = [P] * 33 if miss is None else sampled(j, t, miss)
    for m in ms:
        v = [up(x * y, P) for x, y in zip(v, direct(m, r, t), strict=True)]
    return v


@cache
def cluster(ms, r, t, degree, j, miss):
    z = {(0, 0): P}
    for i in range(1, degree + 1):
        x, y = letters(i)
        assert x >= 0
        if x:
            z[i, 0] = P * x
        if j:
            z[i, 1] = up(dot(y, prices(ms, r, t, j, miss)), P)
    v = raised(z, 8, degree, j)
    return {(i, l): x for (i, l), x in v.items() if l == j}


@cache
def cell(ms, r, t, degree, miss):
    if miss is None:
        z = {(0, 0): P}
        for i in range(1, degree + 1):
            x, y = letters(i)
            if x:
                z[i, 0] = P * x
            if r:
                z[i, 1] = up(dot(y, prices(ms, r, t, r, miss)), P)
        v = multiply(
            raised(z, 32, degree, r), raised(scale(z, 2), 96, degree, r), degree, r
        )
    else:
        z = {}
        for j in range(min(8, r) + 1):
            z.update(cluster(ms, r, t, degree, j, miss))
        v = multiply(
            raised(z, 4, degree, r), raised(scale(z, 2), 12, degree, r), degree, r
        )
    return tuple(v.get((i, r), 0) for i in range(degree + 1))


@cache
def center(ms, t, d, miss):
    out = {}
    for r in range(t + 1):
        s = cell(ms, r, t, 2 * d, miss)
        if not r:
            assert s[2] == P * A
        for j in range(d + 1):
            v = sum(
                comb(j, l) * (A if r else -A) ** (j - l) * s[2 * l]
                for l in range(j + 1)
            )
            if v:
                out[j, r] = abs(v)
    return out


@cache
def term(ms, n, c, t, d, miss=None):
    a = center(ms, t, d, miss)
    b = multiply(raised(scale(a, 60), c, d, t), raised(scale(a, 25), n - c, d, t), d, t)
    return b.get((d, t), 0)


def charge(ms, n, c, t, d, gap):
    z = term(ms, n, c, t, d)
    if not t or gap is None:
        return z
    l = term((ms[-1],), n, c, t, d)
    a = term(ms, n, c, t, d, 0)
    b = term(ms, n, c, t, d, 1)
    main = up(
        (16 * (MASS - REST) - MISSING) * a + MISSING * b + 16 * REST * z, 16 * MASS
    )
    er = error(48 - n // 4 - gap, t) * l
    return min(z, main + ceiling(er))


def groups():
    for a in range(8):
        ks = [(28 + 8 * a + i) % 64 for i in range(8)]
        for g in [ks] if a != 4 else [ks[:4], ks[4:]]:
            for r in range(3):
                grid = [j for j in g if j % 3 == r]
                assert grid == list(range(grid[0], grid[0] + 3 * len(grid), 3))
                for row in range(12):
                    if (64 * row + r) % 3:
                        continue
                    cs = [(64 * row + k) // 3 for k in grid]
                    good = [
                        (b * 256 + cs[0] - 16768) // 11
                        for b in range(65, 110)
                        if 0
                        <= (b * 256 + cs[0] - 16768) // 11
                        == (b * 256 + cs[-1] - 16768) // 11
                        < 1024
                    ]
                    assert len(set(good)) == len(good) == 48 - 4 * len(grid)
                y = [p for j in grid for p in range(16 * j, 16 * j + 16)]
                yield a, len(y), sum((3 * p + 1) % 512 < 240 for p in y)


def score(ms, d, gap):
    total = 0
    source = dual.parts if gap is None else groups
    for a, n, c in source():
        sizes = ms or (7 + (a < 4), 5 + (1 <= a <= 4))
        z = sum(charge(sizes, n, c, t, d, gap) for t in range(2 * d + 1))
        total += root(1001 * z, 1000 * P * 4**d, d)
    return total


def verify_inputs():
    dual.verify()
    assert len(list(groups())) == 27
    assert sum(n for _, n, _ in groups()) == 1024
    assert sum(c for _, _, c in groups()) == 480
    assert (
        min(
            sum(
                (16768 + 11 * g) // 256 == (16778 + 11 * g) // 256 == t
                for g in range(1024)
            )
            for t in range(65, 109)
        )
        == 11
    )
    assert sum(w for n, k, f, w in CYL) == MASS
    assert all(n >= 112 and k * 121 >= 29 * n for n, k, f, w in CYL[:4])
    for x in range(65):
        assert abs_hat([1] * 8, 2 * x) <= GP ** min(x * x, 192)
    assert bound(1, 128)[12] <= Q(1, 2**236)


def check():
    verify_inputs()
    cases = [
        ((), 6, None, 1728, 1395),
        ((), 6, 0, 1728, 1662),
        ((), 6, 10, 1728, 1662),
        ((7, 5), 6, 10, 1669, 1437),
        ((6, 5), 6, 10, 1640, 1279),
        ((5, 5), 4, 10, 1545, 994),
        ((5,), 4, 10, 3072, 557),
    ]
    for ms, d, gap, target, centibits in cases:
        u = score(ms, d, gap)
        p = Q(u, 10600 * (target**2 - A)) ** d
        assert (p + Q(1, 2**150)) ** 100 < Q(1, 2**centibits)
        print(ms, d, gap, target, u, centibits, flush=True)


if __name__ == "__main__":
    check()
