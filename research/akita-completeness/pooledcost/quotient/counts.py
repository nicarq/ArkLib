from fractions import Fraction as F
from functools import lru_cache
from itertools import combinations_with_replacement
from math import comb, floor
from lift import layers, S as GRID, Q, cos_bound
from midatom import laplace

B = 2**98
S = 2**31
L = [(n, k) for n, k in layers() if n >= 100]


@lru_cache(None)
def histogram(a, b, c, d):
    if not a + b + c + d:
        return (1,) + (0,) * 15
    x = [a, b, c, d]
    u = next(i for i, j in enumerate(x) if j)
    x[u] -= 1
    h = histogram(*x)
    return tuple(h[(i - u - 1) % 16] + h[(i + u + 1) % 16] for i in range(16))


def extrema(t):
    for a in range(t + 1):
        for b in range(t - a + 1):
            for c in range(t - a - b + 1):
                h = histogram(a, b, c, t - a - b - c)
                for j in range(9):
                    yield sum(
                        n * (64 - ((i + j + 8) % 16 - 8) ** 2) for i, n in enumerate(h)
                    )


G = [min(extrema(t)) * 2 ** (31 - t) for t in range(14)] + [32 * S] * 18
assert G[13] == 32 * S
assert (
    min(
        sum(
            histogram(0, 0, 0, 1)[i] * (64 - ((i + j + 8) % 16 - 8) ** 2)
            for i in range(16)
        )
        for j in range(16)
    )
    == 64
)


def signed(n, k, t):
    return sum(
        (-1) ** j * comb(t, j) * comb(n - t, k - j) for j in range(min(t, k) + 1)
    )


def mixed():
    cost = F(0)
    for n, k in L:
        maxabs = max(abs(signed(n, k, t)) for t in range(1, n))
        cost += F(max(0, 224 - 4 * (128 - n)) * 32 * (comb(n, k) - maxabs), B)
    return floor(cost)


def positive():
    for a in range(-8, 8):
        assert a * a * GRID <= 32 * (GRID - cos_bound(32 * a)[1])
    assert min(signed(126, 31, t) for t in range(8)) >= 0
    assert 8 * comb(126, 31) > 7 * B
    assert 14336 - 224 * 36 > 3220


@lru_cache(None)
def contribution(n, k, d, p, m):
    a = n - d - p - 2 * m
    assert a >= 0
    return 32 * S * comb(n, k) - sum(
        (32 * S - G[t]) * comb(d, t) * comb(m, j) * comb(a, k - t - 2 * j)
        for j in range(m + 1)
        for t in range(min(d, k - 2 * j, 12) + 1)
    )


@lru_cache(None)
def floor_gain(d, p=0, m=0):
    assert p * m == 0 or m == 1
    assert d + p + 2 * m <= 64
    out = 0
    for n, k in L:

        def z(x, y, v):
            return contribution(n, k, x, y, v)

        a = z(d, p, m)
        cap = 2 * (128 - n) - (128 - n) // 4
        X = range(max(0, d - (128 - n)), d + 1)
        dx = max([0] + [F(a - z(x, p, m), d - x) for x in X if x < d])
        dy = max(
            [0] + [F(a - z(x, y, m) - dx * (d - x), p - y) for x in X for y in range(p)]
        )
        dv = max(
            [0]
            + [
                F(a - z(x, y, v) - dx * (d - x) - dy * (p - y), m - v)
                for x in X
                for y in range(p + 1)
                for v in range(m)
            ]
        )
        out += max(0, 224 * a - cap * (dx * d + dy * p + 2 * dv * m))
    return floor(F(out, B * S))


def marks():
    out = [min(floor_gain(t - m, 0, m) for m in range(t + 1)) for t in range(33)]
    assert out == [floor_gain(t) for t in range(33)]
    assert all(out[j] * t >= out[t] * j for t in range(1, 33) for j in range(t))
    assert all(out[t + 1] > out[t] for t in range(32))
    return out


def active(out):
    a = mixed()
    assert a >= 3367
    per = out[::4]
    for w in range(5):
        for d in combinations_with_replacement(range(9), w):
            for p in range(5 - w):
                m = 4 - w - p
                g = max(a if m else 0, floor_gain(sum(d), p, int(m > 0)))
                assert 4 * g >= sum(per[i] for i in d) + (p + m) * 3367
    print("mixed", a, "lane", per)
    for rank, alpha in [(7, 314), (8, 235)]:
        prob = F(sum(comb(128 - rank, j) for j in range(31 - rank, 32)), B)
        assert prob < F(alpha, 1000)
    assert F(sum(comb(121, j) for j in range(24, 32)), B) < F(31375, 100000)
    assert 68625 * 3367 > 2310 * 100000
    assert all(per[t] >= 1608 + 551 * t for t in range(1, 9))
    assert 765 * 1608 + 551 * 1999 >= 2331 * 1000
    expected = []
    marg = [0] * 128
    for z in range(128):
        v = 0
        forced = set()
        for n, k in layers():
            window = {(z + j) % 128 for j in range(8)}
            c = sum(j < n for j in window)
            f = len(forced & window)
            v += sum(
                comb(c, j) * comb(n - c, k - j) * per[f + j]
                for j in range(min(c, k) + 1)
            )
            marg[z] += comb(n, k) if z in forced else comb(n - 1, k - 1) if z < n else 0
            forced.add(n)
        expected.append(F(v, B))
    assert max(marg) * 1000 < 246 * B
    assert min(expected) > 2448
    print("one coefficient", floor(min(expected)))
    lam = F(comb(126, 31), B)
    q = F(31, 126)
    for n in range(2, 6):
        base = 3 * lam * (1 - (1 - q) ** n)
        bonus = 3 * n * lam * q * (1 - F(246, 1000) * (n - 1)) if n < 5 else 0
        print("coefficients", n, "milli-count", floor(1000 * (base + bonus)))
        assert 1000 * (base + bonus) > 1999


def inactive(out):
    positive()
    assert out[8] >= 3220
    laplace()
    c = 4 * (F(74, 1000) + F(1, 10**12))
    e = F(2**28, Q) + F(11, Q**4)
    assert c < F(296001, 10**6) and e < F(62501, 10**6)
    assert 3220 * (1 - c) > 2266 and 3220 * (1 - c - e) > 2065
    assert 3220 * (1 - 2 * e) > 2266
    print("ordinary", floor(3220 * (1 - c)), "consistency", floor(3220 * (1 - c - e)))


if __name__ == "__main__":
    out = marks()
    print("fixed-source gains", out)
    active(out)
    inactive(out)
