import sys
from collections import Counter
from fractions import Fraction as F
from itertools import product
from pathlib import Path

assert __debug__
path = Path(__file__).resolve().parents[1]
sys.path[:0] = [str(path / k) for k in ["precursor", "terminal", "l3"]]
import cellcheck
import faces
import gridcost
import zprice as z
from tail3 import bigexp

from terminal import Q, explow


def packing():
    ys = [[] for _ in range(128)]
    for i in range(128):
        k = 4 * (i % 16)
        j = i // 16 % 4
        if not j:
            xs = [k + 64 * (i // 64)]
        elif i < 64:
            xs = [k + j, k + 68 - j]
        else:
            xs = [k + 64 + j, k + 4 - j]
        assert all((x // 4) % 16 == i % 16 for x in xs)
        for x in xs:
            ys[x].append(i)
    assert [len(row) for row in ys] == [1 + (i % 4 != 0) for i in range(128)]
    assert all(sum(row == other for other in ys) == len(row) for row in ys)
    for j in range(128):
        inputs = list(range(j, 896, 128))
        assert [i // 2 for i in inputs[:4]] == list(range(j // 2, 256, 64))
        u = inputs[4:]
        assert sum((i - 512) % 6 == 5 for i in u) == j % 2
        if j % 2 == 0:
            assert sum(i >= 560 for i in u) == 2 + (j >= 48)
            if j < 48:
                assert (u[0] - 512) // 6 == j // 6
        else:
            assert sum(i >= 560 and (i - 512) % 6 != 5 for i in u) in [1, 2]
    assert (
        31 * 47009140 <= 1457283367 and 4096 * F(9927, 10000) * F(2812, 100000) >= 114
    )


def dependencies():
    groups = [list(range(x, x + 7)) for x in range(1108, 1780, 7)]
    for face, r in product((faces.MAIN, faces.BROAD, faces.EARLY), range(4, 7)):
        a, b, c = face[r - 4]
        protected = {r * 256 + j for j in range(a, b)}

        def time(i, c=c):
            return (i - c) % 256

        def late(i, a=a, time=time):
            return time(i) >= time(a)

        d, fee = faces.pattern(face, r)
        frozen = {r * 256 + j for j in range(a, c)}
        if face == faces.MAIN:
            for g in groups:
                if time(g[0]) > time(g[-1]):
                    frozen.update(i for i in g[:-1] if time(i) < time(g[0]))
        else:
            frozen.update(i for i in (1265, 1266, 1267, 1525, 1526) if i // 256 != r)
            if r == 5:
                frozen.update([1777, 1778])
        fee2 = 1
        count = Counter()
        for g in groups:
            if protected.intersection(g):
                assert protected.issuperset(g) and all(late(i) for i in g)
                continue
            ds = set(g[:-1]) - frozen
            for i in ds:
                count[i % 256] += 1
                if late(i):
                    assert i // 256 != r and g[-1] // 256 != r
            if any(time(i) > time(g[-1]) for i in ds):
                n = g[-1] - max(ds) - 1
                assert n >= 1
                fee2 *= (1 + F(1, 4 * 32**n)) ** 128
        assert fee2 == fee and d == [count[j] for j in range(256)]
        assert min(d) >= 1
        print("layout", r, a, b, c, sorted(Counter(d).items()), float(fee))
    ds = [i for g in groups for i in g[:-1] if i not in (1286, 1287, 1288)]
    assert len(ds) == 573
    assert [i for i in ds if (i - 6) % 256 > (i - (i - 1108) % 7) % 256] == [
        1283,
        1284,
        1285,
    ]


def arithmetic():
    for j in [2, 4]:
        L = 64**j
        t = F(2**32 - 99, 64 * L)
        assert abs(t - round(t)) * 32 + F(32 * (L - 1), 63 * L) <= F(".52")
    for u in (12, 104):
        assert bigexp(u) == bigexp(F(u))
    t = F(8, 10000)
    assert cellcheck.one(t, True) ** 32 * cellcheck.one(
        2 * t, True
    ) ** 96 < cellcheck.base(t) * F(explow(F(".00001")), Q)
    cellcheck.ancillary(t)
    cellcheck.estimate()
    for r, losses in gridcost.RATES.items():
        for v in losses:
            bb = F(31 * (v * 100) ** 2 * r, 256 * 10**6)
            assert 0 < int(bb * F(95, 100)) and -(-bb * 118 // 100) < max(z.GRID)


def all_bad():
    rows = z.table()
    for u in z.GRID[1:]:
        assert len(rows[u]) == 4
        for m in (1, 2, 3):
            base = z.transform(u, m)
            cost = z.avg(u)[1]
            universal = cost + base
            if u <= 450:
                universal = min(universal, z.variance(u, m))
            assert rows[u][3][m - 1] == universal
            for i in range(4):
                k = min(m, i) if m > 1 and u <= 200 else m
                allowed = min(universal, cost + z.up(k * base + (m - k) * 500000, m))
                assert rows[u][i][m - 1] >= allowed
    print("All four classes checked on all slopes")


if __name__ == "__main__":
    packing()
    dependencies()
    arithmetic()
    all_bad()
