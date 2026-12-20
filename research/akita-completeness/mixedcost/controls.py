from fractions import Fraction as F
from math import ceil, prod
from itertools import product, pairwise, combinations
from functools import cache
import check as c
import slots
import control

PROFILE = (25, 8, 28, 110)


def cycles():
    for a, b, d in ((1, 2, 3), (2, -3, 1), (-5, 0, 4)):
        edges = [
            (i, j, [a, b, d, -b][(j - i) % 4])
            for i in range(4)
            for j in range(i + 1, 4)
        ]
        e = {(i, j): w for i, j, w in edges}
        e.update({(j, i): w for i, j, w in edges})
        expected = (
            sum(
                sum(s[i] * s[j] * w for i, j, w in edges) ** 4
                for s in product((-1, 1), repeat=4)
            )
            / 16
        )
        B = sum(w**4 for _, _, w in edges)
        P = sum(
            w * w * t * t
            for (i, j, w), (k, l, t) in combinations(edges, 2)
            if {i, j} & {k, l}
        )
        T = sum(
            e[0, i] * e[i, j] * e[j, k] * e[k, 0]
            for i, j, k in ((1, 2, 3), (1, 3, 2), (2, 1, 3))
        )
        L = sum(w * w for _, _, w in edges)
        assert B + 3 * (L * L - B) + 24 * T == expected
        trace = sum(
            e.get((i, j), 0) * e.get((j, k), 0) * e.get((k, l), 0) * e.get((l, i), 0)
            for i, j, k, l in product(range(4), repeat=4)
        )
        assert trace == 2 * B + 4 * P + 8 * T
    for r in range(128):
        assert sum((r + 4 * t) % 128 >= 121 for t in range(32)) <= 2
    print("cycle, trace and rotation identities checked", flush=True)


def slot_controls():
    for q in (2, 4, 8):
        for h in (4, 5, 6, 7, 8):
            lo, top, one = slots.profiles(h, q)
            f = [lo, top, one]
            y = F(43, 100)
            abc, lower = slots.tilted(h, q, 43)
            for idx, r in enumerate(f):
                weights = {
                    v: r[sum(v)] * y ** sum(v) for v in product((0, 1), repeat=h)
                }
                assert sum(weights.values()) == abc[idx]
                for i in range(h):
                    prefixes = {}
                    for v, w in weights.items():
                        row = prefixes.setdefault(v[:i], [F(), F()])
                        row[v[i]] += w
                    for x, z in prefixes.values():
                        assert x * z * 1000 >= lower[i] * (x + z) ** 2
    for n, z in ((25, 160), (85, 180), (126, 210)):
        a = [1]
        for _ in range(n // 2):
            b = [0] * (len(a) + 2)
            for i, x in enumerate(a):
                b[i] += x * z
                b[i + 1] += x * (1000 - 2 * z)
                b[i + 2] += x * z
            a = b
        assert slots.integral(n, z) == F(a[n // 2], 1000 ** (n // 2))
    n = 7
    for k in (2, 3):
        for h in (2, 3):
            sites = slots.profiles(h, 8)
            f = [sites[i % 3] for i in range(n)]
            masks = [sum(1 << j for j in I) for I in combinations(range(n), k)]
            exact = sum(
                prod(f[i][sum((m >> i) & 1 for m in ms)] for i in range(n))
                for ms in product(masks, repeat=h)
            )
            abc, bounds = slots.tilted(h, 8, 43)
            upper = (
                prod(abc[i % 3] for i in range(n))
                * prod(slots.integral(n, v) for v in bounds)
                / F(43, 100) ** (k * h)
            )
            assert upper >= exact > 0
    print("independent next-bit, convolution and toy slot checks passed", flush=True)


def layout():
    hits = []
    for r in range(512):
        counts = [0, 0, 0]
        for x in range(r, 30720, 512):
            idx = (
                (1 if x // 16 % 3 == 2 else 0)
                if x < 12288
                else (2 if 15808 <= x < 29696 else 0)
            )
            counts[idx] += 1
        assert sum(counts) == 60
        hits.append(tuple(counts))
    assert tuple(max(x) for x in zip(*hits)) == (25, 8, 28)
    for lo, hi in product(range(-8, 8), repeat=2):
        for mid in range(-8, 8):
            z = lo + 16 * mid + 256 * hi
            assert 258048 * hi * hi <= 5 * z * z + 325312
    assert 258048 * 2**2 > 5 * 376**2 + 325311
    print(
        "all 512 layouts and 4096 balanced triples checked, intercept decrease rejected",
        flush=True,
    )


def envelope():
    data = c.lists(PROFILE)
    assert data[0][0] == 0 and data[-1][1] == 1
    assert all(
        a[1] == b[0] and all(x >= y for x, y in zip(a[2:], b[2:]))
        for a, b in pairwise(data)
    )
    src = c.sources(PROFILE)
    A = H = pos = F()
    count = 0
    for x, y, a, h, z in data:
        assert x == pos and x < y and z > 0
        assert x == 0 or x * z * z >= 1
        assert x or z == 2**30
        A += (y - x) * a
        H += (y - x) * h
        pos = y
        if y in c.GRID:
            j = c.GRID.index(y)
            if j < len(c.GRID) - 1:
                assert A >= y * src[j + 1][0] and H >= y * src[j + 1][1]
            else:
                assert A >= y * c.AP * 60 * 103000 and H >= y * c.HI
            count += 1
    assert count == len(c.GRID)
    print(
        "every upper-mean inequality and normalized error ceiling checked",
        count,
        len(data),
        flush=True,
    )


@cache
def rate4(a, z, b, op):
    err = c.errors(b)
    n = 157353 if op else 0
    t = [1, a + 11, (2 * a + 11) ** 2, (5 * a + 64) ** 3]
    s2 = 4 * 157352 + a * a + 121
    e2 = 4 * z * (err[2, 0] + err[1, 1] * t[1])
    s4 = 16 * 74125360508 + 24 * 157352 * (a * a + 121) + (F(887, 500) * a + 11) ** 4
    e4 = z * (
        16 * err[4, 0]
        + 32 * err[3, 1] * t[1]
        + 24 * err[2, 2] * t[2]
        + 8 * err[1, 3] * t[3]
    )
    m = (s4 + e4) * (F(200001, 200000) if op else 1)
    m += c.V**2 + (6 * n - 2 * c.V) * s2 + (6 * n + 2 * c.V) * e2
    if op:
        m += (
            3 * n * n
            - 2 * n * c.V
            + 10**6
            + 2 * z * err[1, 0] * (3176 * n + F(c.V, 250))
        )
    assert ceil(m) == c.fourth(a, z, b, op)
    return ceil(m)


@cache
def prices(i, guard):
    exact = []
    allvals = c.high.wall(i)
    ranges = [
        (k - guard, 25000 * v, 37 * d)
        for k, (v, d) in enumerate(allvals)
        if v and k <= 57232 + guard
    ]
    for h, q in zip(c.KNOTS, c.knots(i, guard)):
        limit = min(
            (((k - h) ** 2 - 620000) ** 2 * den) // num for k, num, den in ranges
        )
        assert q == F(1, limit)
        assert any(
            q.numerator * 999999 * ((k - h) ** 2 - 620000) ** 2 * den
            < q.denominator * 1000000 * num
            for k, num, den in ranges
        )
        exact.append((h, q))
    return list(pairwise(exact))


def confirm(b, guard, theta, target):
    total = 0
    for i in range(4):
        k = prices(i, guard)
        result = 0
        for x, y, a, h, z in reversed(c.lists(PROFILE)):
            (t, u), (r, v) = next(
                ((t, u), (r, v)) for (t, u), (r, v) in k if t <= h <= r
            )
            m = rate4(a, z, b, i < 2)
            f = m * (u + (h - t) * (v - u) / (r - t))
            result += (y - x) * max(F(), F(ceil(f * 10**10), 10**10) - theta)
        total += (
            result
            * [80, 160, 32, 240][i]
            * [5, 4, 5, 5][i]
            * c.high.P[i][14336]
            * F(37, 25000)
        )
    exc = 512 * 10**9 * (F(218 * 251, 250 * 2**289) + F(14 * 512, 2**60))
    v = (total + exc) * 10**9 * F(1000, 199) / (512 * 10**9 - F(3 * 509958579976, 5))
    assert ceil(v) == target, (b, guard, theta, float(v), target)
    print(
        "slots, guard, credit, integrated ppb",
        b,
        guard,
        theta,
        round(float(v), 6),
        target,
        flush=True,
    )


if __name__ == "__main__":
    cycles()
    slot_controls()
    layout()
    envelope()
    control.mean_cumulants()
    for band in range(4):
        control.walls(band)
    for b, guard, n, target in [
        (4, 0, 8, 30014),
        (4, 100, 9, 54840),
        (5, 0, 8, 1895),
        (5, 100, 9, 6574),
        (5, 150, 9, 45929),
        (5, 200, 10, 40390),
        (6, 0, 8, 1483),
        (8, 0, 8, 1466),
        (-1, 0, 8, 1464),
    ]:
        confirm(b, guard, F(n, 10), target)
