from cmath import exp as cexp
from collections import Counter
from fractions import Fraction as F
from itertools import combinations, pairwise, product
from math import ceil, cos, factorial, pi, sqrt

import check as c
from exact import FULL, SPARSE, V, grid, poly, rates
from geometry import column_counts, source
from harmonic_tail import U, data

import high


def sources():
    rows = set()
    for k in range(68, 109):
        choices = [
            r
            for r in range(1024)
            if (16768 + 11 * r) // 256 == (16778 + 11 * r) // 256 == k
        ]
        assert len(choices) >= 22
        rows.add(choices[0])
    assert len(rows) == 41
    all_indices = {(k - 16768) // 11 for k in range(68 * 256, 109 * 256)}
    assert all_indices == set(range(58, 1013))
    late = {}
    for r in range(68, 109):
        for t in range(128):
            address = 15808 + 128 * r + t
            b, v = divmod(address, 1024)
            if 24 <= b <= 28:
                assert (b, v) not in late
                late[b, v] = (r, 2 * (t // 16) + t % 2)
    assert len(late) == 5120
    tally = Counter()
    for j in range(512):
        r, m = 171 * j % 512, 171 * (j - 1) % 512
        four = (r, r + 512, m, m + 512)
        assert (m - r) % 2
        mrows = [late[b, v][0] for b in range(24, 29) for v in four[2:]]
        assert len({x % 11 for x in mrows}) == 10
        viable = []
        for pair0 in combinations(range(24, 29), 2):
            lowrows = [late[b, v][0] for b in pair0 for v in four]
            if len({x % 11 for x in lowrows}) == 8:
                viable.append((pair0, lowrows))
        assert viable
        tally[len(viable)] += 1
        for target in [mrows, viable[0][1]]:
            for j0 in range(11):
                a = next(
                    t
                    for t in range(11)
                    if all((16768 + t - 256 * x - j0) % 11 for x in target)
                )
                pivots = []
                for x in target:
                    pos = next(r for r in rows if (16768 + 11 * r) // 256 == x)
                    pivots.append(16768 + 11 * pos + a - 256 * x)
                assert len({i % 11 for i in pivots}) == len(pivots)
                assert j0 not in [i % 11 for i in pivots]
                for h, (x, k) in enumerate(zip(target, pivots)):
                    assert all(
                        ((256 * y + k - 16768) % 11 == a) == (y == x) for y in target
                    )
                assert min(e % 11 for e in range(8 * a, 8 * a + 8)) <= 3
    assert tally == Counter({5: 300, 2: 212})
    q = high.Q
    pieces = F(q, 2) + 14 * 8**3
    assert c.PREFIX * 2 * 512 * 2 * 10 * (pieces / q) ** 256 < F(1, 2**240)
    assert 41 * 11 < 256 * 41
    sup = tuple(max(v) for v in zip(*source(range(1024), range(256))))
    assert sup + (max(column_counts(range(1024), range(256)).values()),) == SPARSE
    print(
        "late cells, S1 rows, complete anchors",
        len(late),
        len(range(68, 109)),
        len(rows),
    )
    print("columns with two or five admissible low block choices", tally[2], tally[5])
    print("extra selected mass below 2^-240, restricted profile", SPARSE, flush=True)


def digits(s, base, count):
    out = []
    for _ in range(count):
        x = (s + base // 2) % base - base // 2
        out.append(x)
        s = (s - x) // base
    assert s == 0
    return out


def slicer():
    for q in [2**15 - 19, 2**16 - 59]:
        for d in range(4):
            keys = {}
            for x in range(-(q // 2), q // 2 + 1):
                vals = [digits((s * x + q // 2) % q - q // 2, 8, 7) for s in (1, -1, 2)]
                fixed = tuple(t for a in vals for j, t in enumerate(a) if j != d)
                z = tuple(a[d] for a in vals)
                key = (x % 8**d, fixed)
                if key in keys:
                    old, z0 = keys[key]
                    step = (x - old) // 8**d
                    assert all(a - b == s * step for a, b, s in zip(z, z0, (1, -1, 2)))
                keys[key] = (x, z)
            assert len(keys) <= F(q, 2) + 14 * 8**d
    print("radix slices checked on both toy grids and four digit indices", flush=True)


def harmonic():
    g = [(((z + 8) // 16 + 8) % 16 - 8) ** 2 - 21.5 for z in range(256)]
    assert all(x == y for x, y in zip(g[::2], g[1::2]))
    for d in (1, 2):
        raw, b = data(d)
        v = [
            sum(g[z] * cexp(-1j * pi * z * k / 128) for z in range(1, 256, 2)) / 128
            for k in range(1, d + 1)
        ]
        y = [
            x
            - 2
            * sum(
                (a * cexp(1j * pi * (z | 1) * k / 128)).real for k, a in enumerate(v, 1)
            )
            for z, x in enumerate(g)
        ]
        assert max(abs(x) for x in y) <= float(b) + 1e-10
        for p in range(5):
            for k in range(65):
                c0 = (
                    sum(
                        y[z] ** p * cexp(-1j * pi * k * z / 128)
                        for z in range(1, 256, 2)
                    )
                    / 128
                )
                assert abs(c0.imag) < 1e-9
                assert (
                    abs(c0) * (1 + (0 < k < 64)) / factorial(p) < raw[k][p] / U + 1e-8
                )
                if k in (1, 3) and p >= 2:
                    assert c0.real < -1
        for t in range(1, 4):
            assert (
                sum(
                    abs(
                        sum(
                            y[z] ** t * cexp(-1j * pi * k * z / 128) for z in range(256)
                        )
                        / 256
                    )
                    for k in range(256)
                )
                < (33000 / 448) ** t
            )
        for k in (1, 3):
            assert min(cos(pi * k * z / 128) for z in range(-16, 17)) > 0
        assert min(cos(pi * 5 * z / 128) for z in range(-16, 17)) < 0
        print(
            "harmonic and signed alias checks",
            d,
            "minimum scalar",
            round(min(y), 8),
            "maximum",
            round(max(y), 8),
            flush=True,
        )


def orthogonality():
    masks = [(-1, 0), (1, 0), (0, 1)]

    def dot(u, v):
        return sum(a * b for a, b in zip(u, v))

    for count in (1, 2):
        law = [sum(v, ()) for v in product(masks, repeat=count)]
        basis = [(1,) * len(law)] + [
            tuple(sqrt(2) * v[j] for v in law) for j in range(2 * count)
        ]
        dim = 1 + 2 * count
        grid = list(product(range(4), repeat=2 * count))
        mass = 0
        for x in grid:
            phi = [
                cexp(
                    1j
                    * (
                        dot(x, v) * pi / 2
                        + sum((k + 1) * (a + 1) ** 2 for k, a in enumerate(v))
                    )
                )
                for v in law
            ]
            mass += sum(abs(dot(phi, t) / len(law)) ** 2 for t in basis) / len(grid)
        assert abs(mass - dim / 3**count) < 1e-10
        print(
            "toy kernel projection, independent blocks",
            count,
            "unconditional phase bound",
            round(mass, 9),
            flush=True,
        )


def integrate():
    spec = (5, 1, 1, 2)
    lev = F(9, 10)
    total = c.S * (c.PREFIX * F(218, 2**289) + F(1, 2**220) + F(5120, 2**60))
    for i in range(4):
        wall = high.wall(i, 66000)
        for k, (x, v) in enumerate(wall):
            if not x:
                continue
            for h, rate in zip(c.KNOTS, rates(i, 0)):
                assert (
                    25000 * x * rate.denominator <= 37 * v * ((k - 1 - h) ** 2 - V) ** 2
                )
        assert all(
            any(
                25000 * x * rate.denominator * 1000000
                > 37 * v * 999999 * ((k - 1 - h) ** 2 - V) ** 2
                for k, x, v in ((k, x, v) for k, (x, v) in enumerate(wall) if x)
            )
            for h, rate in zip(c.KNOTS, rates(i, 0))
        )
        val = F()
        for p, q, a, h, z in reversed(grid(FULL)):
            assert not p or p * z * z >= 1
            u = next(k for k, (x, y0) in enumerate(pairwise(c.KNOTS)) if x <= h <= y0)
            x, y0 = c.KNOTS[u : u + 2]
            t, r = rates(i, 0)[u : u + 2]
            w = t + (r - t) * (h - x) / (y0 - x)
            g = F(ceil(10**10 * w * poly(spec, z, a, i < 2)), 10**10)
            val += (q - p) * max(0, g - lev)
        total += (
            val * (80, 160, 32, 240)[i] * (5, 4, 5, 5)[i] * high.P[i][-1] * F(37, 25000)
        )
    amount = 10**9 * F(1000, 199) * total / (512 * 10**9 - F(3 * 509958579976, 5))
    assert ceil(amount) == 39285
    print(
        "reverse integration at 90% credit", round(float(amount), 6), "ppb", flush=True
    )


if __name__ == "__main__":
    sources()
    slicer()
    harmonic()
    orthogonality()
    integrate()
