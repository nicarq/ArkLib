from collections import Counter
from fractions import Fraction as F
from functools import cache
from hashlib import sha256
from itertools import accumulate, pairwise, product
from math import ceil, lcm
from pathlib import Path

SRC = Path(__file__).resolve().parents[2]
Q = 2**32 - 99
N = (80, 160, 32, 240)
M = (5, 4, 5, 5)
J = 10**9
L = 16384
U = 10**6
V = 2**70
H = 14336
R = 6 * H
DEN = lcm((800**2 * 100000) ** 2, 10000**4)
GRID = sorted(
    Counter(56 * sum(x * x for x in y) for y in product(range(-8, 8), repeat=4)).items()
)
assert sum(w for x, w in GRID) == 65536 and GRID[-1][0] == H
COEFF = (
    (4717, 2325, 550, 90, 15),
    (1790, 914, 262, 63, 12),
    (1190, 602, 128, 20, 5),
    (1124, 573, 122, 20, 5),
)
ARCHIVE = (
    (5982, 160, 415, 250000000, 750),
    (6000, 135, 375, 24000000, 750),
    (5677, 120, 340, 2400000, 750),
    (5633, 85, 275, 960000, 750),
    (5712, 50, 190, 800000, 750),
    (5577, 30, 60, 480000, 750),
    (5238, 120, 330, 1200000, 950),
    (5794, 30, 60, 1200000, 950),
)


def levels(file, digest):
    s = file.read_bytes()
    assert sha256(s).hexdigest() == digest
    p = [tuple(map(int, x.split())) for x in s.splitlines()]
    assert all(i * 50 == a for i, (a, b) in enumerate(p)) and p[-1][1] == 512 * J
    return [b for a, b in p]


a = levels(
    Path(__file__).with_name("fourier.txt"),
    "1c2162674cec7ac98cac950381641d6c09b836bb243d2420bed8afc7f3d58360",
)
b = levels(
    SRC / "columnlaw/sparse/levels.txt",
    "c1e0a437cce851c1510ad1392ef4205f3b05ada984292d7d139f06e6d127d071",
)
C = [min(x, y) for x, y in zip(a, b)] + a[len(b) :]
assert len(C) == 2863 and C == sorted(C)
G = C[:2]
for x in C[2:]:
    G.append(max(x, 2 * G[-1] - G[-2]))
assert all(x <= y for x, y in zip(C, G)) and G == sorted(G)
assert all(z + x >= 2 * y for x, y, z in zip(G, G[1:], G[2:]))


def tick(e):
    t, w = divmod(e + 49, 50)
    return (((50 - w) * G[t] + w * G[t + 1]) * L + 50 * J - 1) // (50 * J)


K = 2364
assert tick(50 * (K - 1) + H) <= 450 * L


@cache
def table():
    return [[(tick(50 * k + x), w) for x, w in GRID] for k in range(K)]


def rate(r):
    return ceil(F(100 * L, r))


@cache
def charges(r):
    if not r:
        return C
    n = rate(r)
    assert F(9 * (8 * 450 * L + n), 2 * Q**2) <= F(8, 2**39)

    @cache
    def power(i):
        if i == 0:
            return V
        if i == 1:
            return V + (V + n - 1) // n
        if i == -1:
            return V - V // (n + 1)
        u = power(i // 2)
        t = (u * u + V - 1) // V
        return (t * power(1) + V - 1) // V if i % 2 else t

    out = []
    rhs = (65536 * V * V) ** 8 * Q**4
    for row in table():
        h = row[-1][0]
        u = sum(w * power(z - h) for z, w in row)
        a, b = -1, h + 4 * n

        def ok(j, u=u, h=h):
            return (u * power(h - j)) ** 8 * 2**128 <= rhs

        while b - a > 1:
            mid = (a + b) // 2
            if ok(mid):
                b = mid
            else:
                a = mid
        assert ok(b)
        out.append(ceil(F((b + 2) * J, L)))
    assert out[0] <= J
    power.cache_clear()
    return out


def increments(fn):
    y = [fn(x) for x in range(R + 1)]
    d = [v - u for u, v in pairwise(y)]
    assert y[0] == 0 and d[0] >= 0 and all(v >= u for u, v in pairwise(d))
    return d


low = increments(
    lambda x: (
        max(0, 100000 * x * x + 32849 * 800 * x - 89736 * 800**2) ** 2
        * (DEN // (100000 * 800**2) ** 2)
    )
)


@cache
def merged(f):
    high = increments(lambda x: f * x**4 * (DEN // 10000**4))
    return list(accumulate(sorted(low + high)[:R], initial=0))


@cache
def images(i, clip):
    a, b, c, d, e = COEFF[i]
    m = M[i]
    D = m * 400

    def value(s):
        t = s - 4816 * m - 194
        if clip:
            t = max(-5 * D // 2, t)
        return a * D**4 + t * (b * D**3 + t * (c * D**2 + t * (d * D + t * e)))

    p = [value(s) for s in range(m * H + 1)]
    assert min(p) >= 0 and all(x + z >= 2 * y for x, y, z in zip(p, p[1:], p[2:]))
    if clip:
        assert p[0] <= p[1]
    return p


@cache
def frontier(i, f, c, empty, z, clip):
    m = (M[i] - empty) * H
    D = (M[i] * 400) ** 4
    assert 0 <= z <= empty * H
    a = images(i, clip)
    b = merged(f)
    binary = 224 if i in (1, 2) else 0
    vals = []
    for k in range((R + binary + m + 49) // 50 + 1):
        t = 50 * k - 49 - binary
        l, u = max(0, t - R), min(m, t + 49)
        if l > u:
            continue

        def score(s, t=t):
            return DEN * a[s + z] + D * b[max(0, t - s - 19264 - c)]

        x, y = l, u
        while x < y:
            w = (x + y) // 2
            if score(w) <= score(w + 1):
                y = w
            else:
                x = w + 1
        p = score(x)
        assert (x == l or p <= score(x - 1)) and (x == u or p <= score(x + 1))
        vals.append((k, x, p))
    return vals


def band(i, row, empty=0, z=0, clip=False):
    T, r, s, f, c = row
    vals = frontier(i, f, c, empty, z, clip)
    q = charges((r, s, 0, 0)[i])
    scale = DEN * (M[i] * 400) ** 4
    err, k, x = min(
        (J * p - T * (q[k] if k < len(q) else 513 * J) * scale, k, x)
        for k, x, p in vals
    )
    return err * U // (J * scale), k, x, len(vals)


def line(row, empty=0, z=(0, 0, 0, 0), clip=False):
    T, r, s, _, _ = row
    y = [band(i, row, empty, z[i], clip)[0] for i in range(4)]
    v = T * U + sum(n * t for n, t in zip(N, y)) // 512
    k = ceil(
        U * T * (F(1, 4096) + F(80 * (rate(r) + 1) + 160 * (rate(s) + 1), 512 * 8 * L))
    )
    return v, k, y


def old():
    path = SRC / "pooledcost/switching/switch_prices.log"
    items = [
        tuple(map(int, x.split()))
        for x in path.read_text().splitlines()
        if x[:1].isdigit()
    ]
    assert [(r[0], r[1]) for r in items] == list(product(range(8), range(4)))
    return [
        [min(items[j * 4 + i][2], items[j * 4 + i][6]) for i in range(4)]
        for j in range(8)
    ]
