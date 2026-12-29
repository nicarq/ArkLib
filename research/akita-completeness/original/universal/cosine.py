import sys
from fractions import Fraction as Q
from functools import cache
from math import ceil
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "l3"))
from certificate import P, cos_range, exp_up
from earlier import G, abs_hat

assert __debug__
for i in range(256):
    assert (((i + 8) // 16 + 8) % 16 - 8) ** 2 + 32 * Q(cos_range(4 * i)[1], P) <= Q(
        32615, 1000
    )
for i in range(193):
    assert abs_hat([1] * 16, i) <= G ** min(i * i, 192)
D = 10**30


def mul(A):
    return [
        [-(-sum(x * y for x, y in zip(row, col)) // D) for col in zip(*A)] for row in A
    ]


params = {
    (2, 128): [33, 26, 32, 34],
    (4, 128): [24, 21, 23, 24],
    (6, 128): [21, 19, 20, 21],
    (12, 128): [19, 17, 18, 18],
    (2, 64): [26, 24, 28, 28],
    (4, 64): [22, 20, 22, 22],
    (6, 64): [20, 19, 20, 20],
    (12, 64): [18, 17, 18, 18],
}


@cache
def power(n, r, v):
    return ceil(D * G ** (n * r * min(48, v * v)))


@cache
def moment(m, n, L, h, kernel=None):
    scalar = power if kernel is None else kernel
    z = Q(params[m, n][L.bit_length() - 1], 100)
    g = {0: Q(1)}
    for _ in range(m):
        g = {
            i: g.get(i, 0) + z * (g.get(i - 1, 0) + g.get(i + 1, 0))
            for i in range(min(g) - 1, max(g) + 2)
        }

    def tr(r):
        if L == 1:
            return sum(g[i] * scalar(n, r, h * abs(i)) for i in g) / D
        A = [[ceil(g[i] * scalar(n, r, h * abs(i - j))) for j in g] for i in g]
        for _ in range(L.bit_length() - 1):
            A = mul(A)
        return Q(sum(row[i] for i, row in enumerate(A)), D)

    return tr(1) ** (32 // L) * tr(2) ** (96 // L) / (z ** (31 * m) * 2 ** (129 * m))


def root(x, n):
    lo = 0
    hi = 10**6
    while lo + 1 < hi:
        mid = (lo + hi) // 2
        if Q(mid, 10**6) ** n >= x:
            hi = mid
        else:
            lo = mid
    assert Q(hi, 10**6) ** n >= x
    return Q(hi, 10**6)


w = [1 + int(j % 4 != 0) for j in range(128)]
s = [sum(w[j] * w[(j + delta) % 128] for j in range(128)) for delta in range(128)]
assert sum(s) == 224**2


@cache
def envelope(c):
    return max(
        Q((((i + 8) // 16 + 8) % 16 - 8) ** 2)
        - sum(v * Q(cos_range(4 * j * (i + 128))[0], P) for j, v in enumerate(c, 1))
        for i in range(256)
    )


choices = [
    (32, 0, 0, 0),
    (30, 7, 0, 0),
    (31, 5, 0, 0),
    (29, 7, 3, 1),
    (28, 7, 3, 1),
    (30, 7, 3, 2),
    (28, 8, 3, 2),
    (29, 8, 3, 1),
]


def bound(c, ab, n):
    a, b = [sum(x * y for x, y in zip(c, vals)) / sum(c) for vals in zip(*ab)]

    def price(t):
        val = 1 + t * a + (Q(exp_up(t), P) - 1 - t) * b
        lo = 0
        hi = 10000
        while lo + 1 < hi:
            mid = (lo + hi) // 2
            if (val * Q(exp_up(-t * mid / 10000), P)) ** n * 2**148 <= 1:
                hi = mid
            else:
                lo = mid
        return hi

    cap = min(price(Q(j, 10)) for j in range(20, 81))
    return (
        min(14336, ceil(224 * (envelope(c) + sum(c) * Q(cap, 10000)))),
        c,
        cap,
    )


for m, d in [(2, 2), (2, 3), (2, 4), (2, 5), (2, 6), (4, 2), (4, 3), (6, 2), (12, 1)]:
    for n in [128, 64]:
        ab = []
        for h in range(1, 5):
            a, x, y, z = [root(moment(m, n, L, h) ** d, n) for L in (1, 2, 4, 8)]
            b = (
                s[0]
                + s[64] * x
                + (s[32] + s[96]) * y
                + (sum(s) - s[0] - s[64] - s[32] - s[96]) * z
            ) / sum(s)
            ab.append((a, b))

        print(m, d, n, min(bound(c, ab, n) for c in choices), flush=True)
