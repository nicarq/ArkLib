import sys
from fractions import Fraction as Q
from functools import cache
from math import ceil, comb, isqrt, prod
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "l3"))
from certificate import CYL, P, cos_range, exp_up, power_up, up
from groupprice import B, S, a, amp, c, residues, sharper, taps
from sharpfull import check_inputs

assert __debug__
orders = (
    1,
    2,
    3,
    4,
    5,
    6,
    7,
    8,
    10,
    12,
    14,
    16,
    18,
    20,
    24,
    28,
    32,
    36,
    40,
    48,
    56,
    64,
    80,
    96,
    112,
    128,
    160,
    200,
    240,
    320,
)


@cache
def test(h, k, w, i):
    if h == 8:
        return power_up(64 * P // 100, k) if i == 1 else P
    assert h in (1, 2)
    return power_up(ceil(c.G * P), k * w * min(48, (h * i) ** 2))


@cache
def signs(h, k, w, n):
    return up(
        sum(comb(n, j) * test(h, k, w, abs(2 * j - n)) for j in range(n + 1)), 1 << n
    )


def even_bound(k, w, m):
    v = [signs(1, 2 * k, w, n) for n in range(2 * m + 1)]
    D = [isqrt(P * x) for x in v[::2]]
    T = [P] + [
        max(up(P * v[i + j], D[j]) for j in range(m + 1)) for i in range(1, m + 1)
    ]
    assert all(T[i] * T[j] >= P * v[i + j] for i in range(m + 1) for j in range(m + 1))
    return T


@cache
def hit_counts(k, w, edge, m):
    return even_bound(k, w, m) if edge else [signs(1, k, w, n) for n in range(m + 1)]


@cache
def ratio_step(k, edge, m):
    v = [hit_counts(k, w, edge, m) for w in (1, 2)]
    assert all(row[0] == P and min(row) > 0 for row in v)
    cost = Q(1)
    for i in range(m):
        r = [[up(P * row[j + 1], row[j]) for j in range(i + 1)] for row in v]
        slopes = {0} | {
            (row[t] - row[s]) // (t - s)
            for row in r
            for t in range(1, i + 1)
            for s in range(t)
            if row[t] > row[s]
        }
        dual = [
            (b, *[max(x - b * j for j, x in enumerate(row)) for row in r])
            for b in slopes
        ]
        forced = max(map(max, r))
        val = 0
        for n, l, F, count in CYL:
            assert n > 0 and l + len(F) == 31 and n <= 128
            z = min(32, n)
            s = min(up(31 * i * b + z * max(x, y) + (n - z) * y, n) for b, x, y in dual)
            val += count * power_up(s, l) * power_up(forced, len(F))
        cost *= Q(val, (P * P) << 98)
    return min(cost, 1)


@cache
def angle(j):
    return cos_range(j * 16)[1]


@cache
def atom(m, k, h, z):
    def var(w):
        low = []
        for n in range(m):
            x = 100 * signs(h, k, w, n)
            y = 2 * z * signs(h, k, w, n + 1)
            low.append(Q(x * y, (x + y) ** 2))
        return min(low)

    V = 32 * var(1) + 96 * var(2)
    return min(P, up(sum(exp_up(V * Q(angle(j) - P, P)) for j in range(64)), 64))


@cache
def shell(m, k, h):
    def price(z):
        def part(w):
            return sum(
                comb(m, n) * (100 ** (m - n)) * (2 * z) ** n * signs(h, k, w, n)
                for n in range(m + 1)
            )

        return Q(
            part(1) ** 32 * part(2) ** 96 * atom(m, k, h, z) ** m,
            (100 ** (97 * m) * z ** (31 * m) * P ** (128 + m)) << (129 * m),
        )

    return min([Q(1)] + [price(z) for z in (16, 17, 18, 19, 20, 22, 25, 30, 35)])


@cache
def site(m, k, h):
    f = shell(m, k, h)
    return min(f, ratio_step(k, False, m)) if h == 1 and k <= 32 else f


@cache
def exclusive(m, k, L):
    def price(z):
        g = taps(m, z)
        p = (g[0], 2 * g[1], sum(g.values()) - g[0] - 2 * g[1])
        K = power_up(64 * P // 100, k)
        v = [
            [p[i] * (K if {i, j} == {0, 1} else P) for j in range(3)] for i in range(3)
        ]
        for _ in range(L.bit_length() - 1):
            v = [[sum(x * y for x, y in zip(r, s)) for s in zip(*v)] for r in v]
        t = sum(v[i][i] for i in range(3))
        return Q(
            t ** (128 // L), (P**128 * 100 ** (97 * m) * z ** (31 * m)) << (129 * m)
        )

    return min(
        [Q(1)] + [price(z) for z in (16, 17, 18, 20, 22, 24, 26, 28, 31, 34, 37)]
    )


@cache
def two(m, h, k, L):
    if h == 9:
        return exclusive(m, k, L)
    v = a.moment(m, k, L, 160 if h == 8 else h, residues)
    return min(v, ratio_step(k, True, m)) if h == 1 and k <= 20 else v


def mono(t):
    x = S
    out = []
    for v in reversed(t):
        x = min(x, v)
        out.append(x)
    return out[::-1]


@cache
def singles(M, h):
    return mono([a.root(prod(site(m, k, h) for m in M), k) for k in orders])


@cache
def edges(M, h):
    d = c.s
    w = (d[64], d[32] + d[96], sum(d) - d[0] - d[64] - d[32] - d[96])
    return mono(
        [
            up(
                sum(
                    x * a.root(prod(two(m, h, k, L) for m in M), k)
                    for x, L in zip(w, (2, 4, 8))
                ),
                sum(d),
            )
            for k in orders
        ]
    )


@cache
def profile(M):
    assert all(m in (2, 4, 6) for m in M)
    o = [None] + [edges(M, h) for h in range(1, 10)]
    out = []

    def root(v):
        return min(S, isqrt(ceil(S * v)) + 1)

    d = Q(c.s[0], sum(c.s))
    for i, (x, y, z) in enumerate(zip(*(singles(M, h) for h in [1, 2, 8]))):
        u = up(amp[1] * x + sum(amp[2:8]) * y + amp[8] * z, B)
        v = sum(
            amp[h] * root(o[h][i] + d * (S + (y if h < 4 else z)) / 2)
            for h in range(1, 8)
        )
        diag = 8 * d * Q(1000, amp[8]) ** 2 * (2 * S + 4 * x + 24 * y + 256 * z)
        v += amp[8] * root(min(o[8][i] + d * S, o[9][i] + diag))
        out.append((u, min(S, up(v * v, S * B**2))))
    return out


@cache
def thresholds(M):
    b = {2: (29, 118, 129), 4: (28, 143, 175), 6: (27, 151, 207)}
    return (0, *[sum(t) for t in zip(*(b[m] for m in M))])


def poly(n, w, cost):
    m = 0
    powers = []
    for k, v in zip(orders, w):
        T = [1]
        for _ in range(min(k, n)):
            T.append(T[-1] * v)
        powers.append(T)
    for j in range(n + 1):
        z = min(
            row[j] << (cost * j // k + int(cost * j % k != 0))
            for row, k in zip(powers, orders)
            if k >= j
        )
        m += comb(n, j) * z * P ** (n - j)
    return Q(m, (P ** (n - 1)) << cost)


@cache
def rate(t, M, n, p):
    assert (p * n).denominator == 1
    b = int(p * n)
    assert b > 0 and b < n <= 128
    u = t / (1 - p) * 224 * B / 1000
    x = exp_up(u) - P - P * u
    assert x >= 0
    w = [ceil((P * u * m + x * v) / S) for m, v in profile(M)]
    a0 = [power_up(sharper(r, t / p), b) for r in (2, 4, 8, 16)]
    C = sum(poly(n - b, w, cost) * v for v, cost in zip(a0, thresholds(M)))
    l, r = 0, 1000000
    while r > l + 1:
        q = (l + r) // 2
        if C * exp_up(Q(-q, 20000)) ** 20 <= P**22:
            r = q
        else:
            l = q
    assert C * exp_up(Q(-r, 20000)) ** 20 <= P**22
    return r


def check():
    from valuation import bound

    check_inputs()
    v = [bound(i) for i in range(3)]
    v[2][2] = Q(1, 1 << 129)
    for m in (2, 4, 6):
        assert all(x[m] * 2**b <= 1 for x, b in zip(v, thresholds((m,))[1:]))
