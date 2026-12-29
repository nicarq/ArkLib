import sys
from bisect import bisect_right
from fractions import Fraction as Q
from functools import cache
from math import ceil, gcd, log2
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent.parent / "l3"))
from earlier import certify_tables, coefficient
from masks5 import G, abs_hat, f, g
from repeat import distribution, exponent, p

assert __debug__
D = 10**12
T = 1 << 60
tilts = [
    (6, 0, 4),
    (5, 6, 6),
    (9, 1, 2),
    (9, 3, 2),
    (11, 2, 3),
    (9, 8, 5),
    (10, 5, 4),
    (15, 5, 4),
    (20, 8, 5),
    (30, 9, 5),
    (40, 9, 5),
]
amp = [500, 13214, 3410, 1585, 945, 651, 494, 404]
alias = [500, 161, 82, 57, 45, 38, 34, 32]


def constants():
    certify_tables()
    for k in range(1, 8):
        assert abs_hat(f, k) + abs_hat(f, 128 + k) <= Q(amp[k], 1000)
        assert abs_hat(f, 128 + k) <= Q(alias[k], 1000)
    assert abs_hat(f, 1) <= Q(13054, 1000)
    assert abs_hat(f, 2) <= Q(3328, 1000)
    assert abs_hat([x * x for x in f], 2) + abs_hat([x * x for x in f], 130) <= 232
    assert abs_hat([x * x for x in f], 3) + abs_hat([x * x for x in f], 131) <= 125
    u = [abs_hat([1] * 16, k) for k in range(256)] * 2
    assert all(u[k] <= G ** (k * k) for k in range(1, 15))
    assert max(u[k] for k in range(8, 121)) <= Q(64, 100)
    assert (
        max(u[i + j] * u[i - j] for i in range(8, 121) for j in range(128))
        <= Q(64, 100) ** 2
    )
    assert max(u[k] for k in range(114, 143)) <= Q(1, 15)
    assert Q(224, 15**5) + Q(8 * 13054 * 161, 10**6 * 15**5) < Q(1, 1000)
    for n, rad, lim in [(2, 13, 134)] + [(1 << i, 14, 112) for i in range(2, 8)]:
        assert coefficient(n, Q(rad)) ** 5 * 2**151 < 2**490 * rad ** (lim + 1)
    U = Q(64, 100)

    def moments(e):
        x = G**e
        m = (
            43
            + 2 * (Q(13054, 1000) * x + Q(3328, 1000) * x**4 + 56 * x**9)
            + 112 * (Q(1, 5) ** 5 + U**155)
        )
        v = (
            Q(1513, 2)
            + 2 * (125 * x + 232 * x**4 + 125 * x**9 + 4230 * x**16)
            + 8460 * U**155
        )
        return m, v

    a, b = moments(155)
    c, d = moments(310)
    assert 56 * (a + 3 * c) < 10800
    assert 104 * (b + 3 * d) < 337000
    assert Q(416 * bound(310, 0), D) < 4000
    assert 112**2 * (416 * U**21 + 49760 * U**43 + 50176 * U**155) < 500
    assert 337000 + 4000 + 500 < 346000
    assert G**4350 * D < 1


@cache
def hi(n):
    return ceil(G**n * D) if n < 4350 else 1


@cache
def lo(n):
    return int(g**n * D)


def bound(s, c, count=5):
    q = 124 * count - s
    r = max(31 * count, 62 * count - s)
    x = 251000 * D + 2000 * sum(alias[i] * hi(i * i * r) for i in range(1, 8))
    x += 2 * 13054**2 * (hi(q - 2 * c) - lo(q) + hi(q) - lo(q + 2 * c))
    x += 2 * 161**2 * (hi(q - 2 * c) + hi(q + 2 * c) + 2 * hi(q))
    for i in range(1, 8):
        for j in range(i, 8):
            if i == j == 1:
                continue
            k = i * i * q + (j * j - i * i) * r
            a = max(16, (i + j) ** 2)
            z = 2 * i * j * c
            y = 2 * hi(k) + hi((k + z) * 16 // a) + hi(max(0, k - z) * 16 // a)
            x += (2 if i == j else 4) * amp[i] * amp[j] * y
    return p.up(x, 10**6)


@cache
def root(n):
    a, b = 0, T << max(0, n // 20 + 1)
    while b - a > 1:
        m = (a + b) // 2
        if (m**20 << max(0, -n)) <= (T**20 << max(0, n)):
            a = m
        else:
            b = m
    return a


def convolve(x, y):
    return [
        p.up(sum(a * b for a, b in zip(x[: i + 1], y[i::-1])), T) for i in range(32)
    ]


@cache
def mgf(alpha, beta, count=5):
    W = [p.up(root(t) + root(-t) + 2, 2) for t in [2 * alpha, alpha]]
    K = [root(j * beta) + 1 for j in range(3)]

    def cyc(start, shift):
        res = [0] * 32
        for initial in [0, 1]:
            a, b = [0] * 32, [0] * 32
            (b if initial else a)[0] = T
            x = start
            while True:
                u = int(x % 64 < 16)
                v = int((x + shift) % 64 < 16)
                h = W[u]
                k = K[u + v]
                a, b = (
                    [i + j for i, j in zip(a, b)],
                    [0]
                    + [
                        p.up((i * T + h * j) * k, T * T) for i, j in zip(a[:-1], b[:-1])
                    ],
                )
                x = (x + shift) % 128
                if x == start:
                    break
            res = [i + j for i, j in zip(res, b if initial else a)]
        return res

    end = 0
    for shift in range(1, 64):
        seq = [T] + [0] * 31
        for start in range(gcd(shift, 128)):
            seq = convolve(seq, cyc(start, shift))
        end = max(end, seq[31])
    return p.up(end**count, T ** (count - 1) << (98 * count))


def prepare():
    assert sum(Q(1, 2**r) for i, j, r in tilts) <= 1
    table = []
    for i, j, r in tilts:
        m = mgf(i, j)
        a = [root(i * c) for c in range(225)]
        b = [root(j * s) for s in range(311)]
        table.append((a, b, m << (r + 1)))
    return table


def cap(table, s, c):
    return sum(x[c] * y[s] // d for x, y, d in table)


def prices(A, B):
    data = []
    for v in (
        list(range(500, 2001, 100))
        + list(range(2250, 5501, 250))
        + list(range(6000, 10001, 500))
    ):
        p.CLIP = (
            6050
            if v < 650
            else 6000
            if v < 800
            else 5950
            if v < 1800
            else 5900
            if v < 3200
            else 5800
        )
        distribution.cache_clear()
        p.mix.cache_clear()
        a = Q(7, 2) if v < 1800 else Q(3) if v < 3000 else Q(5, 2) if v < 5500 else Q(2)
        b = exponent(64, a, A, B, 10800, v * 1000)
        data.append((1000 * v, max(b, 0)))
    return data


def envelope(data):
    xs = [0] + [x for x, b in data]
    ys = [1 << (200 - b) for x, b in data] + [1 << 200]
    assert xs == sorted(set(xs)) and ys[0] <= ys[1]
    for j in range(2, len(xs)):
        ys[j] = max(
            ys[j],
            ys[j - 1]
            + p.up(
                (ys[j - 1] - ys[j - 2]) * (xs[j] - xs[j - 1]), xs[j - 1] - xs[j - 2]
            ),
        )

    def price(x):
        i = min(bisect_right(xs, x), len(xs) - 1)
        return ys[i - 1] + p.up(
            (ys[i] - ys[i - 1]) * (x - xs[i - 1]), xs[i] - xs[i - 1]
        )

    return price


def verify():
    constants()
    t = prepare()
    costs = [
        (A, B, envelope(prices(A, B)))
        for A, B in [(6000, 800), (5800, 700), (5500, 500)]
    ]
    high = [0] * len(costs)
    for s in range(311):
        for c in range(min(224, (620 - s) // 2) + 1):
            v = 346000 + p.up(49760 * bound(s, c), D)
            z = cap(t, s, c)
            for i, (A, B, price) in enumerate(costs):
                high[i] = max(high[i], p.up(T * price(v), z))
    for (A, B, price), h in zip(costs, high):
        b = {6000: 138, 5800: 142, 5500: 146}[A]
        assert h * 2**b <= 2**200
        R = Q(1001, 1000)
        S = Q(101, 100)
        total = (
            R * (Q(1, 2**148) + Q(512, 2**160))
            + Q(39, 40) ** 4096
            + S * S * (R * Q(h, 2**200) + Q(64, 2**151))
        )
        assert total < Q(1, 2 ** min(143, b))
        print(A, B, 200 - log2(h), float(total * 2 ** min(143, b)), flush=True)


if __name__ == "__main__":
    verify()
