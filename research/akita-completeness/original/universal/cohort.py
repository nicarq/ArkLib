from contextlib import redirect_stdout
from fractions import Fraction as Q
from functools import cache
from io import StringIO
from math import ceil, comb, isqrt

with redirect_stdout(StringIO()):
    import cosine as c
    import harmony as a
from certificate import P, exp_up, power_up, up
from earlier import abs_hat
from valuation import bound

assert __debug__
S = a.S
N = 600
amp = [0, 26427, 6819, 3169, 1890, 1302, 988, 807, 27352]
B = sum(amp)


def verify():
    f = [2 * (((i + 8) // 16 + 8) % 16 - 8) ** 2 - 43 for i in range(256)]
    h = [abs_hat(f, i) / 2 for i in range(256)]
    assert sum(f) == sum((-1) ** i * v for i, v in enumerate(f)) == 0
    for j in range(1, 9):
        mass = sum(x for i, x in enumerate(h) if min(i % 128, 128 - i % 128, 8) == j)
        assert 1000 * mass <= amp[j], (j, mass)
    u = [abs_hat([1] * 16, k) for k in range(256)] * 2
    assert max(u[k] for k in range(8, 121)) <= Q(64, 100)
    assert (
        max(u[i + j] * u[i - j] for i in range(8, 121) for j in range(128))
        <= Q(64, 100) ** 2
    )
    for j in range(-56, 57):
        assert max(u[j], u[j + 128]) <= c.G ** min(192, j * j)
    for i, b in enumerate([29, 118]):
        assert bound(i)[2] <= Q(1, 2**b)
    assert Q(101, 100) * Q(2**32, 2**32 - 99) ** (6 * 2048) < Q(1011, 1000)
    assert [sum(t % 8 == j for t in range(66, 109)) for j in range(8)] == [
        5,
        5,
        6,
        6,
        6,
        5,
        5,
        5,
    ]


@cache
def power(n, r, v):
    if v > 150:
        assert v % 160 == 0
        return up(c.D * power_up(64 * P // 100, n), P) if v == 160 else c.D
    return a.sharp_power(n, r, v)


c.power = power
a.K = [
    2,
    4,
    6,
    8,
    10,
    12,
    16,
    20,
    24,
    32,
    48,
    64,
    80,
    96,
    112,
    128,
    160,
    192,
    224,
    256,
    320,
]


@cache
def quantile(d, h):
    v = a.seq((2,) * d, 160 if h == 8 else h)
    return [min(S, isqrt(up(S * (c.s[0] * S + k * sum(c.s)), sum(c.s))) + 1) for k in v]


@cache
def overlap(d, unsigned=False):
    M = {}
    for j in range(32):
        f = comb(31, j) * comb(97, 31 - j)
        for l in range(j + 1):
            k = 62 - 2 * j + (0 if unsigned else 4 * l)
            M[k] = M.get(k, 0) + f * comb(j, l) * 2 ** (31 - j)
    Y = {0: 1}
    for _ in range(d):
        z = {}
        for x, v in M.items():
            for y, w in Y.items():
                z[x + y] = z.get(x + y, 0) + v * w
        Y = z

    def q(j):
        p = 0
        for k, w in sorted(Y.items()):
            p += w
            if p << j >= 1 << (129 * d):
                return k
        raise ArithmeticError

    return [q(j) for j in range(N + 1)]


@cache
def G(n):
    return up(S * power_up(ceil(c.G * P), n), P)


@cache
def profile(d):
    q = [None] + [quantile(d, h) for h in range(1, 9)]
    v = [up(sum(amp[h] * q[h][j] for h in range(1, 9)), B) for j in range(N + 1)]
    M = []
    for x, y in zip(overlap(d), overlap(d, True)):
        m = amp[8] * up(S * power_up(64 * P // 100, y), P)
        for h in range(1, 8):
            z = min(12, h * h) * x
            m += amp[h] * up(G(z) + 3 * G(2 * z), 4)
        M.append(up(m, B))
    return list(zip(M, v))


def low(r, t):
    def part(w):
        return up(
            sum(exp_up(t * w * ((k - 8) ** 2 - Q(43, 2))) for k in range(0, 16, r)),
            16 // r,
        )

    return up(power_up(part(1), 32) * power_up(part(2), 96), P)


@cache
def value(t, d, n, p):
    assert (p * n).denominator == 1
    b = int(p * n)
    u = t / (1 - p) * 224 * B / 1000
    x = exp_up(u) - P - P * u
    D = [power_up(low(r, t / p), b) for r in (2, 4, 8, 16)]
    assert D == sorted(D)
    C = power_up(exp_up(u), n - b) * D[-1]
    for j, (x1, y) in enumerate(profile(d)):
        if not j:
            continue
        r = sum(j > k * d for k in (29, 118, 129))
        z = P + ceil(P * u * x1 / S + x * (Q(y, S) ** 2))
        C += D[r] * power_up(z, n - b) * (1 << (N - j))
    v = Q(C, (P**2) << N)
    lo, hi = 0, 1000000
    while hi - lo > 1:
        k = (lo + hi) // 2
        if v * exp_up(Q(-k, 1000)) <= P:
            hi = k
        else:
            lo = k
    assert v * exp_up(Q(-hi, 1000)) <= P
    return hi


def check(s, price):
    t = Q(s, 10**9)
    R = Q(17, 20)
    u = value(8 * t * R, 2, 128, Q(3, 32))
    v = value(8 * t / R, 3, 128, Q(3, 32))
    x = value(8 * t, 3, 128, Q(3, 32))
    y = value(16 * t, 3, 64, Q(3, 32))
    w = Q(5 * (u + v) + 4 * x + 2 * y, 16000)
    print(s, u, v, x, y, float(w), price, flush=True)
    assert Q(1011, 1000) * exp_up(w - Q(price)) <= P


if __name__ == "__main__":
    verify()
    for s, price in [
        (1000, "1.41"),
        (2000, "2.90"),
        (3000, "4.52"),
        (4000, "6.28"),
        (4666, "7.53"),
        (5000, "8.19"),
        (5534, "9.29"),
        (6000, "10.29"),
        (6240, "10.83"),
        (6500, "11.42"),
        (7000, "12.60"),
        (7500, "13.85"),
        (8000, "15.15"),
        (8500, "16.52"),
        (9000, "17.99"),
    ]:
        check(s, price)
