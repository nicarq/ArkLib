"""L4 residue exponential moments on the 32-point donor grid."""

import sys
from math import ceil, comb, isqrt, log
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "terminal"))
from aggregate import check_variance, expower, fibers, invexp, spec
from l5 import P, cosine

from terminal import F, Q, cache, explow, mul, powup, product

assert __debug__
S = 10**84
N = 10**6
BOUND = 200
BETA = F(7115, 10000)
GRID = (
    0,
    5,
    10,
    15,
    20,
    22,
    24,
    26,
    28,
    30,
    32,
    34,
    36,
    38,
    40,
    42,
    44,
    46,
    48,
    50,
    52,
    54,
    56,
    58,
    60,
    65,
    70,
    75,
    80,
    85,
    90,
    95,
    100,
    110,
    120,
    130,
    140,
    150,
    160,
    170,
    180,
    190,
    200,
    210,
    220,
    240,
    260,
    280,
    300,
    320,
    340,
    360,
    380,
    400,
    425,
    450,
    475,
    500,
    525,
    550,
    575,
    600,
    625,
    650,
    675,
    700,
    725,
    750,
    775,
    800,
    825,
    850,
    875,
    900,
    925,
    950,
    975,
    1000,
)


def up(x, y):
    return -(-x // y)


def root(v, n):
    if v <= 1 or n == 1:
        return v
    assert n > 0
    x = 1 << up(v.bit_length(), n)
    while True:
        y = ((n - 1) * x + v // x ** (n - 1)) // n
        if y >= x:
            break
        x = y
    assert x**n <= v < (x + 1) ** n
    return x + int(x**n < v)


def ratpow(x, a, b):
    if not x:
        return 0
    assert x > 0 and a > 0 and b > 0
    y = x**a
    return root(y * S ** (b - a) if b >= a else up(y, S ** (a - b)), b)


def logup(v, scale=Q):
    n = ceil((log(v) - log(scale)) * N) + 1
    assert n > 0 and explow(F(n, N)) * scale >= Q * v
    return n


def loglow(v, scale=Q):
    n = int((log(v) - log(scale)) * N) - 1
    assert n >= 0 and expower(F(n, N)) * scale <= Q * v
    return n


@cache
def phi(u):
    if not u:
        return Q, Q
    assert u > 0
    p = F(u, N)
    x = [expower(p * k * k) for k in range(33)]
    y = [explow(p * k * k) if k else Q for k in range(33)]
    return (
        sum(y[abs(i)] for i in range(-32, 32)) // 64,
        up(sum(x[abs(i)] for i in range(-32, 32)), 64),
    )


@cache
def avg(u):
    if not u:
        return 0, 0
    a, b = phi(u)
    c, d = phi(2 * u)
    return 32 * loglow(a) + 96 * loglow(c), 32 * logup(b) + 96 * logup(d)


@cache
def fold(u):
    p = F(u, N)
    values = [expower(p * i * i) for i in range(-32, 32)]
    for i, x in enumerate(values, -32):
        assert x - (explow(p * i * i) if i else Q) < Q // 10**14
    den = 64 * phi(u)[0]
    q = [S]
    for j in range(1, 64):
        v = 0
        for i, x in enumerate(values, -32):
            l, h = cosine(i * j)
            v += x * (h if j % 2 == 0 else -l) + P * (Q // 10**14 + 1)
        assert v > 0
        q.append(up(S * v, P * den))
    return tuple(x + y for x, y in zip(q[:32], q[32:]))


@cache
def envelope():
    def psi(i):
        if i % 64 == 0:
            return S
        if i % 2 == 0:
            return 0
        lower = isqrt(P * (P - cosine(i)[1]) // 2)
        assert lower > 0
        return up(P * S, 32 * lower)

    single = [max(psi(i), psi(i + 32)) for i in range(1, 32, 2)]
    pair = [
        up(max(psi(i + j + k) * psi(i - j + k) for k in (0, 32)), S)
        for i in range(1, 32, 2)
        for j in range(0, 32, 2)
    ]
    return single, pair


def norm(v, a, b):
    return ratpow(sum(ratpow(x, a, b) for x in v), b, a)


def grade():
    a, b = 4, 3
    assert 2 * BOUND * 1024 < N
    g, h = fold(BOUND), fold(2 * BOUND)
    j, k, l, m = [F(norm(v, a, b), S) for v in [g[::2], g[1::2], h[::2], h[1::2]]]
    x, y = [F(ratpow(sum(ratpow(e, 8, 1) for e in v), 1, 4), S) for v in envelope()]
    assert max(x, y) < 1
    rate = max(k / j, m / l)

    def array(v):
        return [ceil(S * v**i) for i in range(129)]

    uu = array(rate)
    vv = array(max(x, y))
    tot = 0
    X = j**32 * l**96
    K = (j + k) ** 32 * (l + m) ** 96
    V = (1 + x) ** 32 * (1 + 2 * y) ** 48
    for d in range(1, 129):
        w = [a0 - b0 for a0, b0 in zip(spec(128, d), spec(128, d - 1))]
        A = min(ceil(S * K), ceil(X * sum(i * j0 for i, j0 in zip(w, uu))))
        B = min(ceil(S * V), sum(i * j0 for i, j0 in zip(w, vv)))
        q = ceil(B * fibers(d) / (BETA * comb(128, 31)))
        tot += A * min(S, q)
    print("log expected nonzero parity", log(tot) - 2 * log(S))
    assert tot * expower(F("15.8")) < S**2 * Q
    even = F(g[0], S) ** 32 * F(h[0], S) ** 96
    assert (F(1, 2) + even) * Q < explow(F(".5"))
    assert 2 * expower(F(15)) < explow(F("15.8"))
    return tot


def transform(u, m):
    f, g = fold(u), fold(2 * u)
    a, b = envelope()
    r = round(16 * (1 + (0.09 + 0.22 * (m - 1)) + 0.00085 * u * (1 + 0.8 * (m - 1))))
    r = max(17, r)

    def power(x, num, den):
        from math import gcd

        z = gcd(num, den)
        return ratpow(x, num // z, den // z)

    def mass(y):
        return sum(power(x, r, 16) for x in y)

    def active(y):
        return sum(power(x, m * r, r - 16) for x in y)

    def product_bound(x, y, n):
        return up(x**32 * y**n, S ** (31 + n))

    q = product_bound(mass(f), mass(g), 96)
    z = product_bound(S + active(a), S + 2 * active(b), 48)
    val = power(q, 16, r) * power(z, r - 16, r)
    return logup(val, S * S)


@cache
def lift(v):
    beta = F(v, N)
    factors = []
    for w, c in ((1, 32), (2, 96)):
        s = max(
            up(
                sum(
                    expower(w * beta * (32 - abs(i)) ** 2)
                    for i in range(-16 + j, 16, 2)
                ),
                16,
            )
            for j in (0, 1)
        )
        factors.append(powup(s, c))
    return product([*factors, invexp(beta * 76496)])


@cache
def tail(u):
    t = F(u, N)
    out = []
    for a in range(66000, 85001, 500):
        b = max(u + 1, round(500 + (a - 66000) / 28))
        p = mul(lift(b), invexp(F((b - u) * a, N)))
        value = F(expower(t * a), Q) - 1 - t * a
        out.append((a * a, value, p))
    return out


def variance(u, m):
    t = F(u, N)
    v = (0, 74, 46, 41)[m] * 10**6
    q = min(ceil((1 + t + F(v, d) * w) * Q) + p for d, w, p in tail(u))
    return u * 76496 + logup(q)


def table():
    check_variance()
    entries = {0: [[0] * 3 for _ in range(4)]}
    for u in GRID[1:]:
        cost = avg(u)[1]
        entries[u] = [[] for _ in range(4)]
        for m in [1, 2, 3]:
            v = variance(u, m) if u <= 450 else 1000 * N
            base = transform(u, m)
            for bad in range(4):
                k = min(m, bad) if m >= 2 and u <= BOUND else m
                h = min(base, up(k * base + (m - k) * 500000, m))
                entries[u][bad].append(min(v, cost + h))
        for i in range(3):
            assert all(
                a <= b for a, b in zip(entries[u][i], entries[u][i + 1], strict=True)
            )
        assert entries[u][3][-1] == min(v, cost + base)
        print(u, *[round((v - cost) / N, 4) for v in entries[u][3]], flush=True)
    return entries


if __name__ == "__main__":
    grade()
    table()
