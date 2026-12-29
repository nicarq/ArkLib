from math import comb, log, prod

from cohort import power
from sharpfull import (
    B,
    G,
    N,
    P,
    Q,
    S,
    a,
    amp,
    c,
    cache,
    ceil,
    exp_up,
    isqrt,
    power_up,
    sharper,
    up,
)
from singlegrid import p


@cache
def residues(k, r, v):
    if v >= 160:
        return power(k, r, v)
    return a.sharp_power(k, r, abs((v + 32) % 64 - 32))


import boost
from valuation import bound

assert __debug__


@cache
def taps(m, z):
    g = {0: 1}
    for _ in range(m):
        g = {
            i: 100 * g.get(i, 0) + z * (g.get(i - 1, 0) + g.get(i + 1, 0))
            for i in range(min(g) - 1, max(g) + 2)
        }
    return g


@cache
def shell_count(m, h, r):
    def price(z):
        w = taps(m, z)

        def f(i):
            return int(abs(i) == 1) if h == 8 else min(48, (h * i) ** 2)

        num = (
            sum(
                v * ((0 if i % (-r) else P) if r < 0 else boost.PWR(r, f(i)))
                for i, v in w.items()
            )
            ** 128
        )
        den = (100 ** (97 * m) * P**128 * z ** (31 * m)) << (129 * m)
        return Q(num, den)

    return min(price(z) for z in range(14, 34))


@cache
def shell(m, h, r):
    if h == 8 or r < 0:
        return shell_count(m, h, r)

    def f(j):
        return Q(
            sum(
                comb(j, l) * boost.PWR(r, min(48, (h * (j - 2 * l)) ** 2))
                for l in range(j + 1)
            ),
            P << j,
        )

    row = [f(j) for j in range(m + 1)]
    tail = (
        sum(comb(m, k) * p**k * (1 - p) ** (m - k) * max(row[k:]) for k in range(m + 1))
        ** 123
    )
    return min(tail, shell_count(m, h, r))


@cache
def quant(M, h):
    Z = [0] * (N + 1)
    for r in [
        1,
        2,
        3,
        5,
        7,
        10,
        14,
        19,
        25,
        33,
        45,
        60,
        80,
        100,
        140,
        200,
        300,
        500,
        800,
    ]:
        val = prod(shell(m, h, r) for m in M)
        x = min(
            1200, max(0, int((log(val.denominator) - log(val.numerator)) * 100 / r))
        )
        e = exp_up(Q(r, 100))
        v = val * Q(power_up(e, x), P)
        for j in range(1, N + 1):
            while x > 0 and (v.numerator << j) > v.denominator:
                x -= 1
                v = val * Q(power_up(e, x), P)
            if not x:
                break
            Z[j] = max(Z[j], x)
    return Z


@cache
def cost(M):
    assert 1 <= len(M) <= 5 and all(m in (2, 4, 6) for m in M)
    q = [None]
    for h in range(1, 9):
        q.append(a.seq(M, 160 if h == 8 else h, residues))
    zz = [None] + [quant(M, h) for h in range(1, 9)]
    d = c.s
    A = []
    for j in range(N + 1):
        uv = amp[8] * up(S * power_up(64 * P // 100, zz[8][j]), P)
        v = 0
        for h in range(1, 9):
            if h < 8:
                z = zz[h][j]
                uv += amp[h] * up(G(z) + 3 * G(2 * z), 4)
            v += amp[h] * min(
                S, 1 + isqrt(up(S * (d[0] * S + q[h][j] * sum(d)), sum(d)))
            )
        A.append((up(uv, B), up(v, B)))
    return A


@cache
def thresholds(M):
    def bits(p):
        return p.denominator.bit_length() - p.numerator.bit_length() - 1

    return (
        bits(prod(bound(0)[m] for m in M)),
        bits(prod(shell(m, 0, -2) for m in M)),
        bits(prod(shell(m, 0, -4) for m in M)),
    )


@cache
def revised(t, M, n, p):
    assert (p * n).denominator == 1
    b = int(p * n)
    u = t / (1 - p) * 224 * B / 1000
    x = exp_up(u) - P - P * u
    D = [power_up(sharper(r, t / p), b) for r in (2, 4, 8, 16)]
    assert D == sorted(D)
    C = power_up(exp_up(u), n - b) * D[-1]
    for j, (x1, y) in enumerate(cost(M)):
        if not j:
            continue
        r = sum(j > k for k in thresholds(M))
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
