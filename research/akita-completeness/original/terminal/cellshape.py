from decimal import Decimal, localcontext
from math import log
from pathlib import Path

import bias
from kernel5 import F, ceil, comb, law, p

assert __debug__
D = 10**30
STATES = [
    (342, 3000, 16),
    (360, 2150, 26),
    (256, 1650, 31),
    (360, 715, 30),
    (344, 2020, 16),
    (344, 2480, 16),
    (347, 2620, 25),
]


def histogram(i):
    return [
        (int(x), int(h))
        for t, x, h in map(str.split, Path("bins_o4.hist").read_text().splitlines())
        if int(t) == i
    ]


def data(i, n, u, hist):
    assert sum(v for x, v in hist) == p
    M = [sum(v * (x - u * 16) ** k for x, v in hist) for k in range(n + 1)]
    print("hist", i, len(hist), "mean", float(F(M[1], p * 16)) + u)
    assert abs(F(M[1], p * 16)) + 1 < ([5, 5, 100, 5, 5, 5, 5][i])
    raw = bias.conv(
        bias.power(M, 32), bias.power([x * 2**k for k, x in enumerate(M)], 96)
    )
    return [F(t, (16 * 6240) ** k * p**128) for k, t in enumerate(raw)]


def multiply(a, b):
    c = [0] * (len(a) + len(b) - 1)
    for i, y in enumerate(a):
        for j, x in enumerate(b):
            c[i + j] += y * x
    return c


def fit(v, d):
    with localcontext() as ctx:
        ctx.prec = 120
        w = [Decimal(x.numerator) / Decimal(x.denominator) for x in v]
        pp = [Decimal(1)]
        qq = []
        a = Decimal(1)
        results = []
        for m in range(d + 1):
            results.append([round(x * D) for x in pp])
            u = multiply(pp, pp)
            b = sum(y * x for x, y in zip(w, u))
            r = sum(y * x for x, y in zip(w[1:], u)) / b
            nxt = [0] + pp
            for i, x in enumerate(pp):
                nxt[i] -= x * r
            for i, x in enumerate(qq):
                nxt[i] -= x * b / a
            qq, pp, a = pp, nxt, b
        return results


def squares(i, u, m, hist):
    v = data(i, 2 * m, u, hist)
    T = 10**92
    mom = [round(z * T) for z in v]
    pp = fit(v, m)
    for d in range(1, m + 1):
        y = pp[d]
        Y = 0
        for j in range(d + 1):
            qcoeff = [z * comb(k, j) for k, z in enumerate(y) if k >= j]
            sq = multiply(qcoeff, qcoeff)
            dot = sum(b * c + abs(b) for b, c in zip(sq, mom))
            Y += law.sqrt_up(F(dot, T)) * F(224, 15 * 6240) ** j
        iid = ceil(Y**2)
        yield d, y, iid


def certs(i):
    u, A, m = STATES[i]
    lines = []
    for d, y, iid in squares(i, u, m, histogram(i)):
        c = ceil(sum(abs(z) * F(A * 224, 6240) ** k for k, z in enumerate(y)) ** 2)
        cost = min(iid + ceil(F(c, 2**159)), 41 * (iid + ceil(F(c, 2**235))))
        lines.append((d, y, cost))
    return u, lines


def cross(i, x):
    return x if i != 2 else 16 * (x - 224 * 576) // 7


def eval_at(x, u, y):
    r = x - 224 * u
    if r <= 0:
        return 0
    v = 0
    z = 1
    for t in reversed(y):
        v = v * r + t * z
        z *= 6240
    return v


def positive(x, u, y):
    for j in range(len(y)):
        if eval_at(x, u, [t * comb(k, j) for k, t in enumerate(y) if k >= j]) <= 0:
            return False
    return True


def grid(i, start=75000, step=250):
    u, lines = certs(i)
    out = []
    avail = []
    k = 0
    for x in range(start, 229376, step):
        z = cross(i, x)
        while k < len(lines) and positive(z, u, lines[k][1]):
            avail.append(lines[k])
            k += 1

        def tail(d, y, c, z=z):
            v = eval_at(z, u, y)
            return F(c * 6240 ** (2 * d), v * v), d

        out.append(min([(F(1), 0)] + [tail(*line) for line in avail]))
    print(
        "table",
        i,
        *[
            (x, round(log(y) + x * 0.0008 - 74.618, 2), d)
            for x, (y, d) in zip(range(start, 229376, step), out)
            if x % 10000 == 0
        ],
    )
    return out
