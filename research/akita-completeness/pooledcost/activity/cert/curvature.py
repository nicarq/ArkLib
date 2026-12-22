from fractions import Fraction as F
from functools import cache
from math import comb

from observations import TRANSFER, Q, upper

A = F(1204, 10**6)
B = F(242, 10**9)
assert A <= F(333, 106 * 64) ** 2 / 2 and B >= F(355, 113 * 64) ** 4 / 24
GRID_E = F(2**32, Q) ** 128
RANKFAIL = TRANSFER * 128 * F(5 * 8**10, Q) ** 128 / 5**48


@cache
def patterns(labels):
    if not labels:
        return {()}
    x = labels[0]
    out = set()
    for tail in patterns(labels[1:]):
        out.add(tuple(sorted((x,) + tail)))
        out.add(tuple(sorted((x, x) + tail)))
    for j, y in enumerate(labels[1:], 1):
        for tail in patterns(labels[1:j] + labels[j + 1 :]):
            a = (x + y, abs(x - y)) if x != y else (x + y,)
            out.add(tuple(sorted(a + tail)))
    return out


@cache
def moments(a):
    if not a:
        return (F(1),) + (F(0),) * 4
    x = a[0]
    u = moments(a[1:])
    v = tuple(
        F(sum(((2 * j + 1) * x) ** (2 * t) for j in range(-8, 8)), 16 * 2 ** (2 * t))
        for t in range(5)
    )
    return tuple(
        sum(comb(2 * t, 2 * j) * v[j] * u[t - j] for j in range(t + 1))
        for t in range(5)
    )


@cache
def stats(a):
    l = sum(i * i for i in a)
    x = moments(a)
    values = []
    for c in range(sum(a), -1, -2):

        def moment(t, c=c):
            return sum(
                comb(2 * t, 2 * j) * F(c, 2) ** (2 * (t - j)) * x[j]
                for j in range(t + 1)
            )

        p = A * moment(1) - B * moment(2)
        v = A * A * moment(2) - 2 * A * B * moment(3) + B * B * moment(4) - p * p
        values.append((p, v))
    return (
        l,
        min((p for p, v in values)),
        max((p for p, v in values)),
        max((v for p, v in values)),
    )


@cache
def indices(labels):
    t = sum(k * k for k in labels)
    low, high = (210 * t, 217 * t)
    vals = [stats(a) for a in patterns(labels)]
    assert min((l for l, x, y, v in vals)) == t
    assert max((l for l, x, y, v in vals)) == 2 * t

    def bound(axis):
        nodes = {}
        for row in vals:
            l, u = (row[0], row[axis])
            nodes[l] = u if l not in nodes else (min if axis == 1 else max)(u, nodes[l])
        a = [121 * y for x, y in nodes.items() if low <= 121 * x <= high]
        for x, y in nodes.items():
            for z, w in nodes.items():
                if x >= z:
                    continue
                for q in (low, high):
                    if 121 * x <= q <= 121 * z:
                        a.append((y * (121 * z - q) + w * (q - 121 * x)) / (z - x))
        return (min if axis == 1 else max)(a)

    return (bound(1), bound(2), 2 * len(labels) * bound(3))


@cache
def exp_minus(x):
    assert x >= 0
    z = 1 + x / 2**28
    y = 1 - x / 2**28
    hi, lo = (upper(1 / z), 1 - upper(1 - y))
    for _ in range(28):
        hi = upper(hi * hi)
        lo = 1 - upper(1 - lo * lo)
    return (lo, hi)


@cache
def bound(labels, s):
    assert s > 0 and len(labels) > 0
    bot, top, var = indices(labels)
    if bot <= 0:
        return F(1)
    lam = F(245 * s, 4000)
    mag = 1000 * sum(labels)
    norm = 121 * (A * mag**2 + B * mag**4)

    def cost(c):
        a, b = exp_minus(lam * c)
        d = (1 - (1 + lam * c) * a) / (c * c)

        def price(u):
            t = 1 - lam * (u - c)
            return t * (b if t >= 0 else a) + d * (u - c) ** 2

        ans = max(price(bot), price(top)) + d * var
        err = F(11, Q**4) * ((lam * b + 2 * d * c) * norm + d * norm**2)
        return GRID_E * ans + err

    return min(1, upper(min(cost(F(c)) for c in range(1, 100))))


def dense():
    complete = [
        sum(
            (16768 + 11 * i) // 256 == r and (16778 + 11 * i) // 256 == r
            for i in range(1024)
        )
        for r in range(110)
    ]
    sums = []
    for w in range(1024):
        a = [
            complete[(z - 12288) // 32]
            for z in range(w, 15808, 1024)
            if z >= 12288 + 65 * 32
        ]
        sums.append((len(a), sum(a)))
    print(
        "dense own",
        min(complete[65:110]),
        min((x for x, y in sums)),
        min((y for x, y in sums)),
    )
    print("worst", [(i, n) for i, n in enumerate(complete) if i >= 65 and n < 22])
