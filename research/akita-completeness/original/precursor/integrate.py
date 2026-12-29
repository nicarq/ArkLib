"""Assemble the range part of L5 exhaustion on the original shared setup."""

from bisect import bisect_right
from functools import cache
from math import comb, factorial, log

import faces
from gridcost import RATES, build
from zprice import (
    GRID,
    F,
    N,
    Q,
    avg,
    expower,
    grade,
    invexp,
    logup,
    mul,
    powup,
    table,
    up,
)

from terminal import explow

assert __debug__
P = F(2812, 100000)
ODD = F(27, 100000)
T = 60
ORDERS = (0, *RATES.keys())
assert T == ORDERS[-1] and list(ORDERS) == sorted(ORDERS)
assert 114 <= 4096 * F(9927, 10000) * P
Z = {}
COST = {}
CAP = 210000
START = 90000
WIDTH = 1000


@cache
def chunk(k):
    return expower(F(k, N)) if k >= 0 else invexp(F(-k, N))


def mass(k):
    a, b = divmod(k, 10000)
    return mul(chunk(a * 10000), chunk(b))


@cache
def phi(k):
    x = mass(k)
    y = explow(F(k, N))
    u = v = Q
    a, b = x, y
    lo = hi = Q
    for i in range(1, 33):
        u = mul(u, a)
        v = v * b // Q
        a = mul(a, mul(x, x))
        b = b * y * y // Q**2
        f = 1 + (i != 32)
        hi += f * u
        lo += f * v
    return lo // 64, up(hi, 64)


@cache
def opening(mode, s):
    times = 3 if mode == 1 else 1
    t = s * times
    _, a = phi(t)
    b, c = phi(2 * t)
    _, d = phi(4 * t)
    x = F(2**32, 2**32 - 99)
    y = max(F(a, Q), F(c, Q))
    assert y == F(c, Q)
    r = max(x * F(c * Q, phi(t)[0] ** 2), x * F(d * Q, b * b)) ** 4
    lead = 32 * logup(a) + 96 * logup(c)
    delta = F(7, 4096)
    assert delta**2 >= F(3, 2**faces.BITS)
    e = logup(up((1 + delta * r**3).numerator * Q, (1 + delta * r**3).denominator))
    return up(3 * lead + 16 * e, 3 * times)


@cache
def residue(s, bad, h):
    j = bisect_right(GRID, s)
    a, b = GRID[j - 1 : j + 1]
    t = sum(c * ((b - s) * x + (s - a) * y) for c, x, y in zip(h, Z[a][bad], Z[b][bad]))
    return up(t, 3 * (b - a))


def prepare():
    assert set(Z) == set(GRID)
    norm = logup(up(Q * P.denominator, P.numerator))
    rows = set()
    for r, loss, val, slopes in build():
        rows.add((r, loss))
        for s, b in slopes:
            for l in [2, 3]:
                a = r * (val[l - 2] + (7 - l) * b + norm)
                key = (l, r, s)
                COST[key] = min(a, COST.get(key, a))
    assert rows == {(r, 100 * t) for r, g in RATES.items() for t in g}


@cache
def terms(mode, h, bad):
    l = 2 + (mode == 3)
    vals = {r: [] for r in RATES}
    for (j, r, s), v in COST.items():
        if l == j:
            a = v + residue(s, bad, h)
            if mode in (1, 2):
                a += opening(mode, s)
            vals[r].append((s, a))
    return vals


@cache
def moments(mode, h, bad, x):
    last = v = 0
    y = [Q]
    for r, pairs in terms(mode, h, bad).items():
        w = min(a + x * s for s, a in pairs)
        for i in range(last + 1, r + 1):
            y.append(mass(up((r - i) * v + (i - last) * w, r - last)))
        last, v = r, w
    return y


@cache
def coefficients(b):
    return [up(Q * b**i, factorial(i)) for i in range(T)] + [mass(b * N)]


@cache
def column(mode, h, bad, x, b):
    return up(sum(i * j for i, j in zip(moments(mode, h, bad, x), coefficients(b))), Q)


@cache
def odd(b):
    return mass(
        up(b * ODD.numerator * P.denominator * N, ODD.denominator * P.numerator)
    ) + up(coefficients(b)[-1] * (ODD / P).numerator ** T, (ODD / P).denominator ** T)


def price(face, x, bad, b):
    assert 0 < b <= 114
    k = mul(mass(-b * N), odd(b))
    for (mode, h), n in faces.layout(face).items():
        y = column(mode, h, bad, x if mode == 0 else 0, b)
        k = mul(k, powup(y, n))
    return min(Q, k)


def cdf(x):
    assert START <= x < CAP
    terms = [
        avg(t)[1] + fee - t * x for t, fee in [(200, 330), (400, 6000), (800, 3070000)]
    ]
    if x >= 120000:
        g = (
            50,
            50,
            -68,
            -64,
            -127,
            -410,
            -558,
            -546,
            -547,
            -506,
            -436,
            -343,
            -230,
            -110,
            -146,
            -458,
            -678,
            -601,
        )
        terms.append(avg(800)[1] + 10000 * g[(x - 120000) // 5000] - 800 * x)
    return min(Q, 12 * mass(min(terms)))


def scaled(x):
    return log(x) - log(Q)


def integral(bad):
    total = prev = 0
    for x in range(START, CAP + WIDTH, WIDTH):
        best = min(
            price(faces.MAIN, x, bad, b)
            for b in (
                12,
                16,
                20,
                24,
                28,
                32,
                36,
                40,
                45,
                50,
                55,
                60,
                65,
                70,
                75,
                80,
                85,
                90,
                95,
                100,
                105,
                108,
                110,
                111,
                112,
                113,
                114,
            )
        )
        assert best >= prev
        total += mul(best - prev, Q if x == START else cdf(x - WIDTH))
        prev = best
    return total


def run():
    grade()
    Z.update(table())
    faces.check()
    prepare()
    regular = boolean = 0
    for i in range(4):
        a = integral(i)
        b = max(
            min(price(face, CAP, i, k) for k in range(10, 41, 2))
            for face in (faces.BROAD, faces.EARLY)
        )
        print("bad", i, "regular log", scaled(a), "Boolean log", scaled(b), flush=True)
        fee = comb(3, i) * mass(-15 * i * N)
        regular += mul(fee, a)
        boolean += mul(fee, b)
    boolean = up(16 * boolean, faces.Q)
    extra = mass(-104 * N) + mass(-96 * N) + up(Q, 2**139) + cdf(CAP - 1)
    bound = extra + 45 * (regular + boolean)
    print(
        "regular,Boolean,exceptions,total log",
        *[scaled(c) for c in (45 * regular, 45 * boolean, extra, bound)],
    )
    assert bound * expower(F(94)) < Q**2


if __name__ == "__main__":
    run()
