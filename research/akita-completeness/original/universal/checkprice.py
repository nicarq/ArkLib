from fractions import Fraction as Q
from functools import cache
from math import ceil, floor, isqrt
from pathlib import Path

from certgrid import BASE, BUDGET
from certificate import (
    BMAX,
    M,
    P,
    check_pair,
    cos_range,
    exp_up,
    mag,
    pair_bound,
    sin_range,
    times,
    up,
)
from colexpair import logprice
from colexratio import logupper
from complexprice import RATES, estimate
from table import build
from tiles import UNIT, quantile

assert __debug__
HERE = Path(__file__).resolve().parent
ANGULAR = tuple(
    (int(j), int(w))
    for j, w in (r.split() for r in (HERE / "angular.txt").read_text().splitlines())
)
assert [j for j, w in ANGULAR] == list(range(40, 513)) and all(
    0 <= w <= P for j, w in ANGULAR
)
LIMIT = quantile(1)
assert LIMIT == 10941


def kernel(j, q):
    f = q**33
    h = (1 - f) / (1 + q)
    c, d = cos_range(j)
    ss, tt = sin_range(j)
    l, r = cos_range(j * 33)
    a, b = sin_range(j * 33)
    re = (floor((1 - q * h) * P + l * f + h * c), ceil((1 - q * h) * P + r * f + h * d))
    im = (floor(f * a - h * tt), ceil(f * b - h * ss))
    den = isqrt(floor(P * (P * (1 + q * q) - 2 * q * d)))
    assert den > 0
    return up(P * mag(re, im), den) * (1 if j in (0, M // 2) else 2)


def positive(xs):
    return tuple(Q(ceil(x * P), P) for x in xs)


def lowrule(s, j, z, e, H):
    v = tuple(max(0, m - P) for _, _, m in z)
    if check_pair(z):
        return H, (Q(0),) * 17
    K, N, c = logprice(v, e, z)
    a = K, positive((1 - c) * x for x in N)
    if (s, j) in RATES:
        b = estimate(s, j, z)

        def cost(x):
            k, r = x
            return k * exp_up(e * r[-1] / 256)

        a = min(a, b, key=cost)
    return a


def site(j, a, ch, sh):
    x = times(cos_range(j * a), ch[a])
    y = times(sin_range(j * a), sh[a])
    return x, y, mag(x, y)


@cache
def slope(v):
    return logupper(BASE * Q(v, P))


@cache
def components(s):
    q = Q(10000 - s, 10000)
    assert 100 <= s <= 430
    ch = tuple((q**a + q ** (-a)) / 2 for a in range(17))
    sh = tuple((q ** (-a) - q**a) / 2 for a in range(17))
    H = pair_bound(ch[-1] - 1)
    assert 0 < ch[-1] - 1 <= BMAX
    e = max(35000, min(145000, round(Q(17500000, max(1, s - 52)))))
    mx = max(logupper(BASE * (ch[a] - 1)) / a**2 for a in range(1, 17))
    bill = [{} for _ in range(17)]

    def add(a, h, b, w):
        above = max(h, b)
        key = (h, above)
        bill[a][key] = bill[a].get(key, 0) + w

    for j in range(40):
        z = tuple(site(j, a, ch, sh) for a in range(17))
        k = kernel(j, q)
        K, N = lowrule(s, j, z, e, H)
        assert N[0] == 0 and min(N) >= 0
        t = max(N[a] / a**2 for a in range(1, 17))
        for a in range(1, 17):
            add(a, N[a] / a**2, t, k * K)
    for j, m in ANGULAR:
        k = kernel(j, q)
        for a in range(1, 17):
            v = max(0, site(j, a, ch, sh)[2] - P)
            add(a, slope(v) / a**2, mx, k * m)
    return tuple(tuple((w, h, b) for (h, b), w in row.items()) for row in bill[1:])


@cache
def rows(E, s, t):
    q = Q(10000 - s, 10000)
    scale = Q(65536 * UNIT, M * P**3) * q**496
    return tuple(
        ceil(scale * sum(w * exp_up((E - LIMIT) * h + LIMIT * b) for w, h, b in row))
        for row in components(s)
    )


def tuned(E, s, t):
    k = min(
        430,
        s
        + (
            20
            if s >= 360
            else 15
            if s >= 335
            else 10
            if s >= 290
            else 5
            if s >= 245
            else 0
        ),
    )
    return rows(E, k, t)


def verify(emit=False):
    t = build(tuned)
    print(
        "last",
        50 * (len(t) - 1),
        "limit",
        50 * max(i for i, v in enumerate(t) if v <= 975000000),
    )
    assert t == sorted(t)
    for e in (45000, 51500, 55000, 56000, 56050, 60000, 70000):
        print(e, t[e // 50])
    assert t[51500 // 50] == 417045382
    assert t[56050 // 50] <= 975000000 < t[56100 // 50]
    data = "".join(f"{i * 50} {v}\n" for i, v in enumerate(t))
    target = HERE / "single.txt"
    if emit:
        target.write_text(data)
    assert target.read_text() == data
    p = Q(1001, 1000) * 512 * (Q(473, 2**BUDGET) + Q(1, 2**160)) * 2**136 + Q(
        1, 2 ** (18000 - 136)
    )
    print("excluded", float(p))
    assert p < Q(49, 100000)


if __name__ == "__main__":
    import sys

    verify("--emit" in sys.argv)
