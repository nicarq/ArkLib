from fractions import Fraction as F
from functools import cache
from math import ceil, isqrt

from geometry import column_counts
from high import (
    BETA,
    CELL,
    FACTOR,
    FULL,
    GRIDP,
    HI,
    LO,
    PEAK,
    PROB,
    SELECT,
    WALLEND,
    XI,
    K,
    M,
    N,
    P,
    S,
    averages,
    root,
    wcoeff,
)

NPT = 157353
A_CAP = 1057
UNIT = 10**4
PRICE_SCALE = 10**5


def arithmetic():
    assert K * 60 * PEAK <= A_CAP and A_CAP + 9520 < 11000
    assert 397**2 >= NPT
    assert F(2, 1000) * 11000 + F(3, 2) * NPT + F(2, 5) * NPT <= F(192, 100) * NPT
    assert F(3, 16) * NPT**2 + F(5, 8) * NPT * 397**2 <= F(96, 100) ** 2 * NPT**2
    assert F(1, 1000) * A_CAP <= 2
    assert A_CAP * 2 == 2114
    for rows in [
        {0},
        {512},
        {11, 58, 104, 151},
        {11, 58, 104, 151, 197, 244, 337, 663},
    ]:
        s = max(column_counts(rows, {0}).values())
        live = {((16768 + 11 * r + d) // 256) for r in rows for d in range(11)}
        reached = sum(
            any(
                15808 <= 1024 * b + p < 29696 and (1024 * b + p - 15808) // 128 in live
                for b in range(15, 29)
            )
            for p in range(1024)
        )
        print("rows, maximum L1 slots, live T1 channels", sorted(rows), s, reached)
    print(
        "opening variance, quadratic shift and floor",
        NPT,
        ceil(F(3, 16) * NPT + 1),
        ceil(F(96, 100) * NPT),
    )


@cache
def limits(i, d, hi, joint, point):
    assert hi <= HI and (FULL + 19040 * joint + 9520 * point + d) <= WALLEND
    b = wcoeff(i)
    vals = []
    for t in (LO, hi):
        v = min(
            (k - d - t) * 10**12 // (2 * z)
            for k, z in b
            if k <= FULL + 19040 * joint + 9520 * point + d
        )
        vals.append(v)
    assert vals[0] >= vals[1] > 0
    return tuple(vals)


def inverse(x, joint, point):
    if not point:
        return x
    if joint:
        q = x * x - ceil(F(96, 100) * NPT) * UNIT**2
    else:
        r = ceil(F(3, 16) * NPT + 1)
        z = x**4 - (ceil(F(3, 16) * NPT**2) - r * r) * UNIT**4
        if z < 0:
            return -1
        q = isqrt(z) - r * UNIT**2
    return isqrt(q) if q >= 0 else -1


def quantile(segs, a, h, hi, joint, point):
    def safe(q):
        lo, up = segs
        x = inverse(lo * q // PRICE_SCALE, joint, point)
        y = inverse(up * q // PRICE_SCALE, joint, point)
        if y < 0:
            return False
        assert x >= y
        return (hi - LO) * UNIT * a <= (hi - h) * x + (h - LO) * y

    l, r = 0, PRICE_SCALE
    while not safe(r):
        r *= 2
    while r - l > 1:
        m = (l + r) // 2
        if safe(m):
            r = m
        else:
            l = m
    assert safe(r) and not safe(l)
    return F(r, PRICE_SCALE) ** 4


@cache
def low_bounds(err):
    if not err:
        return [0] * len(GRIDP)
    return [
        min(9520, root(74125360508 + err * root(SELECT / p, 2, 10**6), 4, 10**3))
        for p in GRIDP
    ]


@cache
def combined(i, d, profile, lowerr, point):
    f, n, t, _slots = profile
    hi = min(HI, LO + ceil(XI * ((f + n + t) * CELL)))
    assert hi > LO
    joint = bool(lowerr)
    segs = limits(i, d, hi, joint, point)
    result = []
    for (a, h), x in zip(averages(*profile), low_bounds(lowerr), strict=True):
        result.append(quantile(segs, a + x, h, hi, joint, point))
    return tuple(result)


def joint_fee(profile, d, share, lowerr=0, point=False):
    exc = SELECT * F(218, 2**289)
    total = 0
    for i, num in enumerate(N):
        costs = combined(i, d, profile, lowerr, point and i < 2)
        upper = sum(
            (p - q) * max(F(0), x - share)
            for p, q, x in zip(GRIDP, GRIDP[1:], costs[1:])
        )
        total += num * M[i] * P[i][-1] * upper * BETA
    total += 512 * S * GRIDP[-1]
    return ceil(PROB * FACTOR * (total + S * exc))


def output():
    arithmetic()
    for profile, lowerr, point, guards in [
        ((25, 8, 28, 110), 0, True, [-100, 0, 100, 200, 300]),
        ((25, 8, 28, 110), 26000, False, [-2900, -2600, -2400, -2200, -2000, -1800]),
        ((25, 8, 28, 110), 26000, True, [-2900, -2600, -2400, -2200, -2000, -1800]),
        ((11, 5, 6, 12), 0, True, [400, 600, 800, 1000, 1200]),
        ((11, 5, 6, 12), 26000, False, [-400, -200, -100, 0, 50, 100, 150, 200]),
        ((11, 5, 6, 12), 26000, True, [-1000, -800, -600, -400, -300, -200, -100, 0]),
        ((9, 4, 2, 4), 0, True, [400, 600, 800, 1000, 1200, 1400]),
        ((9, 4, 2, 4), 26000, False, [-100, 0, 100, 200, 300, 400, 500, 600, 700, 800]),
        ((9, 4, 2, 4), 26000, True, [-400, -200, -100, 0, 100, 200, 300, 400]),
    ]:
        print("F,H,T,slots,low error,projected", *profile, lowerr, point, flush=True)
        for d in guards:
            print(
                "guard and ppb at 10% through 100%",
                d,
                *[joint_fee(profile, d, F(k, 10), lowerr, point) for k in range(1, 11)],
                flush=True,
            )


if __name__ == "__main__":
    output()
