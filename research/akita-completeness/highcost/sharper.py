from fractions import Fraction as F
from functools import cache
from math import ceil, isqrt

from combined import NPT, PRICE_SCALE, UNIT
from high import (
    BETA,
    CELL,
    FACTOR,
    FULL,
    GRIDP,
    HI,
    LO,
    PROB,
    SELECT,
    WALLEND,
    XI,
    M,
    N,
    P,
    S,
    averages,
    root,
    wcoeff,
)

LAM = F(76, 100)
ETA = F(2, 1000)
MOMERR = (F(21, 10**8), F(12, 1000), F(26000))
BASE = 522
WID = F(435, 1000)
ERR = F(18, 100000)


def check():
    assert BASE**4 >= 74125360508 and LAM**2 * BASE**2 >= 157352
    b, e, d = MOMERR
    assert b / ETA + e / (2 * LAM**2 * BASE) + d / (4 * BASE**3) <= ERR
    assert F(2, 1000) * 11000 + F(3, 2) * LAM**2 * NPT + ETA * NPT / 2 <= 2 * WID * NPT
    assert F(3, 16) * NPT**2 + ETA * NPT * 397**2 / 2 <= WID**2 * NPT**2
    print("baseline, error, quadratic shift", BASE, ERR, ceil(WID * NPT))


@cache
def low():
    return [min(9520 / ETA, BASE + ERR * root(SELECT / p, 2, 10**6)) for p in GRIDP]


@cache
def endpoints(i, d, hi, pt, clip):
    maximum = FULL + clip + 9520 * pt + d
    assert hi <= HI and maximum <= WALLEND
    b = wcoeff(i)
    vals = []
    for t in (LO, hi):
        v = min((k - d - t) * 10**12 // (2 * z) for k, z in b if k <= maximum)
        vals.append(v)
    assert vals[0] >= vals[1] > 0
    return tuple(vals)


def quantile(segs, a, h, hi, pt):
    def inv(x):
        q = x * x - pt * ceil(WID * NPT) * UNIT**2
        return isqrt(q) if q >= 0 else -1

    def safe(q):
        lo, up = segs
        x = inv(lo * q // PRICE_SCALE)
        y = inv(up * q // PRICE_SCALE)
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
def new_cost(i, d, profile, pt, clip):
    f, n, t, _slots = profile
    hi = min(HI, LO + ceil(XI * ((f + n + t) * CELL)))
    assert hi > LO
    segs = endpoints(i, d, hi, pt, clip)
    return tuple(
        quantile(segs, a + x, h, hi, pt)
        for (a, h), x in zip(averages(*profile), low(), strict=True)
    )


def joint(profile, d, share, pt=True, clip=19040):
    exc = SELECT * F(218, 2**289)
    total = 0
    for i, num in enumerate(N):
        costs = new_cost(i, d, profile, pt and i < 2, clip)
        upper = sum(
            (p - q) * max(F(0), x - share)
            for p, q, x in zip(GRIDP, GRIDP[1:], costs[1:])
        )
        total += num * M[i] * P[i][-1] * upper * BETA
    total += 512 * S * GRIDP[-1]
    return ceil(PROB * FACTOR * (total + S * exc))


def output():
    check()
    for profile, guards in [
        ((11, 5, 6, 12), [-100, 0, 50, 100, 150, 200]),
        ((9, 4, 2, 4), [0, 100, 200, 300, 400]),
        ((25, 8, 28, 110), [-2800, -2300, -1800, -1400, -1000, -600]),
    ]:
        for clip in [19040, 9000]:
            print("F,H,T,slots,clip", *profile, clip, flush=True)
            for d in guards:
                print(
                    "guard and ppb at 50% through 100%",
                    d,
                    *[joint(profile, d, F(k, 10), True, clip) for k in range(5, 11)],
                    flush=True,
                )


if __name__ == "__main__":
    output()
