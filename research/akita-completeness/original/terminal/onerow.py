from functools import cache
from math import ceil, comb, floor, log

from signedlag import F, Q, bigexp, explow, loglow, maxj, rarity, tail, verify
from tworow import (
    clip,
    density,
    full,
    g,
    low,
    powup,
    price,
    product,
    q,
    ranks,
    raw,
    tilt,
    up,
)

assert __debug__
rate = 38
schedule = {
    86: (94, 94, 94, 92, 86, 78, 66, 56),
    92: (100, 98, 98, 94, 86, 78, 68, 58),
    98: (106, 102, 100, 94, 86, 78, 68, 58),
    105: (110, 102, 98, 92, 86, 78, 68, 60),
    110: (110, 102, 98, 94, 86, 78, 70, 60),
    115: (110, 102, 98, 94, 86, 78, 70, 60),
}


@cache
def grade(d, m):
    assert m in (1, 2, 3, 4)
    if d == 8:
        return 0
    if d == 7:
        cost = m * F(Q, explow(rarity[7])) + 2 * m * F(Q, explow(rate))
        r = F("37.25") - (0, F(".70"), F("1.10"), F("1.40"))[m - 1]
    else:
        cost = m * F(Q, explow(rarity[d]))
        r = rarity[d] - (F(".001"), F(".70"), F("1.10"), F("1.40"))[m - 1]
    assert cost * bigexp(r) <= Q
    return r


def outside():
    return F(1, 2**155) + F(4 * comb(9, 2), q * q)


@cache
def scalar(T, d, m):
    step = schedule[T][8 - d]
    u = F(step, 10**6)
    s = tilt * u
    phi = s / 1024
    t, td = raw(step, maxj[min(d, 7)], 1)
    tau = F(T, 10**9)
    assert phi < t <= tau, (T, step, float(t * 10**9))
    for w in (1, 2):
        assert (density * g(8 * w * u, True) / g(4 * w * u, False) ** 2) ** 8 < 9
    outer = F(
        product(
            [40 * Q, powup(up(density), (300 + 96) * 128 + 768), powup(full(s), 96)]
        ),
        Q,
    )
    face = F(4, 3) * step
    n = 64 * m
    U = 1281500 - 115500 * (m - 1)
    fixed = (
        phi * 114688 * 135 / 2
        + 2 * phi * 400000
        + td * 512 * 12152 * F(85, 4)
        + t * 1090000000
        + s * (U + 41664 - 25033103)
    )
    inner = [up(F(1000, 999)), bigexp(F(".1")), powup(up(density), 128 * m)]
    if d == 8:
        fees = F(512 - n, 512) * price(step, 1, rate) + F(3 * n, 4 * 512) * price(
            face, 1, rate
        )
        inner.extend([powup(low(step), 512 - n), powup(low(face), 3 * n // 4)])
    else:
        fees = (512 - n) * loglow(step, d) + 3 * n // 4 * loglow(face, d)
    fixed += tilt * fees
    fixed -= grade(d, m) * (1 - t / tau)
    ref = outer**40 * F(product(inner), Q) ** 36 * F(full(4 * u), Q) ** (9 * m)
    return F(ceil(fixed * 10**6), 10**6), t / tau, ref


def check(T, L, m):
    total = outside()
    vals = []
    for d in range(8, 0, -1):
        fixed, r, ref = scalar(T, d, m)
        x = fixed + r * L
        power = ref * F(Q, explow(-x)) ** 40
        a = F(
            floor(1000 * (log(power.denominator) - log(power.numerator)) / 40) - 1, 1000
        )
        assert power * bigexp(a) ** 40 < Q**40
        total += F(Q, explow(a))
        vals.append(round(float(a), 2))
    print("one", T, L, m, -log(float(total)), vals, flush=True)
    assert total * bigexp(92) < Q


if __name__ == "__main__":
    tail()
    verify()
    clip()
    ranks()
    for T, B, L, L3, L4 in [
        (86, 4, 3, 2, 1),
        (92, 9, 8, 6, 5),
        (98, 14, 12, 10, 8),
        (105, 19, 17, 15, 12),
        (110, 22, 20, 17, 15),
        (115, 24, 22, 20, 17),
    ]:
        check(T, B, 1)
        check(T, L, 2)
        check(T, L3, 3)
        check(T, L4, 4)
