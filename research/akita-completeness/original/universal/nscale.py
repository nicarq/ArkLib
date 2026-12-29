from functools import cache
from math import ceil

from nquant import cuts, prof
from nshift import LN, D, both, exp, grades, grid, log, weight
from nweighted import logd


@cache
def tcap(i):
    return min(
        3211264,
        224
        * ceil(
            min(
                (
                    32 * logd(D(j) / 10000)
                    + 96 * logd(D(2 * j) / 10000)
                    + (D(i) / 4 + 6) * LN
                )
                * 10000
                / j
                for j in range(5, 1001, 5)
            )
        ),
    )


@cache
def broaden(g, mode, count):
    def amt(c, m):
        old = grid(c, m, 17)
        return exp(both(c, g, m, mode) - old + D("1e-21") + grid(c, m + 1, 17 + count))

    return [
        (c, amt(c, 57), amt(c, 17))
        for c in range(
            max(
                (125000, 165000, 120000, 125000)[mode],
                5000 * ((4760 * (17 + count)) // 5000 + 1),
            ),
            340000,
            5000,
        )
    ]


@cache
def scaledterms(g, mode, b, r, count):
    a = min(1432804 * r, 112 * 224 * r * b)
    return [
        (c, 2 * c * log(v + weight(c, a, b, r) * z) + a, 2 * c * log(v + 63 * z))
        for c, v, z in broaden(g, mode, count)
    ]


@cache
def limits(i, mode, b, r, count):
    g = next(j for j, gr in enumerate(grades) if 4 * gr[0] >= i + 28)
    p = D(i) * LN / 4
    _, c1, c2 = cuts((24, 24))
    l = min(ceil(2 * c * (p + c1) + v) for c, _, v in scaledterms(g, mode, b, r, count))
    w = min(ceil(2 * c * (p + c2) + v) for c, v, _ in scaledterms(g, mode, b, r, count))
    return l + 58000, max(l + 1, w) + 58000


def extend(i, b, cl, group, row, kappa):
    t, s, l, x = prof(i, b, cl, (24, 24))
    lt = 125440
    lo = 71680
    count = 0
    if row == 23:
        m = 1 if group in (2, 5) else 2
        lt += m * tcap(i) + (2 - m) * 12544
        lo += (2 - m) * 7168
        count = m * (kappa - 1)
    if row == 29:
        lt += 224 * (56 + 224 if group not in (2, 3, 5) else 14336 + 224)
        if group in (2, 3):
            count = kappa - 1
            lt += tcap(i) - 3211264
            lo += 28672 + 7168
        else:
            lo += 7168 + 28672 if group != 5 else 1432804 + 28672
    if count:
        l, x = limits(i, cl[0], b, cl[1], count)
    t += lt * (kappa - 1)
    l += lo * (kappa - 1)
    x += lo * (kappa - 1)
    return t, s, l, x
