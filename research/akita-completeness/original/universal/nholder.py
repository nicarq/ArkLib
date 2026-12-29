from functools import cache

from ncall import B
from ncall import num as callnum
from nquart import LN, D, caps, choices, log, num, probs
from nswap import groups


@cache
def inverse(i, g):
    return probs(i * g // 8)


def trial(n, k, b, j, g, stop=False):
    F = choices(sum(k[-2:]) - 2)[j][1]
    M = 1008000000 if stop else 1
    T = callnum if stop else num

    @cache
    def point(i):
        a = caps(k, b, ((n * 5) // 4 if g <= 4 else n), j, i)
        return D(0) if a is None else min(D(M), F * T(*a, n))

    best = D(M) / 2**161

    def branch(lo, hi):
        nonlocal best
        value = point(hi) * inverse(lo, g) / 2**256
        if value <= best:
            return
        if hi - lo <= 2:
            best = value
            return
        m = (hi + lo) // 2
        branch(lo, m)
        branch(m, hi)

    branch(-21, 648 * 8 // g)
    point.cache_clear()
    return best * D("1.04")


def table(g, n, j=2, stop=False):
    rows = [[trial(n, k, b, j, g, stop) for b in B] for k in groups]
    caps.cache_clear()
    return rows


def allprice(rows, groups=groups):
    q = 2**32 - 99
    tot = D(0)
    for k, row in zip(groups, rows):

        def upper(d, h, row=row):
            return max(t * (h + d - a) / h for a, t in zip((0,) + B, row))

        v = min(
            max(
                upper(16, h),
                sum(upper(i * i, h) for i in range(-8, 8)) * 2**32 / (16 * q)
                + 12 * upper(64, h) / q**4,
            )
            for h in range(2, 55)
        )
        tot += v * groups[k]
    return max(0, int(-100 * log(tot) / LN) - 1) / 100


if __name__ == "__main__":
    for n in (11500, 13000, 15000, 18000, 20000, 24000):
        for g in (6, 4, 2):
            print(n, g, allprice(table(g, n)), flush=True)
