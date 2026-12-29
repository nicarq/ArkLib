from collections import Counter
from fractions import Fraction as Q
from functools import cache

from before_point import RES, exp_price, price_using
from spectral_test import TABLE as STAR
from tiles import TABLE, UNIT, quantile

assert __debug__
plans = {
    7: (24, [53250, 48200, 43150, 39700, 34650, 29550]),
    10: (26, [53100, 48000, 42950, 39500, 34400, 29300]),
    13: (30, [53000, 47900, 42800, 39300, 34150, 29050]),
    15: (26, [52750, 47650, 42600, 39150, 34100, 29000]),
    16: (26, [52650, 47600, 42550, 39100, 34050, 28950]),
    21: (38, [52800, 47600, 42450, 38850]),
    64: (64, [51900, 46550, 41150, 37350]),
}


@cache
def rates(a, s):
    return [exp_price(v, a) for v in (STAR if s else TABLE)]


@cache
def charge(n, r, a):
    return price_using(n, 4816 * n + r, rates(a, n >= 3))


def premium(n, r, a, L):
    return Q(charge(n, r, a), RES * a) + Q(141 * L, 512 * a)


@cache
def bump(n, r, delta):
    c = STAR if n >= 3 else TABLE

    def val(k):
        return c[min(k, len(c) - 1)]

    assert delta % 50 == 0 and r % 50 == 0
    return Q(
        max(
            val(j + delta // 50) - val(j)
            for j in range(r // 50, (r + quantile(n) + 49) // 50 + 1)
        ),
        UNIT,
    )


def tile(r, b):
    return (30 + 10 * r + b) % 64


def counts(h, b):
    F = {0, 1, 2, 3, 4, 5, 10, 11, 12, 13, 14} - ({0} if h else set())
    c = Counter(
        tile(r, i)
        for r in F | set(range(16, 29))
        for i in range(10)
        if r >= 16 or i != b
    )
    assert len(c) == 64 and min(c.values()) >= 2 and max(c.values()) <= 4
    return Counter(c.values())


def check():
    for L, (a, B) in plans.items():
        for N, r in enumerate(B):
            assert max(premium(n, r, a, L) for n in range(N + 1)) <= Q(39, 40)
        print("groups", L, "tilt", a, "caps", B)
    for h in (0, 1):
        for b in range(11):
            c = counts(h, b)
            assert c[2] <= 4 and sum(t * n for t, n in c.items()) >= 220
    assert counts(0, 10) == Counter({3: 16, 4: 48})
    assert tile(1, 1) == 41
    edge = Counter(
        tile(r, i)
        for r in [*range(6), *range(10, 15), *range(16, 29)]
        for i in range(10)
        if (r >= 16 or i != 0) and (r, i) != (1, 1)
    )
    assert Counter(edge.values()) == Counter({4: 37, 3: 26, 2: 1})
    assert min(TABLE[(57344 + 49) // 50], STAR[(57344 + 49) // 50]) * 40 > 39 * UNIT
    fixed = Counter(tile(r, i) for r in [12, 13, *range(16, 29)] for i in range(10))
    assert Counter(fixed.values()) == Counter({2: 42, 3: 22})
    assert Q(2**32, 2**32 - 99) ** (128 * 150) < Q(1001, 1000)
    for L, (a, B) in plans.items():
        Nmax = 2 if L == 7 else 4 if L in (15, 16) else 3
        for slack in [1500, 3000]:
            p = max(
                premium(n, B[N] - slack, a, L)
                for N in range(Nmax + 1)
                for n in range(N + 1)
            )
            row = []
            for d in [1000, 2000, 3000, 5000, 8000, 10000]:
                q = max(
                    bump(n, B[N] - slack, d + slack)
                    for N in range(Nmax + 1)
                    for n in range(N + 1)
                )
                k = min(512, int(512 * (Q(39, 40) - p) / q))
                assert p + q * k / 512 <= Q(39, 40)
                row.append(k)
            print("groups", L, "off", slack, "column allowances", row)
    assert Q(1001, 1000) * (Q(1, 2**148) + Q(512, 2**160) + Q(1, 2**141)) + Q(
        1, 2**500
    ) + Q(39, 40) ** 4096 < Q(1, 2**140)


if __name__ == "__main__":
    check()
