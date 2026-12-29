from fractions import Fraction as Q
from functools import cache
from math import comb

from dyadic import cell
from valuation import bound, table

assert __debug__


@cache
def lazy(m):
    s = 0
    for a in range(129):
        for b in range(129 - a):
            v = sum((comb(a, i) * comb(b, 31 - i)) << i for i in range(32))
            s += (comb(128, a) * comb(128 - a, b) << b) * v**m
    return Q(s, 1 << (256 + 129 * m))


def good(q):
    return Q(sum(comb(105, k) * comb(23, 31 - k) * q**k for k in range(32)), 2**98)


rho = Q(2**32, 2**32 - 99)


@cache
def letter(m):
    assert m in (0, 1, 2, 4, 6, 8)
    if not m:
        return (Q(0),) * 4
    c = Q(629, 1000)
    assert c * 8 > 1 + 2 * (Q(924, 1000) + Q(708, 1000) + Q(383, 1000))
    if m == 1:
        return (rho**2048 * good(c),) * 3 + (rho**2048 * Q(1, 1 << 45),)
    t = min(good(Q(1, 2)), 2**16 * lazy(m // 2))
    p = rho**2048 * Q(1, 1 << 75)
    return (max(p, rho**2048 * t), p, p, p)


def root(v, d, e=64):
    a, b = 0, 1 << e
    while Q(b, 1 << e) ** d < v:
        b *= 2
    while b - a > 1:
        u = (a + b) // 2
        if Q(u, 1 << e) ** d < v:
            a = u
        else:
            b = u
    return Q(b, 1 << e)


@cache
def estimate(m, d, k):
    assert d in (1, 2) and 2 <= k <= 192 and k % 2 == 0
    z = [cell(h, 1)[k] for h in (16, 8, 4, 2)]
    z.append(cell(1, 1)[k])
    total = Q(z[-1])
    for a, p, b in zip(range(4), (129, 98, 29, 0), letter(m)):
        q = ((Q(251, 100000) if p == 0 and k < 16 else Q(1, 1 << p)) + b) * (
            rho**128 if m == 0 else 1
        )
        assert z[a] >= z[a + 1]
        total += (z[a] - z[a + 1]) * (q if d == 2 else root(q, 2))
    return (total + Q(19040**k, 1 << 320)) / 2**k


POWERS = (2, 4, 8, 12, 20)
TARGETS = {
    (0, 1): (399, 525, 716, 869, 1239),
    (0, 2): (397, 522, 710, 860, 1235),
    (1, 1): (732, 2419, 4798, 6029, 7238),
    (1, 2): (399, 682, 2418, 3818, 5502),
    (2, 1): (429, 1250, 3438, 4828, 6334),
    (2, 2): (397, 524, 1243, 2448, 4215),
    (4, 1): (399, 539, 1696, 3014, 4774),
    (4, 2): (397, 522, 711, 974, 2394),
    (6, 1): (399, 525, 754, 1606, 3273),
    (6, 2): (397, 522, 710, 860, 1244),
    (8, 1): (399, 525, 716, 1097, 2596),
    (8, 2): (397, 522, 710, 860, 1235),
}


def checks():
    assert 1414**2 < 2 * 10**6 < 1415**2
    assert 4 * 924**2 >= 3415 * 1000 and 4 * 383**2 >= 586 * 1000
    assert 2 * 708**2 >= 10**6 and 1000 + 2 * 708 < 4 * 629
    assert good(Q(1, 2)) < good(Q(629, 1000))
    assert bound(0, 32)[2] <= Q(1, 1 << 29)
    parity = sum(
        comb(16, j) * max(table(128, i)[31] ** 2 for i in range(j, 113 + j))
        for j in range(17)
    )
    assert Q(parity, 1 << 212) < Q(251, 100000)
    for (m, d), row in TARGETS.items():
        assert len(POWERS) == len(row)
        for k, z in zip(POWERS, row):
            v = estimate(m, d, k)
            assert (z - 1) ** k < v <= z**k
        print(m, d, row)


if __name__ == "__main__":
    checks()
