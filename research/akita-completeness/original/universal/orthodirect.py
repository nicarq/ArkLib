from decimal import localcontext
from fractions import Fraction as Q
from functools import cache
from math import ceil

import ortholow as o

assert __debug__


def factor(m, j):
    a = o.cost(m - m % 2, j) + o.cost(m + m % 2, j)
    return Q(1, 1 << (a // 2)) * (Q(708, 1000) if a % 2 else 1)


def direct_charge(e, l, j):
    if j in (41, 49):
        return Q(1, 1 << ((37 if j == 41 else 45) * 2))
    return factor(e, j) * factor(l, j)


@cache
def low_setup(n, c):
    fac = [o.factorial(i) * Q(60, 25 * n + 35 * c) ** i for i in range(o.K + 1)]
    out = []
    for up in (0, 1):
        powers = (0, 26, 42, 50)
        mats = [
            o.multiply(o.repeat(n - c, 25, j, up), o.repeat(c, 60, j, up), up)
            for j in range(4)
        ]
        L = [
            [
                sum(A[i][j] * Q(1 << 25, 1 << cost) for A, cost in zip(mats, powers))
                for j in range(o.K + 1)
            ]
            for i in range(o.K + 1)
        ]
        out.append(
            tuple(
                tuple(fac[i] * fac[j] * Q(L[i][j], o.B << 25) for j in range(o.K + 1))
                for i in range(o.K + 1)
            )
        )
    return out


@cache
def calc(n, c, e, l, bits):
    assert min(e, l) >= 2
    L, U = low_setup(n, c)
    mean = (25 * n + 35 * c) * o.MEAN
    H = [Q()] * (2 * o.K + 1)
    prev = Q(1)
    for j, v in o.high_bins(n, c):
        p = direct_charge(e, l, j)
        p = min(p, prev)
        prev = p
        H = [s + p * x for s, x in zip(H, v)]
    H = [x / mean**i for i, x in enumerate(H)]
    with localcontext() as ctx:
        ctx.prec = 124
        v = []
        for p in o.proposals(U, H):
            z = o.cost_poly(p, L, U, H)
            assert z > 0
            a = o.ceiling(p, z, mean, bits)
            v.append((a, len(p) - 1, p, z))
    a, h, p, z = min(v)
    x = Q(4 * a - mean, mean)
    assert all(
        sum(o.comb(i, j) * z * x ** (i - j) for i, z in enumerate(p) if i >= j) > 0
        for j in range(h + 1)
    )
    o.tangent(p, x)
    assert o.eval_poly(p, x) ** 2 >= z * 2**bits
    return a, h


def parts():
    for a in range(8):
        cells = [(448 + 128 * a + i) % 1024 for i in range(128)]
        for group in [cells] if a != 4 else [cells[:64], cells[64:]]:
            yield a, len(group), sum(3 * p % 512 < 240 for p in group)


def run():
    assert sum(c for _, _, c in parts()) == 480
    assert o.rho**4096 < Q(1001, 1000)
    for bits, fee in ((146, 10), (143, 79), (140, 626)):
        assert Q(1001, 1000 * 2 ** (bits - 136)) + Q(60, 2**22) + Q(
            1, 2 ** (40000 - 136)
        ) < Q(fee, 10000)
    o.verify_binary(40, 37)
    o.verify_binary(48, 45)
    assert [o.cost(2, j) for j in (17, 25, 29)] == [13, 21, 25]
    for (e, l), rows in {
        (0, 0): {146: (188916, 1686), 143: (181577, 1728), 140: (174603, 1768)},
        (7, 5): {146: (200076, 1624), 143: (191985, 1669), 140: (184277, 1712)},
        (6, 5): {146: (205898, 1592), 143: (197088, 1640), 140: (188751, 1687)},
        (5, 5): {146: (225183, 1490), 143: (214766, 1545), 140: (204936, 1597)},
        (5, 4): {146: (250350, 1363), 143: (237957, 1425), 140: (226292, 1484)},
        (4, 4): {146: (276127, 1240), 143: (261927, 1307), 140: (248575, 1372)},
        (4, 3): {146: (329831, 1000), 143: (310539, 1083), 140: (292516, 1164)},
        (3, 3): {146: (397732, 723), 143: (371964, 825), 140: (348028, 923)},
        (2, 3): {146: (532408, 236), 143: (495299, 363), 140: (460919, 486)},
        (2, 5): {146: (334957, 978), 143: (315069, 1063), 140: (296506, 1146)},
        (3, 5): {146: (285118, 1198), 143: (269586, 1270), 140: (255029, 1340)},
        (6, 2): {146: (294212, 1156), 143: (278117, 1230), 140: (263033, 1302)},
        (7, 2): {146: (283046, 1207), 143: (267840, 1279), 140: (253578, 1347)},
    }.items():
        for bits, (limit, rms) in rows.items():
            s = 0
            for a, n, c in parts():
                x, y = (e, l) if e or l else (7 + (a < 4), 5 + (1 <= a <= 4))
                u, _ = calc(n, c, x, y, bits)
                s += u
            d = Q(ceil(Q(s, 256000)), 10**6)
            r = 0
            for t in range(3000, 0, -1):
                m = Q(t * t * 21200, 512 * 10**9)
                gap = Q(605, 1000) - d - m
                if gap >= 0 and gap**2 >= 4 * d * m:
                    r = t
                    break
            assert ceil(Q(s, 256000)) == limit and r == rms
            print(bits, e, l, limit, r, flush=True)


if __name__ == "__main__":
    run()
