from fractions import Fraction as F
from functools import cache
from math import comb

from group29 import geometry
from hole import c
from together import bands, columns, lows, q, touched, union, ysets

assert __debug__


def p(n):
    return F(1, 2**n)


def group():
    for k, ts in [(0, [67, 68, 70, 71]), (1, [66, 67, 70, 77])]:
        ob = union(columns(r) for r in lows(k) if r < 12)
        d = 2044 + 4 * 255 + 128 * (sum(len(bands(k, b)) for b in range(4)) + 2)

        def eligible(K, k=k):
            W = geometry(k, K)
            if k:
                W -= {154, 155, 218, 219}
            return W

        for t in ts:

            def whole(c, t=t):
                n = c - ((256 * t - 16768 + c) % 11)
                return set(range(n, n + 11))

            def clean(c, ob=ob):
                return whole(c) <= set(range(256)) - ob

            C = eligible([t])
            S = {u for u in C if clean(u)}
            assert min(len(C) - 11, len(S)) >= 166
            assert (
                max(
                    sum((8 * (256 * t - 16768 + u) + h) % 11 == 10 for u in C)
                    for h in range(8)
                )
                <= 20
            )
            C -= {2 * v + j for v in ts for j in (0, 1)}
            S = {u for u in C if clean(u)}
            assert min(len(C) - 11, len(S)) >= 166
            print("anchor geometry", k, t, len(C), len(S))
        assert 16 * (42 * 1024 - d) - 2 * 256 * 42 > 3 * (32768 * 2 + 5000)
        cost = F()
        for r in range(1, 2049):
            R = 91 * r
            if r < 64:
                R -= d * r // 128
            elif r < 128:
                R -= 2044 * r // 256 + d - 2044
            else:
                R -= d
            if r == 1:
                assert R >= 54
                continue
            bits = max(2 * R, (8 * R - 2 * 20 * r) // 3)
            if r == 2:
                cost += comb(2047, 2) * (q + 1) * p(bits)
            else:
                cost += 4 * p(min(1000, bits - 32 * (2 * r - 1)))
        assert 8 * cost < p(197)
        assert 2 * 2047 * c(16) ** 54 < p(177)
    print("A1 test checked")


@cache
def atom(n, a):
    t = [1]
    for _ in range(n):
        t = [sum(t[max(0, j - a + 1) : j + 1]) for j in range(len(t) + a - 1)]
    return F(max(sum(t[l::256]) for l in range(256)), a**n)


def check():
    vals = []
    for k in range(7):
        F0, _ = ysets(k)
        for b in range(10):
            H = bands(k, b)
            for r in H & set(range(12)):
                if b >= 4:
                    W = {
                        u
                        for u in range(64)
                        if (64 * r + u) % 3 == 0
                        and (6 not in H or u < 3 or u >= 39)
                        and (15 not in H or u not in [26, 27])
                    }
                    for j in H & set(range(12)):
                        assert all(not 129 <= (64 * j + u) // 3 <= 140 for u in W)
                    late = union(touched(j) for j in H if j >= 23)
                    ts = set(range(66, 109)) - late
                    if 14 in H:
                        ts -= set(range(66, 96))
                    if 15 in H:
                        ts -= set(range(96, 109))
                    assert ts
                    n = len(W)
                    d = 511 + 128 * (len(H) - 1)
                    for sign in (1, 2):
                        val = (
                            (8 * 2048 - 2 * 256) * n // 3
                            - (8 // sign) * d
                            - 2048 * sign
                            - 32768
                        )
                        vals.append((val, r, k, b, sign, n))
                else:
                    W = {
                        u
                        for u in range(63)
                        if (64 * r + u) % 3 == 0
                        and (15 not in H or {u, u + 1}.isdisjoint({26, 27}))
                    }
                    n = len(W)
                    C = sorted((64 * r + u) // 3 for u in W)
                    pieces = sum(i == 0 or C[i - 1] + 1 != v for i, v in enumerate(C))
                    assert pieces <= 2
                    ts = (
                        range(96, 108)
                        if 14 in H
                        else range(66, 96)
                        if 15 in H
                        else range(66, 108)
                    )
                    m = len(ts)
                    assert m in (12, 30, 42)
                    groups = set()
                    for t in ts:
                        curr = {
                            (8 * (256 * t - 16768 + z) + j) // 11
                            for z in C
                            for j in range(8)
                        }
                        assert curr.isdisjoint(groups)
                        groups.update(curr)
                    for sign in (1, 2):
                        d = 1024 * sign * len(F0) + 511 + 636 + 128 * (len(H) - 1)
                        fee = (
                            (8 // sign) * d
                            + 2048 * sign
                            + 32768
                            + (65536 if r == 6 else 0)
                            + m * 256 * pieces // 3
                            + 1
                        )
                        L8 = {12: 433, 30: 498, 42: 522}[m]
                        L4 = {12: 329, 30: 394, 42: 418}[m]
                        assert atom(m, 8) ** 100 <= p(L8) and atom(m, 4) ** 100 <= p(L4)
                        val = (1792 * L8 + 256 * L4) * n // 100 - fee
                        vals.append((val, r, k, b, sign, n))
    assert len(vals) == 240
    print("Z", min(vals), min(v for v in vals if v[3] < 4))
    assert min(vals)[0] >= 1000


if __name__ == "__main__":
    check()
    group()


def rest():
    from free import one

    assert 2 * one(82, 65, 1533, 1) < p(445)
    assert 4 * ((22 - 14) * 1024 - 511 - 636 - 3 * 128) - 4096 > 20000
    assert 2 * 2 * 33**256 * p((3 * 112 - 32) * 28) < p(7100)
    assert 96010 - 32768 > 1000
    assert 2 * (
        p(187)
        + 2 * p(178)
        + 2 * p(445)
        + p(197)
        + 2 * 2047 * c(16) ** 54
        + 2 * p(228)
        + p(5000)
        + p(4000)
    ) < p(175)
    assert p(10500) + p(7100) + p(15500) + p(187) + 20 * p(178) + 2**33 * p(1000) + F(
        101, 100
    ) * p(175) < p(173)


if __name__ == "__main__":
    rest()
