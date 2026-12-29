from fractions import Fraction as Q
from math import comb

from group29 import d, geometry
from hole import c
from onehole import atom
from together import bands, q, touched, union, ysets

assert __debug__


def p(e):
    return Q(1, 1 << e)


def root():
    for n, shortening in ((353, False), (33, True)):
        fee = Q()
        for r in range(1, 257):
            rank = 8 * n * r - (2558 * r // 256 if r < 128 and shortening else 2558)
            fee += 4 * p(min(2 * rank - 288 * r, 1000))
        assert fee < p(219)
    print("B0 ok")


def reduced():
    assert 96010 - 2 * 2047 > 90000
    assert 20000 - 4 * 2047 > 10000
    assert 4 * (192 * 64 - 2558 - 5 * 128) - 4096 > 30000
    assert 4 * ((26 - 14) * 1024 - 2558 - 636 - 3 * 128) - 4096 > 30000
    assert 140 * Q(q**64 * 33 ** (2 * (2558 + 256)), q**1024) < p(2000)
    assert 4 * (448 * 64 - 2558 - 5 * 128) - 4096 > 60000
    fee = Q()
    for r in range(1, 257):
        rank = 8 * (86 - 65) * r - (3580 * r // 256 if r < 128 else 3580)
        fee += 8 * p(min(4 * rank - 64 * r, 1000))
    assert fee < p(540)
    print("Y, raw, openings, D1 ok")


def response():
    margins = []
    for k in range(7):
        F, _ = ysets(k)
        for b in range(10):
            h = bands(k, b)
            for r in h & set(range(12)):
                if b >= 4:
                    W = {
                        u
                        for u in range(64)
                        if (64 * r + u) % 3 == 0
                        and (6 not in h or u < 3 or u >= 39)
                        and (15 not in h or u not in {26, 27})
                    }
                    assert all(
                        not 129 <= (64 * j + u) // 3 <= 140
                        for u in W
                        for j in h & set(range(12))
                    )
                    late = union(touched(v) for v in h if v >= 23)
                    ts = set(range(66, 109)) - late
                    if 14 in h:
                        ts -= set(range(66, 96))
                    if 15 in h:
                        ts -= set(range(96, 109))
                    assert ts
                    bits = (8 * 2048 - 2 * 256) * len(W) // 3
                    for s in (1, 2):
                        margins.append(
                            (
                                bits - 8 // s * (2558 + 128 * (len(h) - 1)) - 2048 * s,
                                k,
                                b,
                                r,
                                s,
                            )
                        )
                else:
                    W = {
                        u
                        for u in range(63)
                        if (64 * r + u) % 3 == 0
                        and (15 not in h or {u, u + 1}.isdisjoint({26, 27}))
                    }
                    C = sorted((64 * r + u) // 3 for u in W)
                    pieces = sum(i == 0 or C[i - 1] + 1 != z for i, z in enumerate(C))
                    ts = (
                        range(96, 108)
                        if 14 in h
                        else range(66, 96)
                        if 15 in h
                        else range(66, 108)
                    )
                    seen = set()
                    for t in ts:
                        G = {
                            (8 * (256 * t - 16768 + z) + j) // 11
                            for z in C
                            for j in range(8)
                        }
                        assert G.isdisjoint(seen)
                        seen |= G
                    m = len(ts)
                    a = {12: 433, 30: 498, 42: 522}[m]
                    z = {12: 329, 30: 394, 42: 418}[m]
                    assert atom(m, 8) ** 100 <= p(a) and atom(m, 4) ** 100 <= p(z)
                    bits = (
                        (1792 * a + 256 * z) * len(C) // 100
                        - (m * 256 * pieces // 3 + 1)
                        - 65536 * (r == 6)
                    )
                    for s in (1, 2):
                        margins.append(
                            (
                                bits
                                - 8
                                // s
                                * (2558 + 636 + 128 * (len(h) - 1) + 1024 * s * len(F))
                                - 2048 * s,
                                k,
                                b,
                                r,
                                s,
                            )
                        )
    assert len(margins) == 240 and min(margins)[0] > 1000
    print("response", min(margins), min(x for x in margins if x[2] < 4))


def pair():
    for k, ts in [(0, [66, 67, 68, 69, 96, 97]), (1, [66, 67, 68, 69, 70, 77])]:
        D = d(k) + 2047
        assert D <= 6903
        assert min(2 * (42 * 1024 * s - D) - 32768 * s for s in (1, 2)) > 30000
        C = geometry(k, ts)
        assert len(C) == 182
        top = max(
            sum((8 * (256 * t - 16768 + i) + j) % 11 == 10 for i in C)
            for t in ts
            for j in range(8)
        )
        assert top <= 18

        def loss(r, F, D=D):
            if r < 64:
                return (D + F) * r // 128
            if r < 128:
                return (4091 + F) * r // 256 + D - 4091
            return D + F

        fee = Q()
        for r in range(1, 2049):
            R = 107 * r - loss(r, 0)
            if r == 1:
                assert R >= 54
                assert 2 * 2047 * c(24) ** R < p(191)
            else:
                bits = max(2 * R, (8 * R - 36 * r) // 3)
                if r == 2:
                    fee += comb(2047, 2) * (q + 1) * p(bits)
                else:
                    fee += 4 * p(min(bits - 32 * (2 * r - 1), 1000))
        assert 12 * fee < p(196)
        late = Q()
        for r in range(1, 257):
            R = 8 * (132 - 110) * r - loss(r, 4095)
            late += 16 * p(min(4 * R - 128 * r, 1000))
        assert 4 * late < p(218)
    assert 2 * (
        p(187) + 2 * p(178) + p(540) + p(30000) + p(191) + p(196) + p(218) + p(4000)
    ) < p(175)
    print("two low pairs ok")


def verify():
    root()
    reduced()
    response()
    pair()
    assert p(219) + p(7700) + p(2000) + p(187) + 20 * p(178) + 2**33 * p(1000) + Q(
        101, 100
    ) * p(175) < p(173)
    print("all seven <2^-173")


if __name__ == "__main__":
    verify()
