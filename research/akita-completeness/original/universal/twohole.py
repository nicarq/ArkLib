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
        for t in ts:

            def whole(x, t=t):
                n = x - ((256 * t - 16768 + x) % 11)
                return set(range(n, n + 11))

            def clean(x, ob=ob):
                return whole(x) <= set(range(256)) - ob

            C = geometry(k, [t])
            if k:
                C -= {154, 155, 218, 219}
            C -= {2 * v + j for v in ts for j in (0, 1)}
            S = {u for u in C if clean(u)}
            assert min(len(C) - 22, len(S) - 11) >= 155
            assert (
                max(
                    sum((8 * (256 * t - 16768 + u) + h) % 11 == 10 for u in C)
                    for h in range(8)
                )
                <= 20
            )
            print("anchor geometry", k, t, len(C), len(S))
        assert 16 * (42 * 1024 - d) - 2 * 256 * 42 > 3 * (32768 * 3 + 5000)
        cost = F()
        for r in range(1, 2049):
            R = 80 * r
            if r < 64:
                R -= d * r // 128
            elif r < 128:
                R -= 2044 * r // 256 + d - 2044
            else:
                R -= d
            if r == 1:
                assert R >= 43
                continue
            if r == 2:
                assert R >= 85
                continue
            bits = max(2 * R, (8 * R - 2 * 20 * r) // 3)
            if r < 128:
                cost += comb(2047, r) * 2 * q ** (r - 1) * p(min(bits, 32 * r + 3000))
            else:
                cost += 4 * p(min(1000, bits - 32 * (2 * r - 1)))
        print("high", cost.denominator.bit_length() - cost.numerator.bit_length())
        assert 8 * cost < p(193)
        assert 2 * comb(2047, 2) * (q + 1) * c(8) ** 85 < p(200)
        assert 2 * 2047 * c(128) ** 43 < p(200)
        assert 4 * sum(
            min(1, F(4 * comb(16, s) * comb(8 * s, 31), 2**98)) * c(4 * s) ** 43
            for s in range(4, 17)
        ) < p(182)
    print("A1 test checked")


@cache
def atom(n, a, mod):
    t = [1]
    for _ in range(n):
        t = [sum(t[max(0, j - a + 1) : j + 1]) for j in range(len(t) + a - 1)]
    return F(max(sum(t[l::mod]) for l in range(mod)), a**n)


@cache
def entropy(m, a, mod):
    v = atom(m, a, mod) ** 1000
    b = v.denominator.bit_length() - v.numerator.bit_length()
    if v > p(b):
        b -= 1
    assert v <= p(b)
    return b


def check():
    vals = []
    for k in range(7):
        F0, _ = ysets(k)
        for b in range(10):
            H = bands(k, b)
            for r in H & set(range(12)):
                if b >= 4 and 6 not in H:
                    W = {
                        u
                        for u in range(64)
                        if (64 * r + u) % 3 == 0 and (15 not in H or u not in [26, 27])
                    }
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
                            - 65536
                        )
                        vals.append((val, r, k, b, sign, n))
                else:
                    safe = set(range(64))
                    if 15 in H:
                        safe -= {26, 27}
                    if b >= 4:
                        safe -= set(range(3, 39))
                        assert not H & {14, 15}
                        for j in H & set(range(12)):
                            assert all(
                                not 129 <= (64 * j + u) // 3 <= 140 for u in safe
                            )
                    W = {u for u in safe if (64 * r + u) % 3 == 0}
                    mods = {(64 * r + u) // 3: 256 if u + 1 in safe else 16 for u in W}
                    C = sorted(mods)
                    if b >= 4:
                        late = union(touched(j) for j in H if j >= 23)
                        ts = sorted(set(range(66, 109)) - late)[:32]
                    else:
                        ts = (
                            range(96, 108)
                            if 14 in H
                            else range(66, 96)
                            if 15 in H
                            else range(66, 108)
                        )
                    m = len(ts)
                    assert m in (12, 30, 32, 42)
                    groups = set()
                    bits = 0
                    extra = 0
                    for t in ts:
                        digits = {
                            8 * (256 * t - 16768 + z) + j for z in C for j in range(8)
                        }
                        curr = {u // 11 for u in digits}
                        assert curr.isdisjoint(groups)
                        groups.update(curr)
                        extra += sum(11 * u + 10 not in digits for u in curr) * 256
                        bits += sum(
                            256
                            * entropy(
                                m,
                                4 if u % 11 == 10 else 8,
                                mods[(u // 8 + 16768) % 256],
                            )
                            for u in digits
                        )
                    for sign in (1, 2):
                        d = (
                            1024 * sign * (len(F0) if b < 4 else 0)
                            + 511
                            + (636 if b < 4 else 0)
                            + 128 * (len(H) - 1)
                        )
                        fee = (
                            (8 // sign) * d
                            + 2048 * sign
                            + 65536
                            + (65536 if r == 6 and b < 4 else 0)
                            + (extra + 2) // 3
                        )
                        val = bits // (m * 1000) - fee
                        vals.append((val, r, k, b, sign, len(C)))
    assert len(vals) == 240
    print("Z", sorted(vals)[:20])
    assert min(vals)[0] >= 1000


def rest():
    from free import one

    assert 2 * one(78, 65, 1533, 1) < p(322)
    assert 4 * ((18 - 14) * 1024 - 511 - 636 - 3 * 128) - 4096 > 6000
    assert 2 * 2 * 33**256 * p((3 * 112 - 32) * 26) < p(6500)
    assert 96010 - 65536 > 1000
    assert 2 * (
        p(187)
        + 2 * p(178)
        + 2 * p(322)
        + p(193)
        + 2 * p(200)
        + p(182)
        + 2 * p(228)
        + p(5000)
        + p(4000)
    ) < p(175)
    assert p(10500) + p(6500) + p(15500) + p(187) + 20 * p(178) + 2**33 * p(1000) + F(
        101, 100
    ) * p(175) < p(173)
    print("all seven groups <2^-173")


if __name__ == "__main__":
    check()
    group()
    rest()
