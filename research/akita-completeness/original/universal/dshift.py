from fractions import Fraction as Q
from math import comb

import exterior126
import nearjoint
import nofar
from nearjoint import atom, bands, c, d, geometry, p, q, ysets

assert __debug__


def example():
    def digits(x, base, n):
        lim = min(q // 2, sum((base // 2 - 1) * base**j for j in range(n)))
        x = x % q if x % q <= lim else x % q - q
        out = []
        for _ in range(n):
            x, v = divmod(x + base // 2, base)
            out.append(v - base // 2)
        assert x == 0
        return out

    active = {}
    for b in range(1024):
        u, i = divmod(640 + b, 5)
        assert 0 <= u < 512
        assert digits(128**i, 128, 5) == [int(j == i) for j in range(5)]
        if u == 268:
            for j, v in enumerate(digits(128**i, 8, 11)):
                if v:
                    active[11 * b + j] = v
    assert active[11 * 700] == 1
    assert {j // 11 for j in active} == set(range(700, 705))
    assert all(640 <= j // 8 < 1664 for j in active)


def affected():
    pos = 128 * 2048
    blocks = []
    for n in (
        11 * 256,
        11 * 2048,
        11 * 2048,
        11 * 256,
        32 * 2048,
        32 * 256,
        11 * 128,
        11 * 128,
        32 * 128,
        32 * 128,
        11 * 64,
        11 * 64,
    ):
        blocks.append(set(range(pos // 2048, (pos + n - 1) // 2048 + 1)))
        pos += n
    assert blocks[3] == {151, 152}
    red = blocks[5] | blocks[7] | blocks[9] | blocks[11]
    assert red == set(range(184, 195)) - {191}
    return blocks[3] | red


def high():
    exterior126.large()
    exterior126.small_rank()
    scores = []
    assert (1 + Q(1, 4 * 8**6)) ** 256 < 2
    for r in range(12):
        for b in range(4, 10):
            U = exterior126.small if r == 6 else set(range(28, 64))
            assert all(
                (64 * i + j) // 3 not in {151, 152} for i in range(12) for j in U
            )
            C, mods, ts = exterior126.calc(b, r, U)
            m = min(10, 2 * (len(ts) // 2))
            assert m >= 6 and (r != 6 or m == 10)
            bits = exterior126.score(ts, C, mods, m)
            if r == 6:
                assert C == list(range(141, 150))
                ends = [(8 * (256 * t - 16768 + C[-1]) + 7) % 11 for t in ts[:m]]
                assert set(ends) <= {0, 1, 2, 3, 10}
                n = m - ends.count(10)
                bits += (n * 256 + 2) // 3 - n
            scores.append(
                bits - 8 * (2558 + 4088 + 64 * (22 - int(r != 6))) - 2048 - 8192
            )
    assert min(scores) >= 547
    assert p(1290) + p(187) + 4 * p(178) + 2**35 * p(540) < p(175)
    print("high response", min(scores))


def low():
    nofar.correction()
    nearjoint.reduced()
    assert 96010 - 2 * 2047 - 511 * 32 > 1000
    assert 4 * ((22 - 14) * 1024 - 2558 - 636 - 3 * 128) - 4096 > 1000
    margins = []
    for k in range(7):
        F, _ = ysets(k)
        for b in range(4):
            h = bands(k, b)
            for r in h & set(range(12)):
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
                        )
                    )
    assert len(margins) == 96
    assert min(margins)[0] - 511 * 32 >= 5000
    print("low response", min(margins)[0] - 511 * 32)


def pairs():
    S = affected()
    prices = Q()
    for k, ts in [(0, [66, 67, 68, 69, 96, 97]), (1, [66, 67, 68, 69, 70, 77])]:
        D = d(k) + 2047
        assert (
            min(2 * (42 * 1024 * s - D) - 32768 * s - 511 * 32 for s in (1, 2)) > 10000
        )
        z = {
            64 * b + j
            for b in range(4)
            for j in range(64)
            for r in bands(k, b)
            if r < 12 and (64 * r + j) // 3 in S
        }
        C = geometry(k, ts) - z - S - {2, 3}
        assert len(C) == 167 + k
        top = max(
            sum((8 * (256 * t - 16768 + i) + j) % 11 == 10 for i in C)
            for t in ts
            for j in range(8)
        )

        def loss(r, F, D=D):
            if r < 64:
                return (D + F) * r // 128
            if r < 128:
                return (4091 + F) * r // 256 + D - 4091
            return D + F

        fee = Q()
        for r in range(1, 2049):
            R = (len(C) - 75) * r - loss(r, 0)
            if r == 1:
                assert R >= 40
                fee += 2 * 2047 * c(192) ** R + 4 * sum(
                    min(1, 6 * comb(16, s) * comb(8 * s, 31) * p(98)) * c(6 * s) ** R
                    for s in range(4, 17)
                )
            elif r == 2:
                fee += 2 * comb(2047, 2) * (q + 1) * c(12) ** R
            else:
                bits = max(2 * R, (8 * R - 2 * top * r) // 3)
                if r < 128:
                    fee += 24 * comb(2047, r) * p(min(bits - 32 * (r - 1), 3000))
                else:
                    fee += 48 * p(min(bits - 32 * (2 * r - 1), 1000))
        print(k, len(C), top, float(fee * 2**180))
        assert fee < p(179)
        late = sum(
            16 * p(min(4 * (8 * (132 - 110) * r - loss(r, 4095)) - 128 * r, 1000))
            for r in range(1, 257)
        )
        assert 4 * late < p(218)
        prices += p(187) + 2 * p(178) + p(540) + p(10000) + fee + p(218) + p(4000)
    assert prices < p(175)
    assert p(175) + p(1290) + p(210) + p(7700) + p(2000) + p(187) + 8 * p(
        178
    ) + 2**33 * p(1000) + Q(101, 100) * prices < p(173)


if __name__ == "__main__":
    example()
    high()
    low()
    pairs()
