from fractions import Fraction as F
from math import isqrt

from retain import BASE, B, sample, slots
from suffix import window
from together import colors, tile

assert __debug__


def phase_bonus():
    cosine = [1000, 924, 708, 383, 0, -382, -707, -923, -1000]

    def atom(n, i):
        s = sum(
            cosine[min(i * (x - y) % 16, i * (y - x) % 16)]
            for x in range(n)
            for y in range(n)
        )
        return F(isqrt(s * 10**9) + 1, n * 10**6)

    a8 = sum(atom(8, i) ** 7 for i in range(16))
    lower = [1000, 923, 707, 382, 0]
    assert (
        F(sum(lower[abs(i - j)] for i in range(5) for j in range(5)), 25000)
        > F(85, 100) ** 2
    )
    a5 = 1 + 2 * F(85, 100) ** 7
    assert a5 / a8 > F(37, 25)
    for d, bits in enumerate([101, 91, 20]):
        scale = F(5, 4) / (1 + F(1, 4 * 8 ** (2 - d)))
        assert (F(37, 25) * scale**7) ** 256 > 2 ** (7 * bits)


def bonus(t, r, W):
    return sum(
        (101, 91, 20, 0, 0, 0, 0, 0, 0, 0, 0)[
            (8 * (256 * t + (64 * r + j % 64) // 3 - 16768)) % 11
        ]
        for j in W
    )


def geometry():
    margins = []
    for b in range(4):
        for r in range(12):
            k = colors[tile(r, b)]
            W, C = sample(k, r, b)
            donors = list(range(96, 103))
            occupied = set.union(*(slots(k, a) for a in range(4)))
            assert len(occupied & set(range(12, 16))) <= 1
            if 15 in occupied:
                choices = [t for t in range(66, 96) if not {2 * t, 2 * t + 1} & (W | B)]
                choices.sort(key=lambda t: -bonus(t, r, W))
                donors = choices[:7]
                assert len(donors) == 7
                C = BASE - {2 * t + i for t in donors for i in (0, 1)}
                C -= {
                    64 * a + j % 64 + i
                    for a in range(4)
                    if r in slots(k, a)
                    for j in W
                    for i in range(3)
                }
                C -= {(64 * r + j % 64) // 3 for j in W}
                assert B <= C and not W & C and len(C) >= 175
                assert (
                    min(len((C - B) & set(h)) for h in (range(4, 126), range(130, 254)))
                    >= 18
                )
            early = sum(len(slots(k, a) & set(range(23))) for a in range(4))
            assert early <= 16
            bits = 8 * 7200 + sum(bonus(t, r, W) for t in donors)
            d = 5112 + 128 * (early - 1)
            margins.append(min(bits - (8 // s) * d - 2048 * s for s in (1, 2)))
    print("response surplus", min(margins))
    assert min(margins) > 256
    assert len([i for i in range(4, 26) if i not in {x % 64 for x in B}]) == 19
    assert 4 * (19 * 8 * 52 - 1022 - 510 - 7 * 128) - 32 * (511 + 128) > 1000
    assert 4 * (8 * 1024 - 1022 - 511 - 510 - 7 * 128) - 32 * 128 > 1000
    for r in range(23, 30):
        for b in range(4):
            W, _ = sample(colors[tile(r, b)], r, b)
            assert all(65 <= (64 * r + w % 64 - 988) // 8 < 110 for w in W)


def budget():
    d = 511 * 3 + 8 * 128
    for t in range(65, 110):
        C = window(t) - {64 * a + 2 * (t % 32) + i for a in range(4) for i in (0, 1)}
        assert len(C) - (65 if t == 65 else 66 if t == 109 else 109) >= 24
    for t in (66, 96):
        C = set(range(32, 254)) - {218, 219, 2 * t, 2 * t + 1}
        assert len(C) == 218
        assert (
            max(
                sum((8 * (256 * t - 16768 + c) + j) % 11 == 10 for c in C)
                for j in range(8)
            )
            <= 21
        )
    p = lambda n: F(1, 2 ** min(n, 1000))
    cost = F()
    for r in range(1, 2049):
        rank = 109 * r - (d * r // 128 if r < 64 else d)
        bits = max(2 * rank, (8 * rank - 42 * r) // 3) - 32 * (2 * r - 1)
        assert bits >= 193
        cost += 4 * p(bits)
    assert 2 * 4096 * 7 * cost < p(175)
    for r in range(1, 257):
        rank = 8 * 26 * r - ((d + 4095) * r // 128 if r < 64 else d + 4095)
        assert 4 * rank - 128 * r >= 490
        rank = 8 * 21 * r - ((d - 511) * r // 256 if r < 128 else d - 511)
        assert 4 * rank - 64 * r >= 550
    assert p(175) + p(173) + 20 * p(178) + p(182) + 2**40 * p(256) < p(171)
    print("anchor < 2^-175, joint price < 2^-171")


if __name__ == "__main__":
    phase_bonus()
    geometry()
    budget()
