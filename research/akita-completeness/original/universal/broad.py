from fractions import Fraction as Q
from itertools import combinations

from divisor import bit
from pairbound import ORDINARY, existing, phasetable
from star import fail

assert __debug__


def slots(c, d):
    return {t for t in range(66, 109) if 8 * (256 * t + c - 16768) % 11 == d}


def clean():
    for c in range(256):
        assert len(slots(c, 0) | slots(c, 1)) >= 7
        for d in (0, 1):
            for t in slots(c, d):
                p = 256 * t + c
                start = (8 * (p - 16768) - d) // 11
                assert 0 <= start < 8192
                for i in range(8):
                    assert 8 * (p - 16768) + i == 11 * start + d + i
                assert (11 * start + 10) // 8 + 16768 == p + 1
    for c, j in combinations(range(11), 2):
        assert len(slots(c, 0) | slots(j, 0)) >= 7
    for r in range(12):
        for e in range(4):
            starts = [
                i
                for i in range(14)
                if (64 * r + 16 * e + i) % 3 == 0 and 64 * r + 16 * e + i < 765
            ]
            cols = [(64 * r + 16 * e + i) // 3 for i in starts]
            assert 4 <= len(cols) <= 5 and len({c % 11 for c in cols}) == len(cols)
            assert all({j >> i & 1 for j in starts} == {0, 1} for i in range(4))
            if r != 6:
                assert all(c < 255 and not 129 <= c < 141 for c in cols)
    for r in range(12):
        cols = [
            c
            for c in range(255)
            if 48 * c // 1024 == (48 * c + 15) // 1024 == r and not 129 <= c < 141
        ]
        assert len(cols) >= 9


def losses():
    q = 2**32 - 99
    order = q**4
    loss = Q(257, 256) ** 1024 * Q(33, 32) ** 256
    zero = loss * bit(3 * 3 * 4 * 16)
    factor = loss * bit(3 * min(3 * 16, 2 * 4 * 8))
    collision = Q(1024, order**2) + Q(8, order) * (2 * zero + 8 * factor) + zero**2
    divergence = 2 * (q**2 - 1) * collision
    charge = 11 * 64 * 2 * 2**12 * divergence
    assert charge < bit(157)
    assert fail + bit(737) + 4 * bit(178) + 12 * 8 * Q(2**6, 16**12) ** 8 < bit(171)
    print("opening projection", float(2**157 * charge))
    for r, s in ((14, 1), (14, 2), (15, 0)):
        assert {32 * (r - 12) + 2 * s + i for i in range(2)} <= {66, 67, 68, 69, 96, 97}
    for j in range(4):
        s = 1 if j else 2
        assert 1 <= s ^ (1 << j) < 16
        assert (1 << j) < 6 or 15 * 1024 + 64 * (1 << j) >= 15808
    endpoint, prior = existing()
    past = 0
    total = Q(0)
    for b, a in zip(phasetable.schedule, ORDINARY, strict=True):
        total += min(1, 15 * bit(past)) * bit(a)
        past = b
    amount = (
        endpoint + prior + 4 * (total + 15 * bit(past) + bit(277)) + 2**20 * bit(737)
    )
    print("fraction of 2^-137", float(amount * 2**137))
    assert amount < Q(762, 1000) * bit(137)


if __name__ == "__main__":
    clean()
    losses()
