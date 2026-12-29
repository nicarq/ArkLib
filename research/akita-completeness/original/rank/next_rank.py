from fractions import Fraction as F
from math import comb

assert __debug__
q = 2**32 - 99
Q = q**4
eta = F(2**32, q)


def loss(n):
    return F(1, 2**n)


def openings():
    assert comb(64, 31) * comb(33, 10) >= 2**87
    for a in [24, 27]:
        for b in range(28, 32):
            J = {20, 21, 22, a, 26, b}
            early = {226 if t == 26 else 2 * t + 24 for t in J}
            assert all(
                any(c >> k & 1 == v for c in early | {11})
                for k in range(8)
                for v in [0, 1]
            )
            cc = [64, 66, 68, 2 * a + 24, 2 * b + 24]
            assert [(i ^ 64).bit_length() for i in cc[1:]] == [2, 3, 4, 5]
            late = []
            for t in [52, 53, 54, a + 32]:
                y = {c for c in range(256) if (256 * t + c) % 6 == 0} - {
                    8 if t == 52 else -1
                }
                assert all(
                    any(c >> k & 1 == v for c in y) for k in range(1, 8) for v in [0, 1]
                )
                c = min(y)
                st = [c, c + (6 if c == 4 else 12), c + 24, c + 48, c + 96]
                assert set(st) <= y and [(v ^ c).bit_length() for v in st[1:]] == [
                    4,
                    5,
                    6,
                    7,
                ]
                assert all((t * 256 + k) // 6 > 1536 for k in y)
                late.append(st)
            assert min(192 + 2 * t + 1 for t in J) > 219
            assert max(192 + 2 * t + 1 for t in J) <= 255
    failure = (q * q + q + 1) * F(q * q - 1, Q - 2) ** 4
    regular = 8 * (5 * failure + loss(256))
    boolean = F(24, Q) * 8 * (10 * F(q * q - 1, Q - 2) + loss(128))
    odd = F(1, Q) * F(Q, Q - 2) ** 2 * (F(1, q) + F(1, q * q))
    common = comb(12, 7) * (F(1, q**256) + F(255, q**6))
    mixed = 0
    for h in [0, 1, 2]:
        for r in range(1, 257):
            rank = max(abs(128 * h - r), 64 * h - 12)
            saving = 9 * rank - (2 * r - 1 + 64 * h)
            assert saving >= 8
            mixed += F(8, q**saving)
    common += 8 * comb(30, 11) * mixed
    total = (
        F(4 * comb(12, 2), Q**2)
        + regular
        + boolean
        + odd
        + loss(178)
        + F(101, 100) * (common + F(16, q**256))
    )
    assert total * 2 < loss(157)
    print("opening cost relative to 2^-157", float(total * 2 * 2**157))


def prior():
    failure = sum(loss(256) + 127 * loss(n - 2) for n in [192, 256])
    assert 2 * failure < loss(181)
    assert eta ** (2048 + 1024) < 2
    assert 88 * 64 - 510 == 5122
    assert (1 + loss(24)) ** 352 - 1 < F(1, 1024)
    ideal = 2 * eta ** (128 * 11) * 2**4096 * loss(4 * 5122)
    d = loss(160) + ideal + loss(1000)
    assert ideal * 2**2000 < loss(2000)
    assert 2 * failure + 2 * d < loss(158)


def outer():
    free = (2400 - 512) // 16 - 101
    assert free == 17
    cost = 2047 + 511 + 4 * 511 + 90 * 128
    assert cost == 16122
    one = free * 1024 - cost
    both = free * 2048 - cost
    assert one == 1286 and both == 18694
    total = 2 * 2**2048 * loss(4 * one) + 2**4096 * loss(4 * both)
    total += 2**4096 * loss(4 * (704 - 30) * 64)
    assert eta ** (300 * 128) < 2 and total * 2 < loss(3000)


def compression():
    r = 12
    d = 16 * (r + 1) - (128 + r)
    assert d > 5 * (r + 1)
    assert 2 * sum(loss(128 * i * 2 + 128 * (6 - i - 1)) for i in range(6)) + 2 * loss(
        128 * 2 * 6
    ) < loss(637)
    rank = 16 * 128 - 255
    assert 4 * r == 48 and rank - 32 * 4 * r == 257
    assert eta**512 * (loss(637) + loss(257)) < loss(256)


if __name__ == "__main__":
    openings()
    prior()
    outer()
    compression()
