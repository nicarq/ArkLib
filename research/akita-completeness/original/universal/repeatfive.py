from fractions import Fraction as F
from math import gcd

assert __debug__
q = 2**32 - 99


def p(n):
    return F(1, 2**n)


def law():
    assert next(n for n in range(1, 11) if pow(q, 64 * n, 11) == 1) == 5
    assert gcd(8 * 256, 11) == 1
    for r in range(24, 29):
        for j in range(64):
            u = 1024 * r + 16 * j - 15808
            t = 4 + 8 * (r - 16) + (j + 4) // 8
            assert u == 128 * t + 16 * ((j + 4) % 8)
            assert 66 <= t <= 108
    assert F(2**32, q) ** (11 * 2048) < 2
    assert 2 * 255 + 2 * 2047 + 511 + 255 == 5370
    for m, loss in [(21, 4095), (37, 0)]:
        for s in [1, 2]:
            d = (56 - 12 - m) * 1024 * s - 5370
            bits = (8 // s) * d - 32 * (loss + 5 * 64 * s)
            assert bits > 4000
    assert p(3067) + 60 * p(4000) < p(3066)
    print("general five ok")


def allreadings():
    for j in range(256):
        assert j + 660 >= 640 and j + 660 < 1408 and 660 % 55 == 0
        for a in (0, 27, 55, 82):
            if j < 224:
                i = a + j // 8
                if i in (65, 109):
                    assert 80 <= j < 88 or 216 <= j < 224
    assert 1024 * 32 == 16 * 2048

    def ok(j):
        return 16 <= j < 256 and not (80 <= j < 88 or 216 <= j < 224)

    C = [j for j in range(256) if ok(j) and j % 8 in [2, 3, 6, 7]]
    assert len(C) == 112
    for b in (1, 2, 3):
        seen = {0}
        for _ in range(41):
            for j in C:
                if j // 64 not in [0, b]:
                    continue
                E = {j % 11, 11 + j % 30}
                if E & seen:
                    seen |= E
        assert len(seen) == 41
    assert all((j + 4) % 8 >= 2 and j % 8 >= 2 for j in C)
    for b in range(4):
        active = [64 * b + i for i in range(64) if ok(64 * b + i) and i % 8 in [4, 5]]
        assert len(active) >= (14 if b else 12)
        for h in (0, 1):
            assert len({(j % 64 + 4) // 8 for j in active if j % 8 == 4 + h}) >= 6
    for j in range(256, 640):
        assert 640 <= j + 660 < 1408
    assert 4 * 511 + 511 + 2047 + 255 + 12 * 128 == 6393
    for s in (1, 2):
        rank = min((12 - 2) * 1024 * s - 6393, (14 - 2) * 1024 * s - 6393 - 640)
        bits = 8 // s * rank - 32 * (512 + 5 * 64 * s)
        assert bits > 4000
    assert p(3067) + 60 * p(4000) < p(3066)
    print("full readings and twelve extra products ok")


if __name__ == "__main__":
    law()
    allreadings()


def supplied_unit():
    for s in [1, 2]:
        loss = 4857 + 30 * 128
        rank = min((12 - 2) * 1024 * s - loss, (14 - 2) * 1024 * s - loss - 640)
        assert 8 // s * rank - 32 * 5 * 64 * s > 2100
    assert p(3067) + 60 * p(2100) < p(1999)


if __name__ == "__main__":
    supplied_unit()
