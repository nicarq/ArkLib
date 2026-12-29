from fractions import Fraction as R
from itertools import product
from math import comb

assert __debug__
q = 2**32 - 99
eta = R(2**32, q)


def loss(n):
    return R(1, 2**n)


def geometry():
    I = set(range(752, 762))
    J = set(range(2000, 2010))
    assert {u - 672 for u in I} == set(range(80, 90))
    assert sum((u - 672) % 7 != 6 for u in I) >= 8
    assert all((3312 + u) // 512 == 10 for u in J)
    F = {512 * a + (3312 + u) % 512 for u in J for a in range(1, 8)}
    assert {(3312 + u) % 512 for u in J} == set(range(192, 202))
    L = {
        512 * a + 16 * r + j
        for a in range(1, 8)
        for r in [0, 1, 3, 4]
        if a >= 3 or r % 2
        for j in range(16)
    }
    H = {
        512 * a + 16 * r + j
        for a in range(1, 8)
        for r in [17, 19, 21, 23, 25, 27, 31]
        for j in range(16)
    }
    assert len(L) == 384 and len(H) == 7 * 112
    assert sum(map(len, [I, J, F, L, H])) == len(I | J | F | L | H)
    assert all(512 <= u < 4096 for u in I | J | F | L | H)
    assert all(240 <= u % 512 < 512 for u in H)
    for b in range(6):
        columns = [
            j for j in range(272, 510) if (512 * b + j) % 3 == 0 and not 368 <= j < 376
        ]
        assert len(columns) >= 76
        assert all(3 * ((512 * b + j) // 3) + 2 < 512 * (b + 1) for j in columns)
        assert 320 * len(columns) - 11 * (255 + 128 + 5 * 128) - 4096 > 8000
    assert all(7 * 10 <= i < 7 * 11 for i in range(70, 77))
    assert all(512 * 11 + i >= 5712 and 512 * 11 + i < 5904 for i in range(168, 256))


def exterior():
    for m, n in product(range(6), repeat=2):
        if m + n:
            rank = 64 * 112 * (m + n) - 576 - 7 * 128
            size = 2048 * (m * (12 - m) + n * (12 - n))
            assert 4 * rank - size >= 256
    for m, n in product([0, 2, 7], repeat=2):
        if m + n:
            table = {0: 0, 2: 32, 7: 64}
            rank = 64 * (table[m] + table[n]) - 256
            assert 4 * rank - 2048 * (m + n) >= 256
    for h in [1, 2]:
        assert 4 * 64 * 10 * h - 2048 * h >= 256
        assert 4 * (64 * 240 * h - 255 - 128 - 10 * 128) - 2048 * h >= 256
        assert 4 * (64 * 13 * h - 2 - 128) - 2048 * h >= 256
        assert 4 * (64 * 48 * h - 255) - 2048 * h >= 256
        assert 4 * (64 * 80 * h - 255) - 2048 * h >= 256
        assert 5 * 64 * 8 * h - 2 * 42 - 2048 * h >= 256
        assert 5 * (64 * 190 * h - 255 - 128 - 12 * 128) - 36 * 42 - 2048 * h > 256
    assert R(5, 4) ** 128 < 2**42
    assert sum(j % 7 != 6 for j in range(272, 512)) >= 190
    assert 511 // 7 - 272 // 7 + 1 <= 36


def binary():
    for n in [192, 240]:
        assert loss(256) + 127 * loss(n - 2) < loss(182)
    assert loss(256) + comb(127, 3) * loss(3 * (88 - 2)) < loss(230)
    assert 18 * 11 - (128 + 10) > 5 * 11
    assert 14 * 128 - 255 - 4 * 10 * 32 == 257
    assert comb(6, 3) * 2**3 * loss(3 * 128) < loss(376)
    assert R(2 * 32, 2**189) + R(4 * comb(9, 2), q**8) < loss(182)
    assert R(7 * 32**128 * q**2, q**128) < loss(3000)
    assert eta ** (128 * 400 + 4096) < 2
    assert 2 * (4 * loss(160) + 4 * loss(182) + 10**5 * loss(254)) < loss(156)


if __name__ == "__main__":
    geometry()
    exterior()
    binary()
    print("checked windows, matrix counts, binary shifts and charges")
