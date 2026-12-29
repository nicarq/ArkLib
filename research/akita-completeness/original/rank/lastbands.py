from fractions import Fraction as F
from math import comb

from fullrank import PERM

assert __debug__
W = {16 * r + j for r in (5, 7, 12) for j in range(16)}
Z = [90, 92, 94, *range(112, 128, 2), *range(192, 208, 2)]
Y = [85, 86, 87, 88, 89, 91, 195, 201, 205, 207, 193, 197, 199, 203]
B = [93, 95, *range(113, 128, 2)]
D = list(range(80, 85))
C = list(range(432, 439))


def check():
    assert len(W) == 48 and set(Z + Y + B + D) == W
    assert (len(Z), len(Y), len(B), len(D)) == (19, 14, 10, 5)
    assert all(j % 2 == 0 and j + 1 in W for j in Z)
    assert set(Z).isdisjoint((2 * c + e) % 256 for c in C for e in (0, 1))
    assert all(0 <= 7 * 512 + c - 3312 < 1024 for c in range(512))
    assert all(0 <= c < 512 for c in C)
    assert all((256 * b + j) // 16 not in PERM for b in [4, 5, 6] for j in W)
    for c in C:
        for e in (0, 1):
            j = (2 * c + e) % 256
            assert j // 16 == 6 and {64 + j // 16, 80 + j // 16} <= PERM
            assert 96 + j // 16 == 102
    for j in D:
        p = 352 + j
        # StockFold.foldParts, T₃ digits begin at offset 1108.
        s, t = divmod(1108 + p, 256)
        assert s == 6 and 0 <= t < 16 and {64, 80} <= PERM
        assert t // 16 + 96 == 96
    assert (352 + D[-1]) % 7 != 6
    for k in [4, 5, 6]:
        for j in Y:
            p = 256 * k + j - 1108
            assert 0 <= p < 672
            if j in Y[-4:]:
                assert p % 7 != 6
    assert max(B) < 180
    assert F(5, 4) ** 128 < 2**42


def shrink(d, r, steps):
    for i in range(steps):
        d = d * r // (r + 1)
    return d


def charge():
    def u(n):
        return F(1, 2**n)

    z = 16 * 4 * u(512) + u(3 * 512 - 32 * shrink(4 * 384, 4, 16))
    row = 5 * u(512) + u(2 * 512 - 32 * shrink(768, 1, 5))
    raw = 10 * 3 * u(256) + 3 * u(4 * (640 - 42) - 32 * shrink(3 * 384, 3, 10))
    bits = comb(7, 2) * u(256) + u(3 * 128 - 32 * shrink(384, 1, 6))
    second = 4 * u(256) + u(640 - 42 - 32 * shrink(128, 1, 4))
    total = 2 * (4096 * (z + row) + raw + bits + second)
    print(*(float(x) for x in [z, row, raw, bits, second, total]))
    assert total < u(190)


if __name__ == "__main__":
    check()
    charge()
