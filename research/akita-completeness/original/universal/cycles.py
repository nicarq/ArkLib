from fractions import Fraction as F
from math import gcd

assert __debug__
q = 2**32 - 99


def p(e):
    return F(1, 1 << e)


def check():
    assert 160**20 < q**5
    assert all(x * x % 11 != 10 for x in range(11))
    assert next(n for n in range(1, 11) if pow(q, n, 11) == 1) == 5
    assert gcd(5, 1024) == 1
    z = F(11, 10)
    a = sum(z**i for i in range(-4, 4)) / 8
    b = sum(z**i for i in range(-1, 3)) / 4
    density = F(2**32, q) ** 2048
    assert density * (a**10 * b) ** 2048 < p(549)
    assert density * F(5, 8) ** 2048 < p(1300)
    for P in [1, 2, 4, 8, 16]:
        L = 11 * P
        assert gcd(L, 256) == P and 128 % P == 0
        assert L <= 224 and L <= 1408 - 640
        assert {j % L for j in range(32, 256)} == set(range(L))
        h = (10 - 8 * P) % 11
        assert h < 10 and (h + 8 * P) % 11 == 10
        for i in range(P):
            for j in range(8):
                assert ((11 * (8 * i + j) + h + 8 * P) % (8 * L)) % 11 == 10
    for r, m in [(1, 21), (2, 12), (3, 3)]:
        for s in [1, 2]:
            rank = (56 - 11 - r - m) * 1024 * s - 5370
            assert 8 // s * rank - 32 * ((r + 1) * 2048 - 1 + 5 * 64 * s) > 4000
    for s in [1, 2]:
        rank = (56 - 11 - 4) * 1024 * s - 2557
        assert 8 // s * rank - 32 * (4 * 2048 + 5 * 64 * s) > 4000
    assert 16 * p(549) + p(1300) + 60 * p(4000) < p(544)
    print("joint 50 for P=1,2,4,8,16 verified")


if __name__ == "__main__":
    check()
