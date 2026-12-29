from fractions import Fraction as F
from math import factorial

assert __debug__


def sparse():
    assert 28032 * 2048 + 136832 == 57546368
    assert 2816 + 22528 + 22528 + 2816 + 65536 + 8192 + 2816 + 8192 + 1408 == 136832
    assert 16768 + 11 * 1024 == 28032
    assert 29888 * 128 + 648 * 128 == 3908608
    assert 31 * 4 * 13 < 1912
    assert 4 * 51 * 64 < 112348
    assert 3 + 8 * 3 + 8**2 * 3 >= 128 and -4 * (1 + 8 + 8**2) <= -128
    assert 3 * sum(8**j for j in range(5)) >= 51 * 64
    for n, bits in [(10, 53), (11, 46), (12, 40)]:

        def ep(t, n=n):
            x = F(t * t * 40, 21 * 14336 * n)
            return 1 / sum(x**j / factorial(j) for j in range(120))

        charge = 131072 * (ep(1912) + ep(2185))
        print(n, float(charge))
        assert charge < F(1, 2**bits)


if __name__ == "__main__":
    sparse()


def zero_pool():
    from math import comb

    assert 2**87 <= comb(64, 31) * comb(33, 10)
    p = F(1423, 2000) * F(comb(128, 31), 1 << 99)
    print("candidate", float(p))
    assert comb(128, 31) < 1 << 99
    for n, k in [(172, 8), (165, 7), (151, 5)]:
        err = sum(comb(n, i) * p**i * (1 - p) ** (n - i) for i in range(k))
        print(n, k, float(err))
        assert err < F(1, 2**147)


if __name__ == "__main__":
    zero_pool()
