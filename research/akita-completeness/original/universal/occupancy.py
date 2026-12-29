from fractions import Fraction as F
from itertools import permutations
from math import ceil, comb

from frequency import G

assert __debug__
LIMIT = 10710
scale = 1 << 32


def cost(n):
    x = G ** (310 - n)
    v = 43 + 2 * (F(13054, 1000) * x + F(3328, 1000) * x**4 + 56 * x**9)
    v += 112 * (F(1, 15) ** 5 + F(64, 100) ** 155)
    return ceil(56 * scale * v)


def verify():
    vals = [cost(n) for n in range(156)]
    sizes = [comb(160, k) for k in range(156)]
    bad = 0
    all_cases = 0
    for i in range(39):
        for j in range(i, (155 - i) // 3 + 1):
            for k in range(j, (155 - i - j) // 2 + 1):
                l = 155 - i - j - k
                ways = (
                    sizes[i]
                    * sizes[j]
                    * sizes[k]
                    * sizes[l]
                    * len(set(permutations((i, j, k, l))))
                )
                all_cases += ways
                if vals[i] + vals[j] + vals[k] + vals[l] > LIMIT * scale:
                    bad += ways
    assert all_cases == comb(640, 155)
    assert 0 < 16 * bad * 2**160 < 2**490
    assert sum([1, 2, 2, 2] * 32) == 224
    print("conditional five-donor mean", LIMIT, "except below 2^-160")


if __name__ == "__main__":
    verify()
