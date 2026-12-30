from fractions import Fraction
from itertools import product
from math import ceil, comb

from sign_center import _moment

assert __debug__


def _pair_cost(k, squares):
    singles = 31 - 2 * k
    numerator = sum(
        comb(k, i) * comb(singles, j) * squares[2 * i + j]
        for i in range(k + 1)
        for j in range(singles + 1)
    )
    return Fraction(numerator, 10**9 << (31 - k))


def _grid_cost(q, n):
    rate = Fraction(q, 128)
    squares = [ceil(10**9 * _moment(u, rate) ** 2) for u in range(32)]
    squares[0] *= next(a for a in range(1, 200) if a**32 >= 2**q)
    bound = max(_pair_cost(k, squares) for k in range(16))
    units = ceil(10**6 * bound)
    left = 1001**124 * units ** (224 * n) << (124 * 181)
    right = 1000**124 * 10 ** (6 * 224 * n)
    exp = left.bit_length() - right.bit_length()
    exp += int(left >= right << exp)
    assert right << (exp - 1) <= left < right << exp
    return ceil(Fraction(exp, 2) / rate)


def _high():
    def high(y):
        return (y + 136) // 256

    for y in range(930 * 16 + 1):
        assert 45227 * (high(y)**2 + high(-y)**2) <= 2 * y**2 + 52918
    assert ceil(Fraction(2 * 930 * 14336 + 224 * 26459, 45227)) == 721


def _small():
    for a in range(2):
        counts = {}
        for x, y in product(range(16), repeat=2):
            if (x + y) % 2 == a:
                key = ((x + y) % 16 // 2, (y - x) % 16 // 2)
                counts[key] = counts.get(key, 0) + 1
        assert len(counts) == 64 and set(counts.values()) == {2}
    for c in product(range(16), repeat=3):
        fourth = sum(sum(v * x for v, x in zip(s, c, strict=True)) % 4 == 0
                     for s in product((-1, 1), repeat=3))
        if sum(c) % 2 == 0 and any(x % 2 for x in c):
            assert fourth == 4


def _check():
    _small()
    _high()
    results = [(q, _grid_cost(q, 8), _grid_cost(q, 128)) for q in (192, 200, 201, 202, 208)]
    print("rate numerator, partial, whole", results)
    assert results[2] == (201, 7155, 7271) and results[-1][1] == 6991
    assert Fraction(229, 2**181) + Fraction(1, 2**320) < Fraction(1, 2**173)
    center = 2 * (224 * 22 + 5444 + 721)
    budget = 9 * 7271
    gap = 58302 - 2 * center
    stars = budget // gap
    assert (center, budget, gap, stars) == (22186, 65439, 13930, 4)
    f = max(comb(2 * budget // gap, 2), comb(512, 2) - comb(512 - stars, 2))
    assert f == 2038
    print("center, budget, gap, matching, pairs", center, budget, gap, stars, f)


if __name__ == "__main__":
    _check()
