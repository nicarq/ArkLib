from fractions import Fraction
from itertools import product
from math import ceil, comb

from sign_center import _moment

assert __debug__


def _pair_cost(k, squares, taps):
    singles = taps - 2 * k
    numerator = sum(
        comb(k, i) * comb(singles, j) * squares[2 * i + j]
        for i in range(k + 1)
        for j in range(singles + 1)
    )
    return Fraction(numerator, 10**9 << (taps - k))


def _grid_cost(q, n, donors=1, bits=181):
    taps = 31 * donors
    rate = Fraction(q, 128)
    squares = [ceil(10**9 * _moment(u, rate, taps) ** 2) for u in range(taps + 1)]
    squares[0] *= next(a for a in range(1, 1 + (1 << ceil(4 * rate))) if a**32 >= 2**q)
    bound = max(_pair_cost(k, squares, taps) for k in range(15 * donors + 1))
    units = ceil(10**6 * bound)
    left = 1001**124 * units ** (224 * n) << (124 * bits)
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


def _paired():
    from joint_masks import _GROUPS, _rows
    from polynomial import Q

    assert Fraction(2**32, Q)**4096 < Fraction(1001, 1000)
    costs = [sum(any(
        256 * v <= 16768 + 11 * i and 16768 + 11 * (i + 1) <= 256 * (v + 1)
        for v in range(65, 109) if v % 8 == r
    ) for i in range(1024)) for r in range(8)]
    assert costs == [112, 123, 134, 134, 134, 112, 112, 112]
    assert 1025 - min(costs) == 913

    def rows(t):
        a, b = next((a, b) for a, b in _GROUPS if a <= t < b)
        return {v for _, v in _rows(a, b) if v >= 65}

    for j in range(512):
        t = 171 * j % 512
        assert 3 * t % 512 == j
        assert rows(t) and rows(t + 512)
        for a in rows(t):
            for b in rows(t + 512):
                assert (a - b) % 8 == 4 and (a - b) % 11
    across = min((_grid_cost(q, 2, 1, 178), q) for q in range(209, 215))
    within = min((_grid_cost(q, 128, 2, 174), q) for q in range(408, 417))
    print("opposite cells and paired donors", across, within)
    assert across == (6762, 211) and within == (3358, 413)
    assert 58302 - 2 * (22186 + max(across[0], 2 * within[0])) == 406
    bad = sum(Fraction(n, 2**k) for n, k in (
        (1, 168), (65 * 44, 40958), (1, 320), (229, 181), (512, 178), (9, 174)
    ))
    assert bad < Fraction(1, 2**167)
    assert 512 * 511 * bad < Fraction(2, 2**150)


def _check():
    _paired()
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
