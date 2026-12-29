from collections import Counter
from fractions import Fraction as F
from itertools import product
from math import comb, isqrt

from mask_moment import _DENSITY, _mass, _parity

assert __debug__


def _syndrome(groups):
    size = 128 // groups
    polys = [[comb(size, i) for i in range(j, size + 1, 2)] for j in (0, 1)]

    def count(odd):
        coeff = [1] + [0] * 15
        for i in range(groups):
            p = polys[int(i < odd)]
            coeff = [
                sum(x * coeff[t - j] for j, x in enumerate(p) if j <= t)
                for t in range(len(coeff))
            ]
        return coeff[(31 - odd) // 2]

    return F(max(count(j) for j in range(1, min(32, groups + 1), 2)), 2**98)


def _code(step, groups, h=80):
    def even(w):
        bias = _mass(h, 2 * step, w) / _mass(h, step, w) - 1
        assert 0 <= bias <= 1
        size = 128 // groups
        return ((1 + bias) ** size + (1 - bias) ** size) / 2

    return (even(1) * even(2) ** 3) ** groups


def _grid(step, h=80, singles=120):
    def ratio(w):
        return _mass(h, step, w) / _mass(h, 1, w)

    return (ratio(1) * ratio(2) ** 3) ** singles


def _reference():
    def ratio(w):
        return (
            sum(F(81, 80) ** (2 * w * j * j) for j in range(-8, 8))
            / 16
            / _mass(80, 1, w) ** 2
        )

    rms = (ratio(1) * ratio(2) ** 3) ** 60
    assert 2**76 < rms < 2**77
    return rms


def _twelve(h=80):
    def classes(w):
        b = _mass(h, 2, w) / _mass(h, 1, w) - 1
        even = ((1 + b) ** 8 + (1 - b) ** 8) / 2
        odd = ((1 + b) ** 8 - (1 - b) ** 8) / 2
        return even**4 + odd**4

    return (classes(1) * classes(2) ** 3) ** 4


def _cap(terms):
    assert _twelve() < 4 < _code(1, 8)
    p32 = _syndrome(32)
    refined = [(_code(1, 8), p32 * 2048), *terms[1:]]
    k = 2**172
    tolerance = F(5, 8 * 2**76)
    assert 12 * 256 + F(k, 432) * tolerance**2 < 4096
    assert 12 * 256 + F(k, 432) * F(1, 2**76) ** 2 > 4096
    scale = 2**180
    for rows, d in [(10, 0), (11, 7), (12, 11), (13, 16), (14, 20)]:
        lo = 0
        for mass, p in refined:
            t = (mass * _DENSITY ** (2 * rows)) ** 2 * p**rows
            lo += isqrt(scale**2 * t.numerator // t.denominator)
        assert F((lo + len(refined)) * 4**d, scale) < tolerance
        assert F(lo * 4 ** (d + 1), scale) > tolerance
        print("capped upper test rows", rows, "missing digits", d)
    assert F(k, 432) * (_code(1, 8) * _DENSITY**20 * terms[0][1] ** 5) ** 2 > 4096
    assert 16 * 2**168 == k and 4096 * 2**18 * 2**138 == 2**168


def _prices():
    p16, p32, p64 = map(_syndrome, (16, 32, 64))
    g2, g4, g8, g16 = map(_grid, (2, 4, 8, 16))
    lead = _code(1, 16)
    assert lead < 4
    terms = [
        (_code(1, 8), p16 / 2),
        (g2, p32 * 128),
        (g2 * _code(2, 64), p32),
        (g4, p64),
        (g8, F(1, 2**98)),
        (g16, F(1, 2**129)),
    ]
    _cap(terms)
    rms = _reference()
    assert g2 * _parity(16, F(325, 1000)) ** 5 * rms > 2**35
    assert g16 * g16 * rms * rms > 2 ** (2 * 63 + 9 * 129)
    for rows, exponent in [(10, 72), (12, 88), (14, 103)]:
        total = sum(mass * prob ** (rows // 2) for mass, prob in terms) * _DENSITY ** (
            2 * rows
        )
        print("weighted rows", rows, "error coefficient below 2^-", exponent)
        assert total < F(1, 2**exponent)
        if rows == 10:
            assert 12 < total * rms < 13
    assert 4 * 128 + 2 ** (80 - 72) <= 1024


def _reduced():
    masks = list(product((1, -1), repeat=3))
    tested = 0
    largest = 0
    for x in product(range(4), repeat=3):

        def key(m, x=x):
            return sum(i * j for i, j in zip(m, x, strict=True)) % 4

        counts = Counter(map(key, masks))
        bound = max(counts.values())
        for pattern in range(1, 256):
            weights = [int(bool(pattern & (1 << j))) for j in range(8)]
            sums = Counter()
            for m, w in zip(masks, weights, strict=True):
                sums[key(m)] += w
            value = sum(z * z for z in sums.values())
            assert value <= bound * sum(weights)
            largest = max(largest, F(value * 8, bound * sum(weights) ** 2))
            tested += 1
    assert tested == 16320 and largest == 2
    print(
        "weighted fibers",
        tested,
        "largest loss replacing the second moment by the squared mean",
        largest,
    )


if __name__ == "__main__":
    _reduced()
    _prices()
