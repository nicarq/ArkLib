from fractions import Fraction
from functools import cache
from math import ceil, comb, prod

from survivor_mean import _moment, _pair_cost

assert __debug__


def _counts(sites, taps, size):
    out = [0] * (1 + taps // 4)
    fixed = [0] * 4
    remaining = size
    for k in range(taps, -1, -1):
        if not remaining:
            break
        n = max(i for i in range(sites + 1) if comb(i, k) <= remaining)
        remaining -= comb(n, k)
        for a in range(k + 1):
            for b in range(k - a + 1):
                for c in range(k - a - b + 1):
                    t = a, b, c, k - a - b - c
                    bucket = min(x + y for x, y in zip(fixed, t, strict=True))
                    out[bucket] += prod(comb((n + 3 - r) // 4, x) for r, x in enumerate(t))
        fixed[n % 4] += 1
    assert sum(out) == size
    return out


@cache
def _chord(q, donors):
    taps = 31 * donors
    squares = [
        ceil(10**9 * _moment(u, Fraction(q, 128), taps)**2) for u in range(taps + 1)
    ]
    squares[0] *= next(i for i in range(1, 1 + (1 << ceil(q / 32))) if i**32 >= 2**q)
    last = 15 * donors
    a = [_pair_cost(k, squares, taps) for k in range(last + 1)]
    assert a[0] <= a[-1]
    assert all(last * x <= (last - k) * a[0] + k * a[-1] for k, x in enumerate(a))
    return ceil(10**7 * (a[0] + 3 * a[-1]) / 4)


def _cost(counts, q, donors, cells, bits):
    degree = 224 * cells
    left = 1001**124 * _chord(q, donors)**degree
    right = 1000**124 * 10**(7 * degree)
    exponent = left.bit_length() - right.bit_length()
    exponent += int(left >= right << exponent)
    assert right << (exponent - 1) <= left < right << exponent

    def clears(cut):
        assert 64 * exponent < q * cut
        bound = Fraction()
        for i, freq in enumerate(counts):
            tail = sum(counts[i:])
            pairs = tail**2 - (tail - freq)**2
            z = bits - 196 + Fraction(64 * exponent - q * cut, 128 * (62 - i))
            base = z.numerator // z.denominator
            bound += pairs * Fraction(2)**base * (1 + z - base)
        return bound < 1

    lo, hi = 64 * exponent // q + 1, 9000
    assert not clears(lo) and clears(hi)
    while lo + 1 < hi:
        mid = (lo + hi) // 2
        if clears(mid):
            hi = mid
        else:
            lo = mid
    return hi, q


def _check():
    for stop in range(1, 1 << 12):
        if stop.bit_count() == 5:
            mask = [x for x in range(stop + 1) if x.bit_count() == 5]
            expected = [0, 0]
            for x in mask:
                expected[min((x & (273 << r)).bit_count() for r in range(4))] += 1
            assert expected == _counts(12, 5, len(mask))

    counts = _counts(128, 31, 1 << 98)
    print("minimum per residue", counts)
    best = [
        min(_cost(counts, i, d, n, b) for i in range(q - 4, q + 4))
        for d, n, b, q in ((1, 128, 181, 202), (1, 8, 181, 208), (1, 2, 178, 211), (2, 128, 174, 413))
    ]
    print("cut and rate numerator", best)
    assert best == [(6875, 201), (6618, 208), (6400, 212), (3180, 413)]
    assert 58302 - 2 * (22186 + max(6400, 2 * 3180)) == 1130


if __name__ == "__main__":
    _check()
