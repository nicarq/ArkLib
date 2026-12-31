from collections import Counter
from fractions import Fraction as F
from functools import cache
from itertools import accumulate
from math import ceil
from pathlib import Path

assert __debug__
_Q = 2**32 - 99
_GRID = F(2**32, _Q)
_UNIT = 10**9
_ROWS = (0, 1, 2, 3, 4, 5, 10, 11)
_CUT = 6900
_FITS = {
    (0,) * 6: (
        (68, 473, 512, 458, 52, 11, 828, 44),
        (753, 575, 649, 9, 76, 89, 10, 13),
    ),
    (4000,) * 6: (
        (166, 912, 977, 865, 110, 28, 1523, 122),
        (1125, 847, 953, 22, 148, 169, 24, 32),
    ),
    (0, 8500, 17000, 12000, 3500, 12000): (
        (789, 911, 931, 894, 445, 384, 477, 66),
        (636, 561, 651, 177, 292, 305, 256, 344),
    ),
}
_STOPS = (2, 6, 10, 12, 16, 22, 26, 30)


@cache
def _majorant(count):
    path = Path(__file__).resolve().parents[2] / f"l3/direct{count}.txt"
    table = [tuple(map(int, s.split())) for s in path.read_text().splitlines()]
    assert all(e == 50 * i for i, (e, _) in enumerate(table))
    v = [y for _, y in table]
    assert v == sorted(v) and v[1820] < 512 * _UNIT
    lines = []
    for i in range(1810):
        lo, hi = max(i - 7, 0), i + 7
        slope = (v[hi + 1] - v[lo + 1]) // (hi - lo)
        lines.append((v[i + 1] - i * slope, slope))
    knots = [max(b + i * m for b, m in lines) for i in range(1811)]
    diff = [b - a for a, b in zip(knots, knots[1:])]
    assert all(knots[i] >= v[i + 1] for i in range(1810))
    assert 0 <= diff[0] and diff == sorted(diff)
    assert knots[-1] < 64 * _UNIT and max(diff) <= 50 * 4_000_000
    return [50 * knots[i] + t * m for i, m in enumerate(diff) for t in range(50)]


@cache
def _laws(size):
    counts = [1]
    for i in range(size):
        weights = Counter((1 + (i % 4 != 0)) * x * x for x in range(-8, 8))
        out = [0] * (len(counts) + max(weights))
        for cost, freq in weights.items():
            for j, mass in enumerate(counts):
                out[j + cost] += mass * freq
        counts = out
    assert sum(counts) == 16**size
    assert sum(e * v for e, v in enumerate(counts)) == (4816 * size // 128) * 16**size
    return counts


def _excess(size):
    numer = sum(v * max(0, e * (128 // size) - _CUT) for e, v in enumerate(_laws(size)))
    return _GRID**size * F(numer, 16**size)


def _tile(z, shift):
    costs, levels = _FITS[shift]
    rows = [i // 10 for i in range(300) if (30 + i) % 64 == z]
    n = sum(r in (12, 13) or 16 <= r < 29 for r in rows)
    prices = dict(zip(_ROWS, costs, strict=True))
    rebates = sorted((prices[r] for r in rows if r in prices), reverse=True)
    h = next((a for stop, a in zip(_STOPS, levels, strict=True) if z < stop), 0)
    assert n in (2, 3) and len(rebates) <= len(rows) - n
    assert (h > 0) == (z < 30)
    allowance = shift[sum(z >= stop for stop in (10, 22, 30, 42, 62))]
    return allowance, n, len(rows) - n, 10 <= z < 34, h, tuple(accumulate(rebates, initial=0))


def _bound(table, shift, fixed, other, bits, h, credits):
    total = 0
    scale = 50 * 16 * _UNIT // 1000
    for e, mass in enumerate(_laws(128)):
        base = shift + fixed * e + 14336 * other + 224 * bits
        if not h:
            value = 8 * max(
                16 * table[base - k * (14336 - _CUT)] + scale * c
                for k, c in enumerate(credits)
            )
        else:
            low = middle = rest = 0
            for k, c in enumerate(credits):
                x = base - k * (14336 - _CUT)
                u = sum(table[x + 224 * i * i] for i in range(-8, 8))
                low = max(low, scale * c + max(u, 16 * table[x + 14336] - 7 * scale * h))
                middle = max(middle, scale * c + max(u, 16 * table[x + 224] + scale * h))
                rest = max(rest, scale * c + max(u, 16 * table[x] + scale * h))
            value = low + middle + 6 * rest
        total += mass * value
    return _GRID**128 * F(total, 8 * 16 * 50 * _UNIT * 16**128)


def _check():
    tail = F(1, 250) * F(8, 64) * (9 * _excess(128) + 12 * _excess(64))
    assert tail < F(163, 10**6)
    opening = 64 * (_GRID - 1 + F(9, _Q**4))
    limits = ((4886209, 4925614), (9161168, 9235049), (9487233, 9563743))
    for shift, limit in zip(_FITS, limits, strict=True):
        table = _majorant(12 if any(shift) else 11)
        groups = Counter(_tile(z, shift) for z in range(64))
        gross = sum(n * _bound(table, *args) for args, n in groups.items()) / 64
        credit = F(4 * sum(_FITS[shift][0]), 64000)
        upper = gross - credit + tail + opening + F(64, 2**130)
        terms = gross, credit, tail, opening, upper, upper / F(992, 1000)
        bounds = tuple(ceil(v * 10**7) for v in terms)
        assert bounds[-2:] == limit
        print(shift, *bounds)


if __name__ == "__main__":
    _check()
