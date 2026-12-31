import sys
from collections import Counter
from functools import cache
from math import comb
from pathlib import Path

import numpy as np

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from dense import PREFIX
from direct_baseline import SCALE, _read_prices
from certificate import CYL
from low_ceiling import _convex
from shared import _digest
from six.dense import _middle_pair

assert __debug__
_UNIT = 10**8
_TABLE = _convex(_read_prices())[1]
_CHOICES = np.arange(32)
_LIMIT = 75
_DELTAS = np.arange(-_LIMIT, _LIMIT + 1)


@cache
def _piece(n, k, free, fixed):
    counts = [Counter({0: 1})] + [Counter() for _ in range(k)]
    for v in free:
        for j in reversed(range(k)):
            for value, weight in counts[j].items():
                counts[j+1][value-v] += weight
                counts[j+1][value+v] += weight
    total = Counter()
    for j, part in enumerate(counts):
        factor = comb(n-len(free), k-j) << (31-j-len(fixed))
        if factor:
            for value, weight in part.items():
                total[value] += weight * factor
    for v in fixed:
        minus = Counter({y-v: count for y, count in total.items()})
        plus = Counter({y+v: count for y, count in total.items()})
        total = minus + plus
    assert sum(total.values()) == comb(n, k) << 31
    return total


@cache
def _row(coords):
    result = []
    for i in range(128):
        coeff = [((i-j) % 128, v) for j, v in coords]
        total = Counter()
        for n, k, f, _ in CYL[:6]:
            free = tuple(sorted(v for t, v in coeff if t < n))
            fixed = tuple(sorted(v for t, v in coeff if t in f))
            total.update(_piece(n, k, free, fixed))
        radius = max(total)
        result.append(np.array([total[y]*_UNIT // 2**129 for y in range(-radius, radius+1)],
                               dtype=np.int64))
    return result


@cache
def _residual(rows):
    values = [np.array([_UNIT], dtype=np.int64)] * 128
    for coords in rows:
        values = [np.convolve(a, b) // _UNIT for a, b in zip(values, _row(coords), strict=True)]
    table = np.zeros((128, len(_DELTAS)), dtype=np.int64)
    for i, counts in enumerate(values):
        radius = len(counts)//2
        assert radius <= _LIMIT and 0 <= counts.sum() <= _UNIT
        table[i, _LIMIT-radius:_LIMIT+radius+1] = counts
    return table


@cache
def _intervals(shift):
    dist = []
    for i in range(128):
        lo, hi = sorted((i, (i - shift) % 128))
        counts = [0]*32
        for n, k, f, _ in CYL:
            width = max(0, min(hi+1, n) - lo - 1)
            inside = sum(lo < t <= hi for t in f)
            for t in range(min(width, k)+1):
                counts[inside+t] += comb(width, t) * comb(n-width, k-t)
        assert sum(counts) == 2**98
        dist.append(counts)
    return np.array(dist, dtype=object)


def _middle(base, delta):
    return ((base*(2*_CHOICES-31) + 136 + delta)//16 % 16 - 8)**2


@cache
def _small(d, a, b, shift):
    squares = np.arange(9)**2
    result = np.zeros((128, 9), dtype=object)
    for du in ((-1, 0) if a else (0,)):
        for dv in ((-1, 0) if b else (0,)):
            totals = np.add.outer(_middle(a, du), _middle(b, dv))
            price = _TABLE[d + 224*(2 + totals[:, :, None] + 2*squares)].reshape(1024, 9)
            joint = np.stack([_middle_pair(h) for h in range(32)]).reshape(32, 1024)
            exact = _intervals(shift) @ (joint @ price.astype(object))
            result = np.maximum(result, (exact + 2**129 - 1) // 2**129)
    return result


@cache
def _exception(d):
    weights = np.array([comb(31, i) for i in range(32)], dtype=object)
    largest = max(int(max(_TABLE[d + 224*(130 + 2*_middle(b, _DELTAS[:, None]))] @ weights))
                  for b in (-8, 0))
    return (largest + 2**31 - 1) // 2**31


def _price(x, offsets, shifts):
    total = extra = 0
    weights = np.tile([1, 2, 2, 2], 32).astype(object)
    for j, d in enumerate(map(int, offsets)):
        rows = sorted(range(6), key=lambda r: (512*r+j) % 3)[:4]
        cells = [(512*r+j)//3 for r in rows]
        base = [int(x[25, cell, 0]) for cell in cells]
        low = _small(d, base[2], base[3], (shifts[rows[3]] - shifts[rows[2]]) % 128)
        low = np.roll(low, shifts[rows[2]], axis=0)
        for z, (r, c, b) in enumerate(zip(rows, cells, base, strict=True)):
            coords = tuple(tuple((int(i), abs(int(row[i]))) for i in np.flatnonzero(row))
                           for t, row in enumerate(x[:, c]) if t != 25 and row.any())
            prob = np.roll(_residual(coords), shifts[r], axis=0)
            if z < 2:
                digits = abs((_DELTAS + b + 8) % 16 - 8)
                upper = (low[:, digits] * prob).sum(axis=1)
                total += int(weights @ (upper + (_UNIT - prob.sum(axis=1))*low[:, 8]))
            else:
                bad = _UNIT - prob[:, abs(_DELTAS) < (16 if b else 8)].sum(axis=1)
                extra += int(weights @ bad) * _exception(d)
    mass = 512 * 224 * _UNIT
    return total, 2*extra, 2*mass*SCALE


def _dense(root, shifts):
    assert all(s % 4 == 0 for s in shifts) and len(shifts) == 6
    assert _digest(root / "prefix.i8") == PREFIX
    assert _digest(root / "third.i8") == "21d48898cf34029a0847c14bd13d54dcba0d71fa04d18e3a116c22a913ca13ed"
    x = np.fromfile(root / "prefix.i8", np.int8).reshape(30, 1024, 128).astype(np.int32)
    third = np.fromfile(root / "third.i8", np.int8).reshape(5904, 128).astype(np.int32)
    energy = (third**2).sum(axis=1)
    offsets = [sum(energy[3072+j::512]) for j in range(512)]
    assert np.all(x[25] == x[25, :, :1]) and set(x[25, :, 0]) == {-8, 0}
    other = np.delete(x, 25, axis=0)
    assert np.sort(abs(other), axis=2)[:, :, -31:].sum(axis=(0, 2)).max() <= _LIMIT
    assert _LIMIT + 31*8 < 376
    core, extra, denominator = _price(x, offsets, shifts)
    upper = core + extra + denominator//SCALE
    print(shifts, core, extra, denominator, "upper in billionths", (upper*SCALE-1)//denominator + 1)
    return upper, denominator


if __name__ == "__main__":
    root = Path(sys.argv[1]) / "1"
    for shifts, ceiling in (
        ([0]*6, 1106339955),
        ([20*r for r in range(6)], 952031832),
        ([0, 20, 40, 64, 84, 104], 951041606),
        ([0, 0, 0, 64, 64, 64], 951041596),
    ):
        n, den = _dense(root, shifts)
        assert (ceiling-1)*den < SCALE*n <= ceiling*den
