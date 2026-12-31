import sys
from fractions import Fraction as Q
from math import comb
from pathlib import Path

import numpy as np

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from direct_baseline import P, SCALE, _read_prices, cos_range, exp_up
from low_ceiling import _convex
from residual_tape import _PREFIX, _THIRD
from shared import _digest

assert __debug__


def _forms(grid):
    columns = np.arange(512)
    forms = []
    for digit, half in ((0, 0), (0, 3), (1, 0), (1, 3)):
        row = (columns - digit) % 3 + half
        cell, plane = divmod(512 * row + columns, 3)
        assert np.all(plane == digit)
        index = np.arange(128) - 20 * row[:, None]
        taps = grid[:, cell[:, None], index % 128] * np.where(index < 0, -1, 1)
        forms.append(taps.transpose(1, 0, 2).reshape(512, 3840))
    return forms


def _parities(forms):
    for bits in range(1, 16):
        z = sum(form for i, form in enumerate(forms) if bits >> i & 1)
        odds = (z.reshape(512, 30, 128) % 2).sum(axis=2)
        assert ((odds >= 4) & (odds <= 124)).sum(axis=1).min() >= 27
    assert 3 * 2 * 29 * 93 >= 126 * 125
    assert 10 * cos_range(32, 256)[0] >= 7 * P
    assert Q(3, 25) + Q(22, 25) * (Q(4, 9) + Q(5, 9) * Q(3, 20)) < Q(3, 5)


def _paired_distances(forms):
    columns = np.stack(forms, axis=1)
    positions = np.arange(3840)
    for target in range(4):
        frequencies = 16 * np.arange(1, 5) if target < 2 else np.arange(5, 65)
        squares = ((np.arange(33)[:, None] * frequencies + 64) % 128 - 64)**2
        for column in columns:
            others = np.delete(column, target, axis=0)
            low_count = 1 if target < 2 else 2
            others[:low_count] %= 8
            keys = np.array([1, 33, 33**2]) @ (others + 16)
            order = np.argsort(keys, kind="stable")
            starts = np.r_[True, np.diff(keys[order]) != 0]
            offsets = positions - np.maximum.accumulate(positions * starts)
            pairs = np.diff(column[target, order])[offsets[1:] % 2 == 1]
            counts = np.bincount(abs(pairs), minlength=33)
            assert (counts @ squares).min() >= 1190000


def _middle_box(left, right):
    for i, j in np.ndindex(9, 9):
        a, b = i - 4, j - 4
        squares = ((a * left + b * right + 64) % 128 - 64)**2
        if max(abs(a), abs(b)) >= 2:
            assert squares.sum(axis=1).min() >= (400000 if abs(a) + abs(b) == 2 else 500000)
        elif a or b:
            rows = np.sort(squares.reshape(512, 30, 128), axis=2)
            assert rows[:, :, :126].sum(axis=2).max() <= 14000
            assert rows[:, :, :126].sum(axis=(1, 2)).min() >= (181000 if a and b else 92000)


def _relative_error():
    assert comb(128, 31)**30 < 409000 * 2**(98 * 30)
    assert 25 * comb(126, 31) > 22 * 2**98
    for radius, divisor in ((32, 3500), (64, 4096)):
        for v in range(radius + 1):
            assert divisor * (P - cos_range(v, 256)[1]) >= v*v * P
    assert all(14000 * (P - cos_range(d, 512)[1]) >= d*d * P for d in range(65))
    assert 31 * 14000 <= 126 * 3500
    assert (3*P + 22*exp_up(Q(-1))) * exp_up(Q(4, 5)) < 25 * P**2
    error = 135 * Q(3, 5)**27
    for count, energy, divisor in ((2**24, 1190000, 7000), (64, 400000, 3500), (68 * 16, 500000, 4096)):
        error += count * 409000 * Q(exp_up(-Q(31 * energy, 128 * divisor)), P)
    for energy in (92000, 181000):
        error += 4 * Q(exp_up(-Q(4 * 31 * energy, 5 * 126 * 3500)), P)
    assert error < Q(1, 40)
    return error


def _comparison(root):
    prefix, third = root / "prefix.i8", root / "third.i8"
    assert _digest(prefix) == _PREFIX and _digest(third) == _THIRD
    grid = np.fromfile(prefix, np.int8).reshape(30, 1024, 128).astype(np.int32)
    assert abs(grid).max() <= 16
    forms = _forms(grid)
    _parities(forms)
    _paired_distances(forms)
    _middle_box(*forms[2:])
    _relative_error()
    cells = np.fromfile(third, np.int8).reshape(5904, 128).astype(np.int64)
    energy = (cells[3072:]**2).sum(axis=1)
    offsets = np.array([energy[j::512].sum() for j in range(512)])
    assert offsets.max() == 31104
    single = np.bincount(np.arange(-8, 8)**2)
    pair = np.convolve(single, single)
    counts = np.convolve(pair, pair)
    prices = _convex(_read_prices())[1][offsets[:, None] + 224 * np.arange(257)]
    assert counts.sum() == 16**4 and prices.min() >= 0
    assert int(prices.max()) * 512 * 16**4 < 2**63
    total = int((prices @ counts).sum())
    return Q(41 * total, 40 * 512 * 16**4 * SCALE)


if __name__ == "__main__":
    print("Four-digit upper price", _comparison(Path(sys.argv[1])))
