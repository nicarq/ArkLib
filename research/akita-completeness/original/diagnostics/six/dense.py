import sys
from collections import Counter
from functools import cache
from math import comb
from pathlib import Path
from random import Random

import numpy as np

sys.path.insert(0, str(Path(__file__).resolve().parent.parent))
from dense import PREFIX
from direct_baseline import SCALE, _read_prices
from low_ceiling import _convex
from physical import later
from shared import _digest

assert __debug__


@cache
def _middle_pair(h):
    counts = np.zeros((32, 32), dtype=object)
    for a in range(h + 1):
        for b in range(32 - h):
            counts[a + b, h - a + b] = comb(h, a) * comb(31 - h, b)
    assert counts.sum() == 1 << 31
    return counts


@cache
def _digits(coefficients, base, middle):
    mass = Counter({0: 1})
    for v in coefficients:
        plus = Counter({y + v: n for y, n in mass.items()})
        minus = Counter({y - v: n for y, n in mass.items()})
        mass = plus + minus
    counts = np.zeros((9, 32 if middle else 1), dtype=object)
    for a in range(counts.shape[1]):
        for y, n in mass.items():
            raw = y + base * (2 * a - 31)
            z = (raw + 136) // 16 if middle else raw + 8
            counts[abs(z % 16 - 8), a] += n
    return counts


_SQUARES = np.add.outer(np.arange(9) ** 2, np.arange(9) ** 2).ravel()
_CONVEX = _convex(_read_prices())[1]


@cache
def _cost(sites, h, d):
    l, r, u, v = (_digits(*site, i >= 2) for i, site in enumerate(sites))
    low = (l @ r.T).ravel()
    middle = (u @ _middle_pair(h) @ v.T).ravel()
    i, j = np.flatnonzero(low), np.flatnonzero(middle)
    energy = d + 224 * (2 + np.add.outer(_SQUARES[i], _SQUARES[j]))
    price = _CONVEX[energy].astype(object)
    bits = 31 + sum(len(c) for c, _ in sites)
    assert low.sum() * middle.sum() == 1 << bits
    return int(low[i] @ price @ middle[j]) << (930 - bits)


def _check(folder):
    assert _digest(folder / "prefix.i8") == PREFIX
    assert _digest(folder / "third.i8") == "21d48898cf34029a0847c14bd13d54dcba0d71fa04d18e3a116c22a913ca13ed"
    x = np.fromfile(folder / "prefix.i8", np.int8).reshape(30, 1024, 128).astype(np.int16)
    third = np.fromfile(folder / "third.i8", np.int8).reshape(5904, 128).astype(np.int32)
    energies = (third**2).sum(axis=1)
    assert np.all(x[25] == x[25, :, :1])
    base = x[25, :, 0].tolist()
    assert set(base) == {-8, 0}
    x[25] = 0
    assert np.sort(abs(x), axis=2)[:, :, -31:].sum(axis=(0, 2)).max() == 75
    rng = Random(69)
    row, tap = np.nonzero([later(rng.getrandbits(129)) for _ in range(30)])
    assert len(tap) == 930
    position = (np.arange(128)[:, None] - 20 * np.arange(6)) % 128
    cut = np.searchsorted(tap[row == 25], position, side="right")
    other = row != 25
    total = 0
    for j in range(512):
        d = int(energies[3072 + j::512].sum())
        sources, planes = divmod(j + np.arange(6) * 512, 3)
        shifted = np.stack([np.roll(x[:, s], 20 * t, axis=1) for t, s in enumerate(sources)])
        assert (np.count_nonzero(shifted, axis=0) <= 1).all()
        order = planes.argsort()[:4]
        index = (np.arange(128)[:, None] - tap[other]) % 128
        groups = abs(shifted[order[:, None], row[other], index[:, None, :]])
        for i, group in enumerate(groups):
            sites = tuple((bytes(np.sort(g[g > 0]).astype(np.uint8)), base[sources[t]])
                          for g, t in zip(group, order, strict=True))
            h = int(abs(cut[i, order[2]] - cut[i, order[3]]))
            total += (1 + int(i % 4 != 0)) * _cost(sites, h, d)
    denominator = (512 * 224 * SCALE) << 930
    assert 1000 * total < 889 * denominator
    return total, denominator


if __name__ == "__main__":
    numerator, denominator = _check(Path(sys.argv[1]) / "1")
    print("dense floor in ten-billionths", numerator * 10**10 // denominator)
