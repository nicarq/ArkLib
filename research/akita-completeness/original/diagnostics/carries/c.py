import sys
from fractions import Fraction
from itertools import product
from math import isqrt
from pathlib import Path
from random import Random

import numpy as np

_parent = Path(__file__).resolve().parent.parent
sys.path[:0] = [str(_parent / "breadth"), str(_parent)]
from dense import PREFIX, fixture
from joint_gate import _moments, _Q
from physical import later, unrank
from residual_tape import _PREFIX
from shared import _digest
from shift_budget import BAND, _prices
from stock import _witness

assert __debug__


def _masks(h):
    if h:
        return np.array(fixture()[1].split()[-30 * 128:], dtype=int).reshape(30, 128)
    rng = Random(2753)
    for _ in range(1024):
        rng.getrandbits(128)
    return np.array([later(rng.getrandbits(129)) for _ in range(140)][-30:])


def _energy(raw):
    assert -2184 <= raw.min() and raw.max() <= 1911
    low = (raw + 8) % 16 - 8
    mid = (raw + 136) // 16 % 16 - 8
    high = (raw + 136) // 256
    assert np.array_equal(raw, low + 16 * mid + 256 * high)
    weights = np.array([1, 2, 2, 2] * 32)
    return np.stack([a**2 @ weights for a in (low, mid, high)], axis=1)


def _scatter(cells):
    return np.stack([np.roll(cells[:, d].reshape(2, 512).sum(axis=0)[np.arange(512) * 171 % 512], d)
                     for d in range(3)])


def _price(energies):
    indices = (energies + 49) // 50
    return sum(_prices(j >= 80)[int(i)] for j, i in enumerate(indices))


def _replay(root, h):
    x3 = _witness(root, h)
    assert _digest(root / "prefix.i8") == (_PREFIX, PREFIX)[h]
    x = np.fromfile(root / "prefix.i8", np.int8).reshape(30, 1024, 128)
    m = _masks(h)
    parts = np.zeros_like(x, dtype=np.int16)
    for r, k in zip(*np.nonzero(m), strict=True):
        v = int(m[r, k])
        parts[r, :, k:] += v * x[r, :, :128-k]
        parts[r, :, :k] -= v * x[r, :, 128-k:]
    raw = parts.sum(axis=0)
    suffix = (x3[6:]**2).sum(axis=(0, 2))
    base = _energy(raw)
    assert np.array_equal(base.ravel(), (x3[:6]**2).sum(axis=2).ravel())
    assert np.array_equal(_scatter(base).sum(axis=0), (x3[:6]**2).sum(axis=(0, 2)))
    prices = []
    for r in [-1, *range(30)]:
        cells = _energy(raw if r == -1 else raw - 2 * parts[r])
        low, mid, high = _scatter(cells)
        price = _price(low + mid + high + suffix)
        prices.append(price)
        if r in (-1, 25):
            print(h, r, low.sum(), mid.sum(), high.sum(), suffix.sum(), price,
                  _price(low + suffix), _price(mid + suffix), _price(low + mid + suffix))
    print(h, "reversals", min(prices[1:]), max(prices[1:]))
    if h:
        assert min(prices) == prices[26] > 7 * BAND
        assert np.all((x3.ravel()[3312*128:5712*128].reshape(-1, 128)**2).sum(axis=1) == 4817)
    else:
        assert 1000 * max(prices) < 145 * BAND
    return x


def _tails(width, weight, ranks, thresholds):
    last = set(unrank(width, weight, ranks - 1))
    total = ranks << weight
    bits = total.bit_length()
    masks = [(1 << (bits * t)) - 1 for t in thresholds]
    above = [total] * len(masks)
    for start in range(1, 9):
        states = {(0, start, False): 1}
        for i in reversed(range(width)):
            following = {}
            for (k, u, smaller), poly in states.items():
                distance = max(0, min(u % 16 - 1, 16 - u % 16))
                cost = (1 + (i % 4 != 0)) * distance**2
                value = (poly << (bits * cost)) & masks[-1]
                if not value:
                    continue
                if k + i >= weight:
                    key = (k, u, smaller or i in last)
                    following[key] = following.get(key, 0) + value
                if k < weight and (smaller or i in last):
                    for sign in (-1, 1):
                        key = (k + 1, (u + sign) % 32, smaller)
                        following[key] = following.get(key, 0) + value
            states = following
        for smaller in (False, True):
            poly = states.get((weight, (1 - start) % 32, smaller), 0)
            for i, mask in enumerate(masks):
                above[i] -= 2 * ((poly & mask) % ((1 << bits) - 1))
    return above


def _check_counts():
    for n, k, ranks in [(5, 1, 4), (7, 3, 32), (9, 5, 119)]:
        scores = []
        for rank in range(ranks):
            taps = unrank(n, k, rank)
            for signs in product((-1, 1), repeat=k):
                total = 0
                for i in range(n):
                    raw = 8 * sum(s if j > i else -s for j, s in zip(taps, signs, strict=True))
                    square = min(((y + 136) // 16 % 16 - 8)**2 for y in (raw, -raw))
                    total += (1 + (i % 4 != 0)) * square
                scores.append(total)
        levels = range(1, max(scores) + 2)
        assert _tails(n, k, ranks, levels) == [sum(s >= t for s in scores) for t in levels]


def _failure(x, threshold):
    magnitude = np.abs(x)
    peak = np.sort(magnitude, axis=2)[:, :, -31:].sum(axis=2)
    assert peak.sum(axis=0).max() == 323
    use = (x[25] == -8).all(axis=1)
    bound = peak.sum(axis=0) - peak[25]
    assert use.sum() == 882 and (use & (bound == 0)).sum() == 601
    mass = magnitude.sum(axis=(0, 2)) - magnitude[25].sum(axis=1)
    low = (np.maximum(1792 - 62 * mass, 0)**2 + 223) // 224
    mid = np.array([threshold + d - isqrt(4 * threshold * d) if d < threshold else 0
                    for d in 224 * (bound // 16)**2])
    cells = np.stack([low, mid, np.zeros_like(low)], axis=1)
    floor = _scatter(use[:, None] * cells).sum(axis=0)
    n = [5 - int(80 <= j < 240) for j in range(512)]
    fixed = _price(floor + 4817 * np.array(n))
    assert fixed > BAND
    moments = [_moments(n[j], j >= 80, int(r), 0) for j, r in enumerate(floor)]
    mean, variance, fourth = map(sum, zip(*moments, strict=True))
    fourth += 3 * (variance**2 - sum(v**2 for _, v, _ in moments))
    assert mean > BAND * _Q
    risk = Fraction(2**32, 4294967197)**38400 * Fraction(fourth, (mean - BAND * _Q)**4)
    print(threshold, "fixed", fixed, "grid mean", float(Fraction(mean, _Q)), "risk", float(risk))
    return risk


if __name__ == "__main__":
    root = Path(sys.argv[1])
    _replay(root / "0", 0)
    dense = _replay(root / "1", 1)
    _check_counts()
    levels = [3575, 3650]
    first, second = _tails(128, 31, 2**98, levels)
    print("word counts", first, second)
    a, b = [_failure(dense, level) for level in levels]
    assert a < Fraction(97, 1000) and b < Fraction(52, 10000)
    lower = ((first - second) * (1 - a) + second * (1 - b)) / 2**129
    print("joint lower", float(lower))
    assert lower > Fraction(51, 1000)
