import sys
from fractions import Fraction as Q
from pathlib import Path
from random import Random
from subprocess import run
from tempfile import TemporaryDirectory

import numpy as np

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from direct_baseline import P, SCALE, _read_prices, exp_up
from low_ceiling import _convex
from physical import later
from residual_tape import _PREFIX, _THIRD
from shared import _digest

assert __debug__


def _distances(grid):
    rng = Random(69)
    taps = [(r, k) for r in range(30) for k, v in enumerate(later(rng.getrandbits(129))) if v]
    assert len(taps) == 930 and grid.shape == (30, 1024, 128)
    assert grid.min() >= -16 and grid.max() <= 16
    payload = grid.tobytes() + np.array(taps, np.int16).tobytes()
    with TemporaryDirectory() as folder:
        binary = Path(folder) / "fixed"
        run(["clang++", "-std=c++20", "-O3", "-Wall", "-Wextra", "-Werror",
             Path(__file__).with_suffix(".cpp"), "-o", binary], check=True)
        result = run([binary], input=payload, capture_output=True, check=True)
    rows = [tuple(map(int, line.split())) for line in result.stdout.splitlines()]
    counts, high, axis, other, lifts = zip(*rows, strict=True)
    assert sum(counts) == 512 * 128
    print("groups and residue boxes lifted", sum(counts), sum(lifts))
    return max(high), min(axis), min(other)


def _price(root):
    assert _digest(root / "prefix.i8") == _PREFIX
    assert _digest(root / "third.i8") == _THIRD
    x = np.fromfile(root / "prefix.i8", np.int8).reshape(30, 1024, 128)
    high, axis, other = _distances(x)
    assert (high, axis, other) == (32586, 21280, 40000)
    err = Q(4 * exp_up(-Q(986 * axis, 100 * 128**2)) +
            (2**20 - 5) * exp_up(-Q(986 * other, 100 * 128**2)), P)
    assert err < Q(8, 1000)**2
    cells = np.fromfile(root / "third.i8", np.int8).reshape(5904, 128).astype(np.int64)
    e = (cells[3072:]**2).sum(axis=1)
    offsets = np.array([e[j::512].sum() for j in range(512)])
    assert offsets.max() == 31104
    f = _convex(_read_prices())[1]
    s = np.arange(257)
    cost = f[offsets[:, None] + 224 * (s + 8)].astype(object)
    m = np.bincount(np.arange(-8, 8)**2, minlength=65)
    maximum = np.zeros((2, 512), dtype=object)
    for p, q in ((0, 0), (0, 1), (1, 1)):
        lows = [np.bincount(np.arange(k-8, 8, 2)**2, minlength=65) for k in (p, q)]
        hist = np.convolve(np.convolve(*lows), np.convolve(m, m))
        assert sum(hist) == 16384
        maximum = np.maximum(maximum, np.stack([cost @ hist, cost**2 @ hist]))
    avg, second = (Q(int(sum(z)), 512*16384) for z in maximum)
    assert avg <= 731000000 and second <= 1768000000**2
    positions = np.arange(31104 + 224 * 256 + 1)
    penalty = Q(1)
    for k in range(3, 9):
        jump = int(max(f[positions + 448*k*k] - f[positions + 448*(k-1)**2]))
        penalty += 2 * jump * Q(exp_up(-Q((256*k-136)**2, 2*high)), P)
    price = (avg + 1768000000 * Q(8, 1000) + penalty) / SCALE
    print("first fixed upper price", float(price))
    assert price < Q(778, 1000)
    return price


if __name__ == "__main__":
    _price(Path(sys.argv[1]) / "0")
