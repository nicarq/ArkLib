import sys
from fractions import Fraction
from math import comb, isqrt
from pathlib import Path
from struct import pack
from subprocess import run
from tempfile import TemporaryDirectory

import numpy as np

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "breadth"))
from stock import _witness
from physical import unrank

_SCALE = 1 << 100
_PERIOD = 640
_BOUND = unrank(128, 31, 2**98)


def _roots():
    s = _SCALE
    a = (s + isqrt(5 * s * s)) // 4
    for _ in range(6):
        a = isqrt(s * (s + a) // 2)
    b = isqrt(s * s - a * a)
    x, y = s, 0
    roots = []
    for _ in range(_PERIOD):
        roots.append((x, y))
        x, y = (x * a - y * b) // s, (y * a + x * b) // s
    assert abs(x - s) + abs(y) < 2**24
    return roots


def _prices(roots, thresholds):
    s = _SCALE
    m = _PERIOD
    discounts = [
        (j, s * 32**j // 33**j)
        for t in thresholds
        for j in range(t, t + m)
    ]
    values = []
    factors = []
    for k in range(m // 2 + 1):
        scale = 1 if k in (0, m // 2) else 2
        for part in (0, 1):
            total = sum(roots[-k * j % m][part] * v for j, v in discounts)
            values.append(Fraction(total * scale, m * s * s))
        for v in range(-16, 17):
            u, w = 33**abs(v), 32**abs(v)
            if v < 0:
                u, w = w, u
            for phase in (-20, -14, 0, 14, 20):
                a, b = roots[(k * v + phase) % m]
                factors.extend((a * (u * u + w * w) / (2 * s * u * w),
                                b * (u * u - w * w) / (2 * s * u * w)))
    assert sum(map(abs, values)) < Fraction(2, 10**6)
    return pack(f"{len(values)}d", *values) + pack(f"{len(factors)}d", *factors)


def _mass(roots):
    counts = [0] * 32
    for k, n in enumerate(_BOUND, 1):
        for h in range(k + 1):
            counts[h + sum(j < 64 for j in _BOUND[k:])] += (
                comb(min(n, 64), h) * comb(max(n - 64, 0), k - h)
            )
    assert sum(counts) == 2**98

    def group(phase, size):
        c = Fraction(roots[phase][0] - 2**24, _SCALE)
        left = sum(n * c**i for i, n in enumerate(counts)) / 2**98
        right = sum(n * c**(31 - i) for i, n in enumerate(counts)) / 2**98
        return (1 + left**size + right**size + c**(31 * size)) / 4

    return group(20, 2)**3 * group(14, 4)


def _envelopes(x):
    for t in range(32):
        count = sum(comb(n - t, k - t) for k, n in enumerate(_BOUND, 1) if t <= k <= n)
        assert count * 1000**t <= 2**98 * 246**t
    r = Fraction(33, 32)
    c = Fraction(246, 1000) * ((r**16 + r**-16) / 2 - 1) / 256
    energy = (x.astype(np.int64)**2).sum(axis=2)
    for rows, cap in ((range(12), 50000), (range(7, 11), 15)):
        z = c * int(energy[list(rows)].sum(axis=0).max())
        assert 0 < z < 1024 and (1 - z / 1024)**1024 * cap > 1


def _data(x):
    columns = np.unique(x.transpose(1, 0, 2), axis=0)
    cells, indices = np.unique(columns.reshape(-1, 128), axis=0, return_inverse=True)
    indices = indices.reshape(-1, 12)
    assert len(columns) == 400 and (indices[:, 7:11] == indices[0, 7]).all()
    return (pack("i", len(cells)) + cells.astype(np.int8).tobytes()
            + pack("i", len(columns)) + indices.astype(np.int32).tobytes())


if __name__ == "__main__":
    assert __debug__ and len(_BOUND) == 31 and _BOUND == sorted(set(_BOUND))
    assert sum(comb(a, i + 1) for i, a in enumerate(_BOUND)) == 2**98
    x = _witness(Path(sys.argv[1]) / "1", 1)
    _envelopes(x)
    roots = _roots()
    mass = _mass(roots)
    assert mass > Fraction(13056, 100000)
    with TemporaryDirectory() as folder:
        binary = Path(folder) / "bound"
        run(["clang++", "-O3", "-ffp-contract=off", "-Werror", "-Wall", "-Wextra",
             "-std=c++20", Path(__file__).with_suffix(".cpp"), "-o", binary], check=True)
        for thresholds, ceiling, saving in (
            ((496, 529), 6480, 65),
            ((484, 517), 10131, 29),
            ((496, 496), 10085, 29),
        ):
            payload = pack("31i", *_BOUND) + _prices(roots, thresholds) + _data(x)
            output = run([binary], input=payload, check=True, capture_output=True).stdout
            check, main, tail, maximum = map(float, output.split())
            assert abs(float(mass) - check) < 1e-10
            assert 0 < main < ceiling / 100000 and 0 < tail < .000001 and 0 < maximum < 1500
            print(thresholds, "mass, low frequencies, remainder, maximum", check, main, tail, maximum)
            assert 13056 - ceiling - 1 - 10 > 100 * saving
    assert 935**4096 * 2**397 < 1000**4096
    assert 971**4096 * 2**173 < 1000**4096
