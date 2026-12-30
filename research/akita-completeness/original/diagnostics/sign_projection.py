from fractions import Fraction
from math import factorial
from pathlib import Path
from random import Random
from tempfile import TemporaryDirectory

from band_rows import _T, _bounds, _response
from physical import later
from residual_tape import _trace
from shared import _read

assert __debug__


def _run_length(a, b):
    def hits(z):
        return min(abs((z + 8) % 16 - 8), abs((z + 136) // 16 % 16 - 8)) >= b

    for n in range(1, min(127, 760 // (2 * a)) + 1):
        if all(any(hits(y + 2 * a * k) for k in range(n + 1)) for y in range(256)):
            return n
    return 931


def _slack(x, masks, t, limits):
    counts = [[0] * 17 for _ in range(128)]
    for r, mask in enumerate(masks):
        start = (r * 1024 + t) * 128
        row = list(map(abs, x[start : start + 128]))
        for k in mask:
            for c, v in zip(counts, row[-k:] + row[:-k], strict=True):
                c[v] += 1
    for i, c in enumerate(counts):
        assert sum(c) == 930
        var = sum(n * a * a for a, n in enumerate(c))
        budget = [
            sum(max(0, c[a] - n + 1) for a, n in test.items())
            for test in limits
        ]
        yield 1 + (i % 4 != 0), var, budget


def _check(work):
    _trace(work)
    x = _read(work / "prefix.i8", "b")
    e = _response(work)
    g = [
        (224 * (80 <= j < 272) + sum(e[3072 + j : 5712 : 512]) + 49) // 50
        for j in range(512)
    ]
    rng = Random(69)
    masks = [[k for k, v in enumerate(later(rng.getrandbits(129))) if v] for _ in range(30)]
    limits = [{a: _run_length(a, b) for a in range(1, 17)} for b in (5, 6)]
    for test in limits:
        print("available runs", {a: n for a, n in test.items() if n < 931})
    maximum = 0
    depth = [930, 930]
    bounds = {k: [0] * 512 for k in (234, 235)}
    for t in range(1024):
        for weight, var, budget in _slack(x, masks, t, limits):
            maximum = max(maximum, var)
            depth = list(map(min, depth, budget))
            for k, columns in bounds.items():
                assert k < budget[0]
                value = weight * (36 if k < budget[1] else 25)
                for place in (3 * t, 3 * t + 1):
                    columns[place % 512] += value
    assert maximum == 32586 and depth == [256, 172]
    exponent = Fraction(1152**2, 2 * maximum)
    assert sum(exponent**n / factorial(n) for n in range(41)) > 2**29
    print("maximum variance, deletion thresholds", maximum, depth)
    print("minimum column energy", {k: min(v) for k, v in bounds.items()})
    assert min(bounds[234]) == 29253 and min(bounds[235]) == 29143
    price, pairs, lower, upper = _bounds("projection", g, bounds[234])
    assert price == 738313217058 > _T and pairs == 512 * 511
    assert lower == upper == 251462


if __name__ == "__main__":
    with TemporaryDirectory() as tmp:
        _check(Path(tmp))
