import os
from collections import Counter
from fractions import Fraction as F
from functools import cache
from itertools import combinations, product
from math import comb
from pathlib import Path
from subprocess import run
from tempfile import TemporaryDirectory

import affine_profile
import band_rows
import dense
import physical
from polynomial import Q
from shared import _digest, _read
from shift_budget import BAND, _grid, _prices

assert __debug__

_Z = 5098
_T = BAND * 39 // 40
_FLOOR = 500000000000
_Q = 16**640
_RHO = F(2**32, Q) ** 38400


def _distribution(work, width, taps, supports, threshold):
    last = physical.unrank(width, taps, supports - 1)
    assert sum(comb(t, i + 1) for i, t in enumerate(last)) == supports - 1
    data = [width, taps, threshold, *(int(j in last) for j in range(width))]
    result = run(
        [work / "count"],
        input=" ".join(map(str, data)),
        check=True,
        text=True,
        capture_output=True,
    )
    bins = list(map(int, result.stdout.split()))
    assert len(bins) == 16 and all(n >= 0 for n in bins)
    return bins


def _reduced(work):
    checks = 0
    for width, taps, size in ((5, 1, 4), (7, 3, 32), (9, 5, 119)):
        order = sorted(combinations(range(width), taps), key=lambda s: s[::-1])
        scores = []
        for support in order[:size]:
            for signs in product((-1, 1), repeat=taps):
                m = [0] * width
                for j, v in zip(support, signs, strict=True):
                    m[j] = v
                total = sum(m)
                energy = 0
                for i in range(width):
                    y = 8 * (total - 2 * sum(m[: i + 1]))
                    a = ((y + 8) // 16 + 8) % 16 - 8
                    energy += (1 + (i % 4 != 0)) * a * a
                scores.append(((1 - total) // 2 % 16, energy))
        for threshold in (1, 7, 17, 32, 53, 91, 200):
            expected = Counter(r for r, energy in scores if energy < threshold)
            assert _distribution(work, width, taps, size, threshold) == [
                expected[i] for i in range(16)
            ]
            checks += len(scores)
    print("reduced checks", checks, flush=True)


def _mask(work):
    run(
        [
            os.environ.get("CXX", "c++"),
            "-std=c++17",
            "-O3",
            "-Wall",
            "-Wextra",
            "-Werror",
            Path(__file__).with_suffix(".cpp"),
            "-o",
            work / "count",
        ],
        check=True,
    )
    _reduced(work)
    above = 2**129 - sum(_distribution(work, 128, 31, 2**98, _Z))
    assert above == 22598407818996265837015474323098713558
    print("mask words", above, flush=True)
    return F(above, 2**129)


def _layout(work):
    physical.build(physical.HERE.parent, work, Path(dense.__file__).with_suffix(".cpp"))
    setup, request = dense.fixture()
    old = dense.replay(work, setup, request)
    cert = dense.directions(work)
    digits = [
        5 if ((i % 4 == 0 and i // 4 < 17) or (i % 4 != 0 and i < 80)) else 4
        for i in range(128)
    ]
    assert sum(v * v for v in dense.pack(digits)) == 4817
    target = [v * sum(16**j for j in range(8)) for v in digits] * 300
    assert max(target) < Q // 2
    delta = dense.lift(cert, old, target)
    for t, z in delta.items():
        for j, y in enumerate(z):
            setup[128 * t + j] = (setup[128 * t + j] + y) % Q
    assert dense.replay(work, setup, request).tolist() == target
    assert (
        _digest(work / "third.i8")
        == "21d48898cf34029a0847c14bd13d54dcba0d71fa04d18e3a116c22a913ca13ed"
    )
    e = band_rows._response(work)
    assert e[3312:5712] == [4817] * 2400
    js = range(512)
    b = [(224 * (80 <= j < 272) + sum(e[3072 + j : 5712 : 512]) + 49) // 50 for j in js]
    assert band_rows._bounds("fixed", b, [sum(e[j:3072:512]) for j in js]) == (
        4911481156395,
        245708,
        232398,
        232398,
    )
    return _read(work / "prefix.i8", "b")


def _columns(x):
    clean = []
    peak = 0
    residues = [set() for _ in range(30)]
    for j in range(1024):
        cells = [x[k : k + 128] for k in range(128 * j, len(x), 128 * 1024)]
        clean.append(
            all(
                all(y == (-8 if i == 25 else 0) for y in cell)
                for i, cell in enumerate(cells)
            )
        )
        peak = max(peak, sum(sum(sorted(map(abs, y))[-31:]) for y in cells))
        for r, y in enumerate(cells):
            residues[r].update(i % 16 for i, v in enumerate(y) if v)
    assert len(clean) == 1024 and sum(clean) == 601 and peak == 323
    caps = [sum(512 * (1 + (j % 4 != 0)) for j in idx) for idx in residues]
    values = []
    profile = Counter()
    for j in range(512):
        low = sum(
            z
            for r, z in enumerate((14336, _Z))
            for i in (0, 512)
            if clean[(171 * (j - r)) % 512 + i]
        )
        n = 5 - int(80 <= j < 240)
        a = (caps[j // 8] if j < 240 else 0) + 224 * (80 <= j < 272)
        profile[n, j >= 80, (low + 49) // 50] += 1
        values.append((n, j >= 80, a, low))
    assert affine_profile._bound(0, 1, False, 1, profile) == (749958017710, 144)
    return values


def _obstruction(values):
    hits = Counter(
        sum(i != j and a + b >= 58302 for j, (_, _, _, b) in enumerate(values))
        for i, (_, _, _, a) in enumerate(values)
    )
    assert hits == {0: 186, 105: 30, 169: 127, 295: 64, 325: 105}
    floor = min(_prices(t)[1167 + 320] for t in (True, False))
    assert floor == 12910340046 and _T // floor == 38
    count = sum(n * max(0, degree - 37) for degree, n in hits.items())
    assert count == 65556
    z = (31500 + 14336 + 224 + 49) // 50
    end = sum(
        k * max(_prices(t)[z + d] for t in (True, False))
        for k, d in ((1, 1167), (511, 4))
    )
    assert end == 208339422913 < _T
    upper = sum(_prices(t)[588 + (a + 4817 * n + 49) // 50] for n, t, a, _ in values)
    lower = sum(_prices(t)[(line + 4817 * n + 49) // 50] for n, t, _, line in values)
    assert upper == 467952752352 < _T and lower == 521721700458 > BAND
    print("minimum hits", count, "fixed tests", upper, lower, flush=True)


@cache
def _image(n):
    fixed, counts = _grid(n, 0)
    assert fixed == 0 and sum(counts) == 16 ** (128 * n)
    return counts


@cache
def _moments(n, small, offset, anchor):
    counts = _image(n)
    first = -offset % 50
    bins = [sum(counts[: first + 1])] + [
        sum(counts[j : j + 50]) for j in range(first + 1, len(counts), 50)
    ]
    table = _prices(small)
    price = [table[max(0, anchor + (offset + 49) // 50 + i)] for i in range(len(bins))]
    weights = [z << (512 * (5 - n)) for z in bins]
    assert sum(weights) == _Q
    a, b, c, d = [
        sum(w * x**i for x, w in zip(price, weights, strict=True)) for i in range(1, 5)
    ]
    return (
        a,
        b * _Q - a * a,
        d * _Q**3 - 4 * a * c * _Q**2 + 6 * a * a * b * _Q - 3 * a**4,
    )


def _risk(values, missing, upper):
    groups = Counter(
        (n, t, a + 128 * missing, 588) if upper else (n, t, h - 128 * missing, 0)
        for n, t, a, h in values
    )
    moments = [(_moments(*k), count) for k, count in groups.items()]
    mean, variance, fourth = (sum(v[i] * c for v, c in moments) for i in range(3))
    fourth += 3 * variance**2 - 3 * sum(v[1] ** 2 * c for v, c in moments)
    gap = (_T * _Q - mean) if upper else (mean - _FLOOR * _Q)
    assert gap > 0
    return _RHO * F(fourth, gap**4)


def _comparison(values, mass):
    assert (40 * _FLOOR - 39 * BAND) * 16 == BAND
    for d, ceilings in ((0, (1, 5, 3)), (1, (6, 39, 5))):
        high = _risk(values, d, True)
        low = _risk(values, d, False)
        off = _RHO * sum(
            F(
                k
                * (
                    sum(_image(n)[: 16000 + 128 * d])
                    + sum(_image(n)[31501 - 128 * d :])
                ),
                16 ** (128 * n),
            )
            for k, n in ((160, 4), (352, 5))
        )
        for value, milli in zip((high, low, off), ceilings, strict=True):
            assert 0 <= value < F(milli, 1000)
        assert sum(ceilings) <= 50 and mass * F(95, 100) > F(1, 32)
        print("omitted per tile", d, "risks per thousand", ceilings, flush=True)


if __name__ == "__main__":
    with TemporaryDirectory() as folder:
        work = Path(folder)
        good = _mask(work)
        columns = _columns(_layout(work))
        _obstruction(columns)
        _comparison(columns, good)
