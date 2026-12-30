from collections import Counter
from fractions import Fraction as F
from functools import cache
from pathlib import Path
from random import Random
from tempfile import TemporaryDirectory

import band_rows
import joint_gate
from joint_load import _raw
from mask_middle import _T, _energy, _fee, _planes
from polynomial import Q
from shift_budget import _grid, _prices
from window_gram import _observe
from window_support import _anchored, _anchors

assert __debug__
_UNIT = 10**9
_C = 975 * 10**6


@cache
def _bins(n, d, phase):
    assert 0 <= d <= 96 * n
    width, count = _grid(n, d)
    assert width == 128 * d
    bands = Counter()
    for x, c in enumerate(count):
        if c:
            j = (x + phase + 49) // 50
            k = (x + phase + width + 49) // 50
            bands[j, k] += c
    assert sum(bands.values()) == 1 << (4 * (128 * n - d))
    return tuple((j, k, c) for (j, k), c in bands.items())


def _upperlog(num, den):
    p = num**16
    e = (p - 1).bit_length()
    return e - 16 * den


@cache
def _column(n, d, op, small, r, u, v):
    prices = _prices(small)
    assert min(op, r, u, v) >= 0
    off, phase = divmod(op, 50)

    def diff(x):
        def cost(y):
            return prices[min(off + x + y, len(prices) - 1)] - _C

        return u * cost(r) - v * cost(583)

    bins = _bins(n, d, phase)
    scores = [diff(i) for i in range(bins[-1][1] + 1)]
    parts = []
    for j, k, c in bins:
        q, a = divmod(max(scores[j : k + 1]), _UNIT)
        parts.append((q, c * (_UNIT + a)))
    low = min(q for q, c in parts)
    top = sum(c << (q - low) for q, c in parts)
    return _upperlog((top + _UNIT - 1) // _UNIT, 4 * (128 * n - d) - low)


def _profile(o, r, d, u, v):
    assert len(o) == len(r) == 512
    return sum(
        _column(5 - int(80 <= j < 240), d, f, j >= 80, t, u, v)
        for j, (f, t) in enumerate(zip(o, r, strict=True))
    )


def _marginal():
    small = [j >= 80 for j in range(512)]
    n = [5 - int(80 <= j < 240) for j in range(512)]
    o = [(5200 if j < 240 else 0) + 224 * (80 <= j < 272) for j in range(512)]
    r = [590 if j % 4 == 0 else 572 for j in range(512)]
    p = q = F(1)
    for a in (4, 5):
        _, counts = _grid(a, 0)
        loss = F(128 * a * (2**32 - Q), 2**32)
        p1 = F(sum(counts[4816 * a + 300 :]), 16 ** (128 * a)) ** 8 - loss
        q1 = F(sum(counts[: 4816 * a - 199]), 16 ** (128 * a)) ** 8 - loss
        assert min(p1, q1) > 0
        p *= p1
        q *= q1
    assert min(p, q) > F(1, 2**24)

    def val(j, adjust, y):
        return _prices(small[j])[(o[j] + 4816 * n[j] + adjust + 49) // 50 + y]

    direct = sum(val(j, 300, r[j]) for j in range(512))
    base = sum(val(j, -200, 583) for j in range(512))
    graph = 0
    for t in range(1168):
        y = min(t, 1167 - t)
        graph = max(
            graph,
            sum(val(j, -200, y) for j in range(512))
            + max(val(j, -200, t) - val(j, -200, y) for j in range(512)),
        )

    assert direct == 503251081900 > _T >= graph == 487485933677 >= base == 487471986672
    print(
        "two repeated tiles, both separate probabilities exceed 2^-24",
        direct,
        base,
        graph,
        flush=True,
    )
    for d, expected in ((0, -196820), (5, -177624), (6, -173808), (7, -170092)):
        score = _profile(o, r, d, 1024, 1038)
        assert score == expected
        assert (score <= -168 * 64 * 16) == (d <= 6)
        print("tile deficit", d, "sixteenths", score, flush=True)
        _grid.cache_clear()


def _dense(work):
    x = joint_gate._layout(work)
    e = band_rows._response(work)

    anchors, _, _ = _anchors(x)
    rng = Random(69)
    w = _observe(list(_raw(x, [rng.getrandbits(129) for _ in range(30)])))
    y = _anchored(w, anchors)
    r = [0] * 512
    for t, z in enumerate(y):
        for b, plane in enumerate(_planes(z)):
            r[(3 * t + b) % 512] += _energy(plane)
    o = [224 * (80 <= j < 272) + sum(e[j + 3072 : 3312 : 512]) for j in range(512)]
    h = sum(r[i] + r[j] >= 58302 for i in range(512) for j in range(512) if i != j)

    assert h == 116544 and max(r) == 33606
    g = [(a + 4817 * (5 - int(80 <= j < 240)) + 49) // 50 for j, a in enumerate(o)]
    direct = sum(_fee([0] * 512, g, j, v) for j, v in enumerate(r))
    base = sum(_prices(j >= 80)[a + 583] for j, a in enumerate(g))
    assert direct < _T
    print("fixed images, proposal 69", h, direct, base, flush=True)
    for d, expected in ((0, -5542), (2, -3818), (4, -2006)):
        score = _profile(o, [(v + 49) // 50 for v in r], d, 8, 0)
        assert score == expected
        assert (score <= -168 * 16) == (d <= 2)
        print("one group, deficit per tile", d, "sixteenths", score, flush=True)
        _grid.cache_clear()


if __name__ == "__main__":
    assert _C * 512 == _T and _UNIT == 10**9
    assert Q == 2**32 - 99 and 1000 * 2 ** (32 * 38400) < 1001 * Q**38400
    assert 512 * 511 * 1001 < 1000 * 2**18
    _marginal()
    with TemporaryDirectory() as folder:
        _dense(Path(folder))
