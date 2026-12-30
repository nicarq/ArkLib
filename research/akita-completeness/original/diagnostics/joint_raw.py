from collections import Counter, defaultdict
from functools import cache
from itertools import combinations, combinations_with_replacement, product
from pathlib import Path
from tempfile import TemporaryDirectory

import dense
import physical
import shift_replay
from shared import _read
from shift_budget import BAND, _prices

assert __debug__

_LIMIT = 39 * BAND // 40
_KNOTS = tuple(448 * (1 + j * j) for j in range(9))
_RAW = tuple(448 * max(0, 16 * j - 8) ** 2 for j in range(9))


def _encode(x):
    a = 0
    for v in x:
        a = (a << 28) + v
    return a


def _correlations(value, width):
    z = []
    for _ in range(2 * width - 1):
        a = (value + (1 << 27)) % (1 << 28) - (1 << 27)
        assert abs(a) <= 1024 * 128 * 16**2
        z.append(a)
        value = (value - a) >> 28
    assert value == 0
    return [z[width - 1]] + [z[width - 1 + j] - z[j - 1] for j in range(1, width)]


def _gram(x, rows=30, positions=1024, width=128, count=31):
    assert len(x) == rows * positions * width and min(x) >= -16 and max(x) <= 16
    values = defaultdict(int)
    active = []
    unsigned = 0
    for t in range(positions):
        hits = []
        total = 0
        for r in range(rows):
            i = (positions * r + t) * width
            y = x[i : i + width]
            if any(y):
                hits.append((r, _encode(y), _encode(reversed(y))))
                total += sum(map(abs, y))
        active.append(bool(hits))
        unsigned += 2 * count * total * total
        for (r, _, u), (s, b, _) in combinations_with_replacement(hits, 2):
            values[r, s] += u * b
    partial = full = 0
    for (r, s), value in values.items():
        v = sorted(map(abs, _correlations(value, width)), reverse=True)
        mult = (1 if r == s else 2) * 2 * count
        partial += sum(v[:count]) * mult
        full += sum(v) * mult
    assert partial <= full <= unsigned
    return active, partial, full, unsigned


def _cost(m):
    if m <= 448:
        return 0
    for i in range(8):
        if m <= _KNOTS[i + 1]:
            a = _KNOTS[i + 1] - _KNOTS[i]
            return _RAW[i] + ((m - _KNOTS[i]) * (_RAW[i + 1] - _RAW[i]) + a - 1) // a
    return _RAW[-1] + 42325 * (m - _KNOTS[-1])


@cache
def _tariff(s, g, lo):
    v = _prices(s)
    return [
        (v[min(g + (lo + i + 49) // 50, len(v) - 1)], _cost(i))
        for i in [0, *range((-lo) % 50 + 1, 57345, 50)]
    ]


def _minimum(z, low, q):
    weights = Counter(
        (i >= 80, x, c) for i, (x, c) in enumerate(zip(z, low, strict=True))
    )
    assert sum(weights.values()) == 512

    def f(u):
        return u * q + sum(
            n * max(a - u * b for a, b in _tariff(*key)) for key, n in weights.items()
        )

    a = 0
    b = 10000
    while b - a > 1:
        m = (b + a) // 2
        if f(m) <= f(m + 1):
            b = m
        else:
            a = m
    result, u = min((f(j), j) for j in [a, b])
    assert u < 10000 and (u == 0 or f(u - 1) >= result) and f(u + 1) >= result
    return result, u


def _rotation(x, k):
    return [-v for v in x[len(x) - k :]] + list(x[: len(x) - k])


def _small():
    width = 5
    choices = []
    for s in combinations(range(width), 3):
        for signs in product((-1, 1), repeat=3):
            choices.append(tuple(zip(s, signs, strict=True)))
    x = [[[-2, 3, -1, 1, 7], [4, 1, 0, -1, 1]], [[1, 1, -3, 4, -8], [-2, 0, 2, 1, 4]]]
    _, bound, full, unsigned = _gram(
        [c for a in x for b in a for c in b], 2, 2, width, 3
    )
    for r, s in product(range(2), repeat=2):
        v = sum(_encode(reversed(x[r][t])) * _encode(x[s][t]) for t in range(2))
        want = [
            sum(
                a * b
                for u, w in zip(x[r], x[s], strict=True)
                for a, b in zip(u, _rotation(w, d), strict=True)
            )
            for d in range(width)
        ]
        assert _correlations(v, width) == want
    peak = 0
    for masks in product(choices, repeat=2):
        total = 0
        for t in range(2):
            row = [0] * width
            for r, mask in enumerate(masks):
                for d, y in mask:
                    for i, w in enumerate(_rotation(x[r][t], d)):
                        row[i] += y * w
            total += sum((1 + (i % 4 != 0)) * v * v for i, v in enumerate(row))
        peak = max(peak, total)
        assert total <= bound
    assert (len(choices) ** 2, peak, bound, full, unsigned) == (
        6400,
        2105,
        3138,
        3702,
        7302,
    )
    print("small", len(choices) ** 2, peak, bound, full, unsigned)


def _digits():
    for y in range(-2184, 1912):
        k = (y + 8) // 16
        m = (k + 8) % 16 - 8
        h = ((k + 8) // 16 + 8) % 16 - 8
        assert y * y >= max(0, 16 * abs(m) - 8) ** 2 + 42325 * max(h * h - 1, 0)
    slopes = [(0, 0, 1)]
    for i in range(8):
        a = _RAW[i + 1] - _RAW[i]
        b = _KNOTS[i + 1] - _KNOTS[i]
        slopes.append((a, _RAW[i] * b - a * _KNOTS[i], b))
    slopes.append((42325, _RAW[-1] - 42325 * _KNOTS[-1], 1))
    for y in range(57345):
        assert _cost(y) == max((a * y + b + c - 1) // c for a, b, c in slopes)
    print("scalar", 4096, "column", 57345)


def _prices_for(work, name):
    x = _read(work / "prefix.i8", "b")
    x.extend([0] * (30 * 1024 * 128 - len(x)))
    y = _read(work / "third.i8", "b")
    assert len(y) == 5904 * 128
    e = [sum(k * k for k in y[j : j + 128]) for j in range(3072 * 128, 5712 * 128, 128)]
    active, h, full, unsigned = _gram(x)
    g = [(224 * (80 <= j < 272) + sum(e[j::512]) + 49) // 50 for j in range(512)]
    lo = [
        14336 * (active[171 * j % 512] + active[171 * j % 512 + 512])
        for j in range(512)
    ]
    probe = sum(_prices(j >= 80)[(29120 + lo[j] + 49) // 50 + g[j]] for j in range(512))
    assert 512 * _cost(29120) <= unsigned and probe > _LIMIT
    values = tuple(_minimum(g, lo, q) for q in (h, full, unsigned))
    print(name, h, full, unsigned, probe, values, flush=True)
    if name == "dense":
        assert (h, full, unsigned) == (12300550760, 28888378580, 57986983908)
        assert 512 * _cost(29120) <= h and probe == 1022167727995
        assert values[0] == (1560047271324, 52)
        return
    assert name == "shift"
    assert (h, full, unsigned) == (217965402, 287133470, 14690448330)
    assert probe == 975973202260
    assert values == ((130153358671, 538), (167070321429, 531), (1461513228676, 40))
    assert values[1][0] < _LIMIT < values[2][0]
    for q, z, here, nxt in (
        (h, 16200, (497799485784, 1924), (500795048818, 1933)),
        (full, 14050, (497903542072, 1564), (500710345720, 1572)),
    ):
        for step, want in enumerate((here, nxt)):
            assert _minimum([z // 50 + step] * 512, [28672] * 512, q) == want
            print("uniform", z + step * 50, want)
        assert here[0] <= _LIMIT < nxt[0]


def _replay(work):
    physical.build(physical.HERE.parent, work, Path(dense.__file__).with_suffix(".cpp"))
    dense.replay(work, *dense.fixture())
    _prices_for(work, "dense")
    shift_replay._trace(work, *shift_replay._fixture())
    _prices_for(work, "shift")


if __name__ == "__main__":
    _small()
    _digits()
    with TemporaryDirectory() as folder:
        _replay(Path(folder))
