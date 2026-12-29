from collections import Counter
from fractions import Fraction
from functools import cache
from itertools import accumulate, product
from math import comb
from pathlib import Path
from tempfile import TemporaryDirectory

import dense
import forced
import physical
import shift_budget
import shift_replay
from polynomial import Q
from shared import _read

assert __debug__
_LIMIT = 8 * (176 + 2 * 80)
_RATES = (0, 4, 8, 12, 16, 20, 24, 28, 32, 40, 48, 64, 96, 160, 256)


def _groups():
    groups = {}
    for i in range(160, 230):
        start = 3312 + 8 * i
        groups.setdefault(start % 512, []).append(start)
    assert len(groups) == 64
    for i in range(120, 140):
        start = 3312 + 8 * i
        assert len(groups[start % 512]) == 1
        groups[start % 512].append(start)
    bands = {r: [] for r in range(16, 23)}
    layout = {}
    for j, slots in groups.items():
        raw = [(c - 3312) // 8 for c in slots if c >= 3312 + 8 * 160]
        opening = [(c - 3312) // 8 for c in slots if c < 3312 + 8 * 160]
        if opening:
            bands[raw[0] // 10].append(opening[0] % 10)
        for i in range(8):
            layout[j + i] = (
                [c + i for c in slots],
                [s // 10 for s in raw],
                len(opening) + 1,
            )
    assert all(len(b) == len(set(b)) for b in bands.values())
    assert sorted(layout) == list(range(512))
    assert Counter((len(r), n) for _, r, n in layout.values()) == {
        (2, 1): 48,
        (1, 1): 304,
        (1, 2): 160,
    }
    assert all(sum(r in rows for _, rows, _ in layout.values()) == 80 for r in bands)
    return layout


def _rank():
    assert comb(128, 31) > 2**98
    assert 2 * 32**2 < Q
    letters = range(-8, 8)
    pairs = Counter(((a + b) % 16, (b - a) % 16) for a, b in product(letters, repeat=2))
    assert len(pairs) == 128 and set(pairs.values()) == {2}
    assert all(x % 2 == y % 2 for x, y in pairs)
    projections = [
        {(a + b, d - c) for a, b, c, d in product(letters, repeat=4)},
        {(a + b, b - a) for a, b in product(letters, repeat=2)},
    ]
    assert list(map(len, projections)) == [961, 256]
    packets = Counter()
    covered = set()
    for k in range(0, 512, 16):
        for parity in range(2):
            cols = [k + parity + m + 2 * i for m in (0, 512) for i in range(8)]
            indices = [j + 1024 * r for j in cols for r in range(30)]
            first = [i for i in indices if 15808 <= i < 15808 + 65 * 128]
            covered.update(first)
            for row in range(16, 23):
                others = [i for i in first if i // 1024 != row]
                words = {(i // 16, i % 2) for i in others}
                assert len(first) - len(others) == 16 and len(others) == 8 * len(words)
                packets[len(words)] += 1
    assert len(covered) == 65 * 128 and packets == {14: 336, 15: 112}
    extra = 15 * 128 + 2 * 64
    cases = 64 * 7 * 20
    assert cases * Q**64 * 1089 ** (1024 + extra) > Q**1024
    assert (cases * Q**64 * 961 ** (1024 + extra) << 268) < Q**1024
    assert Q > 961
    print("other packets", sorted(packets.items()), "joint rank loss below 2^-268")


@cache
def _score(n):
    fixed, mass = shift_budget._grid(n, 0)
    assert fixed == 0 and len(mass) == 14336 * n + 1
    return _tail(mass)


def _tail(mass):
    total = sum(mass)
    tail = list(accumulate(reversed(mass)))[::-1]
    assert tail[0] == total
    result = [(total**6 // m**6).bit_length() - 1 for m in tail]
    assert result[0] == 0 and result == sorted(result)
    return result


@cache
def _bins(n, copies):
    score = _score(n)
    single = [score[max(0, 50 * i - 49)] for i in range((len(score) + 48) // 50 + 1)]
    if copies == 1:
        return single
    assert n == 1 and copies == 2
    merged = [2 * max(single)] * (2 * len(single) - 1)
    for i, a in enumerate(single):
        for j, b in enumerate(single):
            merged[i + j] = min(merged[i + j], a + b)
    assert merged == sorted(merged)
    return merged


@cache
def _cost(n, copies, small, h):
    price = shift_budget._prices(small)
    penalties = _bins(n, copies)
    pairs = [(price[min(h + i, len(price) - 1)], g) for i, g in enumerate(penalties)]
    return [max(v - rate * 125000 * g for v, g in pairs) for rate in _RATES]


def _residual(layout, energy):
    totals = [7 * _LIMIT * rate * 125000 for rate in _RATES]
    for j, (_, rows, n) in layout.items():
        vals = _cost(n, len(rows), j >= 80, (energy[j] + 49) // 50)
        totals = [a + b for a, b in zip(totals, vals, strict=True)]
    return min(zip(totals, _RATES, strict=True))


def _controls(layout):
    rho = Fraction(1 << 32, Q)
    assert 7 * rho**2560 / 2**176 + Fraction(1, 2**268) < Fraction(1, 2**160)
    assert Fraction(1, 2**160) / Fraction(245, 100 * 2**136) < Fraction(244, 10**10)
    for n in (1, 2):
        s = _score(n)
        print("score", n, [s[e * n] for e in (0, 4816, 7200, 12000, 14336)])
    for a, b in [(1, 1), (2, 1), (1, 2)]:
        counts = Counter(
            sum(x * x for x in z[:a]) + 2 * sum(x * x for x in z[a:])
            for z in product(range(-8, 8), repeat=a + b)
        )
        assert shift_budget._counts(a, b) == [counts[i] for i in range(max(counts) + 1)]
    for n, copies in [(1, 1), (2, 1), (1, 2)]:
        b = _bins(n, copies)
        assert len(b) == copies * ((14336 * n + 49) // 50) + 1
        for i, g in enumerate(_score(n)):
            assert _bins(n, 1)[(i + 49) // 50] <= g
        if copies == 2:
            assert all(
                b[i + j] <= x + y
                for i, x in enumerate(_bins(1, 1))
                for j, y in enumerate(_bins(1, 1))
            )
    lo, hi = 0, 144100 // 50
    while hi > lo + 1:
        m = (lo + hi) // 2
        h = [50 * m - 4800 * (len(layout[j][0]) - 1) for j in range(512)]
        if _residual(layout, h)[0] <= 499200000000:
            lo = m
        else:
            hi = m
    assert (50 * lo, 50 * hi) == (48500, 48550)
    for v in (lo, hi):
        h = [50 * v - 4800 * (len(layout[j][0]) - 1) for j in range(512)]
        print("residual", v * 50, v * 50 - 4800, _residual(layout, h))


def _forced(layout):
    scores = Counter()
    for j, products in forced.columns().items():
        cells, rows, n = layout[j]
        selected = {3312 + 8 * i + j % 8 for i in products}
        assert all(c % 512 == j for c in selected)
        if len(rows) == 1:
            scores[rows[0]] += _score(n)[14336 * len(selected.intersection(cells))]
        else:
            for r, c in zip(rows, cells, strict=True):
                scores[r] += _score(1)[14336 * (c in selected)]
    assert +scores == {19: 172032, 20: 258048}
    assert scores[20] > _LIMIT
    print("forced lower bounds", sorted((+scores).items()))


def _inspect(name, layout, path):
    vector = _read(path, "b")
    assert len(vector) == 5904 * 128
    energies = [
        sum(z * z for z in vector[k : k + 128]) for k in range(0, len(vector), 128)
    ]
    scores = Counter()
    h = [0] * 512
    full = 0
    for j, (cells, rows, n) in layout.items():
        assert all(i % 512 == j for i in cells)
        vals = [energies[i] for i in cells]
        total = sum(energies[j::512])
        h[j] = total - sum(vals)
        if len(rows) == 1:
            scores[rows[0]] += _score(n)[sum(vals)]
        else:
            for r, e in zip(rows, vals, strict=True):
                scores[r] += _score(1)[e]
        prices = shift_budget._prices(j >= 80)
        full += prices[min((total + 49) // 50, len(prices) - 1)]
    print(
        name,
        "score",
        max(scores.values()),
        "direct",
        full,
        "residual",
        _residual(layout, h),
    )
    return max(scores.values())


def _replays(work, layout):
    physical.build(physical.HERE.parent, work, Path(dense.__file__).with_suffix(".cpp"))
    for name, make, run in [
        ("dense", dense.fixture, dense.replay),
        ("shift", shift_replay._fixture, shift_replay._trace),
    ]:
        tape, request = make()
        images = run(work, tape, request)
        path = work / "third.i8"
        _inspect(name, layout, path)
        cert = dense.directions(work)
        if name == "dense":
            target = images.tolist()
            for products in forced.columns().values():
                for i in products:
                    target[i * 128 : (i + 1) * 128] = [forced.choices()[0]] * 128
        else:
            target = shift_replay._targets(
                shift_replay._check(shift_replay._candidates(work, request))
            )
        for s, z in dense.lift(cert, images, target).items():
            for j, v in enumerate(z):
                tape[128 * s + j] = (tape[128 * s + j] + v) % Q
        assert run(work, tape, request).tolist() == target
        assert _inspect(name + "-lift", layout, path) > _LIMIT

    physical.run(physical.HERE.parent, work, 0)
    assert _inspect("block-315", layout, work / "x3.i8") <= _LIMIT


if __name__ == "__main__":
    _rank()
    layout = _groups()
    _controls(layout)
    _forced(layout)
    with TemporaryDirectory() as folder:
        _replays(Path(folder), layout)
