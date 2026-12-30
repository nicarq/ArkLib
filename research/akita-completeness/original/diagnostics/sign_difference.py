from functools import cache
from itertools import product
from pathlib import Path
from random import Random
from tempfile import TemporaryDirectory

import residual_tape
from band_rows import _bounds, _response
from joint_load import _raw
from joint_masks import _GROUPS
from mask_middle import _T, _energy, _planes
from mask_middle import _measure as _prices_and_count
from offset_structure import _rank
from shared import _read
from shift_budget import _prices
from window_gram import _observe

assert __debug__
_FIELD = 257
_BOUND = 2 * 2 * 31 * 16


@cache
def _letters(d, magnitude, step):
    assert abs(d) <= _BOUND and magnitude in (4, 5) and 0 <= step <= 2
    low = magnitude if d % 16 <= 8 else -magnitude
    high = 7 - step if d >= 0 else -8 + step
    y = low - 128 + 256 * high
    z = y - d
    assert min(y, z) >= -2184 and max(y, z) <= 1911
    assert abs((z + 8) % 16 - 8) <= magnitude
    assert (y + 136) // 256 == high and (y + 136) % 256 == low + 8
    return y, z


def _cell(difference, changes):
    x = []
    y = []
    for i, d in enumerate(difference):
        mag = 4 + (i % 8 >= 4)
        a, b = _letters(d if i < 64 else -d, mag, changes.get(i, 0))
        if i >= 64:
            a, b = b, a
        x.append(a)
        y.append(b)
    return x, y


def _reduce(v, basis):
    row = [a % _FIELD for a in v]
    for j, b in basis.items():
        c = row[j]
        if c:
            row = [(a - c * t) % _FIELD for a, t in zip(row, b, strict=True)]
    return row


def _pivot(row):
    return next((i for i, x in enumerate(row) if x), None)


def _extend(pair, bases, delta):
    free = {next(i for i in range(128) if i not in b) for b in bases}
    for shifts in product(range(3), repeat=len(free)):
        proposal = _cell(delta, dict(zip(free, shifts, strict=True)))
        reduced = []
        for history, basis, v in zip(pair, bases, proposal, strict=True):
            w = [sum(c) for c in zip(*history[-3:], v, strict=True)]
            r = _reduce(w, basis)
            pos = _pivot(r)
            if pos is None:
                break
            reduced.append((pos, r))
        if len(reduced) == 2:
            for basis, (pos, r) in zip(bases, reduced, strict=True):
                scale = pow(r[pos], -1, _FIELD)
                basis[pos] = [(scale * t) % _FIELD for t in r]
            return proposal
    raise AssertionError("both window ranks must extend")


def _completion(differences):
    pair = ([], [])
    ends = {j: b + (3 if j == 64 else 0) for j, b in _GROUPS}
    total = 0
    for t, delta in enumerate(differences):
        if t - 3 in ends:
            bases = ({}, {})
            stop = ends[t - 3]
        if t >= 3 and t < stop:
            a, b = _extend(pair, bases, delta)
            total += 1
        else:
            a, b = _cell(delta, {})
        assert len(delta) == 128 and all(
            x - y == d for x, y, d in zip(a, b, delta, strict=True)
        )
        pair[0].append(a)
        pair[1].append(b)
    assert total == 1024 - 9 * 3 + 3 and len(pair[0]) == 1024
    return pair


def _measure(row):
    energy = [0] * 512
    for t, v in enumerate(row):
        l, m, h = _planes(v)
        assert 2296 <= _energy(l) <= 4592
        assert _energy(m) >= 7168 and _energy(h) >= 5488 - 112
        for k, plane in enumerate((l, m, h)):
            energy[(3 * t + k) % 512] += _energy(plane)
    assert min(energy) >= 29680
    return min(energy), max(energy)


def _control():
    for d in range(-_BOUND, _BOUND + 1):
        for m in (4, 5):
            for k in range(3):
                _letters(d, m, k)
    assert sum(_prices(j >= 80)[506 + 583] for j in range(512)) == 497230568112 < _T
    u, h, lo, hi = _bounds("floor", [506] * 512, [29680] * 512)
    assert u == 546526221536 > _T and h == 512 * 511 and lo == hi == 253440
    constant = _completion([0] * 128 for _ in range(1024))
    assert constant[0] == constant[1]
    print("zero difference", _measure(constant[0]), flush=True)


def _middle_change(x, y):
    _, a, h = _planes(x)
    _, b, k = _planes(y)
    shift = [
        16 * (-8 - min(u, v) if r + s >= 0 else 7 - max(u, v))
        for u, v, r, s in zip(a, b, h, k, strict=True)
    ]
    changed = [[c + e for c, e in zip(z, shift, strict=True)] for z in (x, y)]
    for z, w in zip((x, y), changed, strict=True):
        assert _planes(z)[::2] == _planes(w)[::2]
        if _energy(w) > _energy(z):
            return x, y
    return tuple(changed)


def _actual(work):
    residual_tape._trace(work)
    x = _read(work / "prefix.i8", "b")
    rng = Random(69)
    words = [rng.getrandbits(129) for _ in range(30)]
    other = words.copy()
    for j in (16, 17):
        other[j] = rng.getrandbits(129)
    left, right = (list(_raw(x, w)) for w in (words, other))
    diff = [
        [a - b for a, b in zip(r, s, strict=True)]
        for r, s in zip(left, right, strict=True)
    ]
    peak = max(abs(v) for row in diff for v in row)
    first, second = _completion(diff)
    assert (
        peak == 278
        and _measure(first) == (49634, 52439)
        and _measure(second) == (49408, 52688)
    )
    print("observed difference", peak, _measure(first), _measure(second), flush=True)
    e = _response(work)
    opening = [
        224 * (80 <= j < 272) + sum(e[3072 + j : 3312 : 512]) for j in range(512)
    ]
    g = [
        (224 * (80 <= j < 272) + sum(e[3072 + j : 5712 : 512]) + 49) // 50
        for j in range(512)
    ]
    alternatives = list(
        zip(
            *(_middle_change(u, v) for u, v in zip(left, right, strict=True)),
            strict=True,
        )
    )
    assert (
        sum(row == prev for row, prev in zip(alternatives[0], left, strict=True)) == 2
    )
    assert all(
        [a - b for a, b in zip(r, s, strict=True)] == d
        for r, s, d in zip(*alternatives, diff, strict=True)
    )
    original = (75208853047, 74213842521)
    expected = (
        ((547272231672, 206990, 196921, 196921), (682299407621, 112)),
        ((536541257831, 194122, 184081, 184081), (668661602433, 96)),
    )
    for i, raw in enumerate((left, right)):
        out = alternatives[i]
        assert all(
            _energy(w) <= _energy(v) and _planes(w)[::2] == _planes(v)[::2]
            for v, w in zip(raw, out, strict=True)
        )
        assert _rank(_observe(out)[64:192]) == 128
        assert _prices_and_count(raw, g, opening, "actual")[0][0] == original[i] < _T
        assert _prices_and_count(out, g, opening, "common change") == expected[i]
        assert expected[i][0][0] > _T


if __name__ == "__main__":
    _control()
    with TemporaryDirectory() as folder:
        _actual(Path(folder))
