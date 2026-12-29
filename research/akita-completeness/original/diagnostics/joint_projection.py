from collections import Counter
from fractions import Fraction
from functools import cache
from itertools import product
from math import comb
from pathlib import Path
from tempfile import TemporaryDirectory

import dense
import joint_entropy as joint
import physical
import shift_budget
import shift_replay
from polynomial import Q
from shared import _read

assert __debug__
_RATES = (2, 4, 6, 8, 10, 12, 14, 16, 18, 20, 24, 28, 32, 36, 40, 48, 60, 72, 96, 128)
_LIM = 499200000000


def _reduced():
    outcomes = list(product(range(3), repeat=2))
    laws = set()
    for m, n, u, v in product(range(3), repeat=4):
        images = [
            ((m * x + n * y + 1) % 3, (u * x + v * y + 2) % 3) for x, y in outcomes
        ]
        law = Counter(images)
        rank = {1: 0, 3: 1, 9: 2}[len(law)]
        laws.add(rank)
        assert all(c == 3 ** (2 - rank) for c in law.values())
        colors = (
            [[0, 1]]
            if rank == 2
            else [[i] for i, row in enumerate([(m, n), (u, v)]) if any(row)]
        )
        for color in colors:
            marg = Counter(tuple(p[i] for i in color) for p in images)
            assert len(marg) == 3 ** len(color) and len(set(marg.values())) == 1
        scores = [(x == 1) + (y == 2) for x, y in images]
        if m == u == 1 and n == v == 0:
            assert scores.count(2) == 3 and 3**2 > len(law)
    assert laws == {0, 1, 2}
    print("affine maps", 81, "ranks", sorted(laws))


@cache
def _merge(a, b):
    result = [max(a) + max(b)] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            result[i + j] = min(result[i + j], x + y)
    assert result == sorted(result)
    return tuple(result)


@cache
def _half(n):
    mass = shift_budget._counts(16 * n, 48 * n)
    score = joint._tail(mass)
    values = [score[max(0, 50 * i - 49)] for i in range((len(score) + 48) // 50 + 1)]
    assert len(values) == (7168 * n + 49) // 50 + 1
    return tuple(values)


@cache
def _bins(case, copies, n, raw):
    if case == "split":
        return _merge(tuple(joint._bins(n, copies)), tuple(joint._bins(raw, 1)))
    total = n * copies + raw
    if case == "whole":
        return tuple(joint._bins(total, 1))
    assert case == "half"
    return _merge(_half(total), _half(total))


def _hist(layout, other):
    return Counter(
        (
            len(rows),
            n,
            5 - int(80 <= j < 240) - len(slots),
            j >= 80,
            (other[j] + 49) // 50,
        )
        for j, (slots, rows, n) in layout.items()
    )


@cache
def _cost(case, copies, n, raw, small, h):
    bins = _bins(case, copies, n, raw)
    table = shift_budget._prices(small)
    vals = [(table[min(h + i, len(table) - 1)], s) for i, s in enumerate(bins)]
    return [max(v - t * 125000 * g for v, g in vals) for t in _RATES]


def _bound(case, colors, hist):
    slots = 1024 if case == "half" else 512
    limit = 8 * (2 * slots + 176 * colors)
    if case == "split":
        limit += 7 * joint._LIMIT
    total = [limit * t * 125000 for t in _RATES]
    for key, f in hist.items():
        costs = _cost(case, *key)
        total = [a + f * b for a, b in zip(total, costs, strict=True)]
    return min(zip(total, _RATES, strict=True))


def _frontier(layout):
    rho = Fraction(1 << 32, Q)
    assert rho**38400 < 2
    assert Fraction(1, 2**268) + (7 * rho**2560 + 3 * rho**38400) / 2**176 < Fraction(
        1, 2**160
    )
    for case in ("whole", "split", "half"):
        result = []
        for c in [1, 2, 4, 8, 16, 32, 64]:
            if case == "half" and c == 1:
                continue

            def value(h, case=case, c=c):
                return _bound(case, c, _hist(layout, [h * 50] * 512))

            lo, hi = 0, 1400
            while hi > lo + 1:
                mid = (lo + hi) // 2
                if value(mid)[0] <= _LIM:
                    lo = mid
                else:
                    hi = mid
            assert value(lo)[0] <= _LIM < value(hi)[0]
            result.append((c, 50 * lo, value(lo)[1]))
        print(case, result, flush=True)


def _pair_reduced():
    q = 251
    digits = list(product(range(-2, 2), repeat=4))

    def word(v):
        return sum(x * 4**i for i, x in enumerate(v))

    field = {word(v) % q: v for v in digits if word(v) > 85 - q}
    assert len(field) == q

    def complement(v):
        return tuple((-x) % 4 - 2 for x in v)

    lookup = {v: i for i, v in field.items()}
    targets = [lookup.get(complement(field[i]), i) for i in range(q)]
    assert sorted(targets) == list(range(q))
    pairs = {(x, targets[x]) for x in range(q) if complement(field[x]) in lookup}
    assert len(pairs) >= q - 5
    fibers = Counter((x + y) % q for x, y in pairs)
    assert len(fibers) <= 16 and max(fibers.values()) <= 3**4
    lines = Counter((a, (y - a * x) % q) for a in range(q) for x, y in pairs)
    assert max(lines.values()) <= 3**4
    assert all(n <= 16 for (a, _), n in lines.items() if a != q - 1)
    print(
        "reduced coupling",
        len(pairs),
        "best affine line",
        max(lines.values()),
        "sum fibers",
        len(fibers),
    )


def _obstruction(layout):
    offsets = [-8 if i < 64 or i % 4 == 0 else 0 for i in range(128)]
    assert all(x % 16 == 8 for x in dense.pack(offsets))
    sums = Counter(
        a + b for a, b in product(range(-8, 8), repeat=2) if (a + b) % 16 == 8
    )
    assert sums == {-8: 9, 8: 7}
    residues = {
        sum(x * 16**i for i, x in enumerate(v)) % Q for v in product(sums, repeat=8)
    }
    assert len(residues) == 256
    source = 1 - Fraction(16384 * 99, Q)
    rho = Fraction(1 << 32, Q)
    small = Fraction(sum(shift_budget._grid(1, 0)[1][:3800]), 2**512)
    opening = (1 - 8 * rho**128 * small) ** 30
    assert 8 * rho**128 * small < 1 and opening > Fraction(7, 20)
    h = [28672 + 3800 * (j < 240) for j in range(512)]
    prices = [
        _bound(case, c, _hist(layout, h))[0]
        for case, c in [("whole", 1), ("split", 1), ("half", 2)]
    ]
    charge = min(1, Fraction(min(prices) - _LIM, 12800000000))
    budget = Fraction(245, 100 * 2**136)
    lower = source * opening * charge / 2**129
    assert charge > Fraction(2, 5) and lower > 7 * budget
    print("marginal comparison", prices, "profile multiple down", lower // budget)
    hit = Fraction(9**8, Q)
    sum_hit = Fraction(256, Q)
    trials = comb(30, 2) * 128
    assert hit**32 < Fraction(1, 2**212)
    for a, t in [(8, 0), (0, 2), (5, 1)]:
        assert trials * sum_hit**t * hit ** max(0, a - t) / 2**129 < Fraction(1, 2**161)
    near = trials * comb(32, 12) * hit**12 / 2**129
    assert near < Fraction(1, 2**165)
    assert Fraction(1, 2**161) + near + Fraction(1, 2**268) + (
        7 * rho**2560 + 3 * rho**38400
    ) / 2**176 + Fraction(1, 2**320) + 1744 * 6 * rho**128 / 2**184 < Fraction(
        1, 2**160
    )
    print("affine comparison", trials, "simultaneous near hits below 2^-165")


def _traces(layout, work):
    physical.build(physical.HERE.parent, work, Path(dense.__file__).with_suffix(".cpp"))
    for name, make, run in [
        ("dense", dense.fixture, dense.replay),
        ("shift", shift_replay._fixture, shift_replay._trace),
    ]:
        tape, request = make()
        run(work, tape, request)
        dense.directions(work)
        x = _read(work / "third.i8", "b")
        h = [sum(z * z for z in x[i : i + 128]) for i in range(0, 3312 * 128, 128)]
        caps = [sum(h[j::512]) + 224 * (80 <= j < 272) for j in range(512)]
        hist = _hist(layout, caps)
        print(
            name,
            "caps",
            max(caps),
            "mean up",
            (sum(caps) + 511) // 512,
            "whole",
            _bound("whole", 1, hist),
            "split",
            _bound("split", 1, hist),
            flush=True,
        )


if __name__ == "__main__":
    _reduced()
    layout = joint._groups()
    _frontier(layout)
    _pair_reduced()
    _obstruction(layout)
    with TemporaryDirectory() as tmp:
        _traces(layout, Path(tmp))
