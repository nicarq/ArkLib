from fractions import Fraction as F
from functools import cache
from itertools import combinations, pairwise, product
from pathlib import Path
from runpy import run_path

from mask_moment import _four
from polynomial import Q
from shift_budget import BAND, _prices

assert __debug__
_HERE = Path(__file__).resolve().parent
_MOMENTS = run_path(str(_HERE.parent / "universal" / "geom.py"))
_INTERVALS = (0, *range(64, 961, 128), 1024)
_GROUPS = tuple(pairwise(_INTERVALS))
_PARTIAL = {67, 74, 78, 85, 89, 96, 100, 107}
_SCALE = 9408
_LIMIT = 39 * BAND // 40
_SINGLE = {128: 116, 64: 136, 8: 342}
_JOINT = {128: 84, 64: 90}


def _rows(a, b):
    for r in range(15, 30):
        start = 1024 * r + a - 15808
        end = 1024 * r + b - 1 - 15808
        assert start // 128 == end // 128
        u = start // 128
        if 0 <= u < 109:
            yield r, u


def _moments():
    assert F(2**32, Q) ** 4096 < F(1001, 1000)
    count = sum(1 for a, b in _GROUPS for _ in _rows(a, b))
    assert count == 123
    for n, h in _SINGLE.items():
        bits = 184 if n == 8 else 176
        gap = F(h, 1000) ** 2 - F(1, 2 ** (98 - bits // 2))
        val = _MOMENTS["law"](n, 2)[96]
        assert gap > 0 and F(1001, 1000) * val * 2**bits < (n * _SCALE**2 * gap) ** 96
    assert 16**2 * 2**176 == 2**184
    assert _four() < F(1, 2**161)
    for n, h in _JOINT.items():
        power = 34 if n == 128 else 35
        fine = _MOMENTS["law"](n, 2)[power]
        coarse = _coarse(n)[power]
        den = (n * _SCALE**2) ** power
        total = F(fine, den) + F(coarse, den * 2**196) + F(1, 2**290)
        assert F(1001, 1000) * total * 2**168 < F(h, 1000) ** power
    for r in range(1, 25):
        assert 8 ** (2048 * (r + 3)) * 2**40959 < Q ** (1024 * (r + 1))
    price = F(1, 2**320) + F(2 * 65 * 44, 2**40959) + F(count**2, 2**176) + F(9, 2**168)
    assert 512 * 511 * price < F(1, 2**143)
    print("donor occurrences", count, "counts below 2^-143")


def _coarse(n):
    square, mul = _MOMENTS["square"], _MOMENTS["mul"]

    def parity(p):
        a = [((p - 8) ** 2 - 22) ** k + (p * p - 22) ** k for k in range(193)]
        assert all(x % 2 == 0 for x in a)
        return square(square([x // 2 for x in a]))

    u, v = parity(0), parity(4)
    s = [a + b for a, b in zip(u, v, strict=True)]
    assert min(s) >= 0 and all(x % 2 == 0 for x in s)
    a = [x // 2 for x in s]
    b = [x << i for i, x in enumerate(a)]
    whole = square(square(square(mul(mul(a, b), square(b)))))[::2]
    for _ in range(n.bit_length() - 1):
        whole = square(whole)
    return whole


def _active(x, t, r):
    k = (1024 * r + t) * 128
    v = x[k] % 16
    return v not in (0, 8) or any(y % 16 != v for y in x[k + 1 : k + 128])


def _graph(x):
    rows = []
    for a, b in _GROUPS:
        active = {r for r in range(30) if any(_active(x, t, r) for t in range(a, b))}
        weights = {
            r: _SINGLE[8 if u in _PARTIAL else b - a]
            for r, u in _rows(a, b)
            if r in active
        }
        best = min(weights.values(), default=1000)
        donors = {r for r, v in weights.items() if v == best}
        rows.append((b - a, active, donors, best))
    edges = []
    for i, j in combinations(range(9), 2):
        _, ai, di, _ = rows[i]
        _, aj, dj, _ = rows[j]
        if di and dj and (di - aj or dj - ai):
            edges.append((i, j))
    cap = max(
        sum(n * (1000 if h else v) for h, (n, _, _, v) in zip(hit, rows, strict=True))
        for hit in product(range(2), repeat=9)
        if not any(hit[i] and hit[j] for i, j in edges)
    )
    return len(edges), cap


@cache
def _envelope(z, small, u):
    v = _prices(small)
    den = (2 * _SCALE) ** 2

    def price(x):
        k = min(len(v) - 1, z + (x + 49) // 50)
        return den * v[k] - u * max(0, x - 9856) ** 2

    return max(price(x) for x in [0, *range(1, 28673, 50)])


def _ceiling(z, cap, u):
    den = (2 * _SCALE) ** 2
    value = sum(_envelope(x, j >= 80, u) for j, x in enumerate(z))
    return (value * 2000 + u * cap * den + 2000 * den - 1) // (2000 * den)


def _offsets(e):
    assert len(e) == 5904
    z = []
    for j in range(512):
        g = 224 * (80 <= j < 272) + sum(e[j + 3072 : 5712 : 512])
        y = sum(e[t] for t in range(j, 3072, 512) if t % 3)
        z.append((g + 49) // 50 + (y + 49) // 50)
    return z


def _measure(x, e, u, late=False):
    assert len(x) == 30 * 1024 * 128
    z = _offsets(e)
    edges, cap = _graph(x)
    if late:
        cap = sum((b - a) * _JOINT[b - a] for a, b in _GROUPS)
    return edges, cap, _ceiling(z, cap, u * 10**6)


def _joint_rows():
    slots = [r if r < 640 else 640 + 5 * (r - 640) for r in range(1024)]
    assert len(set(slots)) == len({315 * r % 1024 for r in range(1024)}) == 1024
    early = {
        t
        for t in range(60)
        if any(256 * t <= 6 * s and 6 * s + 6 <= 256 * (t + 1) for s in slots)
    }
    late = {
        t
        for t in range(65, 109)
        if any(
            256 * t <= 16768 + 11 * r and 16768 + 11 * (r + 1) <= 256 * (t + 1)
            for r in range(1024)
        )
    }
    for a, b in _GROUPS:
        entries = [t for _, t in _rows(a, b)]
        assert (
            len(early.intersection(entries)) >= 4
            and len(late.intersection(entries)) >= 2
        )


def _ordered():
    points = tuple(product(range(4), repeat=2))
    masks = ((1, 0), (-1, 0), (0, 1), (0, -1))
    packed = {((x + y) % 4, (y - x) % 4) for x, y in points}

    def orbit(x, y):
        return [((x * a - y * b) % 4, (x * b + y * a) % 4) for a, b in masks]

    outputs = {x: orbit(*x) for x in packed}

    def hits(x, y):
        return {
            sum(
                1 << (4 * i + j)
                for i, (a, b) in enumerate(outputs[x])
                for j, (c, d) in enumerate(outputs[y])
                if ((a + c) % 4, (b + d) % 4) == point
            )
            for point in points
        }

    def maximum(x):
        return max(outputs[x].count(y) for y in points)

    assert {x for x in packed if maximum(x) == 4} == {(0, 0), (2, 2)}
    checked = 0
    for x, y, v in product(packed, repeat=3):
        for z in [(0, 0), (2, 2)]:
            for a, b in product(hits(x, z), hits(v, y)):
                assert (a & b).bit_count() <= maximum(x) * maximum(y)
                checked += 1
    x = (3, 1)
    pairs = max(a.bit_count() for a in hits(x, x))
    assert pairs == 4 and maximum(x) ** 2 == 1
    print("ordered mask tests", checked, "two-way", pairs, maximum(x) ** 2)


def _flat():
    for cap, z, u in (
        (86784, 39000, 5991),
        (289792, 33300, 3016),
        (402944, 31300, 2287),
        (684544, 28050, 1399),
        (742400, 27550, 1291),
        (1024000, 25750, 0),
    ):
        value = _ceiling([z // 50] * 512, cap, u * 10**6)
        assert value <= _LIMIT < _ceiling([z // 50 + 1] * 512, cap, u * 10**6)
        print("flat", cap, z, u, value)


def _trace(name, x, e):
    expected = {
        "pair": (60, 6, 684544, 91995015388),
        "zero": (3180, 18, 742400, 1634172153076),
        "dense": (820, 21, 402944, 296034692754),
        "shift": (6, 35, 289792, 2008766687),
    }
    u, a, b, v = expected[name]
    assert _measure(x, e, u) == (a, b, v)
    print("mask graph", name, u, a, b, v)
    if name == "zero":
        _joint_rows()
        a, b, v = _measure(x, e, 5770, True)
        assert (a, b, v) == (18, 86784, 372989004169)
        print("joint groups", name, 5770, a, b, v)
    assert v <= _LIMIT


if __name__ == "__main__":
    _ordered()
    _flat()
    _moments()
    _joint_rows()
