from collections import Counter
from fractions import Fraction
from functools import cache
from itertools import pairwise
from pathlib import Path
from tempfile import TemporaryDirectory

import dense
import joint_entropy
import physical
import shift_budget
import shift_replay
from polynomial import Q
from shared import _read

assert __debug__
_LIMIT = shift_budget.BAND * 39 // 40


@cache
def _single(step, half=False):
    n = 16 if half else 32
    if step == 1:
        return shift_budget._counts(n, 3 * n)
    a = [1]
    for w in [1] * n + [2] * (3 * n):
        mass = Counter(w * x * x for x in range(-8, 8, step))
        b = [0] * (len(a) + 64 * w)
        for k, m in mass.items():
            for i, z in enumerate(a):
                b[k + i] += m * z
        a = b
    assert sum(a) == (16 // step) ** (4 * n)
    return a


def _round_up(v, width):
    a = [0] * ((len(v) - 2) // width + 2)
    for i, t in enumerate(v):
        a[(i + width - 1) // width] += t
    return a


def _conv(a, b):
    m = sum(a) * sum(b)
    width = (m.bit_length() + 7) // 8

    def encode(c):
        return int.from_bytes(
            b"".join(t.to_bytes(width, "little") for t in c), "little"
        )

    v = encode(a) * encode(b)
    data = v.to_bytes(width * (len(a) + len(b) - 1), "little")
    out = [
        int.from_bytes(data[i : i + width], "little")
        for i in range(0, len(data), width)
    ]
    assert sum(out) == m
    return out


@cache
def _grid(n, k, step, half):
    a = _round_up(_single(1, half), 25 if half else 50)
    b = _round_up(_single(step), 50)
    out = [1]
    for cell in [a] * n + [b] * k:
        out = _conv(out, cell)
    return out


def _hull(y):
    pts = []
    for i, w in enumerate(y):
        while len(pts) > 1:
            a, b = pts[-2:]
            if (y[b] - y[a]) * (i - b) < (w - y[b]) * (b - a):
                break
            pts.pop()
        pts.append(i)
    h = []
    for a, b in pairwise(pts):
        h.extend(Fraction(y[a] * (b - i) + y[b] * (i - a), b - a) for i in range(a, b))
    h.append(Fraction(y[-1]))
    assert all(0 <= u <= v for u, v in zip(h, y, strict=True))
    assert all(0 <= v - u <= w - v for u, v, w in zip(h, h[1:], h[2:]))
    return [int(t) for t in h]


@cache
def _scores(n, k, step, half):
    y = joint_entropy._tail(_grid(n, k, step, half))
    h = _hull(y)
    nbin = ((n + k) * 14336 + 49) // 50
    assert len(h) > nbin
    return [0] + h[:nbin]


_RATES = (
    4,
    8,
    12,
    16,
    20,
    24,
    28,
    32,
    36,
    40,
    44,
    48,
    52,
    56,
    60,
    64,
    72,
    80,
    96,
    112,
    128,
    144,
    160,
    192,
    224,
    256,
    320,
)


@cache
def _charge(n, k, step, half, h, small):
    v = shift_budget._prices(small)
    a = _scores(n, k, step, half)
    costs = [(v[min(h + i, len(v) - 1)], g) for i, g in enumerate(a)]
    return tuple(max(x - t * 125000 * y for x, y in costs) for t in _RATES)


def _bound(k, step, half, groups, profile, loss=0):
    assert 1 <= groups <= 512 and loss >= 0
    assert sum(profile.values()) == 512
    cutoff = 512 * 16 + 8 * (178 * groups + loss)
    total = [cutoff * 125000 * t for t in _RATES]
    for (n, small, h), m in profile.items():
        co = _charge(n, k, step, half, h, small)
        total = [a + m * b for a, b in zip(total, co, strict=True)]
    return min(zip(total, _RATES, strict=True))


def _ceiling(k, step, half, groups, loss=0):
    def fits(h):
        profile = {(5, False, h): 80, (4, True, h): 160, (5, True, h): 272}
        return _bound(k, step, half, groups, profile, loss)[0] <= _LIMIT

    lo, hi = -1, 1000
    assert not fits(hi)
    while hi - lo > 1:
        x = (hi + lo) // 2
        if fits(x):
            lo = x
        else:
            hi = x
    assert not fits(hi)
    if lo < 0:
        return None
    assert fits(lo)
    return lo * 50


def _controls():
    assert Fraction(1 << 32, Q) ** (225280 + 38400) < 4
    for s in (1, 2, 4, 8, 16):
        for r in range(s):
            for x in range(-8, 8, s):
                assert x + r in range(-8, 8)
                assert s * (x + r) ** 2 <= (s - r) * x * x + r * (x + s) ** 2
        for a in (1, 2, 4, 8, 16):
            if s % a == 0:
                for r in range(a):
                    parts = [x + t for t in range(r, s, a) for x in range(-8, 8, s)]
                    assert sorted(parts) == list(range(-8 + r, 8, a))
    for a, b in (([0, 3, 1, 4], [9, 0, 1]), ([2**131, 2**200], [0, 2**100, 2**210])):
        expected = [0] * (len(a) + len(b) - 1)
        for i, u in enumerate(a):
            for j, v in enumerate(b):
                expected[i + j] += u * v
        assert _conv(a, b) == expected
    print("coset interpolation, grids and convolution controls passed", flush=True)


def _clip():
    def holds(step, cap):
        for k in range(64):
            grid = sum(max(x * x - k, 0) for x in range(-8, 8, 2))
            for r in range(step):
                clipped = sum(
                    max(min(x * x, cap) - k, 0) for x in range(-8 + r, 8, step)
                )
                if step * clipped > 2 * grid:
                    return False
        return True

    cuts = (64, 64, 50, 38, 22)
    for step, cap in zip((1, 2, 4, 8, 16), cuts, strict=True):
        assert holds(step, cap)
        if cap < 64:
            assert not holds(step, cap + 1)
    print("largest integral caps against step two", cuts)
    losses = (0, 1, 2, 4, 8, 16)
    base = _ceiling(1, 2, False, 1)
    assert base == 25000
    assert _ceiling(1, 2, True, 1) == 24400
    assert _ceiling(2, 2, False, 1) == 19900
    assert 64 * 8 == 512 and (64 - Fraction(43, 2)) * 2 == 85
    print("omitted doubles per image tile", losses)
    print("residual with clipping", [base - 50 * ((85 * t + 49) // 50) for t in losses])
    print(
        "residual with density cost",
        [_ceiling(1, 2, False, 1, 64 * t * 32) for t in losses],
    )


def _table():
    groups = (1, 2, 4, 8, 16, 32, 64)
    print("low cells, step, halves, H ceiling for groups", groups, flush=True)
    for k, step, half in [
        (0, 1, False),
        (1, 2, False),
        (1, 4, False),
        (1, 8, False),
        (1, 16, False),
        (2, 2, False),
        (2, 4, False),
        (2, 8, False),
        (2, 2, True),
        (1, 2, True),
    ]:
        row = [_ceiling(k, step, half, c) for c in groups]
        print(k, step, half, row, flush=True)
    losses = (0, 128, 512, 2048, 8192, 16384)
    print(
        "single low step two, wrap bits",
        losses,
        [_ceiling(1, 2, False, 1, l) for l in losses],
        flush=True,
    )


def _direct_floor(column, n, known, missing):
    v = shift_budget._prices(column >= 80)
    guaranteed = max(0, 3500 * n - 9000 - 128 * missing)
    return v[min((known + guaranteed + 49) // 50, len(v) - 1)]


def _floor_bill(known, missing):
    return sum(
        _direct_floor(j, 5 - (80 <= j < 240), h, missing) for j, h in enumerate(known)
    )


def _image_floor():
    failed = Fraction()
    for n, m in ((4, 160), (5, 352)):
        grid = _grid(n, 0, 1, False)
        threshold = 3500 * n - 9000
        assert threshold % 50 == 0
        bad = sum(grid[: threshold // 50 + n])
        failed += m * Fraction(1 << 32, Q) ** (128 * n) * Fraction(bad, sum(grid))
    assert failed < Fraction(1, 2**296)
    print("image lower comparison, union below 2^-296")
    for missing, level in (
        (0, 47050),
        (8, 48050),
        (16, 49050),
        (23, 49950),
        (32, 51100),
        (64, 54400),
        (640, 54650),
    ):
        below = _floor_bill([level - 50] * 512, missing)
        above = _floor_bill([level] * 512, missing)
        assert below < shift_budget.BAND <= above
        print("uniform direct saturation", missing, level, below, above)


def _columns():
    boundary = 29 * 1024
    assert 15808 + 110 * 128 == boundary + 192
    assert 3908608 // 128 == boundary + 840
    cols = []
    for j in range(512):
        k = 171 * j % 512
        t = k if k < 352 else k + 512
        assert 3 * t % 512 == j and not 352 <= t < 840
        cols.append(t)
    assert all(t // 16 * 16 + t % 2 + 2 * i in cols for t in cols for i in range(8))
    return cols


def _pivots(work, cols):
    first = (work / "first.i8").read_bytes()
    assert len(first) == 110 * 256 * 2048
    slots = [
        (80, 237),
        (89, 227),
        (74, 214),
        (67, 235),
        (76, 239),
        (77, 243),
        (78, 225),
        (79, 233),
    ]
    assert {t % 8 for t, b in slots} == set(range(8))
    native = {s for _, s, _, _ in dense.ROWS} | {128 * (i + 2) for i in range(18)}
    for t, b in slots:
        assert b not in native
        for row in range(110):
            base = (256 * row + b) * 2048
            assert first[base : base + 2048] == bytes([row == t]) + bytes(2047)
        for section in range(8):
            base = 2048 * (16768 + section * 128 * 11 + b)
            assert not any(first[base : base + 2048])
    donors = Counter((15808 + 128 * t + i) % 1024 for t, b in slots for i in range(128))
    assert all(donors[t] == 1 for t in cols)
    _, _, bases, _ = dense.directions(work)
    assert list(map(len, bases)) == [29] + [30] * 9


def _trace(work, cols, name, make, run):
    setup, request = make()
    run(work, setup, request)
    _pivots(work, cols)
    third = _read(work / "third.i8", "b")
    assert len(third) == 5904 * 128
    cells = [sum(x * x for x in third[i : i + 128]) for i in range(0, len(third), 128)]
    profile = Counter()
    residual = []
    upper = {n: joint_entropy._tail(_grid(n, 1, 2, False)) for n in (4, 5)}
    observed = direct = 0
    for j, t in enumerate(cols):
        h = sum(cells[j:3312:512]) + 224 * (80 <= j < 272) - cells[3 * t]
        residual.append(h)
        n = 5 - (80 <= j < 240)
        profile[n, j >= 80, (h + 49) // 50] += 1
        image = cells[3312 + (j - 3312) % 512 : 5712 : 512]
        assert len(image) == n
        rounded = (cells[3 * t] + sum(image) + 49) // 50
        observed += upper[n][rounded]
        v = shift_budget._prices(j >= 80)
        direct += v[min((sum(cells[j::512]) + 49) // 50, len(v) - 1)]
    price, rate = _bound(1, 2, False, 1, profile)
    print(
        name,
        "sum H",
        sum(residual),
        "max H",
        max(residual),
        "numerator",
        price,
        "rate",
        rate,
        flush=True,
    )
    print(
        name,
        "score upper bound",
        observed,
        "limit",
        8 * (1024 + 178),
        "direct",
        direct,
        flush=True,
    )
    known = [sum(cells[j:3312:512]) for j in range(512)]
    floors = [_floor_bill(known, m) for m in (0, 23, 24)]
    print(name, "direct floor at deficiencies 0, 23 and 24", floors, flush=True)
    if name == "dense":
        assert floors[0] >= floors[1] >= shift_budget.BAND > floors[2]
    else:
        assert floors[0] < _LIMIT
    assert observed < 8 * (1024 + 178)
    assert direct <= _LIMIT and (price <= _LIMIT) == (name == "shift")


if __name__ == "__main__":
    _controls()
    _clip()
    _image_floor()
    _table()
    cols = _columns()
    with TemporaryDirectory() as tmp:
        work = Path(tmp)
        physical.build(
            physical.HERE.parent, work, Path(dense.__file__).with_suffix(".cpp")
        )
        _trace(work, cols, "dense", dense.fixture, dense.replay)
        _trace(work, cols, "shift", shift_replay._fixture, shift_replay._trace)
