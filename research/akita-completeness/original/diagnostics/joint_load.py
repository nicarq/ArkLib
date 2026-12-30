import random
from fractions import Fraction as F
from functools import cache
from itertools import product
from math import comb
from pathlib import Path
from tempfile import TemporaryDirectory

import physical
import residual_tape
from band_rows import _response
from joint_masks import (
    _GROUPS,
    _LIMIT,
    _MOMENTS,
    _SCALE,
    _ceiling,
    _coarse,
    _offsets,
    _rows,
)
from joint_raw import _encode
from polynomial import Q
from shared import _read
from shift_budget import _prices

assert __debug__

_MU = 157248
_LOAD = (
    (4, 9463, 10723, 26, 28, 98514, 5837, 38550, 5711, 496360574394),
    (5, 4333, 5188, 34, 36, 45465, 3965, 40600, 7496, 498966744921),
    (6, 2672, 3317, 40, 44, 28187, 3122, 41400, 9409, 495277990986),
    (7, 1899, 2511, 48, 52, 20230, 2645, 41900, 11122, 497209768883),
    (8, 1524, 2096, 56, 60, 16338, 2377, 42150, 12295, 495680356437),
)


@cache
def _bound(n, count):
    assert 0 <= count <= n * (n - 1)
    best = (F(n), n + 1)
    for h in range(n + 1):
        l = n - h
        cross = (max(0, count - h * (h - 1)) + 1) // 2
        if cross > h * l:
            continue
        rate = F(1, n) - F(1, 4 * l) if h < l else F(1, 4 * h)
        best = min(best, (F(h, 4) + cross * rate, h))
    return best


def _geometry():
    for n in range(2, 7):
        for row in product(range(5), repeat=n):
            count = sum(
                i != j and a + b >= 4
                for i, a in enumerate(row)
                for j, b in enumerate(row)
            )
            assert sum(x * x for x in row) >= 16 * _bound(n, count)[0]
    for k, h, lower in (
        (2, 1, 438),
        (1024, 2, 976),
        (32768, 34, 4875),
        (65556, 69, 6741),
        (108335, 329, 7933),
        (232398, 482, 9598),
        (261632, 511, 9887),
    ):
        level, i = _bound(512, k)
        assert h == i and lower**2 <= 19774**2 * level / 512 < (lower + 1) ** 2
    assert _bound(512, 65556)[0] == F(421833, 7088) > F(5951, 100)
    assert 5951 * 19774**2 > 51200 * 6741**2
    x = [17104] * 69 + [2670] * 442 + [0]
    assert (
        sum(a + b >= 19774 and i != j for i, a in enumerate(x) for j, b in enumerate(x))
        == 65688
    )
    assert 512 * 6751**2 < sum(u * u for u in x) < 512 * 6752**2
    print("ordered hits", 65556, "minimum square bound", _bound(512, 65556))


def _coverage():
    costs = []
    for a, b in _GROUPS:
        late = [v for _, v in _rows(a, b) if v >= 65]
        assert len(late) == len({v % 11 for v in late})
        sizes = sorted(
            sum(
                256 * v <= 16768 + 11 * i and 16768 + 11 * (i + 1) <= 256 * (v + 1)
                for i in range(1024)
            )
            for v in late
        )
        costs.append(sum(sizes[:-3]))
    assert costs == [66, 44, 44, 44, 44, 55, 66, 66, 66]
    assert 1024 - min(costs) + 1 == 981


@cache
def _moment(n, b, k, center):
    def shifted(m):
        return sum(comb(k, i) * m[i] * (-n * center) ** (k - i) for i in range(k + 1))

    fine = shifted(_MOMENTS["law"](n, 2))
    coarse = shifted(_wide(n))
    total = (n * (_SCALE**2 - center)) ** k
    assert 0 <= fine <= coarse <= total
    return F(fine) + F(coarse, 1 << (49 * b)) + F(total, 1 << (129 * b // 2))


@cache
def _wide(n):
    return _coarse(n)


def _moments():
    g = [(j - 8) ** 2 - 22 + j % 2 for j in range(16)]
    assert sum(g) == 0 and sum(x * x for x in g) * 416 == 16 * _MU
    density = F(2**32, Q) ** 8192
    assert density < F(1001, 1000)
    for b, a, c, k, t, cap, loss, z, u, val in _LOAD:
        for n, v, j in ((128, a, k), (64, c, t)):
            assert j % 2 == 0
            gap = n * (F(_SCALE**2 * v, 100000) - _MU)
            assert gap > 0 and density * 2**166 * _moment(n, b, j, _MU) < gap**j
            assert not any(
                density * 2**166 * _moment(n, b, r, 0)
                < F(n * _SCALE**2 * v, 100000) ** r
                for r in range(2, 97, 2)
            )
        assert (896 * a + 128 * c + 99) // 100 == cap
        assert (loss - 1) ** 2 * 1024000 < (2 * _SCALE) ** 2 * cap <= loss**2 * 1024000
        assert _ceiling([z // 50] * 512, cap, u * 10**6) == val <= _LIMIT
        assert _ceiling([z // 50 + 1] * 512, cap, u * 10**6) > _LIMIT
        print("two lists", b, "price", val, "upper excess", 6741 - loss)
    assert 512 * 511 * (F(1, 2**168) + F(9, 2**166)) < F(1, 2**144)


def _raw(x, words):
    assert len(x) == 30 * 1024 * 128 and len(words) == 30
    assert min(x) >= -16 and max(x) <= 16
    p = 1 << 28
    masks = [_encode(reversed(physical.later(word))) for word in words]
    for i in range(1024):
        val = 0
        for r, m in enumerate(masks):
            k = (r * 1024 + i) * 128
            val += m * _encode(reversed(x[k : k + 128]))
        u = []
        for _ in range(255):
            digit = (val + p // 2) % p - p // 2
            assert abs(digit) <= 30 * 31 * 16
            val = (val - digit) // p
            u.append(digit)
        assert val == 0
        u.append(0)
        yield [u[j] - u[j + 128] for j in range(128)]


def _digit_energy(raw):
    e = []
    for y in raw:
        for _ in range(3):
            t = [(v + 8) % 16 - 8 for v in y]
            y = [(v - a) // 16 for v, a in zip(y, t, strict=True)]
            e.append(sum(v * v * (1 + (i % 4 != 0)) for i, v in enumerate(t)))
        assert not any(y)
    return e


@cache
def _probe(z, small, u):
    def score(l):
        price = _prices(small)[z + (l + 49) // 50]
        cost = max(0, l - 9856) ** 2
        return price * 18816**2 - u * cost, cost, price

    return max(map(score, [0, *range(1, 28673, 50)]))


def _replay(work):
    residual_tape._trace(work)
    x = _read(work / "prefix.i8", "b")
    e = _response(work)
    for a, b in _GROUPS:
        assert (
            sum(
                any(x[(r * 1024 + a) * 128 : (r * 1024 + b) * 128])
                for r, v in _rows(a, b)
                if v < 65
            )
            >= 2
        )
    rng = random.Random(2753)
    for i in range(1024 + 110):
        rng.getrandbits(128 if i < 1024 else 129)
    assert _digit_energy(_raw(x, [rng.getrandbits(129) for _ in range(30)])) == e[:3072]
    rng = random.Random(69)
    raw = list(_raw(x, [rng.getrandbits(129) for _ in range(30)]))
    assert (min(map(min, raw)), max(map(max, raw))) == (-750, 748)
    e[:3072] = _digit_energy(raw)
    z = _offsets(e)

    def trial(u):
        probes = [_probe(v, j >= 80, u) for j, v in enumerate(z)]
        return 2000 * sum(t[1] for t in probes) - 129792 * 18816**2, sum(
            t[2] for t in probes
        )

    a, p = trial(5412852477)
    b, q = trial(5412852478)
    assert a > 0 > b
    bound = F(a * q - b * p, a - b)
    assert bound == F(660280857106185841009, 1322140625) > _LIMIT
    assert _ceiling(z, 28187, 6660 * 10**6) == 191011502232 < _LIMIT
    g = [
        (224 * (80 <= j < 272) + sum(e[j + 3072 : 5712 : 512]) + 49) // 50
        for j in range(512)
    ]

    def price(j, v):
        return _prices(j >= 80)[g[j] + v]

    for r in range(1168):
        y = min(r, 1167 - r)
        assert (
            sum(price(j, y) for j in range(512))
            + max(price(j, r) - price(j, y) for j in range(512))
            <= _LIMIT
        )
    actual = sum(price(j, (sum(e[j:3072:512]) + 49) // 50) for j in range(512))
    assert actual == 75208853047
    print("rank zero", actual, "earlier lower", bound, "two lists upper", 191011502232)


if __name__ == "__main__":
    _geometry()
    _coverage()
    _moments()
    with TemporaryDirectory() as folder:
        _replay(Path(folder))
