from collections import Counter
from fractions import Fraction as F
from functools import cache
from itertools import combinations, product
from math import comb, factorial

from affine_profile import _RATES, _scores
from dense import pack
from polynomial import Q
from shift_budget import BAND, _prices

assert __debug__
_ROWS = 15
_COUNT = 31 * _ROWS
_SIZES = (16,) * 7 + (14,)
_TARGET = (11, 31, 38, 21, -10, -34, -36, -16)
_BETA = F(5, 4)
_SCALE = 1 << 35
_WEIGHTS = [1 + int(i % 4 != 0) for i in range(128)]
_CELL = pack([-8] * 128)
_MATRIX = [
    [(-1 if i < j else 1) * _CELL[(i - j) % 128] // 8 for j in range(126)]
    for i in range(128)
]


def _layout():
    assert _CELL == [-8] * 16 + [-16] * 48 + [-8] * 16 + [0] * 48
    assert pack([-7] * 128) == [7 * x // 8 for x in _CELL]
    assert 3 * 256 * 2048 == 12 * 1024 * 128
    assert 12 * 1024 + 110 * 8 * 4 == 15808
    assert -2184 == -8 * (1 + 16 + 256)
    last = 7 * sum(16**j for j in range(8))
    assert last < Q // 2 and last - Q < -8 * sum(16**j for j in range(8)) + 16**2

    def positions(t):
        return tuple(i for i in range(30) if 15808 <= 1024 * i + t < 15808 + 110 * 128)

    sizes = Counter((positions(t), t % 16 in (4, 5)) for t in range(1024))
    assert min(sizes.values()) == 24
    assert all(positions(t) == positions(t - t % 8) for t in range(1024))
    assert Counter(len(positions(t)) for t in range(1024)) == {14: 768, 13: 256}
    assert sum(k for (_, scaled), k in sizes.items() if scaled) == 128


def _prices_and_hits():
    coefficients = []
    boxes = Counter()
    for j in range(512):
        n = 4 if 80 <= j < 240 else 5
        bits = 224 if 80 <= j < 272 else 0
        start, units = (5, 60) if n == 4 else (4, 159 if bits else 164)
        extras = units % 2
        high = set(range(1, 128, 4)) | set(range(2, 128, 4)) | set(range(3, 128, 4))
        positions = set(sorted(high)[: units // 2])
        if extras:
            positions.add(0)
        x = [start + (i in positions) for i in range(128)]
        assert max(x) * sum(16**i for i in range(8)) < Q // 2
        g = n * sum(u * u for u in pack(x)) + bits
        excess = F(n, 2) * sum(
            w * max(2 * u * u - 43, 0) for w, u in zip(_WEIGHTS, x, strict=True)
        )
        assert (g + 49) // 50 == 506 and excess >= 2700
        boxes[n, j >= 80] += 1
        coefficients.append(x)
    assert all(x == coefficients[j - j % 8] for j, x in enumerate(coefficients))
    values = [_prices(small) for small in (False, True)]
    assert min(v[1673] for v in values) == 29054275721
    price = 0
    for x in range(1168):
        y = min(x, 1167 - x)
        price = max(
            price,
            sum(m * v[506 + y] for v, m in zip(values, (80, 432), strict=True))
            + max(v[506 + x] - v[506 + y] for v in values),
        )
    assert price == 497238878237 < BAND * 39 // 40
    point = 512 * 29175

    def floor(v, z, s, last):
        return min(v[min(i + z, len(v) - 1)] - 50 * s * i for i in range(last + 1))

    slope = 169186
    direct = sum(
        c * floor(values[int(sm)], 506, slope, 1721) for (_, sm), c in boxes.items()
    )
    assert direct + slope * point > BAND * 39 // 40
    slope = 180000
    costs = [
        (1024 + 178) * 8 * 125000 * t + slope * (point + 512 * 2700) for t in _RATES
    ]
    for (n, sm), count in boxes.items():
        scores = _scores(n, 0, 1, False)
        d = floor(values[int(sm)], 0, slope, 1721 + 287 * n + len(scores))
        for j, t in enumerate(_RATES):
            costs[j] += count * (
                d + max(50 * slope * l - 125000 * t * b for l, b in enumerate(scores))
            )
    assert min(costs) > BAND
    print(
        "table, minimum direct and primary", price, direct + 169186 * point, min(costs)
    )


def _convolve(a, b, m):
    out = [0] * min(len(a) + len(b) - 1, m + 1)
    for i, x in enumerate(a):
        if x:
            for j, y in enumerate(b[: m + 1 - i]):
                if y:
                    out[i + j] += x * y
    return out


def _total(polys):
    result = [1]
    for p in polys:
        result = _convolve(result, p, _COUNT)
    return result[_COUNT]


@cache
def _signed_count(n, b):
    return [
        0 if k < abs(b) or (k - b) % 2 else comb(n, k) * comb(k, (k + b) // 2)
        for k in range(n + 1)
    ]


def _prefix_weights(p, q, z, sg):
    n = p + q + z
    x = 25 if sg == 1 else 16
    y = 41 - x
    u = x + y + 20
    v = x * y + (x + y) * 20
    w = x * y * 20
    a = p * x + q * y + z * 20
    b = p * x * (y + 20) + q * y * (x + 20) + z * 20 * (x + y)
    d = [0, 0, 1]
    for j in range(n):
        num = (a - j * u) * d[-1] + (b - (j - 1) * v) * d[-2] + (n - j + 2) * w * d[-3]
        value, rem = divmod(num, j + 1)
        assert rem == 0 and value > 0
        d.append(value)
    assert d[-1] == x**p * y**q * 20**z
    return d[2:]


def _small():
    checks = 0
    for n in range(1, 8):
        for p in range(n + 1):
            for q in range(n - p + 1):
                letters = [1] * p + [-1] * q + [0] * (n - p - q)
                for sg in (-1, 1):
                    numbers = _prefix_weights(p, q, n - p - q, sg)
                    for j in range(n + 1):
                        exact = sum(
                            _BETA ** (sg * sum(sub)) for sub in combinations(letters, j)
                        )
                        assert exact == F(numbers[j], 20**j)
                        checks += 1
    for r in range(2, 5):
        profiles = Counter()
        for a in product((-1, 0, 1), repeat=r * 3):
            if sum(abs(x) for x in a) != r:
                continue
            s = tuple(sum(a[j::3]) for j in range(3))
            row = tuple(sum(abs(y) for y in a[j : j + 3]) for j in range(0, 3 * r, 3))
            profiles[s, row] += 1
        for (s, row), k in profiles.items():
            assert profiles[s, (1,) * r] >= k
            checks += 1
    print("prefix and row checks", checks)


@cache
def _tilted(n, b, sg):
    result = [[0] * (n + 1) for _ in range(n // _ROWS + 1)]
    for k, count in enumerate(_signed_count(n, b)):
        if not count:
            continue
        p = (k + b) // 2
        num = _prefix_weights(p, k - p, n - k, sg)
        for m in range(0, n + 1, _ROWS):
            scale = 20**m * comb(n, m)
            result[m // _ROWS][k] = -(-num[m] * count * _SCALE // scale)
    return result


def _path_moment(sign, den):
    total = F(0)
    for row in _MATRIX:
        shift = 0
        polys = []
        for j, (length, b) in enumerate(zip(_SIZES, _TARGET, strict=True)):
            xs = [sign * x for x in row[16 * j : 16 * j + length]]
            shift += xs[-1] * b
            m = xs.count(xs[0]) if xs[0] != xs[-1] else 0
            assert xs == [xs[0]] * m + [xs[-1]] * (length - m)
            assert abs(xs[0] - xs[-1]) <= 1
            polys.append(_tilted(length * _ROWS, b, xs[0] - xs[-1] or 1)[m])
        total += F(_total(polys), den * _SCALE**8) * _BETA**shift
    return total


def _projection(den, polys):
    y = [
        sum(
            F(8 * sum(a[j * 16 : j * 16 + l]) * b, l)
            for j, (b, l) in enumerate(zip(_TARGET, _SIZES, strict=True))
        )
        for a in _MATRIX
    ]
    scales = [F(1)] * 7 + [F(7, 8)]
    terms = [[c * x + F(17, 2) for x in y] for c in scales]
    assert max(abs(x) for t in terms for x in t) <= 1568
    q = sum(sum(w * x * x for w, x in zip(_WEIGHTS, t, strict=True)) for t in terms) / (
        224 * 8
    )
    z = [
        sum(c * a for c, a in zip(scales, parts, strict=True)) / 8
        for parts in zip(*terms, strict=True)
    ]
    x = [
        sum(w * 8 * i * a for w, i, a in zip(_WEIGHTS, k, z, strict=True)) / 224
        for k in zip(*_MATRIX, strict=True)
    ]
    var = 0
    for j, (b, length) in enumerate(zip(_TARGET, _SIZES, strict=True)):
        u = x[j * 16 : j * 16 + length]
        avg = sum(u) / length
        sq = sum((v - avg) ** 2 for v in u)
        poly = [k * s for k, s in enumerate(polys[j])]
        mean = F(_total(polys[:j] + [poly] + polys[j + 1 :]), den)
        n = length * _ROWS
        var += sq * _ROWS * (mean - F(b * b, n)) / (n - 1)
    assert 19264 + q * F(448, 65536) > 30270
    assert var * F(896, 65536) ** 2 < 286**2


def _path():
    assert comb(126, 31) < 2**98
    polys = [_signed_count(l * _ROWS, b) for l, b in zip(_SIZES, _TARGET, strict=True)]
    den = _total(polys)
    d = F(49, 50)
    assert sum(d ** (j * j) for j in range(-126, 127)) < 13 < 22 * d**24
    assert den * 2**123 > 22**14 * 2 ** (129 * 15)
    _projection(den, polys)
    tails = [_path_moment(k, den) for k in (-1, 1)]
    print(
        "profile probability above 2^-123, scaled moments",
        *[int(t / 2**43) for t in tails],
        flush=True,
    )
    return tails


def _series(x, n):
    return sum(x**k / factorial(k) for k in range(n + 1))


def _support(i):
    left = 2**98
    high = 128
    taps = 31
    fixed = 0
    hist = [0] * 32
    while left:
        k = max(t for t in range(taps, high + 1) if comb(t, taps) <= left)
        s = sum((i - j) % 64 < 16 for j in range(k))
        for j in range(taps + 1):
            hist[j + fixed] += comb(s, j) * comb(k - s, taps - j)
        left -= comb(k, taps)
        fixed += int((i - k) % 64 < 16)
        high = k
        taps -= 1
    assert sum(hist) == 2**98
    return tuple(hist)


def _noise():
    for n, odds in ((280, _BETA), (96, _BETA**2)):
        peak = max(comb(n, j) * odds**j / (1 + odds) ** n for j in range(n + 1))
        assert peak / (1 - 1 / odds) < F(24, 100)
    assert 279 + 4 * 95 < 660
    rate = F(27893, 10**6)
    assert _series(8 * rate, 6) > _BETA
    x = F(87, 8) * rate * rate
    mult = F(2017, 2000)
    assert _series(x, 2) + x**3 / 6 / (1 - x) < mult
    bad = 0
    for h, times in Counter(_support(i) for i in range(128)).items():
        single = sum(num * mult ** (62 - j) for j, num in enumerate(h)) / 2**98
        distribution = [1]
        for rows in range(1, 15):
            distribution = _convolve(distribution, h, 31 * rows)
            if rows not in (13, 14):
                continue
            assert single**rows < (410 if rows == 13 else 650)
            mass = sum(distribution[62 * rows - 660 + 1 :])
            bad += F(times * (rows - 12) * mass, 2 ** (98 * rows))
    assert bad < F(1, 10**5)


def _harmonics():
    a = F(99364, 100000)
    for k in (1, 2, 4):
        x = F(314159, 100000) * k / 128
        s = 0
        for i in range(8):
            h = (i + F(1, 2)) * x
            s += 1 - h**2 / 2 + h**4 / 24
        assert s / 8 < a ** (k * k)
    assert F(1, 2) < a**16
    assert 2 * 100 < 16**2
    error = 2 * a**660 + 126 * a**2640 + 127 * F(1, 10) ** 13
    loss = 448 * (F(43, 2) + 2 * F(49, 8) * 16 * 4 / 256) * error
    assert loss < 327
    assert 15 * 31 * 16 + 14 * 31 * 16 + 136 < 57 * 256


def _bill(tails):
    faults = (
        F(24, 100)
        * (410 * 256 + 650 * 768)
        * sum(
            (moment + 128) / _BETA ** (y // 8)
            for moment, y in zip(tails, (2185, 1912), strict=True)
        )
    )
    assert faults < F(33, 100)
    front = F(99999, 200000) * F(420**2, 420**2 + 286**2) - F(33, 100) * F(2, 3)
    assert front > F(12, 100)
    forbidden = F(14 * 128 * (2**32 - Q), 2**32)
    assert F(15, 16) ** 24 - 128 * forbidden > F(1, 5)
    loss = (
        F(3, 2) * (2 * 2 * F(49, 8) * 57 + 43008) / 512
        + 86016 * forbidden * F(16, 15) ** 8
    )
    assert 30270 - 327 - 420 - loss > 29380
    t = F(1, 1250)
    power = t * 11500 + 1 - (t * 86016) ** 2 / 1024
    assert power > 0 and 1250 / _series(power, 16) < 5
    assert 205 * 63 > 11500 + 5 * 64
    bound = F(12, 100 * 5 * 64 * 2**123)
    assert bound > 3 * F(1, 2**136) > F(245, 100 * 2**136) + F(1, 240 * 2**138)
    print("expected bad coordinates below", -(-1000 * faults // 1), "/ 1000")
    print("joint lower bound", bound * 2**136, "* 2^-136")


if __name__ == "__main__":
    _layout()
    _prices_and_hits()
    _small()
    _noise()
    _harmonics()
    _bill(_path())
