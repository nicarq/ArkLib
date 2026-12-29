from collections import Counter
from fractions import Fraction
from functools import cache
from itertools import product

import affine_profile as profile
import joint_entropy as joint
import shift_budget as direct
from polynomial import Q

assert __debug__
_PRIMARY = 8 * (1024 + 178)
_SECONDARY = 8 * (1024 + 169)
_THRESHOLD = direct.BAND * 39 // 40
_SECTIONS = ((80, 5, False), (160, 4, True), (272, 5, True))
_CERTIFICATES = (
    (32, 1, 29250, 80, 192),
    (32, 4, 29000, 80, 512),
    (32, 16, 28300, 80, 1024),
    (64, 1, 28650, 80, 256),
    (64, 4, 28300, 80, 640),
    (64, 16, 27400, 80, 1280),
    (128, 1, 27400, 80, 512),
    (128, 4, 26900, 96, 640),
    (128, 16, 25800, 96, 1600),
    (192, 1, 26200, 96, 512),
    (192, 4, 25550, 112, 768),
    (192, 16, 24000, 112, 2048),
    (256, 1, 24850, 112, 640),
    (256, 4, 24050, 128, 1024),
    (256, 16, 21500, 160, 2048),
    (384, 1, 22100, 144, 768),
    (384, 4, 20100, 160, 1600),
    (384, 16, 15050, 144, 3000),
)


def _excess(x):
    return max(0, 2 * x * x - 43)


@cache
def _digits(n):
    mass = Counter(map(_excess, range(-8, 8)))
    powers = [(e, count) for e, count in mass.items() if e]
    result = [mass[0] ** n]
    for i in range(1, 85 * n + 1):
        total = sum(
            ((n + 1) * e - i) * count * result[i - e] for e, count in powers if i >= e
        )
        coefficient, rem = divmod(total, i * mass[0])
        assert coefficient >= 0 and not rem
        result.append(coefficient)
    assert len(result) == 85 * n + 1 and sum(result) == 16**n
    return result


@cache
def _bins(m, c):
    assert 0 < c <= m and m % c == 0
    grid = [0] * ((85 * m + 49) // 50 + 1)
    for i, v in enumerate(_digits(m // c)):
        grid[(i * c + 49) // 50] += v
    assert sum(grid) == 16 ** (m // c)
    return [0] + profile._hull(joint._tail(grid))[:-1]


@cache
def _entry(n, small, h, t):
    assert t in profile._RATES and h >= 0
    prices = direct._prices(small)
    return max(
        prices[min(h + i, len(prices) - 1)] - t * 125000 * y
        for i, y in enumerate(profile._scores(n, 0, 1, False))
    )


def _joint_charge(n, small, h, b, t, v):
    return max(_entry(n, small, h + i, t) - v * score for i, score in enumerate(b))


def _certificate(m, c, level, t, w):
    v = w * 10000
    b = _bins(m, c)

    def price(h):
        return (
            _PRIMARY * t * 125000
            + _SECONDARY * v
            + sum(
                count * _joint_charge(n, small, h, b, t, v)
                for count, n, small in _SECTIONS
            )
        )

    assert level % 50 == 0
    a = price(level // 50)
    up = price(level // 50 + 1)
    assert a <= _THRESHOLD < up
    return a, up


def _reduced():
    for n in range(4):
        mass = Counter(sum(map(_excess, s)) for s in product(range(-8, 8), repeat=n))
        assert _digits(n) == [mass[i] for i in range(85 * n + 1)]
    q = 5
    points = list(product(range(q), repeat=2))
    grid = Counter(points)
    assert len(grid) == q * q
    ranks = Counter()
    missed = 0

    def value(p):
        return (1 + sum(p)) ** 4

    upper = sum(map(value, points))
    for a, b, c, d in product(range(q), repeat=4):
        z = [((a * x + b * y + 1) % q, (c * x + d * y + 3) % q) for x, y in points]
        rank = {1: 0, q: 1, q * q: 2}[len(set(z))]
        ranks[rank] += 1
        constant = [len({x[i] for x in z}) == 1 for i in range(2)]
        if rank == 2:
            assert Counter(z) == grid
        movable = [i for i, fixed in enumerate(constant) if not fixed]
        if len(movable) < 2:
            assert len(set(z)) == q ** len(movable)
            continue
        joint_mass = sum(map(value, z))
        missed += joint_mass > upper
        doubled = sum(((1 + 2 * x) ** 4 + (1 + 2 * y) ** 4) for x, y in z)
        assert 2 * joint_mass <= doubled
        assert doubled == 2 * q * sum((1 + 2 * x) ** 4 for x in range(q))
    assert set(ranks) == {0, 1, 2} and missed > 0
    print(
        "reduced ranks",
        sorted(ranks.items()),
        "product comparison fails",
        missed,
        flush=True,
    )


def _check():
    assert Fraction(1 << 32, Q) ** 38400 < 2
    assert _THRESHOLD == 499200000000
    assert 2**168 * (Fraction(245, 100 * 2**136) - Fraction(1, 2**160)) > 1
    _reduced()
    assert profile._ceiling(0, 1, False, 1) == 30100
    for m, c, level, t, v in _CERTIFICATES:
        a, up = _certificate(m, c, level, t, v)
        cap = 30100 - 50 * ((85 * m + 49) // 50)
        print(
            "omitted",
            m,
            "sets",
            c,
            "cap only",
            max(-1, cap),
            "level",
            level,
            "price",
            a,
            "next",
            up,
            flush=True,
        )


if __name__ == "__main__":
    _check()
