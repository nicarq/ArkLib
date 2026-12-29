from collections import Counter
from fractions import Fraction as F
from itertools import product
from math import isqrt

from mask_weight import _DENSITY, _code, _grid, _mass, _syndrome, _twelve

assert __debug__


def _energy(x, y):
    return ((x + 2) % 5 - 2) ** 2 + 2 * ((y + 2) % 5 - 2) ** 2


def _small():
    rates = [F(5, 4), F(3, 2), F(2), F(4)]
    prices = [
        [(b**j - 1) / (b**k - 1) for k in range(1, 13)]
        for b in rates
        for j in range(13)
    ]

    def rate(i, j, t):
        if t <= 0:
            return 1
        if t > 12:
            return 0
        return prices[13 * i + j][t - 1]

    cost = Counter()
    for a, b, c, d in product(range(5), repeat=4):
        r = 2 if (a * d - b * c) % 5 else int(any((a, b, c, d)))
        pairs = Counter(
            (_energy(x, y), _energy(a * x + b * y + 1, c * x + d * y + 2))
            for x, y in product(range(5), repeat=2)
        )
        left = Counter()
        right = Counter()
        for (x, y), n in pairs.items():
            left[x] += n
            right[y] += n
        hit = sum(n for (x, y), n in pairs.items() if x + y >= 17)
        independent = F(
            sum(
                n * m for x, n in left.items() for y, m in right.items() if x + y >= 17
            ),
            25,
        )

        def band(steps, rs, pairs=pairs):
            tot = F()
            for key in {y // steps for x, y in pairs}:
                z = [(x, n) for (x, y), n in pairs.items() if y // steps == key]
                p = sum(n for x, n in z)
                t = 17 - min(12, (key + 1) * steps - 1)
                tot += min([F(p)] + [sum(n * rate(i, x, t) for x, n in z) for i in rs])
            return tot

        exact = band(1, range(4))
        coarse = band(3, range(4))
        fixed = band(1, [0])
        assert hit <= exact <= min(coarse, fixed)
        cost[r, "n"] += 1
        cost[r, "bad"] += int(independent < hit)
        cost[r, "fine"] += int(exact < coarse)
        cost[r, "rates"] += int(exact < fixed)
        cost[r, "tight"] += int(exact == hit)
    for r, expected in enumerate(
        [(1, 0, 1, 0, 0), (144, 66, 140, 92, 0), (480, 172, 480, 464, 0)]
    ):
        assert (
            tuple(cost[r, name] for name in ("n", "bad", "fine", "rates", "tight"))
            == expected
        )
        print("reduced rank", r, expected)


def _full(h, bits):
    p32 = _syndrome(32)
    g2, g4, g8, g16 = (_grid(j, h, 128) for j in (2, 4, 8, 16))
    terms = [
        (_code(1, 8, h), p32 * 2048),
        (g2, p32 * 128),
        (g2 * _code(2, 64, h), p32),
        (g4, _syndrome(64)),
        (g8, F(1, 2**98)),
        (g16, F(1, 2**129)),
    ]
    assert _twelve(h) < 4
    threshold = F(h + 1, h) ** 57102
    z2 = (_mass(h, 1, 1) * _mass(h, 1, 2) ** 3) ** 256
    assert 2**bits * z2 <= threshold < 2 ** (bits + 1) * z2
    tolerance = F(5, 8 * 2**74)
    assert F(12 * 2 ** (bits - 160), 2**bits) + tolerance**2 / 432 < F(1, 2**156)
    scale = 2**192
    losses = []
    for b in range(9, 15):
        lo = 0
        for mass, p in terms:
            x = (mass * _DENSITY ** (2 * b)) ** 2 * p**b
            lo += isqrt(scale**2 * x.numerator // x.denominator)
        d = -1
        while F((lo + 6) * 4 ** (d + 1), scale) <= tolerance:
            d += 1
        assert F(lo * 4 ** (d + 1), scale) > tolerance
        losses.append(d)
    print(h, bits, losses, flush=True)
    return losses


if __name__ == "__main__":
    _small()
    assert _full(80, 180) == [-1, -1, 8, 12, 17, 21]
    assert _full(86, 178) == [-1, 0, 8, 13, 17, 22]
    assert _full(88, 177) == [-1, 4, 9, 13, 17, 22]
    assert _full(100, 169) == [0, 5, 9, 13, 18, 22]
