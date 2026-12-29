from fractions import Fraction as F
from itertools import product
from math import comb, isqrt

from polynomial import Q

assert __debug__
_DENSITY = F(2**32, Q) ** 128


def _parity(groups, x):
    size = 128 // groups
    even = sum(comb(size, i) * x**i for i in range(0, size + 1, 2))
    odd = sum(comb(size, i) * x**i for i in range(1, size + 1, 2))
    assert even >= odd and size * groups == 128
    return even**groups / (2**98 * x**31)


def _four():
    counts = [0] * 5
    for taps in product((-1, 0, 1), repeat=4):
        if sum(taps) % 4 == 0:
            counts[sum(abs(x) for x in taps)] += 1
    assert counts == [1, 0, 12, 0, 8]
    x = F(262, 1000)
    return (1 + 12 * x**2 + 8 * x**4) ** 128 / (2 ** (129 * 4) * x ** (31 * 4))


def _factors(rows):
    assert rows in (1, 2, 4)
    p = [
        F(1),
        _parity(16, F(325, 1000)),
        _parity(32, F(382, 1000)),
        F(1, 2**98),
        _four() if rows == 4 else F(1, 2**129),
    ]
    factors = [_DENSITY * x for x in p]
    if rows != 1:
        return factors
    scale = 2**192
    roots = [
        F(isqrt(scale**2 * x.numerator // x.denominator) + 1, scale) for x in factors
    ]
    assert all(y * y >= x for y, x in zip(roots, factors, strict=True))
    return roots


def _mass(h, step, w):
    base = F(h + 1, h)
    return sum(base ** (w * x * x) for x in range(-8, 8, step)) * step / 16


def _price(h, n, rows):
    def grid(step):
        return (_mass(h, step, 1) * _mass(h, step, 2) ** 3) ** n

    z = grid(1)
    b = max(_mass(h, 2, w) / _mass(h, 1, w) - 1 for w in (1, 2))
    assert 0 <= b <= 1
    codes = [(((1 + b) ** 8 + (1 - b) ** 8) / 2) ** 16]
    codes.extend(grid(step) / z for step in [2, 4, 8, 16])
    assert codes[-1] * z == F(h + 1, h) ** (448 * n)
    return sum(c * p for c, p in zip(codes, _factors(rows), strict=True))


def _tiny():
    points = list(product(range(4), repeat=2))
    masks = ((1, 0), (-1, 0), (0, 1), (0, -1))

    def apply(x, m):
        return (x[0] * m[0] - x[1] * m[1]) % 4, (x[0] * m[1] + x[1] * m[0]) % 4

    def packed(x):
        return (x[0] + x[1]) % 4, (x[1] - x[0]) % 4

    def law(x):
        return [apply(packed(x), m) for m in masks]

    def test(x, y, b):
        energy = sum(
            w * ((u + v + t) % 4 - 2) ** 2
            for u, v, t, w in zip(x, y, b, (1, 2), strict=True)
        )
        return 2**energy

    def cost(x, y, b):
        return sum(test(a, c, b) for a in law(x) for c in law(y))

    ref = {x: cost(x, x, (0, 0)) for x in points}
    for x, y, b in product(points, repeat=3):
        v = cost(x, y, b)
        assert 2 * v <= ref[x] + ref[y]
    joint = sum(ref.values()) * len(points)
    independent = sum(cost(x, y, (0, 0)) for x, y in product(points, repeat=2))
    assert joint > independent
    print(
        "dependent mask checks",
        len(points) ** 3,
        "repeat",
        joint,
        "independent",
        independent,
    )


def _check():
    _tiny()
    assert _four() < F(1, 2**161)
    for n, rows, h, limit in (
        (32, 4, 76, 1919),
        (32, 4, 80, 1574),
        (30, 4, 80, 1543),
        (30, 2, 80, 8515029),
        (30, 2, 92, 1407),
        (30, 1, 210, 1080),
    ):
        ratio = _price(h, n, rows)
        milli = (1000 * ratio.numerator + ratio.denominator - 1) // ratio.denominator
        print("singles", n, "rows", rows, "h", h, "ratio in thousandths", milli)
        assert milli == limit, (milli, limit)
    assert _price(80, 30, 2) > 2**13
    assert (
        F(2**157) * _price(76, 32, 4) * (_mass(76, 1, 1) * _mass(76, 1, 2) ** 3) ** 32
        < F(77, 76) ** 14336
    )


if __name__ == "__main__":
    _check()
