from fractions import Fraction as F
from functools import cache
from math import ceil, comb

from groups import CELLS, REF, TARIFF
from hinge import density, earlier
from partial_rank import CAPS, loss
from phase_cost import FIELD, removed
from plane_prices import monomial
from rowbounds import upper_root
from window_prices import SCALE, SHARE

CASES = {
    508: (64, 6, 15),
    800: (90, 6, 55),
    1100: (90, 4, 85),
    1400: (90, 4, 85),
    1700: (90, 4, 65),
    1900: (90, 4, 70),
    2048: (75, 4, 65),
    2150: (90, 4, 80),
    2250: (90, 4, 115),
    2350: (90, 4, 190),
    2400: (105, 4, 280),
    2450: (120, 4, 520),
}
WIDTHS = tuple(CASES)
RATE = 10**12


def combine(a, b):
    return tuple(
        sum(comb(i, j) * a[j] * b[i - j] for j in range(i + 1)) for i in range(len(a))
    )


@cache
def polynomial(c, k):
    a, b = 426699, 215154
    values = [
        ((1000 * z - a) * 400**2 - b * t * 400 - c * t**2) * 400 ** (k - 2)
        for t, z in enumerate(TARIFF[3], start=-4816)
    ]
    d = max(
        [0]
        + [ceil(F(v, t**k)) for t, v in enumerate(values, start=-4816) if t and v > 0]
    )
    assert all(v <= d * t**k for t, v in enumerate(values, start=-4816))
    den = 1000 * 512 * CELLS[3]
    return tuple(F(u, den) for u in (a - REF[3], b, c, d))


@cache
def envelope(c, k, power, origin):
    a, b, h, d = polynomial(c, k)
    poly = (a - origin / 8, b, h)
    sums = [F(1)]
    moments = [F(1)]
    for _ in range(power):
        prev = sums
        sums = [F(0)] * (len(prev) + 2)
        for i, x in enumerate(prev):
            for j, y in enumerate(poly):
                sums[i + j] += x * y
        moments.append(sum(x * monomial(j)[0] for j, x in enumerate(sums)))
    for _ in range(3):
        moments = combine(moments, moments)
    norm = (8 * sum(abs(x) * monomial(i)[1] for i, x in enumerate(poly))) ** power
    first, second = monomial(k)
    return moments[-1], norm, 8 * d * first, 8 * d * second


def quote(cap, c, k, power, origin, h=None):
    if cap == 508:
        g = F(12, FIELD)
        z = F()
    else:
        _, _, x, y, z = loss(cap)
        g = x + y
    avg, norm, rest, tail = envelope(c, k, power, origin)
    if h is None:
        h = upper_root(earlier * (density * avg + (g + z) * norm) / SHARE, power, 1000)
    slope = power * h ** (power - 1)
    weight = origin + h * (power - 1) / power
    a = earlier * (density * (avg / slope + rest) + g * (norm / slope + tail)) / SHARE
    b = earlier * z * (norm / slope + tail) / SHARE
    assert min(a, b, weight) >= 0
    return tuple(ceil(t * SCALE) for t in (weight, a, b))


@cache
def case(cap):
    c, k, t = CASES[cap]
    power = 4 if cap == 508 else 2
    origin = F(1, 4)
    h = (F(t, 10) - origin) * power / (power - 1)
    assert h > 0
    return quote(cap, 1000 * c, k, power, origin, h)


def single():
    return quote(2048, 64000, 4, 2, F(1, 4))


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    assert WIDTHS[1:] == CAPS
    assert 128 * 8**128 * removed(176, 16) < F(1, 2**64)
    print("block 14 individual, three prices in trillionths", *single())
    print(
        "width, quadratic coefficient in thousandths, correction power, target in ten-thousandths, three prices in trillionths"
    )
    for w in WIDTHS:
        print(w, *CASES[w], *case(w))
