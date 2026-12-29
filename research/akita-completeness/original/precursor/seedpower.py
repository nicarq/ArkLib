import sys
from functools import cache
from math import ceil, factorial, log
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "terminal"))

import aggregate
import separate4
from law import F, exp, image, p, rr

from terminal import Q, explow

assert __debug__
N = 10**6
UNIT = 10**24
BINS = 16
LEVELS = (40, 60, 74)
EXPONENTS = (F("64.04"), F("86.21"), F("95.26"))


@cache
def histogram():
    rows = [
        tuple(map(int, line.split()))
        for line in Path("listbins.hist").read_text().splitlines()
    ]
    assert all(0 <= x <= 6000 * BINS and n >= 0 for x, n, _ in rows)
    assert sum(n for _, n, _ in rows) == p
    return [(x, n) for x, n, _ in rows if n]


@cache
def moment(k):
    return sum(n * (x + 4 * BINS + 1) ** k for x, n in histogram())


@cache
def smooth(t):
    v = t / BINS
    assert t * 6005 < 6
    terms = [moment(k) * v**k / factorial(k) for k in range(41)]
    y = (sum(terms) + terms[-1]) / p
    return F(ceil(UNIT * y), UNIT)


def field_envelope(t):
    return image(t, True)


def extra(st):
    s = F(st, N)
    m = image(s, False) ** 32 * image(2 * s, False) ** 96
    penalty = F(3, 8) + F(2, 10**5)
    cost = exp(3 * (1700000 * s + penalty), True)
    for smooth_row, n, d in ((False, 2, 3), (True, 1, 3), (True, 1, 1)):
        for c, w in ((32, 1), (96, 2)):
            t = s * d * w
            hi = smooth if smooth_row else field_envelope
            if smooth_row:
                assert hi(t) >= exp(t * (F(27487, 16) + 4), True)
            assert (rr * hi(2 * t) / hi(t) ** 2) ** 8 <= 9
            cost *= hi(t) ** (n * c * (3 // d))
    y = cost / m**24
    k = ceil((log(y.numerator) - log(y.denominator)) * 1000 / 3) + 1
    assert y < exp(F(3 * k, 1000), False)
    return F(k, 1000)


def point_price(x):
    excess = max(0, x - 1700000)
    t = max(r - F(s * excess, N) for s, r in zip(LEVELS, EXPONENTS, strict=True))
    price = F(Q, explow(t)) if t > 0 else exp(-t, True)
    return min(1, separate4.COIN * price)


def verify():
    aggregate.check_variance()
    for st in LEVELS:
        fee = extra(st)
        print("opening", st, float(fee), flush=True)
        aggregate.charges[st] = fee
    for st in LEVELS:
        for n in (1, 2, 3):
            for improved in (True, False):
                assert aggregate.fallback(st, n, improved) >= Q
    for cut, price in enumerate(EXPONENTS, 1):
        total = aggregate.run(LEVELS[:cut], "worst")
        assert total * 4096 * aggregate.expower(price) < Q**2
    assert separate4.COIN == F(200, 4096)
    assert separate4.total(point_price=point_price) < F(335, 1000)
    assert separate4.total(native=True, point_price=point_price) < F(463, 1000)


if __name__ == "__main__":
    verify()
