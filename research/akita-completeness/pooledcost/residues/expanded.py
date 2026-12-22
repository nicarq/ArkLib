from fractions import Fraction as F
from functools import cache
from math import ceil, isqrt

from allowance import cap, fees, norms, price
from groups import CELLS, SUM, moments, physical, responses
from hinge import density, earlier, ev
from schedule import LIMIT, PPB, polynomials
from separation import ceiling, survival


@cache
def width(i):
    y = moments("res", (i,))[2]
    return 1 + isqrt(y.numerator * 10**20 // y.denominator)


def rows(b):
    return 4 if b in responses else 10


def worst(value, blocks):
    return sum(
        sum(sorted((value[i] for i in physical(b)), reverse=True)[: rows(b)])
        for b in blocks
    )


def extra(i, w, p):
    g, _, e, _, full = norms(i)
    d = 512 * CELLS[i]
    h = LIMIT * F(1, d)
    y = moments("res", (i,))
    mean = (
        w
        * sum(c * m * (20 / w) ** j for j, (c, m) in enumerate(zip(p, y, strict=True)))
        + h * e
    )
    assert mean >= 0
    spectral = w * ev(p, g * 20 / (w * d)) + h * full
    assert 0 <= spectral <= 2**96
    return earlier * (density * mean + F(1, 2**70)) - w * p[0]


def profile(blocks, u, a, p):
    add = worst({i: width(i) for i in range(5)}, blocks)
    k = SUM + add
    first = fees(u * SUM / k, p)
    unit = [extra(i, u * width(i) / k, p) for i in range(5)]
    new = u * F(add, k) * p[0] + worst(unit, blocks)
    assert new >= 0
    rest = F(1, 2**160)
    result = ceil((sum(first[:5]) + new + rest) * PPB)
    return result, ceil(new * PPB), ceil(1000 * first[-1])


def main():
    assert len(responses) == 8
    assert sum(rows(b) for b in range(12)) == 72
    print("base", SUM, "add", worst({i: width(i) for i in range(5)}, range(12)))
    for u, a, p in polynomials():
        cost, new, ratio = profile(range(12), u, a, p)
        budget = ceiling(F(cost + 1060207, PPB))
        lim = cap(u, a, budget) if budget >= 0 else -(10**6)
        t = ceil(survival(F(cost + 1060207, PPB) + price(u, a, 0)) * PPB)
        print(int(1000 * u), int(1000 * a), cost, new, ratio, budget, lim, t)


if __name__ == "__main__":
    main()
