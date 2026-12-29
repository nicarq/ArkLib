from math import ceil

import bias
from kernel5 import density5, field_check
from powers5 import design
from rare5 import rare
from rates5 import RATES
from tail3 import Q, bigexp, q

from terminal import F, explow

assert __debug__


def rate(u):
    return max(
        [F(0)] + [F(v, 100) - F(t, 10**6) * (u - 1580000) for t, v in RATES.items()]
    )


def fallbackrate(u):
    return max(F(0), F(64) - F(60, 10**6) * (u - 1624000))


def scaled(t):
    return F(ceil(t * 10**100), 10**100)


def integrate(fns, price, step=2000):
    totals = [F(0)] * len(fns)
    last = 0
    for x in range(1780000, 3400000, step):
        y = price(x + step)
        v = F(Q, explow(y)) if y else 1
        for j, fn in enumerate(fns):
            totals[j] += scaled((v - last) * fn(x))
        last = v
        if not y:
            break
    assert last == 1
    return totals


def small():
    bias.herm(64, 4, 103, 1580000, 1780000, 27, "-1.8")
    assert F(4096, 100) * Q > bigexp(F("3.71"))
    term = F(Q, explow(F("95.992") + F("3.71") - F("1.80")))
    term += F(1, 2**52) * F(Q, explow(F("90.83") + F("3.71") - F("20.6")))
    term += F(1, q) * F(Q, explow(F(64) - F("9.36")))
    return term + F(1, 2**146) + F(1, 2**153)


if __name__ == "__main__":
    density5()
    field_check()
    b = small()
    r, pr, fb = rare()
    t = design(False)
    s = design(True)
    y = integrate(
        [pr, lambda x: min(t(x), s(x)) if x >= 1930000 else t(x)], rate
    ) + integrate([fb], fallbackrate)
    terms = [b, r] + y
    print("cost breakdown", *[float(t * bigexp(96) / Q) for t in terms])
    print("total", float(sum(terms) * bigexp(96) / Q))
    assert sum(terms) * bigexp(96) < F(38, 100) * Q
    assert F(38, 100) * F(4096, 100) * Q < explow(F(3))
