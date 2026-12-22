from fixed_parity import curves
from conditional import price, moments, SCALE
from lowprofile import THRESHOLDS, SEL
from math import ceil, isqrt
from fractions import Fraction as F
import sys
import json

CUTS = [32, 40, 48, 56, 64, 72, 80]


def mixture(tab, k):
    bound = [ceil(max(row[k:])) for row in tab]
    knots = [224 * t for t in THRESHOLDS]
    if k >= 56:
        bound.pop(7)
        knots.pop(7)
        tab = tab[:7] + tab[8:]
    slopes = [F(x - y, v - u) for x, y, u, v in zip(bound, bound[1:], knots, knots[1:])]
    assert (
        slopes == sorted(slopes, reverse=True) and 1 >= max(slopes) and min(slopes) >= 0
    )
    assert bound[-1] == 0
    rates = []
    for h in range(129):
        rates.append(
            max(
                [F(0)]
                + [
                    F(row[h] - b, 14336 - t - b)
                    for b, t, row in zip(bound, knots, tab)
                    if t < 14336
                ]
            )
        )
    assert max(rates) <= 1
    for h, r in enumerate(rates):
        for t, b, row in zip(knots, bound, tab):
            assert row[h] <= (1 - r) * b + r * (14336 - t)
    return bound, rates


def verify(c, mu, target):
    assert len(c) == len(mu) == 13 and min(c[1:]) >= 0
    for h, y in enumerate(target):
        assert sum(F((64 - h) ** k, 64**k) * a for k, a in enumerate(c)) >= y * SCALE
    return sum(m * a for m, a in zip(mu, c)) / SCALE


if __name__ == "__main__":
    tab = curves()
    mus = moments(12)
    if "--build" in sys.argv:
        data = []
        for k in CUTS:
            bound, r = mixture(tab, k)
            data.append([[price(r, mu), price([x**2 for x in r], mu)] for mu in mus])
        json.dump(data, open("mixture.json", "w"))
    data = json.load(open("mixture.json"))
    assert len(data) == len(CUTS)
    for k, item in zip(CUTS, data):
        row, r = mixture(tab, k)
        assert len(item) == 3
        print("cut", k, row)
        for mu, (a, b) in zip(mus, item):
            p = verify(a, mu, r)
            q = verify(b, mu, [x**2 for x in r])
            print(
                "raw then reached mean/norm in ppm",
                *[
                    v
                    for s in [1, SEL]
                    for v in (ceil(10**6 * p * s), isqrt(ceil(10**12 * q * s) - 1) + 1)
                ],
            )
