from fractions import Fraction as F
from math import floor

from coefficients import KEEP, MILLI, PALETTE, guides
from columns_paid import CENTER, GAIN, OPTIONS, RATE_DEN, constants, placement, radius
from cutoffs import CUBICS, polynomial
from discount import B
from offers import RATE


def main():
    inputs, rates = guides()
    bills = constants(placement(), inputs, OPTIONS)
    _, m = polynomial(next(row for row in CUBICS if F(row[0], 1000) == CENTER))
    b = F(KEEP, MILLI)
    rows = []
    for l, a, d in rates:
        for u, v in PALETTE:
            rows.append((b * l * F(v, 1000), b * a * F(u, 1000), b * d))
    assert len(rows) == 135 and len(bills) == 26
    eta = min([x for _, x, _ in rows] + [F(a, RATE_DEN) for _, _, a, _ in bills])
    assert eta > 0 and m > 0
    print("tangent slope, common coefficient, gap multiplier", m, eta, m / eta)
    tick = [F(i, 4) for i in range(4)]
    print("residual in thousandths and V in millionths for payments 0, 1/4, 1/2, 3/4")
    for x in range(-200, 601, 20):
        terms = []
        for t in tick:
            maximum = max(
                (d + t * eta / m - a * (B + F(x, 1000) + CENTER)) / l
                for l, a, d in rows
            )
            y = floor(maximum * 10**6)
            assert (
                min(
                    l * F(y, 10**6) + a * (B + F(x, 1000) + CENTER) - d
                    for l, a, d in rows
                )
                <= t * eta / m
            )
            terms.append(y)
        print(x, *terms)
    print("power, shift and radii for payments 0, 1/4, 1/2, 3/4")
    for key, cost in bills.items():
        d, s, a, t = key
        rs = [radius(key, cost - j * eta / m) for j in tick]
        for j, r in zip(tick, rs, strict=True):
            assert (
                cost + F(a, RATE_DEN) * CENTER + F(t * r, GAIN) ** d - RATE
                <= j * eta / m
            )
        print(d, s, *rs)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    main()
