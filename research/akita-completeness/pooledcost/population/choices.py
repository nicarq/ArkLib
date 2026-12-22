from fractions import Fraction as F
from functools import cache
from math import ceil, floor

from allowance import fees
from coefficients import PALETTE
from discount import DELTA, RESERVE, RETRY, B
from schedule import PPB, polynomials
from separation import image, response
from weights import LOSS, apply, front, integrate_response

EXCEPTION = F(2307, PPB)
BUDGET = floor(PPB * ((RESERVE - EXCEPTION) / RETRY - DELTA))
DEFAULT = F(839, 1000)
CENTER = F(3, 5)


@cache
def constant(center):
    p = next(p for u, a, p in polynomials() if u == 1 and a == center)
    amounts = fees(F(1), p)
    return ceil(PPB * sum(amounts[:5])), ceil(PPB * amounts[4])


def payment(alpha, center):
    upper, lost = constant(center)
    return ceil(alpha * upper + (1 - alpha) * lost)


def residual(alpha, center, r):
    if alpha == 1:
        return 44 * max(0, B + r - center)
    return (1 - alpha) * image(max(0, alpha * (B + r - center) / (1 - alpha)))


def free(alpha, center):
    return floor((F(23, 50) * (1 - alpha) / alpha + center - B) * 10**6)


def limit(fee):
    lo, hi = 0, 10**7
    while lo + 1 < hi:
        mid = (lo + hi) // 2
        if response(F(mid, 10**9)) <= F(fee, PPB):
            lo = mid
        else:
            hi = mid
    assert response(F(lo, 10**9)) <= F(fee, PPB) < response(F(hi, 10**9))
    return lo


def main():
    if not __debug__:
        raise RuntimeError("Enable assertions")
    print("allowance in ppb", BUDGET)
    for top in (DEFAULT, F(1)):
        paid = payment(top, CENTER)
        budget = BUDGET - paid
        print("upper scale, charge and budget ppb", top, paid, budget)
        ceiling = limit(budget)
        print("scaled moment threshold in billionths", ceiling)
        for a, l in PALETTE:
            alpha = F(a, 1000)
            if alpha > top:
                continue
            r = free(alpha, CENTER)
            assert residual(alpha, CENTER, F(r, 10**6)) == 0
            assert residual(alpha, CENTER, F(r + 1, 10**6)) > 0
            m = ceiling * 1000 // l
            assert response(F(m * l, 10**12)) <= F(budget, PPB)
            print(
                "zero through millionths, raw moment in ppb, image and response scales",
                r,
                m,
                a,
                l,
            )
    rates = [integrate_response(pair) for pair in [*front(), (0, 0)]]
    print("image, response scales, X through 19 and 47 deficits in ppb")
    for a, l in PALETTE:
        rate = F(l, 1000)
        values = [
            ceil(PPB * (LOSS + apply(data, lambda x, rate=rate: response(rate * x))))
            for data in rates
        ]
        print(a, l, values[-1], max(values))
    print("upper scale, center, charge in ppb, zero through millionths, budget ppb")
    for a, c in (
        (755, 600),
        (813, 600),
        (839, 600),
        (839, 660),
        (839, 700),
        (900, 700),
        (1000, 700),
    ):
        alpha = F(a, 1000)
        center = F(c, 1000)
        paid = payment(alpha, center)
        print(a, c, paid, free(alpha, center), BUDGET - paid)


if __name__ == "__main__":
    main()
