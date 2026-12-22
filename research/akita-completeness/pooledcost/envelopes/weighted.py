from fractions import Fraction as F
from math import ceil, floor

from choices import DELTA, EXCEPTION, RESERVE, RETRY, B
from cutoffs import CUBICS, polynomial
from direct import charges, lines
from schedule import LIMIT, PPB

ROWS = (
    (3, 820, 585),
    (3, 813, 602),
    (3, 795, 655),
    (4, 813, 602),
    (4, 813, 602),
    (4, 795, 655),
    (5, 805, 625),
    (5, 795, 655),
    (5, 785, 690),
    (5, 785, 690),
    (5, 765, 785),
    (5, 765, 785),
    (5, 755, 850),
    (6, 765, 785),
    (6, 765, 785),
    (6, 755, 850),
    (6, 755, 850),
    (6, 755, 850),
    (6, 755, 850),
    (7, 755, 850),
    (7, 755, 850),
    (8, 755, 850),
    (9, 755, 850),
    (9, 755, 850),
    (9, 755, 850),
    (9, 755, 850),
    (9, 755, 850),
)


def main():
    p, m = polynomial(next(row for row in CUBICS if row[0] == 180))
    target = F(180, 1000) - 1 / m
    inputs = {(i, k, t): (q, a) for q, a, i, k, t in lines()}
    print("tangent slope and zero", m, target)
    print(
        "cut in thousandths, row, scales, D, image multiple in millionths, covered and budget ppb"
    )
    for n, row in enumerate(ROWS):
        q, a = inputs[row]
        r = F(25 * n, 1000)
        d = q - a * (B + r + target)
        assert d > 0 and 0 < a / d <= LIMIT
        rate = a / (m * d)
        k = charges(tuple(z * rate for z in p))
        image = ceil(PPB // 1000 * a / RETRY)
        assert F(image, PPB // 1000) * RETRY >= a
        base = EXCEPTION + F(k, PPB) + RETRY * DELTA
        budget = floor((RESERVE - base) * d * PPB / RETRY)
        assert budget > 0
        assert (
            base + RETRY * F(budget, PPB) / d
            <= RESERVE
            < base + RETRY * F(budget + 1, PPB) / d
        )
        print(25 * n, *row, d, image, k, budget)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    main()
