from fractions import Fraction as F
from math import ceil

from erased import b0, exponent
from guarded import kernels, opening
from multipliers import Q
from pairs import PENALTY
from rotation import dimensions, loss


def lines(n):
    return (Q**n - 1) // (Q - 1)


def price(delta, k):
    s, _, d = dimensions(15, delta, k)
    assert s == 566 + delta - 22 * k and d == 2558
    single = delta - 2 * k
    a = PENALTY ** (4 * single)
    cut = ceil(F(2660 + 854 * single, 20))
    large = (8 * s - d) // 2
    assert 0 < cut <= large
    evals = 2 * lines(8) * a * (F(1, 4**cut) + F(Q + 1, 4**large))
    rank_two = 2 * lines(3) * lines(16) * a**2 / 4 ** (8 * s - d)
    fixed = 2 * lines(2) * lines(8) * a / 4 ** (8 * s - d - cut + 1)
    extra = d + cut - 1
    spread = 4 * Q**32 * a**2 / 4 ** (12 * s - extra)
    b = Q**16 * a / 4 ** (4 * s)
    assert 0 < b < 1
    tail = 4 * 4**extra * b**3 / (1 - b)
    return evals, rank_two, fixed, spread, tail


def main():
    assert Q == 2**32 - 99 and PENALTY == F(63, 100) * 2**22
    assert F(Q, Q - 1) ** 8 < 2
    costs = []
    print("cap, cases, one, two, fixed, spread, tail, total exponents")
    for d in range(21):
        costs.extend(price(d, k) for k in range(d // 2 + 1))
        if d in (0, 10, 12, 13, 14, 15, 16, 17, 18, 19, 20):
            print(
                d,
                len(costs),
                *(exponent(max(x)) for x in zip(*costs, strict=True)),
                exponent(max(map(sum, costs))),
            )
    assert len(costs) == 121 and max(map(sum, costs)) * 2**40 < 1
    moment, restore = kernels()
    for d, b in ((15, 107), (16, 105), (17, 86), (18, 67)):
        assert opening(d, moment, restore) >= b
    for cap in (13, 14, 15):
        last = exponent(
            max(sum(b0(d, k)) for d in range(cap + 1) for k in range(d // 2 + 1))
        )
        fees = [exponent(loss(b, cap)[2]) for b in (6, 7)]
        print("cap, B0 exponents in blocks 6, 7–9, 29", cap, *fees, last)
        assert min(*fees, last) >= (160 if cap <= 14 else 80)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    main()
