from fractions import Fraction as F

from directions import lines, price
from erased import b0, exponent
from guarded import kernels, opening
from multipliers import FIELD, Q
from pairs import PENALTY
from rotation import dimensions


def paired(b, delta, k):
    s, r, d = dimensions(b, delta, k)
    n = 1408 - (64 if b == 6 else 96) - 11 * k
    assert s == 2 * n - 2048 + delta and d == (2047 if b == 6 else 511)
    t = (8 * s - d) // 2
    assert 0 < r <= t
    a = PENALTY ** (4 * (delta - 2 * k))
    first = 2 * lines(8) * a * (F(1, 4**r) + F(Q + 1, 4**t))
    second = F(4 * Q**16, 4 ** (8 * s - d)) * a
    ratio = F(Q**16, 4 ** (4 * s)) * a
    assert 0 < ratio < 1
    high = 4 * 4**d * ratio**2 / (1 - ratio)
    return first + second + high


def main():
    assert FIELD == Q**4 and Q == 2**32 - 99
    costs = []
    print("deficit cap, cases, exponents for blocks 6, 7 to 9, 15, 29")
    for d in range(21):
        for k in range(d // 2 + 1):
            costs.append(
                (paired(6, d, k), paired(7, d, k), sum(price(d, k)), sum(b0(d, k)))
            )
        values = [exponent(max(a)) for a in zip(*costs, strict=True)]
        print(d, len(costs), *values)
        assert min(values[0], values[1], values[3]) >= (80 if d < 20 else 54)
        assert values[2] >= 40
    assert len(costs) == 121
    moment, restore = kernels()
    assert 2 < restore
    raised = moment + F(1, 2**16)
    k = 478
    charge = 3 * 192 * Q**3 * FIELD**8 * raised**185 * 2**k
    print(
        "sixteenth moment, raised, exponent at largest quota",
        moment,
        raised,
        exponent(charge),
    )
    assert charge * 2**437 < 1
    assert opening(20, raised, F(2)) >= 107


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    main()
