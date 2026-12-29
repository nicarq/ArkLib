from collections import Counter
from fractions import Fraction as Q
from math import log2

from maskfloor import pack_test
from middledeficit import verify as deficit
from thirdlayout import exception, high, mass, q

assert __debug__


def price():
    single = Counter(a * a for a in range(-8, 8))
    double = Counter(2 * a * a for a in range(-8, 8))
    denominator = Counter()
    numerator = Counter()
    for a, m in single.items():
        for b, n in double.items():
            denominator[a + b] += m * n
            numerator[a + b] += (160 * a + 480 * b) * m * n
    assert denominator[0] == 1
    data = [
        (k, top + k * denominator[k], denominator[k])
        for k, top in numerator.items()
        if k
    ]
    total = 16**640
    low = 0
    values = [1]
    keep = (Q(2**28 - 99, 2**28)) ** 640
    assert keep > Q(999, 1000)
    for n in range(1, 59900 - 28672 + 1):
        v = sum((a - n * b) * values[n - k] for k, a, b in data if k <= n)
        digit, remainder = divmod(v, n)
        assert not remainder and digit >= 0
        values.append(digit)
    for n, v in enumerate(values):
        low += v
        middle = 59900 - 28672 - n
        if middle <= 9632:
            charge = 1 + (9632 - middle) ** 2 // (9 * 448**2)
            assert 999 * (total - low) * (1 << charge) >= 1000 * total, (middle, charge)
        if middle == 3700:
            print("tail at 3700", -log2(float(Q(total - low, total))))
    return True


def check():
    pack_test()
    price()
    moment = deficit()
    Z = 3 * moment * Q(2**32, q) ** 512
    assert Z < 167
    retained = 1 - Q(472, 100000) - exception - high
    assert retained > Q(995, 1000)
    coefficient = 23 * retained - 3 - Z / 9
    assert coefficient > 1
    total = mass * coefficient / 2**22
    assert total > Q(1, 2**110)
    print("prefix log2", log2(float(mass)), "lower log2", log2(float(total)))
    print("The third exceedance alone exceeds 2^-110.")


if __name__ == "__main__":
    check()
