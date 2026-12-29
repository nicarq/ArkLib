from fractions import Fraction as F
from itertools import product

assert __debug__


def _calibrate(log_n, credit, divisor, frequency):
    n = 1 << log_n
    m = n * credit // 100000
    a = (divisor + 1) ** m * (40 * divisor) ** n
    b = 2 * divisor**m * (40 * divisor + 1) ** n
    assert b * frequency.denominator <= a * frequency.numerator
    if frequency.numerator == 1:
        assert b * (2 * frequency.denominator) > a
        label = f"2^-{frequency.denominator.bit_length() - 1}"
    else:
        smaller = frequency - F(1, 1000)
        assert b * smaller.denominator > a * smaller.numerator
        label = str(frequency)
    print(n, credit, m, divisor, label, flush=True)


def _small():
    checked = 0
    for values in product(range(3), repeat=4):
        paired = [F(x + y, 4) for x, y in zip(values, reversed(values), strict=True)]
        u = F(sum(values), 8)
        assert u == sum(paired) / 4
        scores = [sum(t) for t in product(paired, repeat=4)]
        for m in range(1, 5):
            actual = F(sum(score >= m for score in scores), len(scores))
            upper = (1 + 2 * u) ** 4 / 3**m
            assert actual <= upper
            checked += 1
    assert F(2, 2**148) + F(245, 100 * 2**136) <= F(24542, 10000 * 2**136)
    print("reduced thresholds", checked)


if __name__ == "__main__":
    _small()
    for row in [
        (18, 3700, 2, F(1, 2**974)),
        (18, 3000, 5, F(1, 2**181)),
        (18, 2550, 50, F(534, 1000)),
        (20, 2525, 100, F(527, 1000)),
        (18, 5000, 1, F(1, 2**3767)),
    ]:
        _calibrate(*row)
