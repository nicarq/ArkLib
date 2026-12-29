from fractions import Fraction as F
from math import comb

assert __debug__
P = 2**32 - 99
CELLS = 30
BUDGET = 2 * 255 + 10 - 2 * 128
WEIGHTS = (8,) + (1,) * 14 + (3,)


def certificate(width, count):
    start = 10 if width == 128 else 9
    costs = [F(BUDGET, count)] * count + [F(0)] * (CELLS - count)
    d = [F(width * j) for j in range(5)]
    values = []
    for i, cost in enumerate(costs):
        exponent = 128 * (CELLS - i) - (128 // width) * sum(costs[i:]) - 32 * d[4]
        values.append(exponent)
        for j in range(1, 5):
            d[j] = (d[j] + cost + d[j - 1]) / 2
    sample = values[start : start + len(WEIGHTS)]
    assert len(sample) == len(WEIGHTS)
    return sum(x * y for x, y in zip(sample, WEIGHTS)) / sum(WEIGHTS)


def check():
    assert BUDGET == 264 and 255 + 10 - 128 <= BUDGET
    for width in (128, 64):
        least = min(certificate(width, n) for n in range(1, CELLS + 1))
        print("active dimension", width, "minimum saving", float(least))
        assert least > 228
    miss = F(4, 2**128)
    last = F(1 + 25 * 4, 2**228)
    cost = 3 * (comb(CELLS, 2) * miss**2 + last)
    assert cost < F(1, 2**219)
    density = F(2**32, P) ** (4 * 256)
    assert density < 2
    assert 4 * cost * density < F(1, 2**216)


if __name__ == "__main__":
    check()
