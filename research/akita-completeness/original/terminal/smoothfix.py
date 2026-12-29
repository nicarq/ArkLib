from fractions import Fraction as F
from math import ceil, factorial

from tail3 import test_grid

assert __debug__
test_grid()


def s(x, n):
    return sum((-1) ** j * x ** (2 * j + 1) / factorial(2 * j + 1) for j in range(n))


def sine(h, d, up):
    h = min(d - h, h)
    if 2 * h == d:
        return F(1)
    return s((F(1571, 500) if up else F(314, 100)) * h / d, 7 if up else 8)


def proof():
    total = 0
    for j, b in enumerate((213, 406, 30, 27, 27, 27)):
        b = F(b, 100)
        p = 2**32 - 99
        n = 32**j
        a = 16 * abs(round(F(p, 32 * n)) - F(p, 32 * n)) + F(16 * (n - 1), 31 * n)
        d = ceil(16 / a)
        for h in range(1, d):
            assert b * sine(h, d, True) <= F(1024, h**2) * F(500, 1571) ** 2
        assert sum(h * b * sine(h, d, True) for h in range(1, d)) <= 512 * F(500, 1571)
        gain = sum(b * sine(h, d, False) for h in range(1, d))
        total += F(512, 3) + 16 * a - gain
        print(j, d, float(gain))
    print("L1 per row", float(224 * total))
    assert 224 * total < 237500


if __name__ == "__main__":
    proof()
