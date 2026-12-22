from fractions import Fraction as F
from math import factorial

from live_labels import POWERS, WINDOWS
from rowbounds import Q
from sparse_orders import exponent, through


def fourier(k):
    x = F(31415926 * min(k, 16 - k), 16 * 10**7)
    low = sum((-1) ** i * x ** (2 * i + 1) / factorial(2 * i + 1) for i in range(6))
    root = F(2236067, 10**6)
    assert low > 0 and root**2 < 5
    return 1 / (4 * root * low)


def coefficient():
    def arctan(k, n):
        return sum(F((-1) ** j, (2 * j + 1) * k ** (2 * j + 1)) for j in range(n))

    assert F(31415926, 10**7) < 16 * arctan(5, 12) - 4 * arctan(239, 11)
    odd = sum(fourier(k) for k in range(1, 16, 2))
    even = sum(fourier(k) for k in range(2, 16, 4))
    assert odd <= F(2046, 1000) and even <= F(827, 1000)
    factor = F(736, 1000)
    assert (odd + even) * max(odd / 8, even / 4) < factor
    return factor


def main():
    r = coefficient()
    density = F(2**32, Q) ** 2048
    print(
        "order, rows, exponent for shorter labels, raw exponent for all, combined exponent with density"
    )
    for (length, h, j), bound in zip(WINDOWS, POWERS, strict=True):
        m = 4 * j
        short = through(length, h, m - 1)
        all_labels = through(length, h, m)
        cost = density * (short + r**m * all_labels)
        print(length, h, exponent(short), exponent(all_labels), exponent(cost))
        assert cost <= F(2) ** bound


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    main()
