from fractions import Fraction as F
from math import isqrt
from pathlib import Path

from colex import C, histogram, SIZE

S = 10**9
B = F(3, 126976000)
K = B / C
ROWS = [
    (
        694488,
        4425000,
        17029,
        (1169500000, 1157889790, 406103823, 98889088, 7960556, 415727),
    ),
    (
        860160,
        6180000,
        16616,
        (893400000, 885743421, 330507445, 75471420, 9473157, 217350),
    ),
]


def upper_root(x):
    y = isqrt((x.numerator * S**2) // x.denominator)
    return F(y + (y * y * x.denominator < x.numerator * S**2), S)


def bounds(u, r):
    mean = min(F("54.408") * u, F("54.25") * 860160 - (860160 - u) * F("54.161"))
    a = B * upper_root((384 * r**2 + (512 - F(392, 30)) * u**2) / 8)
    j2, j4, j6 = (K * F(q) for q in ("1.84961", "2.43396", "2.90403"))
    d2 = F("0.960686") * a**2
    d3 = F("1.88333") * a**3
    d4 = F("8.3071") * a**4
    d5 = F("39.946") * a**5
    z4 = F("1.69771") * a
    z6 = F("2.48456") * a
    m2 = d2 + j2 * j2
    m3 = d3 + 3 * j2 * z4**2 + j4**3
    m4 = d4 + 4 * j2 * z6**3 + 6 * j4**2 * z4**2 + j4**4
    m5 = d5 + 5 * j4 * z6**4 + 10 * j4**2 * z6**3 + 10 * j6**3 * z4**2 + j6**5
    return mean, a, (1, 0, m2, m3, m4, m5)


def threshold(prices, u, r, y, coeff):
    mean, a, moments = bounds(u, r)
    b = tuple(F(c, 10**6) for c in coeff)
    bill = sum(c * m for c, m in zip(b, moments))
    assert bill < 1480

    def f(x):
        return sum(c * x**i for i, c in enumerate(b))

    lo = -B * mean
    assert f(lo) >= 0 and min(b) >= 0
    for k in range(16):
        lower = sum(
            i * c * (lo * (k + (i % 2 == 0)) / 16) ** (i - 1)
            for i, c in enumerate(b)
            if i
        )
        assert lower > 0
    margins = []
    for v in range((y + 28672 + 49) // 50 + 1):
        h = max(0, 50 * v - 49 - y)
        z = max(0, F(isqrt(256**2 * h * S**2), S) - 17 * upper_root(F(y)))
        lower_q = max(F(126976 * h - 448 * 83776, 3), z * z)
        x = B * (lower_q - mean)
        margins.append((f(x) - F(prices[v], 10**6), v))
    margin, index = min(margins)
    assert margin > 0
    print("U, R, y", u, r, y, "a", f"{float(a):.9f}", "mean Q ceiling", float(mean))
    print("moment ceilings", *(f"{float(v):.9f}" for v in moments))
    print(
        "bins",
        len(margins),
        "least surplus ppm",
        f"{float(margin):.8f}",
        "bin",
        index,
        "bill ppm",
        f"{float(bill):.8f}",
    )


if __name__ == "__main__":
    counts = [
        F(sum(i * n for i, n in enumerate(histogram([r]))), SIZE) for r in range(4)
    ]
    assert min(counts) >= F("7.592") and max(counts) <= F("7.839")
    assert sum(counts) == 31
    prices = list(map(int, Path("wide.txt").read_text().splitlines()))
    assert len(prices) == 1722 and prices == sorted(prices)
    for row in ROWS:
        threshold(prices, *row)
