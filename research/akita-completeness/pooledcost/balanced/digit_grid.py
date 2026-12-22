from opening import root
from functools import cache
from math import ceil
from fractions import Fraction as F
import sys

sys.path.insert(0, str(root / "pooledcost/coupled/middle"))
from angles import C, R, up


def low(x):
    return (x + 8) % 16 - 8


def mid(x):
    return low((x - low(x)) // 16)


@cache
def power(x, n, s):
    if not n:
        return R
    a = power(x, n // 2, s)
    v = s * (s * a * a // R)
    return v if n % 2 == 0 else s * (s * v * x // R)


def compare(t=4, start=2440, width=40):
    z = [mid(i) ** (2 * t) for i in range(256)]
    per = sum(z)
    cs = [sum(m * C[k * i % 256] for i, m in enumerate(z)) for k in range(129)]
    assert sum(m * (-1) ** i for i, m in enumerate(z)) == 0
    pos = [k for k in range(1, 128) if k >= 16 or cs[k] >= -per]
    neg = [k for k in range(1, 16) if cs[k] < -per]
    assert len(pos) + len(neg) == 127
    assert F(179, 100) ** 8 >= 105
    x = 0
    while x * x < start:
        x += 1
    small = (F(179, 100) * x / 16 + F(1, 2)) ** 8
    best = (ceil(small), 0, 0, 0)
    for u in range(1, 5):
        rates = [min(R, abs(C[k * u % 256]) + 1) for k in range(129)]
        for lo in range(start, 54561, width):
            hi = min(54560, lo + width)
            lower = sum(
                (-cs[k] - per) * power(C[4 * k] - 1, (hi + 15) // 16, 1) for k in neg
            )
            upper = sum(
                (abs(cs[k]) + per) * power(rates[k], lo // (u * u), -1) for k in pos
            )
            v = up(per * R**2 + 2 * (upper - lower), 256 * R**2)
            best = max(best, (v, lo, hi, u))
    print("middle bound", best, "small", ceil(small))
    return best[0]


if __name__ == "__main__":
    compare()
