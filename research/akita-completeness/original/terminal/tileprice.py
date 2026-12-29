from fractions import Fraction as F
from math import ceil, factorial

import fewangle as angle
from projection import lg
from signtier import upper

assert __debug__
S = 10**10


def directions():
    def ray(i):
        p = F("3.14159") * min(i, 128 - i) / 128
        c = sum((-1) ** k * p ** (2 * k) / factorial(2 * k) for k in range(9))
        return ceil(S * c / (1 - F(22, 7) ** 2 / 131072))

    return [ray(i) for i in range(128)]


def coshup(x):
    k, r = 1, 1
    for j in range(1, 31):
        k *= 2 * j * (2 * j - 1) * x.denominator**2
        r = r * (2 * j * (2 * j - 1) * x.denominator**2) + x.numerator ** (2 * j)
    assert x <= 13 and F(2 * 13**62, factorial(62)) < F(1, S)
    return (S * r) // k + 2


def coeff(rs, u):
    z = [1] + [0] * 31
    for r in rs:
        y = coshup(u * r / S)
        for j in range(31, 0, -1):
            z[j] += z[j - 1] * y
    return F(z[-1], 2**98 * S**31)


def mask():
    rays = directions()
    h = F(1, 4)
    a = F(1, 8)
    R = 12
    val = 0
    z = coeff(rays, F(0))
    for i in range(R * 4):
        x = h * i
        y = x + h
        z1 = coeff(rays, y) * upper(-y * y / (4 * a))
        val += h * y / (4 * a) * (z + z1)
        z = z1
    val *= upper(h * h / (16 * a))
    tail = R / (2 * a) * z
    assert 31 - R / (2 * a) < -1 and R >= 1
    tot = val + 2 * tail
    print("moment", float(lg(tot)), flush=True)
    assert 128 * tot**3 * upper(108 - 3 * F(780, 8)) < 1


def price():
    angle.D = F(".16")
    angle.FMAX = F("3.05")
    angle.profiles[0] = (130, 84, 18)
    for step in [86, 92]:
        t = F(step, 1000)
        d = 4 * 3 * 780
        h = F(85, 4 * 10**6)
        b = 4 * t * h * d
        y = F(ceil(10**5 * t / (1 - b)), 10**5)
        fee = -t * 958 + y * 615 + t * 1376 * 12152 * h * lg(1 / (1 - b)) / b
        costs = [fee + angle.cost(0, F(j, 2), y) for j in [44, 45, 46, 47, 48]]
        assert y < F(".105")
        assert costs[-1 if step == 86 else -2] < F("16.613" if step == 86 else "22.534")
        print(step, float(y), float(fee), *map(float, costs), flush=True)


if __name__ == "__main__":
    mask()
    price()
