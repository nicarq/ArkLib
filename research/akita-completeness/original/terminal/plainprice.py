from fractions import Fraction as F
from math import ceil, factorial

from dualcert import adj
from projection import lg
from signtier import root, upper

assert __debug__
B = F(".2625")
rates = [(B, F(0))]
Y = 60
for k in range(250, 325, 5):
    a = F(k, 1000)
    b = F(4 * k + 1310, 10000)
    rates.append((min(B, b + F(2, 1230)), adj(a)))


def scalar():
    for k in range(250, 325, 5):
        p = F(k, 1000 + k)
        b = F(4 * k + 1310, 10000)
        co = [
            (b**i / (2**i * factorial(i)) - p / factorial(2 * i)) for i in range(1, 16)
        ]
        assert all(y > 0 for y in co[3:]) and 31 * b > 1
        for j in range(256):
            lo = F(j, 16)
            row = co.copy()
            for i in range(14):
                for h in range(13, i - 1, -1):
                    row[h] += lo * row[h + 1]
            assert (
                row[0] + sum(min(0, x) * F(1, 16) ** i for i, x in enumerate(row)) >= 0
            ), k
        assert min(row) > 0
    assert Y / (2 * B) - 1 - lg(Y / (2 * B)) > F("108.5")
    assert upper(F("-.5")) + upper(F(-2)) < 1


def eu(x):
    return F(ceil(10**24 * upper(F(ceil(x * 10**6), 10**6))), 10**24)


def leading(t, l):
    h = t * l * Y
    R = 240
    assert R > h
    x = 0
    for r in range(0, R, 3):
        mid = F(2 * r + 3, 2)
        lines = [(z, 2 * t * l * b - 1) for b, z in rates]
        y = root(h / mid)
        lines.extend(
            (z - Y / (2 * b) + mid * y, y - 1)
            for b, z in rates
            if 4 * t * l * r * b * b >= Y
        )
        c, d = min(lines, key=lambda pair: pair[0] + pair[1] * mid)
        x += F(3, 2) * (eu(c + d * r) + eu(c + d * (r + 3)))
    a = min(z - Y / (2 * b) for b, z in rates if 4 * t * l * R * b * b >= Y)
    tail = eu(a + 2 * root(h * R) - R) / (1 - root(h / R))
    return lg(x + tail)


def residual(t, f=10):
    w = 2 * B * t * f
    assert w < 1
    return F(ceil(10**6 * (lg(1 / (1 - w)) - w) / (2 * f * f)), 10**6)


if __name__ == "__main__":
    scalar()
    for j in (77, 86, 92, 98, 105):
        t = F(j, 1000)
        b = residual(t)
        rateset = [
            F(ceil(1000 * leading(t, l)), 1000)
            for l in (21, 22, 23, F("23.5"), 24, 25, 26)
        ]
        base = rateset[3] + t * 12 + B * t * 229 + b * 158
        print(j, float(b), *map(float, rateset), float(base), flush=True)


def aggregate():
    for j in [77, 86, 92, 98, 105]:
        t = F(j, 1000)
        b = residual(t, 13)
        d = leading(t, F("23.5"))
        val = d + 12 * t + B * t * root(F(1534 * 320)) / 2 + b * 320
        print(j, float(b), float(val))
        if j == 86:
            assert val < F("16.7")


if __name__ == "__main__":
    aggregate()
