from bisect import bisect_right
from fractions import Fraction as F
from math import factorial

assert __debug__
q = 2**32 - 99
bins = 16384
kstop = 5200
scale = 2**60
threshold = F(1, 12)
eta = F(2**32, q)
delta = eta - 1


def digit_bounds():
    pi_lo = F(333, 106)
    pi_hi = F(355, 113)

    def atan(v, n):
        return sum(F((-1) ** i, (2 * i + 1) * v ** (2 * i + 1)) for i in range(n))

    assert pi_lo < 16 * atan(5, 8) - 4 * atan(239, 3)
    assert 16 * atan(5, 9) - 4 * atan(239, 2) < pi_hi
    assert (
        sum((-1) ** i * (pi_hi / 2) ** (2 * i) / factorial(2 * i) for i in range(5)) > 0
    )
    z = pi_lo / 14
    assert (16 * (z - z**3 / 6)) ** 2 > 12
    z = pi_lo / 16
    assert (pi_hi / 7) ** 2 < threshold * (16 * (z - z**3 / 6)) ** 2
    yield F(1)
    for i in range(1, bins):
        x = pi_hi * min(i, bins - i) / bins
        y = pi_lo * i / (16 * bins)
        a = sum((-1) ** j * x ** (2 * j + 1) / factorial(2 * j + 1) for j in range(5))
        b = 16 * (y - y**3 / 6)
        yield min(F(1), (a / b) ** 2)


def histogram():
    low = [scale]
    high = [scale]
    for _ in range(kstop):
        low.append(low[-1] * 2047 // 2048)
        high.append((high[-1] * 2047 + 2047) // 2048)
    assert F(high[-1], scale) < threshold
    costs = [-z for z in low]
    count = [0] * kstop
    per_bin = 2 * ((q + 16 * bins - 1) // (16 * bins))
    for upper in digit_bounds():
        j = bisect_right(costs, -upper * scale) - 1
        assert 0 <= j <= kstop
        if j < kstop:
            count[j] += per_bin
    width = 32
    assert sum(count) ** 8 < 2 ** (8 * width)
    stream = int.from_bytes(
        b"".join(c.to_bytes(width, "little") for c in count), "little"
    )
    mask = 2 ** (kstop * width * 8) - 1
    for _ in range(3):
        stream = stream**2 & mask
    raw = stream.to_bytes(width * kstop, "little")
    return [
        (high[j], int.from_bytes(raw[width * j : width * (j + 1)], "little"))
        for j in range(kstop)
    ]


def clipped(weights, t):
    assert t >= threshold
    cost = 0
    for h, hits in weights:
        cost += hits * max(0, t.denominator * h - t.numerator * scale)
    hinge = F(cost, t.denominator * scale * q**7)
    return eta**2 * (t + hinge) + 2 * eta * delta + delta**2


if __name__ == "__main__":
    value = clipped(histogram(), threshold)
    print(float(value))
    assert value < F(15461, 100000)
