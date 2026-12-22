from fractions import Fraction as F
from functools import cache
from math import ceil, comb

from cells import DENSITY, C, R, bits
from colex import FEE, RATES, REST
from resources import TRANSFER, energy, spectral

SCALE = 2**100


def root(value, h):
    num = ceil(value * SCALE**h)
    low, high = 0, 1 << ((num.bit_length() + h - 1) // h)
    while high - low > 1:
        mid = (low + high) // 2
        if mid**h >= num:
            high = mid
        else:
            low = mid
    assert (high - 1) ** h < num <= high**h
    return F(high, SCALE)


@cache
def scalar(h, k, rate):
    a = [
        (2 * 1000 * R - (1000 - rate) * (R - min(R, C[i * 16] + 1))) ** h
        for i in range(16)
    ]
    num = max(sum(a[i :: 16 // k]) for i in range(16 // k))
    return F(ceil(F(SCALE * num, k * (2000 * R) ** h)), SCALE)


def uniform(h, k):
    def term(rates):
        mass = F(2)
        for rate, count in zip(rates, (121, 1, 1, 3, 1), strict=True):
            mass *= scalar(h, k, rate) ** count
        return root(mass, h) + F(1000 + rates[0], 2000) ** 121

    a = term(RATES) + FEE * term((REST, 1000, 1000, 1000, 1000))
    return F(ceil(a * SCALE), SCALE) ** h


@cache
def running(width, t):
    if t % 2:
        return root(running(width, t - 1) * running(width, t + 1), 2)
    counts = [1] + [0] * 15
    for _ in range(t // 2):
        counts = [sum(counts[(j - i) % 16] for i in range(width)) for j in range(16)]
    return F(16 * sum(n * n for n in counts), width**t)


def factors(t, k):
    count = sum(2 ** (7 - v) for v in range(8))
    assert count == 255
    avg = sum(2 ** (7 - v) * root(F(4 ** max(0, v - 1)), t) for v in range(8)) / count
    if k != 16:
        return avg**t * (2**32 if k == 8 else 1)
    if t == 1:
        return avg * 2**288
    low, high = running(8, t), running(4, t)
    assert low <= high
    return avg**t * (low**112 * high**16) ** 2


@cache
def density(t, k):
    return F(ceil(factors(t, k) * SCALE), SCALE)


def classes(h):
    base = {k: uniform(h, k) ** 2 for k in (2, 4, 8, 16)}
    count = {k: k**8 - (k // 2) ** 8 for k in base}
    for k in (2, 4, 8):
        for t in range(1, 17):
            number = comb(16, t) * count[k] ** t * (k // 2) ** (8 * (16 - t))
            yield k, number, density(t, k) * base[k]
    for t in range(1, 17):
        outer = comb(16, t) * count[16] ** t
        rest = 16 - t
        bound = density(t, 16) * base[16]
        yield 16, outer * 2 ** (8 * rest), bound
        for k in (4, 8):
            for m in range(1, rest + 1):
                number = (
                    outer * comb(rest, m) * count[k] ** m * (k // 2) ** (8 * (rest - m))
                )
                yield 16, number, min(bound, density(m, k) * base[k])


BITS = {
    14: 6,
    15: 13,
    16: 20,
    17: 26,
    18: 31,
    19: 36,
    20: 41,
    21: 46,
    22: 51,
    23: 55,
    24: 59,
    25: 61,
}


def certify():
    grid = energy() + spectral()
    for h, target in BITS.items():
        groups = {k: F(0) for k in (2, 4, 8, 16)}
        size = 0
        for k, number, square in classes(h):
            size += number
            groups[k] += number * square
        assert size == 2**512 - 1
        square_fee = DENSITY**2 * sum(groups.values())
        b = bits(square_fee) // 2
        assert b >= target and 4**target * square_fee <= 1
        risk = TRANSFER * 4096 * (grid + root(grid, 2) * F(2) ** (-b))
        if h >= 17:
            assert risk <= F(5, 10**12)
        print(
            "slots, bits by order, combined, selected union in 10^-15",
            h,
            *[bits(DENSITY**2 * v) // 2 for v in groups.values()],
            b,
            ceil(10**15 * risk),
        )


if __name__ == "__main__":
    certify()
