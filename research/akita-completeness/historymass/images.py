"""Even moments of the total eight packed images, with the full 128-scalar correlations."""
from fractions import Fraction as F
from functools import cache
from math import comb
from law import Q, variation

COUNT = 8
DEGREE = 192
REACH = F(1009, 1000)
CENTER = COUNT*224*(513+4)
RADIUS = COUNT*224*(6*256-513)


def join(left, right):
    return [sum(comb(n, j)*left[j]*right[n-j] for j in range(n+1))
            for n in range(len(left))]


@cache
def moments(count):
    if count == 1:
        return [1]+[32**(n-1)*sum((2*x*x-171)**n for x in range(-16, 16))
                   for n in range(1, DEGREE+1)]
    half = moments(count//2)
    even = join(half, half)
    return even if count % 2 == 0 else join(even, moments(1))


@cache
def reference():
    single = moments(8*32*6)
    double = [v << i for i, v in enumerate(moments(8*96*6))]
    stats = join(single, double)
    assert stats[0] == 1 and stats[1] == 0
    assert stats[2] == (8*32*6+4*8*96*6)*moments(1)[2]
    return stats


@cache
def numerator(k):
    assert k % 2 == 0 and 0 < k <= DEGREE
    ref = F(reference()[k], 64**k)
    density = F(2**32, Q)**1024
    assert density < F(10001, 10000)
    return REACH*(F(10001, 10000)*ref + variation(k)*RADIUS**k)


def required(k, bits):
    goal = numerator(k)*2**bits
    low, high = 0, RADIUS
    if high**k <= goal:
        return CENTER + RADIUS + 1
    while high-low > 1:
        mid = (low+high)//2
        if mid**k > goal:
            high = mid
        else:
            low = mid
    assert (high-1)**k <= goal < high**k
    return CENTER+high


def report():
    print("maximum energy", COUNT*224*(6*256+4), "center", CENTER, "radius", RADIUS)
    print("bits energy_threshold even_order exception_at_pinned_order")
    for bits in (12, 24, 32, 48, 64, 80, 100, 128, 170, 200):
        energy, k = min((required(n, bits), n) for n in range(2, DEGREE+1, 2))
        assert energy < CENTER+RADIUS
        print(bits, energy, k, required(192, bits))


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("assertions required")
    report()
