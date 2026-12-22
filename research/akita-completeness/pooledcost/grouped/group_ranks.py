from fractions import Fraction as F
from functools import cache
from math import ceil

from capacities import layout, loss
from cube_law import GAIN
from edge_shift import strengthened


@cache
def gain(n):
    if n in GAIN:
        return F(GAIN[n], 1000)
    return F(GAIN[n - 1] + GAIN[n + 1], 2000)


@cache
def target(n, b):
    weight = (7 * F(2) / loss(n) + 9 * F(16) / gain(n)) / 16
    return ceil((2 * b + F(1, 2000)) * weight)


def dimension(block, delta, index, single):
    J, h, a, d = layout(block)
    z = min(16384 + 128 * delta, 32768 // index)
    copies = 1 + int(single)
    loss = z + (0 if single else 512) + a * 8 * copies
    if block == 6:
        loss = z + 1024 * copies + (32768 - z) // (128 // copies)
    g = 256 * J // copies - ceil(F(loss, 8 * copies))
    return g, h, d


@cache
def margin(block, delta, index, single, b):
    g, h, d = dimension(block, delta, index, single)
    k = 20 if single else 32
    base = min(h)
    prices = [
        max(0, g - k * base - target(n, b)) if 2 * b <= 100 * n else 0
        for n in range(1, 45)
    ]
    expense = F(70 * (1024 * delta + d), 16) + k * sum(v - base for v in h)
    return sum(prices) - expense


@cache
def bits(block, delta, index, single):
    low, high = 0, 201
    while high - low > 1:
        b = (low + high) // 2
        if margin(block, delta, index, single, b) > 0:
            low = b
        else:
            high = b
    return low


@cache
def comparison(block, delta, index, single):
    newer = bits(block, delta, index, single)
    if single:
        return max(
            min(newer, 14),
            14 if strengthened(block, delta, True, 14, index)[0] > 0 else 0,
        )
    for b in (143, 85):
        if newer >= b or strengthened(block, delta, False, b, index)[0] > 0:
            return b
    return newer


def main():
    print("block, deficit, bits on both components, leading one-component bounds")
    for b in range(12):
        for delta in range(21):
            both = [bits(b, delta, j, False) for j in range(1, 11)]
            one = [bits(b, delta, j, True) for j in range(1, 11)]
            assert both == sorted(both) and one == sorted(one)
            for single, values in enumerate((both, one)):
                for j, u in enumerate(values, 1):
                    if u:
                        assert margin(b, delta, j, single, u) > 0
                    if u < 200:
                        assert margin(b, delta, j, single, u + 1) <= 0
            if delta <= 15:
                assert min(both) >= 53
                assert min(both[2:]) >= 143
            if b in (0, 1, 6, 7, 8, 9) and delta in (0, *range(8, 21)):
                print(b, delta, *both, "|", *one[:5])
    print("block, deficit, index, threshold, dimension, price sum, charge, margin")
    for b, d, j, y in (
        (9, 15, 1, 53),
        (9, 15, 2, 84),
        (9, 14, 1, 68),
        (9, 13, 1, 84),
        (8, 15, 1, 82),
        (6, 15, 1, 92),
    ):
        g, h, a = dimension(b, d, j, False)
        cost = F(70 * (1024 * d + a), 16) + 32 * sum(v - min(h) for v in h)
        room = margin(b, d, j, False, y)
        assert room > 0
        print(b, d, j, y, g, cost + room, cost, room)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    main()
