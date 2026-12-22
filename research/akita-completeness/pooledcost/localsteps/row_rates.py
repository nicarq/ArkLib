from fractions import Fraction as F
from functools import cache
from math import ceil

from capacities import loss
from group_ranks import comparison as previous
from group_ranks import dimension, gain
from local_words import GAIN

SHARES = {3: F(7, 16), 4: F(1, 4)}


@cache
def target(order, n, b):
    if order == 3:
        k, r = divmod(n, 8)
        variable = ((gain(k) if k else F(0)) * (8 - r) + gain(k + 1) * r) / 8
    else:
        assert order == 4
        variable = F(GAIN * min(16, n), 16000)
    a = SHARES[order]
    weight = 2 * a / loss(n) + 2 * (1 - a) / variable
    return ceil((2 * b + F(1, 2000)) * weight)


@cache
def margin(order, block, delta, index, single, b):
    g, h, d = dimension(block, delta, index, single)
    k = 20 if single else 32
    base = min(h)
    prices = [
        max(0, g - k * base - target(order, n, b)) if 2 * b <= 100 * n else 0
        for n in range(1, 45)
    ]
    expense = 10 * SHARES[order] * (1024 * delta + d) + k * sum(v - base for v in h)
    return sum(prices) - expense


@cache
def bits(order, block, delta, index, single):
    low, high = 0, 201
    while high - low > 1:
        y = (low + high) // 2
        if margin(order, block, delta, index, single, y) > 0:
            low = y
        else:
            high = y
    if low:
        assert margin(order, block, delta, index, single, low) > 0
    if low < 200:
        assert margin(order, block, delta, index, single, low + 1) <= 0
    return low


@cache
def comparison(block, delta, index, single):
    key = block, delta, index, single
    return max(previous(*key), bits(3, *key), bits(4, *key))


@cache
def ranks(block, delta, single):
    row = [comparison(block, delta, j, single) for j in range(1, 11)]
    assert row == sorted(row)
    return row


def main():
    print(
        "cap, prior three-difference floor, conditional floor, four-difference floor, first three combined"
    )
    minima = []
    combined = []
    for d in range(21):
        for b in range(12):
            minima.append(
                (
                    previous(b, d, 1, False),
                    bits(3, b, d, 1, False),
                    bits(4, b, d, 1, False),
                )
            )
            combined.append(ranks(b, d, False))
            ranks(b, d, True)
        print(
            d,
            *(min(a) for a in zip(*minima, strict=True)),
            *(min(a) for a in list(zip(*combined, strict=True))[:3]),
        )
    assert len(combined) == 252
    assert min(a[0] for a in combined) >= 54
    assert min(a[1] for a in combined) >= 82
    assert min(a[2] for a in combined) >= 143
    print(
        "block, deficit, first three two-component bounds and single-component bounds"
    )
    for b in (0, 1, 6, 7, 8, 9):
        for d in range(14, 21):
            print(b, d, *ranks(b, d, False)[:3], "|", *ranks(b, d, True))


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    main()
