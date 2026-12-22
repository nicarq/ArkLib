from fractions import Fraction as F
from functools import cache
from math import ceil

from capacities import layout, loss
from group_ranks import dimension, gain
from shift import I, Q, block, determinant, packed, project
from top_rates import GAIN


def filters():
    assert next(i for i in range(1, 257) if pow(Q, i, 256) == 1) == 64
    columns = []
    for i in range(128):
        r = i % 16
        v = packed([int(i == j) for j in range(128)])
        a = block(v, r)
        if r < 4:
            a = [x + (r + 1) * y for x, y in zip(a, block(v, r + 16), strict=True)]
        columns.append(a)
    rank, d = determinant(columns)
    assert (rank, d) == (128, 18475776)
    print("packed determinant", d)
    for root in (I, Q - I):
        sub = [project(c, root) for c in columns]
        assert all(sub[i + 64] == [root * x % Q for x in sub[i]] for i in range(64))
        r, v = determinant(sub[:64])
        assert r == 64
        print("projected root and determinant", root, v)
    for n in (16, 32):
        k = next(i for i in range(1, n + 1) if pow(Q, i, 2 * n) == 1)
        assert k == n // 2 and k * (19 // k) == 16
        print("factor degree and maximum kernel", k, 16)


def profile(count, b, d, j, s):
    if count == 8:
        g, h, a = dimension(b, d, j, s)
        return g, h, a, 20 if s else 32
    assert count == 16
    size, h, _, a = layout(b)
    z = min(8192 + 64 * d, 16384 // j)
    costs = {6: (0, 2047), 7: (0, 255), 8: (256, 382), 9: (512, 126)}
    first, second = costs.get(b, (0, 0))
    assert first + second == a
    tax = first + ceil(F(second, 16))
    copies = 2 if s else 1
    g = size * 128 // copies - (1024 + z) // (16 * copies) - tax
    return g, h, a, 10 if s else 16


SHARES = {(8, 3): F(7, 16), (8, 4): F(1, 4), (16, 4): F(1, 8)}


@cache
def target(lanes, order, n, b):
    if order == 3:
        k, r = divmod(n, 8)
        v = ((gain(k) if k else F(0)) * (8 - r) + gain(k + 1) * r) / 8
    else:
        v = F(GAIN * min(n, 16), 16000)
    a = SHARES[lanes, order]
    return ceil((2 * b + F(1, 2000)) * (2 * a / loss(n) + 2 * (1 - a) / v))


@cache
def price(lanes, order, g, y):
    return sum(
        max(0, g - target(lanes, order, n, y)) for n in range(1, 45) if 2 * y <= 100 * n
    )


def difference(lanes, order, b, d, j, s, y):
    g, h, a, k = profile(lanes, b, d, j, s)
    cost = 10 * SHARES[lanes, order] * (1024 * d + a) + k * sum(x - min(h) for x in h)
    return price(lanes, order, g - k * min(h), y) - cost


@cache
def rate(lanes, order, b, d, j, s):
    args = lanes, order, b, d, j, s
    low, high = 0, 201
    while high - low > 1:
        y = (high + low) // 2
        if difference(*args, y) > 0:
            low = y
        else:
            high = y
    if low:
        assert difference(*args, low) > 0
    if low < 200:
        assert difference(*args, low + 1) <= 0
    return low


@cache
def combined(b, d):
    floor = [0] * 10
    for lanes, order in SHARES:
        tiers = []
        for j in range(1, 11):
            x, y = (rate(lanes, order, b, d, j, s) for s in (False, True))
            tiers.append(201 if x >= 143 and y >= 14 else min(143, x))
        assert tiers == sorted(tiers)
        floor = [max(x, y) for x, y in zip(floor, tiers, strict=True)]
    return tuple(floor)


def main():
    filters()
    print(
        "local deficit and first five sorted comparison tiers outside and inside block 9"
    )
    for d in range(39):
        values = [combined(b, d) for b in range(12)]
        outside = [
            min(a)
            for a in zip(*(v for b, v in enumerate(values) if b != 9), strict=True)
        ]
        print(d, *outside[:5], "|", *values[9][:5])
        assert outside[0] >= 29 and values[9][2] >= 71
        if d <= 25:
            assert values[9][0] >= 53
        if d <= 32:
            assert outside[0] >= 52
            assert values[9][2] >= 117
    print("block, deficit, index, order, classes, dimension, charge, power, surplus")
    for b, d, j in [(9, 25, 1), (9, 32, 3), (8, 32, 1), (9, 38, 3), (8, 38, 1)]:
        for lanes, order in SHARES:
            g, h, _, k = profile(lanes, b, d, j, False)
            y = rate(lanes, order, b, d, j, False)
            surplus = difference(lanes, order, b, d, j, False, y)
            charge = price(lanes, order, g - k * min(h), y) - surplus
            print(b, d, j, order, lanes, g, charge, y, surplus)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    main()
