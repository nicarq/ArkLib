from fractions import Fraction as F
from math import comb

assert __debug__
q = 2**32 - 99
assert q ** (256 + 255 - 23) > 2 ** (20 * 512 + 19 * 256 + 2 * 128 + 250)
assert 2 * 29 == 58
unit = 1 << 256


def priced_groups(d):
    for n in range(2, 10):
        for k in range(9, min(127, d) + 1, 2):
            exponent = ((n - 1) * k - (n * comb(127, k) + 1).bit_length()) // 2
            if exponent > 0:
                yield n, (d + k - 1) // 2, exponent


def ceil_div_pow2(x, k):
    return (x + (1 << k) - 1) >> k


groups = [list(priced_groups(d)) for d in range(256)]
prices = [[0] * 24 + [unit] * 232]
for n in range(1, 59):
    row = [0] * 24
    for d in range(24, 256):
        last = prices[n - 1]
        price = min(last[d], last[d - 1] + ceil_div_pow2(last[d], min(128, d)))
        for size, after, e in groups[d]:
            if size > n:
                break
            old = prices[n - size]
            if old[after] < price:
                price = min(price, old[after] + ceil_div_pow2(old[d], e))
        row.append(price)
    prices.append(row)
print(prices[-1][-1].bit_length())
assert prices[-1][-1] < 1 << (256 - 162)
assert F(1, 2**168) + F(2, 2**162) + F(2 * 4096, 2**250) < F(1, 2**160)
