from functools import cache
from math import comb

assert __debug__


def energy():
    total = 0
    for d in range(32):
        for s in range(32 - d):
            b = 2 * (31 - d - s)
            values = comb(128, d) * 2**d * comb(128 - d, b) * 2**b
            count = comb(b, b // 2) * comb(128 - d - b, s) * 2**s
            total += values * count**2
    assert total < 2 ** (4 * 129 - 175)


@cache
def cost(a):
    if a == 0:
        return 0
    both = comb(a + 126, 127) << (4 * (a + 127))
    one = comb(a // 2 + 62, 63) << (8 * (a // 2 + 63))
    return (both + 2 * one).bit_length()


def bound(d, n):
    return cost((d + min(d // 4, 72 * 64)) // (11 - n))


def threshold(predicate):
    left = 0
    right = 190465
    while left + 1 < right:
        d = (left + right) // 2
        if predicate(d):
            left = d
        else:
            right = d
    assert predicate(left) and (right == 190465 or not predicate(right))
    return left


def enough(rank, n, d):
    k = bound(d, n)
    return 32767 * rank >= 5 * (k + 171) + 170 and 65535 >= 2 * k + 450


def table(rank, n):
    return threshold(lambda d: enough(rank, n, d))


if __name__ == "__main__":
    energy()
    assert 170 + 171 + 2 * 45 < 450
    assert 2**175 > 2**171
    assert 8 * 10 * 6 * 1000000002 < 2**9 * 1000000000
    for r in range(2, 9):
        print(r, [table(r, n) for n in range(1, 11)])
