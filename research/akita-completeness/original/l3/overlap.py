from fractions import Fraction
from math import comb

assert __debug__


def packed(x):
    a = [0] * 128
    for i in range(128):
        u = 4 * (i % 16)
        j = i // 16 % 4
        if j == 0:
            a[i] = x[u + 64 * (i // 64)]
        elif i < 64:
            a[i] = x[u + j] + x[u + 64 + (4 - j)]
        else:
            a[i] = x[u + 64 + j] - x[u + (4 - j)]
    return a


def logical(d):
    return [d if j >= 64 or j % 4 == 0 else 0 for j in range(128)]


def check():
    for d in (-4, 4):
        x = logical(d)
        assert max(x) <= 7 and min(x) >= -8
        assert packed(x) == [d] * 128
    high = 31 * 4 * 4
    assert high == 496 and high < 529
    n = 128
    g = 31
    powers = [comb(i, g) for i in range(n + 1)]
    top = max(powers[d] * powers[n - d] for d in range(n + 1))
    assert top == powers[64] ** 2
    cap = Fraction(n**2 * top**2 * 2**124, 2 ** (98 * 4))
    assert cap < Fraction(1, 2**11)
    exact = Fraction(
        sum(
            (powers[d] * powers[n - d]) ** 2 * (2 if d else 1) * (n - d)
            for d in range(n)
        )
        * 2**124,
        2 ** (98 * 4),
    )
    assert exact < Fraction(1, 2**15)
    print("relative upper bounds", float(cap), float(exact))


if __name__ == "__main__":
    check()
