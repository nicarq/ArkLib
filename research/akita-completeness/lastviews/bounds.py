from fractions import Fraction as F
from functools import cache
from math import comb

if not __debug__:
    raise RuntimeError("Use enabled assertions")

Q = 2**32 - 99
BITS = 128


@cache
def factor(k, width):
    if width == 1:
        count = comb(2 * k, k)
        return F(count**32, Q ** (2 * k))
    assert width in (6, 8)
    count = sum(
        (-1) ** i * comb(2 * k, i) * comb(17 * k - 16 * i - 1, 2 * k - 1)
        for i in range(15 * k // 16 + 1)
    )
    a = [1]
    for _ in range(2 * k):
        prefix = [0]
        for v in a:
            prefix.append(prefix[-1] + v)
        a = [
            prefix[min(i + 1, len(a))] - prefix[max(0, i - 15)]
            for i in range(len(a) + 15)
        ]
    assert a[15 * k] == count and 2 * (15 * k) ** 2 < Q
    return F(count**width * 16 ** ((8 - width) * 2 * k), Q ** (2 * k))


def margin(x):
    return (x.denominator // x.numerator).bit_length() - 1


def axes(label, n, width, offsets, m, k):
    def charge(size):
        return comb(n, size) * Q**offsets * factor(k, width) ** size

    y = charge(m)
    assert y < F(1, 2 ** (2 * k * BITS)) <= charge(m - 1)
    print("axes", label, n, width, offsets, m, k, margin(y) // (2 * k))


def affine(label, n, width, off, k, count=1):
    f = factor(k, width)
    base = count * Q ** (off + n) * f**n
    limit = F(1, 2 ** (2 * k * BITS))
    assert base < limit
    step = Q ** (2 * k - 1)
    lo, hi = 0, n
    while lo + 1 < hi:
        j = (lo + hi) // 2
        if base * step**j < limit:
            lo = j
        else:
            hi = j
    assert base * step**lo < limit <= base * step ** (lo + 1)
    print("affine", label, n, k, lo, n - lo, margin(base * step**lo) // (2 * k))


def charges():
    axes("T-zero", 2560, 6, 766, 854, 14)
    axes("T+", 3072, 8, 766, 639, 13)
    axes("F1", 1024, 1, 255, 141, 11)
    axes("H1", 256, 1, 255, 137, 10)
    axes("second", 128, 1, 63, 53, 4)
    affine("T+", 3072, 8, 766, 9)
    affine("T109+", 2048, 8, 766, 16)
    for n, k in [(512, 6), (768, 4), (1024, 2)]:
        affine("F1", n, 1, 255 if n < 1024 else 0, k, comb(4, n // 256))
    affine("H1", 256, 1, 0, 3)
    affine("both", 1280, 1, 0, 2)
    affine("second", 128, 1, 0, 3)
    affine("secondPair", 256, 1, 0, 3)


if __name__ == "__main__":
    charges()
