from fractions import Fraction as Q
from functools import cache
from math import comb, isqrt, log2

assert __debug__


@cache
def table(n, r):
    return [
        sum((-1) ** i * comb(r, i) * comb(n - r, k - i) for i in range(k + 1))
        for k in range(32)
    ]


def lens(n):
    return [(table(n, r), comb(n, r) * (1 + int(2 * r < n))) for r in range(n // 2 + 1)]


def sums(a, s=32):
    assert s in [16, 32, 64, 128]
    stride = 128 // s
    if a == 0:
        for i in range(s + 1):
            v = table(128, stride * i)[31]
            yield v * v, comb(s, i)
    if a == 1:
        for b in range(s + 1):
            for x, mu in lens(128 - stride * b):
                yield x[31] ** 2, comb(s, b) * mu * (1 << (stride * b))
    if a == 2:
        for b in range(s + 1):
            n = 128 - stride * b
            t = [
                ([x[31 - k] << ((k + 1) // 2) for k in range(32)], mu)
                for x, mu in lens(stride * b)
            ]
            v = comb(s, b)
            for i in range(n + 1):
                z = v * comb(n, i) * (1 << (128 - i))
                for x, ux in lens(i):
                    h = z * ux
                    for y, uy in t:
                        u = sum(x[k] * y[k] for k in range(1, 32, 2))
                        w = sum(x[k] * y[k] for k in range(0, 32, 2))
                        r, cross = u * u + 2 * w * w, 2 * abs(u * w)
                        t1 = isqrt(2 * cross * cross) + 1
                        yield r + t1, h * uy
                        yield r - isqrt(2 * cross * cross), h * uy


def bound(a, s=32):
    A = [0] * 7
    Z = 0
    for v, w in sums(a, s):
        Z += w
        b = w * v
        for m in range(1, 7):
            if m > 1:
                b *= v
            A[m] += b
    assert Z == 1 << (s + 128 * a + int(a == 2))
    return {2 * m: Q(A[m], Z << (2 * m * (98 + 16 * int(a == 2)))) for m in range(1, 7)}


if __name__ == "__main__":
    for a in range(3):
        p = bound(a)
        print(
            a,
            {
                m: round(log2(x.denominator) - log2(x.numerator), 3)
                for m, x in p.items()
            },
            flush=True,
        )
