from fractions import Fraction as F
from functools import cache
from math import ceil

from law import exp

assert __debug__
scale = 10**10
den = (200**4 * scale) ** 4
parameters = [(36, 60), (32, 45), (29, 38), (36, 100), (36, 130), (36, 160), (34, 180)]


@cache
def cutoff(p, x, t, q):
    y = F(p, 100)
    norm = (2**98 * y**31 * (1 - y) ** 97) ** 11
    value = norm / exp(q + F(x * t, 4000), True)
    m = 10**9
    a, b = 0, m
    u = m**88 * value.numerator
    while b > a + 1:
        c = (a + b) // 2
        if c**88 * value.denominator <= u:
            a = c
        else:
            b = c
    assert a > 0 and a**88 * value.denominator <= u
    return (a * den) // m


@cache
def table(x):
    cost = [ceil(scale / exp(F(x * k, 1000), False)) for k in range(109)]
    return [
        [cost[min(108, d * ((j + 64) % 128 - 64) ** 2)] for j in range(128)]
        for d in (1, 2)
    ]


def step(v, h, p):
    return [
        (200 - 2 * p) * v[j] + p * (v[(j + h) % 128] + v[(j - h) % 128])
        for j in range(128)
    ]


@cache
def single(p, x, h):
    return [step(v, h, p) for v in table(x)]


@cache
def pair(p, x, h, k):
    return [step(v, k, p) for v in single(p, x, h)]


def check():
    def sq(j):
        return min(108, max(0, j) ** 2)

    counts = [0, 0, 0]
    for d in range(65):
        for c in range(d, 65):
            for b in range(max(c, 1), 65):
                for a in range(b, 65):
                    n = a + b + c + d
                    if n < 10:
                        continue
                    t = [2300, 2700, 3000, 3000, 3780][min(4, n - 10)]
                    if (
                        239 * sq(a - b - c - d) + 102 * sq(a - c - d) >= t
                        or 102 * (sq(a - c - d) + sq(b - c - d)) >= t
                    ):
                        counts[0] += 1
                        continue
                    assert c > 0
                    hit = 0
                    for p, x in parameters:
                        z = []
                        for v in pair(p, x, d, c):

                            def part(j, p=p, v=v, b=b):
                                return (200 - 2 * p) * v[j] + p * (
                                    v[(j + b) % 128] + v[(j - b) % 128]
                                )

                            z.append((200 - 2 * p) * part(0) + 2 * p * part(a))
                        y = z[0] * z[1] ** 3
                        if y <= cutoff(p, x, t, 146):
                            hit = 1
                            break
                        if y <= cutoff(p, x, t, 134):
                            hit = 2
                    assert hit, (a, b, c, d)
                    counts[hit] += 1
    total = (
        8 * 128**4 * (counts[1] / exp(F(146), False) + counts[2] / exp(F(134), False))
    )
    print(counts, float(total), float(1 / exp(F(108), True)))
    assert total * exp(F(108), True) < 1


def fourth():
    from jointquad import power, spectrum

    def tail(pattern, original):
        a = [F(1)] + [F(0)] * 14
        for n in pattern:
            b = [F(0)] * 15
            for j, v in enumerate(spectrum(n)):
                if v:
                    if original:
                        v *= power(70 * min(54, j * j))
                    for i, f in enumerate(a):
                        b[min(i + j, 14)] += f * v
            a = b
        if original:
            return sum(a[10:])
        return sum(
            x * power(t)
            for x, t in zip(a[10:], [2300, 2700, 3000, 3000, 3780], strict=True)
        )

    def total(original):
        return 6 * 112 * 114**2 * tail((2, 1, 1), original) + 114**4 * tail(
            (1, 1, 1, 1), original
        )

    assert total(False) < total(True)
    print("three and four tails", float(total(False)), float(total(True)))


if __name__ == "__main__":
    check()
    fourth()
