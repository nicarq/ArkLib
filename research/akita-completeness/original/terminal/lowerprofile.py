from contextlib import redirect_stdout
from fractions import Fraction as F
from functools import cache
from io import StringIO
from itertools import pairwise
from math import ceil, comb, log

from jointquad import G, power, root
from law import exp
from projection import lg
from relax import proxy

assert __debug__
levels = (3, 7, 14, 24, 36, 50, 64, 76, 86, 94, 100)
unit = F("33.6")
v = F(".0058")
b = F(".04")


def caps(a):
    sums = [0]
    for k in range(1, 65):
        n = 11 * k
        count = comb(64, k)
        low = 1
        high = 21824
        while low < high:
            mid = (low + high) // 2
            y = mid / 33.6
            if y <= n or y - n - n * log(y / n) < a + log(count) + 4.17:
                low = mid + 1
            else:
                high = mid
        sums.append(low)
        if low == 21824:
            break
        y = low / unit
        assert y > n and y - n - n * lg(y / n) > a + lg(F(count * 64))
    steps = [j - i for i, j in pairwise(sums)]
    assert sums[-1] == 21824
    assert steps == sorted(steps, reverse=True), steps
    V = F(sum(x * x for x in steps), 64) - 341**2
    for m in range(100, 219):
        x = F(3 * (m + 1), 340 - m)
        p = 64 * F(comb(128, 31), 2**98) ** 11 * ((3 + x) / 4) ** 341 / x ** (m + 1)
        if p * exp(F(a), True) < 1:
            return V, m
    raise AssertionError


def price(V, m):
    alpha = F(341, 4 * m)
    result = []
    for p in [1, 2, 0]:
        d = 1 if p else 2
        U = F("3.0625") * V
        H = F(".1875") * (V + 341**2) * (2 + root(F(2)) if p else 2) / F("1.75")

        def f(n, up, d=d, p=p):
            t = F(".42") * n

            def g(j):
                y = n * 2 * d + 2 * j * t
                if up:
                    return power(y // 1)
                return G ** ceil(y)

            if p:
                return (
                    (g(p) + g(-p)) / 2 - (G ** (n * 2) if up else power(n * 2))
                ) / t**2
            return (
                (g(2) + g(-2)) / 4 - (G ** (4 * n) if up else power(4 * n)) / 2
            ) / t**2

        A = (1 - alpha) * power(d * 682) + alpha * power(d * (682 - m))
        mu = (1 - alpha) * f(682, True) + alpha * f(682 - m, True)
        sigma = (f(682 - m, True) - f(682, False)) / 2
        val = (112 if p else 448) * (
            128 * A * A + mu * U + 2 * root(U * H) * sigma + f(682 - m, True) * H
        )
        result.append(F(ceil(10 * val), 10))
    return result


@cache
def profiles():
    out = []
    prev = 0
    for a in levels:
        V, m = caps(a)
        p, q, z = price(V, m)
        assert p >= 12 and q >= 15
        out.append((prev, p, q, z))
        print(a, ceil(V), m, float(p), float(q), float(z))
        prev = a
    return out


def residual(r):
    vals = []
    for prev, p, q, z in profiles():
        with redirect_stdout(StringIO()):
            x = proxy(p, q, r, z)
        vals.append(v * x - b * max(0, prev - F(".7")))
    return max(vals)


if __name__ == "__main__":
    profiles()
    assert exp(F(".7"), False) > 2
    assert F(".214") + b * lg(F("1.01") * len(levels)) < F(".311")
    for r, x in [
        (0, 567),
        (400, 573),
        (5000, 645),
        (20000, 878),
        (50000, 1341),
        (100000, 2110),
        (250000, 4425),
        (500000, 8339),
        (1000000, 16368),
    ]:
        y = residual(r)
        assert y < F(x, 1000)
        print("R", r, float(y))
