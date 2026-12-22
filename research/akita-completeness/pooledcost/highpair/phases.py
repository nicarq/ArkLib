import math
from collections import Counter
from fractions import Fraction as F
from functools import cache
from itertools import product
from math import ceil, comb, factorial

from support import D, Q, cos, root


@cache
def pairs(v, q):
    if not v:
        return {()} if q == 0 else set()
    a, *other = v
    out = set()

    def add(part, u, r):
        for z in pairs(tuple(u), r):
            out.add(tuple(sorted(w for w in z + part if w)))

    if q > 0:
        add((a,), other, q - 1)
    add((a, a), other, q)
    for i, b in enumerate(other):
        add((a + b, abs(a - b)), other[:i] + other[i + 1 :], q)
    return out


@cache
def distribution(weights):
    row = [1]
    for v in weights:
        z = [0] * (len(row) + 15 * v)
        for a, x in enumerate(row):
            for i in range(16):
                z[a + i * v] += x
        row = z
    return row


@cache
def small_exp(x):
    assert x >= 0
    v = 1
    for k in reversed(range(1, 51)):
        v = 1 + v * x / k
    return ceil(D / v)


@cache
def table_exp(K, n, h):
    return [
        small_exp(F(245 * 2 * n * K * (D - max(map(abs, cos(2 * h * r)))), 1000 * D))
        for r in range(128)
    ]


@cache
def rawbound(weights, K, n, h):
    pmf = distribution(weights)
    lo = sum(weights) * 7
    vals = table_exp(K, n, h)
    return max(
        F(
            sum(p * vals[(i - off) % 128] for i, p in enumerate(pmf)),
            D * 16 ** len(weights),
        )
        for off in range(lo, lo + sum(weights) + 1)
    )


@cache
def attenuation(v, K, h):
    n = len(v)
    if not n:
        return F(1)
    rates = [max(rawbound(ws, K, n, h) for ws in pairs(v, q)) for q in range(n + 1)]
    costs = [
        root(x**121, 2 * n, 10**10) for i, x in enumerate(rates) if 121 * i <= 32 * n
    ]
    for j, y in enumerate(rates):
        for i, x in enumerate(rates[:j]):
            if i * 121 < 32 * n < j * 121:
                costs.append(
                    root(
                        x ** (121 * j - 32 * n) * y ** (32 * n - 121 * i),
                        2 * n * (j - i),
                        10**10,
                    )
                )
    return min(F(1), max(costs) * F(2**32, Q) ** 1024 + F(218, 2**289))


@cache
def moments(h, K):
    result = F(0)
    for part in [(4,), (3, 1), (2, 2), (2, 1, 1), (1, 1, 1, 1)]:
        mass = F(24)
        for m in part:
            mass *= F(32 + 96 * 2**m, 224**m * factorial(m))
        for x in Counter(part).values():
            mass /= factorial(x)
        for u in product(*(range(m + 1) for m in part)):
            v = tuple(sorted(abs(m - 2 * k) for m, k in zip(part, u) if m != 2 * k))
            cnt = math.prod(comb(m, k) for m, k in zip(part, u))
            result += mass * cnt / 16 * attenuation(v, K, h)
    return root(result, 4, 10**6)


@cache
def wave(c, weights, offset):
    b = max(
        F(((z + 136) // 256) ** 2)
        - F(c * z * z, 10**7)
        - sum(F(a * cos(2 * k * (z - offset))[0], 10**5 * D) for k, a in weights)
        for z in range(-2184, 1912)
    )
    assert c * 1912**2 >= 10**7 * sum(F(a, 10**5) for k, a in weights)
    return F(ceil(10**6 * b), 10**6)


CHEAP = (237, (), 125)
COMMON = (194, ((2, 46286), (4, 2058), (5, 4894)), 125)
OPTIONS = {0: CHEAP, 5: COMMON}


def parameters(K, opt=None):
    c, w, o = opt or OPTIONS[K]
    b = wave(c, w, o)
    charge = 224 * sum(F(a, 10**5) * moments(h, K) for h, a in w) if w else F(0)
    return c, b, charge


if __name__ == "__main__":
    for k in OPTIONS:
        c, b, s = parameters(k)
        print(k, c, float(b), float(s), [str(moments(h, k)) for h, a in OPTIONS[k][1]])
