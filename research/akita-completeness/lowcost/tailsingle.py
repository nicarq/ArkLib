from fractions import Fraction as F
from functools import cache
from math import ceil, factorial

from binary_low import loss
from singlelow import Q, bias, digit, parts, product_of, radical, weighted

N = 16
W = [32 + 96 * 2**k for k in range(N + 1)]
JUMP = 712260113


@cache
def atoms(r, v):
    co = digit(r)
    if v == 3:
        return co[0], co[8]
    return sum(co[:: 2 ** (v + 1)]), sum(co[2**v :: 2 ** (v + 1)])


@cache
def powerlist(split, v):
    if not split:
        return [F(1)]
    a, b = atoms(split[0], v)
    p = powerlist(split[1:], v)
    return [a * x + b * y for x, y in zip(p + [0], [0] + p)]


@cache
def absolute(n):
    out = [[F() for k in range(n + 1)] for v in range(4)]
    for split in parts(n, n):
        shape = product_of(factorial(r) for r in split) * product_of(
            factorial(split.count(r)) for r in set(split)
        )
        size = factorial(n) // shape * product_of(W[r] for r in split)
        assert factorial(n) % shape == 0
        for v in range(4):
            for k, x in enumerate(powerlist(split, v)):
                if k:
                    out[v][k] += size * x
    return tuple(tuple(ceil(x) for x in row) for row in out)


@cache
def reference():
    digitmom = [
        F(sum((2 * x * x - 43) ** n for x in range(-8, 8)), 16 * 2**n)
        for n in range(N + 1)
    ]
    return weighted(digitmom)


@cache
def error(n, h):
    eps = radical(bias(h)) if h >= 0 else 0
    rho = radical(F(2**32, Q) ** 1024) if h < 0 else 1
    result = sum(
        x * (loss(v, k) + eps)
        for v, row in enumerate(absolute(n))
        for k, x in enumerate(row)
        if k and x
    )
    return ceil(rho * result)


def evaluate(p, x):
    y = 0
    for a in reversed(p):
        y = a + x * y
    return y


def dot(p, q):
    m = reference()
    return sum(x * y * m[i + j] for i, x in enumerate(p) for j, y in enumerate(q))


@cache
def orthogonal(d):
    a = [F()] * d + [F(1)]
    for k in range(d):
        b = orthogonal(k)
        c = dot(a, b) / dot(b, b)
        for i, x in enumerate(b):
            a[i] -= c * x
    return a


def poly(d):
    a = [round(x) for x in orthogonal(d)]
    sq = [0] * (2 * d + 1)
    for i, x in enumerate(a):
        for j, y in enumerate(a):
            sq[i + j] += x * y
    return a, sq


@cache
def numerator(d, h):
    a, sq = poly(d)
    return dot(a, a) + sum(abs(x) * error(i, h) for i, x in enumerate(sq))


@cache
def denom(d, t):
    _a, sq = poly(d)
    low = t - 49
    return max(
        F(v, 50 * evaluate(sq, k))
        for k in range(low // 2 + 1, 9521)
        if (v := 2 * k - low) > 0
    )


def cost(d, t, h):
    price = JUMP * denom(d, t) * numerator(d, h)
    return ceil(price)


def scan():
    ref = reference()
    for i in range(1, N + 1):
        print(
            "order, independent raw moment and error",
            i,
            round(float(ref[i]), 2),
            *[f"{error(i, h):.3g}" for h in (-1, 8, 16)],
            flush=True,
        )
    for d in range(3, N // 2 + 1):
        a, _sq = poly(d)
        print(
            "orthogonal d and coeffs",
            d,
            a,
            "excess ratio above reference",
            *[round(float(numerator(d, h) / dot(a, a)), 3) for h in (-1, 8, 16)],
            flush=True,
        )
    for h in (-1, 5, 7, 8, 11, 16):
        for t in (3000, 3500, 4000, 4400, 4800, 5000, 5500, 6000, 6500, 7000):
            print(
                "live x, cap above 9632, ppb",
                h,
                t,
                *[cost(d, t, h) for d in range(3, N // 2 + 1)],
                flush=True,
            )


if __name__ == "__main__":
    scan()
