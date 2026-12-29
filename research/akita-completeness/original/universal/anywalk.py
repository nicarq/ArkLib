from ast import literal_eval
from fractions import Fraction as F
from functools import cache
from itertools import product
from math import factorial
from pathlib import Path
from sys import argv

assert __debug__
C = literal_eval(
    (Path(argv[1]) / "Roots.lean").read_text().split("#", 1)[1].split("end", 1)[0]
)
P = 2**48
D = 2**80
assert len(C) == 256 and C[0] == P
steps = range(1, 5)
hs = range(129)


def digits(z):
    return ((z + 8) % 16 - 8) ** 2 + (((z + 8) // 16 + 8) % 16 - 8) ** 2


@cache
def powerbase(a, h, upper):
    u = max(0, min(P, abs(C[a * h % 256]) + (1 if upper else -1)))
    z = u * D ** (a * a) // P
    l, r = 0, D + 1
    while r > l + 1:
        m = (l + r) // 2
        if m ** (a * a) <= z:
            l = m
        else:
            r = m
    return min(D, r) if upper else l


def ipower(a, h, n, upper):
    v = powerbase(a, h, upper)
    x = D
    while n:
        if n % 2:
            x = (x * v + (D - 1) * upper) // D
        n //= 2
        v = (v * v + (D - 1) * upper) // D
    return x


def four(K):
    return [sum(x * C[(i * h) % 256] for i, x in enumerate(K)) for h in hs]


def tail(x):
    return min(
        F(1),
        1 / (2 * x),
        2 / (2 + max(F(0), 2 * x - 1) ** 2),
        2 / sum((x**i / F(factorial(i))) for i in range(40)),
    )


def bins():
    n = 16
    while n <= 3410 * 16:
        m = min(3410 * 16, 104 * n // 100)
        lo = [min(ipower(a, h, m, False) for a in steps) for h in hs]
        hi = [[ipower(a, h, n, True) for h in hs] for a in steps]
        t = [tail(F((16 * j - 8) ** 2, 2 * m)) for j in range(1, 9)]
        yield n, m, lo, hi, t
        n = m + 1


def run():
    table = list(bins())
    signs = [
        [
            0
            if any(b and a * h % 128 == 64 for a, b in zip(steps, e))
            else (-1) ** sum(b for a, b in zip(steps, e) if C[(a * h) % 256] < 0)
            for h in hs
        ]
        for e in product(range(2), repeat=4)
    ]
    for k in sorted({digits(i) for i in range(256)})[:-1]:
        K = [max(0, digits(z) - k) for z in range(256)]
        goal = F(sum(K[::8]), 32)
        assert 16 * F(max(0, 65 - k), 65) <= goal
        U = [max(0, 64 + j * j - k) for j in range(9)]
        A = four(K)
        coeffs = []
        for sign in signs:
            V = [
                (1 if j == 0 or j == 128 else 2) * (sign[j] * A[j] + sum(K)) for j in hs
            ]
            coeffs.append(
                (
                    [(h, v) for h, v in enumerate(V) if v > 0],
                    [(h, v) for h, v in enumerate(V) if v < 0],
                )
            )
        for n, m, lo, hi, t in table:
            if U[0] + sum(t[j] * (U[j + 1] - U[j]) for j in range(8)) <= goal:
                continue
            ceiling = int(256 * P * D * goal)
            for pos, neg in coeffs:
                u = sum(lo[h] * x for h, x in neg) + max(
                    sum(z[h] * x for h, x in pos) for z in hi
                )
                assert u <= ceiling, (k, n, m, float(u / ceiling))
    print("all signed walks passed")


if __name__ == "__main__":
    run()
