import sys
from collections import Counter
from fractions import Fraction as Q
from functools import cache
from math import ceil
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "l3"))
from certificate import CYL, MASS, P, cos_range, exp_up
from earlier import abs_hat

assert __debug__


def upper(x, j=0):
    assert isinstance(x, (Q, int))
    r = ceil(P * x)
    for _ in range(j):
        from math import isqrt

        r = isqrt(r * P - 1) + 1 if r else 0
    return Q(r, P)


x = list(range(256))
d = [2 * (((i + 8) % 16 - 8) ** 2) - 43 - (-1) ** i for i in x]
y = [2 * ((((i + 8) // 16 + 8) % 16 - 8) ** 2) - 43 for i in x]


def masses(f, t):
    b = [Q() for i in range(65)]
    for i in x:
        b[min(i % 128, 128 - i % 128)] += abs_hat(f, i) / t
    return b


dm, mm = [masses(f, 2) for f in (d, y)]
assert dm[0] == mm[0] == 0
dd, md = [masses([a * a for a in f], 4) for f in (d, y)]


def signed(f, h):
    return sum(max(a * c for c in cos_range(4 * h * j)) for j, a in enumerate(f))


for f in (y, [a * a for a in y]):
    assert signed(f, 1) < 0 and signed(f, 3) < 0
for i in (1, 3):
    md[i] -= 2 * abs_hat([a * a for a in y], i) / 4
s = list(range(-8, 8))
p = [i + j for i in s for j in s]


def dif(L):
    return [a - b for a in L for b in L]


def counts(L):
    return tuple(Counter(L).items())


S, B, SS, BB, BM = map(counts, [s, p, dif(s), dif(p), dif(s)])


@cache
def factors(m, n, k, j):
    def g(u):
        v = cos_range(4 * u)[1]
        return exp_up(-Q(j * m * k * (P - v), 4 * n * P))

    return [g(2 * i) for i in range(128)]


def poly(a, C, h):
    return Q(sum(a[t * h % 128] * n for t, n in C), P * sum(n for t, n in C))


def power(A, B, n, b, j):
    return upper(max(A**r * B ** (n - r - b) for r in (n - 96, 32)), j)


def price(m):
    res = [Q()] * 4
    for n, k, _, w in CYL[:6]:
        assert n >= 96
        A = factors(m, n, k, 2)
        E = factors(m, n, k, 4)
        diag = [Q(1)]
        off = [[Q(1)] for _ in range(2)]
        for h in range(1, 65):
            diag.append(
                power(poly(A, S, h), max(poly(A, B, h), poly(A, BM, h)), n, 0, 1)
            )
            C, F = poly(E, SS, h), poly(E, BB, h)
            for j in range(2):
                off[j].append(power(C, F, n, j * 32, 3))

        def dot(a, b):
            return sum(x * y for x, y in zip(a, b))

        for j, a in enumerate((dd, md)):
            res[j] += Q(w, MASS) * dot(a, diag)
        for j, a in enumerate((dm, mm)):
            res[2 + j] += Q(w, MASS) * (
                48512 * dot(a, off[0]) ** 2 + 1248 * dot(a, off[1]) ** 2
            )
    tail = Q(sum(c[3] for c in CYL[6:]), MASS)
    for j, a in enumerate((dd, md)):
        res[j] += tail * sum(a)
    for j, a in enumerate((dm, mm)):
        res[2 + j] += tail * 49760 * sum(a) ** 2
    rho = Q(2**32, 2**32 - 99) ** 128
    assert rho < Q(100001, 100000)
    print(m, [round(float(t), 4) for t in res])
    return [
        ceil(upper(rho * (416 * res[j] + res[j + 2]), 1)) + [21, 0][j] for j in range(2)
    ]


assert 224**2 - 416 == 49760
assert Q(416 + 1248 + 48512 * Q(100001, 100000 * 2**17), 4) < 21**2
if __name__ == "__main__":
    expected = [
        5118,
        3373,
        2440,
        1822,
        1394,
        1092,
        877,
        726,
        621,
        549,
        499,
        466,
        444,
        429,
    ]
    for m, v in enumerate(expected, 1):
        got = price(m)
        assert got == [520 if m == 1 else 440, v]
        print(got)
