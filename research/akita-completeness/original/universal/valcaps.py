from fractions import Fraction as Q

from valuation import bound

assert __debug__
from plane import moments


def cap(k, n, w):
    v = sum(moments(h, n)[k] * p for p, h in zip(w, [2, 4, 8, 16]))
    a, b = 4816, 15000
    while b - a > 1:
        t = (a + b) // 2
        if 2**148 * v <= (2 * n * (t - 4816)) ** k:
            b = t
        else:
            a = t
    if b < 15000:
        assert 2**148 * v <= (2 * n * (b - 4816)) ** k
    return b, k


def prices():
    u = [bound(i) for i in range(3)]
    u[2][2] = Q(1, 1 << 129)
    for m, d in [
        (2, 2),
        (2, 3),
        (2, 4),
        (2, 5),
        (2, 6),
        (4, 1),
        (6, 1),
        (8, 1),
        (10, 1),
        (12, 1),
        (4, 2),
        (6, 2),
        (8, 2),
        (4, 3),
    ]:
        w = [1] + [p[m] ** d for p in u]
        for n in [128, 64]:
            best = min(cap(k, n, w) for k in range(2, 194, 2))
            print(m, d, n, best)


if __name__ == "__main__":
    prices()
