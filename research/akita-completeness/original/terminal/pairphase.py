from fractions import Fraction as F
from itertools import product

from linear4 import weights
from mbudget import costs
from phasegrid import A, abs_hat

assert __debug__


def verify():
    w = weights()
    same = F(13, 25)
    for u, v in zip(w[:64], w[64:], strict=True):
        assert 0 < 2 * (u + v) <= 5 * min(u, v)
        assert u * u + v * v <= same * (u + v) ** 2
    for d, e, p, q in product(range(-3, 4), range(-3, 4), range(-1, 2), range(-1, 2)):
        if abs(d) + abs(e) > 3:
            continue
        s, t = d * p - e * q, e * p + d * q
        assert max(abs(s), abs(t)) <= 3
        assert s * s + t * t == (d * d + e * e) * (p * p + q * q)
    for h in range(1, 4):
        for m in range(1, 7):
            assert abs_hat([1] * 16, 2 * h * m) <= A ** (m * m)
    costs(same)


if __name__ == "__main__":
    verify()
