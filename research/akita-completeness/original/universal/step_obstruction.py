import sys
from fractions import Fraction as Q
from math import log2
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "l3"))

from certificate import CYL, MASS, P, exp_up
from earlier import G
from pair_obstruction import smoothing
from steppedmiddle import majorant

assert __debug__


def optional(m):
    return majorant(m, 126, 31)


def comparisons(level):
    n, k, f, mass = CYL[0]
    assert (n, k, f) == (126, 31, ())
    assert 0 < mass <= MASS
    slope = Q(31, 504)
    early, quad = optional(8)
    for m in range(1, 9):
        a, b = optional(m)
        assert a == m * slope and 0 <= 2 * (quad - b) <= early - a
    late = level * slope
    assert 2 * slope <= late <= Q(1, 2)
    assert all(optional(m)[1] == 0 for m in range(1, 6))
    if level >= Q(9, 4):
        a = 3 * slope
        assert a**2 - 3 * late**2 + 4 * late**3 <= 0
        assert (1 - 2 * late) ** 3 <= (1 - 2 * a) ** 2
    if level >= Q(8, 3):
        a, b = optional(6)
        assert b - 3 * late**2 + 4 * late**3 <= 0 and slope >= 2 * b
        assert (1 - 2 * late) ** 3 <= 1 - 2 * a + 4 * b
    return Q(mass, MASS) ** 14


def steps(level):
    counts = [1] + [0] * 37
    denom = 1
    for a, b, n in (
        (*optional(8), 126),
        (level * Q(31, 504), Q(0), 3 * 126),
        (*majorant(4, 121, 29), 128),
    ):
        p = 1 - a + 3 * b / 2
        q = a - 2 * b
        assert min(p, q, b) >= 0 and p + q + b / 2 == 1
        scale = p.denominator * q.denominator
        x, y = int(scale * p), int(scale * q)
        assert Q(x, scale) == p and Q(y, scale) == q
        for _ in range(n):
            counts = [
                x * s + y * t for s, t in zip(counts, [0] + counts[:-1], strict=True)
            ]
        denom *= scale**n
    return Q(counts[37], denom)


def check():
    c = smoothing()
    s = 4 * 37
    first = Q(224 * 261 * 998, 10 * 1000) * Q(P, exp_up(Q(7, 4) * c * s))
    rise = first - 224 * 16 * G ** (12 * s)
    hit = (rise - 1028) / (9520 - 1028)
    assert hit > Q(27, 10000)
    assert 2 * sum(60 if (3 * p + 1) % 512 < 240 else 25 for p in range(512)) == 42400
    for level, bits in ((Q(2), 102), (Q(9, 4), 110), (Q(8, 3), 122)):
        cost = comparisons(level) * steps(level) * hit
        assert cost > Q(1, 2**bits)
        print(level, bits, -log2(float(cost)))


if __name__ == "__main__":
    check()
