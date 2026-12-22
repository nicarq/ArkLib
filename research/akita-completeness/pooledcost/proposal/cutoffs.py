from fractions import Fraction as F
from math import ceil, comb, floor

from allowance import fees
from choices import DELTA, EXCEPTION, RESERVE, RETRY
from coefficients import PALETTE, guides
from discount import B
from schedule import LIMIT, PPB

TRANSPORT = F(1000421, 10**6)

CUBICS = (
    (180, -172, -1759, -33),
    (190, 72, -1776, -248),
    (200, 267, -1785, -418),
    (210, 427, -1790, -555),
    (220, 561, -1791, -669),
    (230, 675, -1791, -764),
    (240, 741, -1797, -829),
    (250, 826, -1795, -900),
    (260, 883, -1797, -952),
    (270, 932, -1798, -998),
    (280, 971, -1801, -1035),
    (300, 987, -1824, -1071),
    (320, 1047, -1823, -1127),
    (350, 1066, -1843, -1165),
    (400, 1142, -1843, -1240),
    (500, 1193, -1862, -1310),
)


def translate(p, z):
    return tuple(
        sum(v * comb(j, i) * z ** (j - i) for j, v in enumerate(p) if j >= i)
        for i in range(len(p))
    )


def polynomial(row):
    c = F(row[0], 1000)
    h = (*row[1:], 1000)
    value, derivative, _, _ = translate(h, 20 * c)
    assert value > 0
    den = value**2
    p = tuple(
        sum(u * v for i, u in enumerate(h) for j, v in enumerate(h) if i + j == k) / den
        for k in range(7)
    )
    a = translate(p, 20 * c)
    slope = 20 * a[1]
    assert a[0] == 1 and 0 < slope <= LIMIT
    assert slope == 40 * derivative / value
    assert h[2] + h[3] * (60 * c - 20 / slope) >= 0
    return p, slope


def cutoffs():
    for row in CUBICS:
        p, m = polynomial(row)
        charges = fees(F(1), p)[:5]
        covered = ceil(sum(charges) * PPB)
        joint = ceil((EXCEPTION + F(covered, PPB) + RETRY * DELTA) * PPB)
        raw = floor((RESERVE * PPB - joint) / (RETRY * TRANSPORT))
        assert raw > 0
        assert F(joint, PPB) + RETRY * TRANSPORT * F(raw, PPB) <= RESERVE
        print(
            "cut, slope in thousandths, covered, joint, remaining and group costs in ppb",
            row[0],
            ceil(1000 * m),
            covered,
            joint,
            raw,
            *(ceil(z * PPB) for z in charges),
        )


def ceilings(rates, threshold):
    for k, (l, a, d) in enumerate(rates):
        for i, j in PALETTE:
            value = (d - a * F(i, 1000) * (B + threshold)) / (l * F(j, 1000))
            yield value, k + 1, i, j


def boundaries():
    _, rates = guides()
    for z in range(-200, 851, 10):
        value, k, i, j = max(ceilings(rates, F(z, 1000)))
        v = ceil(value * 10**6) - 1
        l, a, d = rates[k - 1]
        assert F(v, 10**6) * l * F(j, 1000) + a * F(i, 1000) * (B + F(z, 1000)) < d
        assert v >= 0
        print("c+R in thousandths, V in millionths, support and factors", z, v, k, i, j)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    cutoffs()
    boundaries()
