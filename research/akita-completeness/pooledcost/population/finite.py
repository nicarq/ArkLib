from fractions import Fraction as F
from functools import cache
from hashlib import sha256
from pathlib import Path

from colex import RATE, check
from modes import PERIOD, SCALE, TILT, ceildiv, factors, power

from columns import START, STOP, UNIT, guide, levels, modes, population, rotated

ORDER = 2**32
SUPPORT = 126
HITS = 31
MASKS = 12
MODES = 7
CAP = 7800


@cache
def population_terms(t, k, g):
    r = factors(t, k)
    x = [F(max(0, j - SCALE), SCALE) for j in r]
    peak = max(x)
    upper = F(14336 * g, SCALE * SUPPORT)
    assert 0 <= upper <= F(3, 10)
    assert all(v * SCALE <= j * j * g for j, v in enumerate(x))
    second = 1 + upper + F(41, 125) * peak + F(445, 126 * 125) * peak**2
    coeff = F(465, 125) / ((1 + upper) * second)
    assert 0 < coeff <= F(465, 125)
    assert HITS >= 2 * coeff * (1 + upper) ** 2
    return x, coeff, upper


def exponential(x):
    assert x < ORDER
    den = ORDER * x.denominator - x.numerator
    base = ceildiv(ORDER * x.denominator * SCALE, den)
    return power(base, ORDER)


def adjusted(e, t, k, g):
    x, c, upper = population_terms(t, k, g)
    m = F(e * g, SCALE * SUPPORT * MASKS)
    assert 0 <= m <= upper
    slope = HITS / (1 + m) + 2 * c * m
    scores = [(slope - c * z) * z / SUPPORT for z in x]
    edges = [s - RATE * HITS * z / SUPPORT for s, z in zip(scores, x, strict=True)]
    assert min(edges) >= 0
    d = MASKS * (max(scores) + max(edges))
    beta = (1 + d / 2) / (1 + d + d**2 / 2)
    net = [s - beta * (s + a) / 128 for s, a in zip(scores, edges, strict=True)]
    assert net[0] == 0 and min(net) >= 0
    unit = max(z / (j * j) for j, z in enumerate(net[1:], start=1))
    extra = MASKS * (c * m * m - slope * m) + e * unit
    base = SCALE + ceildiv(e * g, MASKS * SUPPORT)
    return ceildiv(power(base, MASKS * HITS) * exponential(extra), SCALE)


def quote(e, t):
    value = 0
    for k, (kernel, g, peak, discount, _) in enumerate(modes(t)):
        b = e * g
        full = population(b)
        amount = min(rotated(b, peak, full), ceildiv(full * discount, SCALE))
        if k < MODES:
            amount = min(amount, adjusted(e, t, k, g))
        value += kernel * amount
    return ceildiv(
        UNIT * 65536 * value * TILT**496, PERIOD * SCALE**2 * (TILT + t) ** 496
    )


def payments():
    check()
    assert sum(range(1, HITS)) == 465
    assert 2 * sum(i * i for i in range(1, HITS)) <= 465 * 41
    assert sum(i * i * (i - 1) for i in range(1, HITS)) <= 465 * 445
    costs = levels()
    result = costs.copy()
    tilts = {guide(e) for e in range(START, STOP + 1, 50)}
    used = set()
    for j in range(START // 50, STOP // 50 + 1):
        e = 50 * j
        t = min(113, guide(e) + (2 if e <= 55000 else 1))
        used.add(t)
        result[j] = min(costs[j], max(quote(e, t), costs[j - 96]))
    assert used <= tilts
    print(
        "tilts, variance modes, knot count", len(used), MODES, 1 + (STOP - START) // 50
    )
    for a in range(30000, STOP, 10000):
        lo = a // 50
        hi = min(STOP // 50 + 1, lo + 200)
        print(
            "minimum energy, worst excess over .77 in billionths",
            a,
            max(ceildiv(100 * result[j] - 77 * costs[j], 100) for j in range(lo, hi)),
        )
    print(
        "samples",
        [
            (e, result[e // 50])
            for e in (35000, 45000, 50000, 55000, 60000, 80000, 100000, STOP)
        ],
    )
    print("price digest", sha256(save(result)).hexdigest())
    return result


def save(values):
    return (" ".join(map(str, values)) + "\n").encode()


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    Path("population.txt").write_bytes(save(payments()))
