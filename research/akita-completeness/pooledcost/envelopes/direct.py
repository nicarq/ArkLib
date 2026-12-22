from fractions import Fraction as F
from functools import cache
from itertools import pairwise
from math import ceil, floor

from allowance import fees
from choices import BUDGET, DELTA, EXCEPTION, RESERVE, RETRY, B
from coefficients import PALETTE, guides
from schedule import LIMIT, PPB, derivative, interval

PROGRAMS = (
    (18, 75, 150),
    (20, 70, 1400),
    (17, 50, 3400),
    (15, 35, 7000),
    (10, 20, 12000),
)
STEP = 1000


def poly(b, c, d):
    h = (F(0), F(b, 1000 * 20), F(c, 1000 * 20**2), F(0), F(0), F(0), F(d, 20**6))
    a = ceil(-interval(h, F(0), F(0)) * 10**12)
    p = (F(a, 10**12), *h[1:])
    assert interval(p, F(0), F(0)) >= 0 and min(p) >= 0
    return p


def value(p, x):
    return p[0] + x * (p[1] + x * (p[2] + x**4 * p[6]))


@cache
def lines():
    _, rates = guides()
    result = []
    for i, (l, a, d) in enumerate(rates):
        for k, t in PALETTE:
            assert min(l, a, d, k, t) > 0
            result.append((1000 * d / (t * l), k * a / (t * l), i + 1, k, t))
    assert len(result) == 135
    return tuple(result)


@cache
def lower(index):
    x = B + F(index, STEP)
    best = max((p - m * x, i, k, t) for p, m, i, k, t in lines())
    return max(0, best[0])


def bins(p):
    y = F(0)
    for index in range(-STEP, STEP + 1):
        x = F(20 * index, STEP)
        m = 20 * derivative(p, x)
        if m < 0:
            continue
        assert index > -STEP
        yield index, y
        assert 0 <= m <= LIMIT
        q = value(p, x)
        assert q >= y
        if q >= 1:
            return
        y = q
    raise ValueError("The last price must reach one")


def charges(p):
    original = fees(F(1), p)
    return ceil(PPB * sum(original[:5]))


def row(steps, room, r):
    candidates = [(room + y) * lower(r + index) for index, y in steps if room + y < 1]
    h = min(candidates)
    m = floor(h * PPB)
    assert F(m, PPB) <= h < F(m + 1, PPB)
    return m


def report(program):
    p = poly(*program)
    k = charges(p)
    residual = BUDGET - k
    assert (
        residual > 0 and EXCEPTION + RETRY * (DELTA + F(k + residual, PPB)) <= RESERVE
    )
    room = F(residual, PPB)
    steps = list(bins(p))
    print(
        "coefficients, base in trillionths, first and last boundary, covered and remaining ppb",
        *program,
        int(p[0] * 10**12),
        steps[0][0],
        steps[-1][0],
        k,
        residual,
    )
    for i in range(-200, 651, 50):
        vals = [row(steps, room, r) for r in range(i, i + 50, 10)]
        assert all(y <= x for x, y in pairwise(vals))
        print("residual thousandths then response ppb at steps of ten", i, *vals)
    return steps


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    for program in PROGRAMS:
        report(program)
