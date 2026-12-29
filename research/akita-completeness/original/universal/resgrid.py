from math import log2

import lag as l
from scorewide import ONE, TABLE, UNIT, Q, cache, exp2up, high, masses, up

COSTS = TABLE
B = None
DELTA = 11


def contrast(n):
    return 550 if n == 4 else 490


STEP = 35


@cache
def outer(arg):
    n, r, A = arg
    c = masses(n - r)
    md = c.index(max(c))
    f = masses(r) if r else [1]
    z = [
        exp2up(Q(t, UNIT) * B)
        for t in (list(COSTS) + [512 * UNIT] * 500)[: 2350 + len(c) + len(f)]
    ]
    d = [
        up(
            high(sum(a * b for a, b in zip(f, z[i:])), ONE << (512 * r))
            * B.denominator,
            B.numerator,
        )
        for i in range(2350 + len(c))
    ]
    l = [0] * len(c)
    for i in range(md, len(c) - 1):
        j = min(len(d) - 2, max(0, i + contrast(n) + (i - md) * STEP // 50))
        l[i + 1] = l[i] + d[j + 1] - d[j]
    for i in reversed(range(md)):
        j = min(len(d) - 2, max(0, i + contrast(n) + (i - md) * STEP // 50))
        l[i] = l[i + 1] - d[j + 1] + d[j]
    L = [
        l[i]
        if i < md
        else min(
            max(350000000, round(UNIT * (512 * (n - r) - log2(h) - 11) / A)),
            max(l[i], round(UNIT * (512 * (n - r) - log2(h) - DELTA) / A)),
        )
        for i, h in enumerate(c)
    ]
    k = -min(L)
    L = [a + k for a in L]
    assert min(L) >= 0 and len(z) >= 2349 + len(c) + len(f)
    H = high(
        sum(h * exp2up(Q(A * t, UNIT)) for h, t in zip(c, L)), ONE << (512 * (n - r))
    )
    curve = [max(a - b for a, b in zip(d[i:], L)) for i in range(2350)]
    assert min(curve) >= 0 and curve == sorted(curve)
    return H, curve


l.base = outer
