import sys
from fractions import Fraction as Q
from functools import cache
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "l3"))

import steppedmiddle as base
from certificate import P, up
from dual import A, root
from mixedmiddle import projected, pullback

assert __debug__


def check_edges(late):
    assert late in (5, 6)
    edges = ((1, 2, 3), (late - 2, late - 1, late))
    powers = ((2, 2, late - 4), (late - 4, 2, 2))
    assert all(sum(z) == late for z in powers)
    for j in range(1, late + 1):
        mass = sum(
            q
            for edge, s in zip(edges, powers, strict=True)
            for i, q in zip(edge, s, strict=True)
            if i == j
        )
        assert mass == 2


@cache
def best(ms, late, n, c, t, d, gap):
    z = base.term(ms, n, c, t, d)
    if t:
        for taps in (8, 16, 32):
            if taps * t > 128:
                continue
            y = projected(ms, n, c, t, d, taps)
            er = pullback(48 - n // 4 - gap, t, taps) * base.term((late,), n, c, t, d)
            z = min(z, y + base.ceiling(er))
    return z


def score(full, d, gap):
    total = 0
    for a, n, c in base.groups():
        late = 5 + (1 <= a <= 4)
        check_edges(late)
        ms = ((7 + (a < 4),) if full else ()) + (2, 2, late - 4)
        v = 0
        for t in range(2 * d + 1):
            v += best(ms, late, n, c, t, d, gap)
            if full and t:
                v += up(base.term((), n, c, t, d), 2**165)
        total += root(1001 * v, 1000 * P * 4**d, d)
    return total


def check():
    base.verify_inputs()
    assert Q(2**32, 2**32 - 99) ** (2048 + 9 * 256) < Q(1001, 1000)
    assert 61 * Q(1, 2**158) + Q(1, 2**30000) < Q(1, 2**150)
    for full, d, gap, targets in (
        (False, 2, 0, (334, 456)),
        (False, 2, 10, (280, 402)),
        (True, 6, 0, (1844, 2210)),
        (True, 6, 10, (1840, 2207)),
    ):
        u = score(full, d, gap)
        for x, bits in zip((1728, 2056), targets, strict=True):
            p = Q(u, 10600 * (x**2 - A)) ** d
            assert (p + Q(1, 2**150)) ** 100 < Q(1, 2**bits)
            print(full, d, gap, u, x, bits, flush=True)


if __name__ == "__main__":
    check()
