"""Exact checks of the tail arithmetic, layout and varying trial intercept."""
from decimal import Decimal, localcontext
from fractions import Fraction as F
from itertools import product
from math import ceil

from trial_score import K, R, PPB, charge, segment
from score_tail import SCALE, exponential, atom, sigma_of, groups
from interior import interior, q


def rounding():
    cases = {(k, 32) for k in range(-2560, 2561)}
    for g in groups():
        sigma = sigma_of(g)
        for t, w, digit in product((-4, 1, 3, 8), (3, 5, 6, 10, 12, 20), range(-8, 8)):
            cases.add((t*w*(2*digit**2-43), 2*sigma))
    with localcontext() as c:
        c.prec = 75
        for n, d in cases:
            x = (Decimal(n)/d).exp()
            y = Decimal(exponential(n, d))/SCALE
            assert x <= y <= x*Decimal("1.00001")+Decimal("2e-34")
        assert atom(0, 1) == SCALE
    print("exponential comparisons", len(cases))


def dependence():
    checked = 0
    for x, y in product(range(-2, 3), repeat=2):
        points = ((x, y), (-x, -y))
        for a, b in product(range(-3, 4), repeat=2):
            cost = sum(exponential(z-a, 1) for z, _ in points)
            other = sum(exponential(z-b, 2) for _, z in points)
            assert sum(u+v > a+b for u, v in points)*SCALE <= max(cost, other)
            checked += 1
    assert sum(2*x > 1 for x in (-1, 1))*2 > sum(x+y > 1 for x, y in product((-1, 1), repeat=2))
    print("two-atom couplings", checked, "independence shortcut rejected")


def prices():
    tested = 0
    for gap, offset, den in product((1, 7, 29, 10000), range(-4, 5), (1, 3, 17)):
        a = F(K-gap)+F(1, den)
        p = K+offset
        if a > p:
            continue
        estimated = charge(p, a//1, ceil(a))
        exact = min(PPB, R*(p-a)/(K-a)) if a < K else PPB
        assert exact <= estimated
        tested += 1
    points = ((0, 2), (3, 7), (8, 13), (21, 18))
    for n in range(91):
        p, lo, hi = segment(points, n, 4)
        assert lo <= hi <= p
        t = min(n, 84)
        assert p == ceil(max(F(b*(4*z-t)+v*(t-4*x), 4*(z-x)) for x, b in points
                             for z, v in points if x < z and 4*x <= t <= 4*z))
    print("trial comparisons", tested, "hull probes", 91)


def packing():
    assert min(7*(2**32-1)//15+1-q, -(q-1)//2) > -8*(2**32-1)//15
    assert 5*31*64 < 32768
    assert 4312954**2 <= 16384*1135350370 < 4312955**2
    assert 16384*9+2*4312954//256 == 181150 < 196608
    seen = set()
    for p, d in product(range(2048), range(11)):
        c, w = divmod(p, 256)
        h, m = divmod(11*c+d, 8)
        entry = 2048*h+256*m+w
        assert entry == c*256*11+w+d*256 and entry not in seen
        seen.add(entry)
    for r in range(66, 96):
        assert interior(r) == {b for b in range(710) if
                               {(16768+11*b+l)//256 for l in range(11)} == {r}}
    print("layout positions", len(seen), "row checks", 30, "terminal and all-minus-eight checks passed")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions.")
    rounding()
    dependence()
    prices()
    packing()
