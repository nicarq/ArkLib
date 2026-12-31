import sys
from fractions import Fraction as Q
from math import ceil
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
import joint
from joint import P, e, exp_up, up
from certificate import root_up

assert __debug__
_ZERO = (0,) * 8
_CASES = (
    (60, (11943942969, 0, 2847447607, 2500427647, 14593534924, 7198356741, 1805709557, 0),
     ((0, 70, 154207411), (40, 50, 1340690323))),
    (110, (2623490783, 0, 18302944, 0, 6459558994, 3448952884, 0, 392598740),
     ((0, 100, 139469230), (40, 90, 336537372))),
    (135, (11262890, 0, 78541, 0, 27731633, 14806760, 0, 1685452),
     ((0, 100, 139469230), (40, 90, 336537372))),
    (140, _ZERO, ((0, 130, 24140279), (80, 80, 43107081))),
    (145, _ZERO, ((70, 130, 1237674), (70, 140, 8884847))),
    (150, _ZERO, ((0, 180, 314812), (40, 180, 20278), (120, 120, 807593))),
    (155, _ZERO, ((70, 180, 103670), (140, 140, 35068))),
    (160, _ZERO, ((0, 220, 1801), (100, 180, 13451))),
)


def _budget(s, t):
    u = 16*(s+t)
    a = (s*s+t*t)*min(Q(21, 160), e._RHO*(Q(exp_up(u)+exp_up(-u), 2*P)-1)/u**2)
    grid = Q(2**32, 2**32-99)**128
    for w, count in ((1, 32), (2, 96)):
        grid *= Q(sum(exp_up(26*a*w*i*i) for i in range(-8, 8)), 16*P)**count
    grid += Q(exp_up(26*a*14336), P*2**320)
    c = 8*224*a
    high = Q(1)
    for h in range(1, 9):
        tail = sum(Q(exp_up(-Q((256*h-r)**2, 2*54560)), P) for r in (136, 119))
        delta = Q(exp_up(c*h*h), P) - Q(P, exp_up(-c*(h-1)**2))
        high += delta * min(1, tail/(1-Q(15, 10**10)))
    return up(exp_up(13*14336*a)*root_up(ceil(P**2 * grid * high)), P) - P


def _prices(terms):
    states = joint._states()
    costs = [[0]*len(states) for _ in states]
    for i, j, weight in terms:
        assert 0 <= i <= j and j > 0 and weight > 0
        s, t = Q(i, 10000), Q(j, 10000)
        budget = _budget(s, t)
        left = [joint._cosh(s*y) for _, _, y in states]
        right = [joint._cosh(t*y) for _, _, y in states]
        for k in range(len(states)):
            for l in range(len(states)):
                val = left[k]*right[l]+right[k]*left[l]-2*P**2
                costs[k][l] += weight*val//(2*P*budget)
    for k, (a, b, _) in enumerate(states):
        for l, (c, d, _) in enumerate(states):
            yield a+c, b+d, costs[k][l]


def _check(cut, weights, terms):
    assert min(weights) >= 0
    middle = joint._middle(weights)
    high = list(_prices(terms))
    hinge = [10**9*max(0, i-cut) for i in range(257)]
    intercept = max(0, max((hinge[a+c]+hinge[b+d])//2-x-y
                           for (a,b), x in middle.items() for c,d,y in high))
    cost = intercept + up(weights[4]+weights[6]+weights[7], 56) + sum(w for _, _, w in terms)
    return ceil(224*cost/(1-Q(47198061, 10**10)))


if __name__ == "__main__":
    e._moments()
    for k in range(1024):
        cells = range(k, 30720, 1024)
        assert sum(15808 <= i < 15808+109*128 for i in cells) >= 13
        assert sum(i < 12288 and i//16 % 3 == 2 for i in cells) == 4
    assert all(e._middle(i) >= e._middle(-i) for i in range(129))
    limits = (3195, 916, 111, "15.14", "2.283", ".269", ".0353", ".00344")
    for case, limit in zip(_CASES, limits, strict=True):
        value = _check(*case)
        assert value < 10**9*Q(limit)
        print(case[0]*224, value)
    assert 512*Q(limits[-1])/(38000-35840) < Q(82, 100000)
    assert 512*Q(limits[-2])/(36000-34720) < Q(142, 10000)
