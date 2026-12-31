import sys
from fractions import Fraction as Q
from itertools import combinations_with_replacement
from math import ceil
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "routes"))
import e
import sparse
from certificate import P, cos_range, exp_up, up

assert __debug__
_CASES = (
    (30, 11, 0,
     (280016912, 0, 28241008, 18990672, 515790725, 294475846, 15751612, 14600800),
     ((0, 70, 33204821), (50, 50, 50077868))),
    (30, 12, 6200,
     (714818629, 0, 137654615, 70681175, 1063215249, 632134836, 75726826, 21020113),
     ((0, 70, 60430346), (50, 50, 92297176))),
    (17, 11, 0,
     (255604912, 0, 29219438, 18050401, 455420593, 261947221, 16268605, 12354272),
     ((0, 100, 18521949), (70, 70, 16464723))),
    (17, 11, 224,
     (264868118, 0, 30508857, 18798099, 470093116, 270848794, 16870481, 12908716),
     ((0, 100, 19549794), (70, 70, 16418671))),
    (17, 11, 14336,
     (1650946485, 0, 492340237, 222698037, 1770265326, 1306133388, 281187276, 211604090),
     ((0, 70, 5045751), (0, 80, 77487641), (50, 60, 46134149), (60, 60, 36295641))),
    (17, 11, 14560,
     (1685462775, 0, 494313222, 230924926, 1800653969, 1306169958, 302369408, 211495798),
     ((0, 70, 13190126), (0, 80, 81976687), (50, 60, 13688746), (60, 60, 62458254))),
    (17, 11, 28672,
     (7882958513, 2805644091, 4141276065, 873740965, 4216951439, 2574332390, 1022204878, 587911707),
     ((0, 30, 441814547), (50, 50, 215118396))),
)


def _carry(x):
    return min(8, abs((x + 136) // 256))


def _states():
    levels = [0] + [256*h - b for h in range(1, 9) for b in (136, 119)]
    states = [(_carry(y)**2, _carry(-y)**2, y) for y in levels]
    for y in range(31*30*16 + 1):
        i = sum(y >= edge for edge in levels) - 1
        assert states[i][:2] == (_carry(y)**2, _carry(-y)**2)
    return states


def _cosh(x):
    return (P**2 // exp_up(x) + P**2 // exp_up(-x)) // 2


def _charge(active, terms):
    states = _states()
    values = {}
    for a, b, y in states:
        for u, v, z in states:
            total = 0
            for s, t, weight in terms:
                s, t = Q(s, 10000), Q(t, 10000)
                if not s:
                    exponent = active * 56 * e._RHO * (Q(exp_up(16*t) + exp_up(-16*t), 2*P) - 1)
                else:
                    exponent = Q(21, 160) * active * 14336 * (s*s + t*t)
                numer = _cosh(s*y)*_cosh(t*z) + _cosh(t*y)*_cosh(s*z) - 2*P**2
                total += weight * numer // (2 * P * (exp_up(exponent) - P))
            key = a+u, b+v
            values[key] = min(values.get(key, total), total)
    return values


def _middle(weights):
    a, b, c, d, l, m, n, p = weights
    lower, upper = zip(*(cos_range(i, 256) for i in range(256)), strict=True)
    values = {}
    for y, z in combinations_with_replacement(range(129), 2):
        def single(i, q):
            return 2 * (q[(i*y) % 256] + q[(i*z) % 256])

        def pair(i, k, q):
            return sum(q[(r*y+s*z) % 256] for r, s in ((i,k), (i,-k), (k,i), (k,-i)))

        amount = (a*single(2, lower) - (a+l+n+p)*single(1, upper)
                  + b*single(3, lower) - b*single(2, upper)
                  + d*single(4, lower) - (c+d)*single(3, upper)
                  + l*pair(1,1, lower) - m*pair(1,2, upper)
                  + n*pair(1,3, lower) + p*pair(2,2, lower)) // (4*P)
        key = e._middle(y) + e._middle(z), e._middle(-y) + e._middle(-z)
        assert key[0] >= key[1]
        values[key] = min(values.get(key, amount), amount)
    return values


def _check(active, table, offset, weights, terms):
    assert min(weights) >= 0 and all(0 <= s <= t and w > 0 for s, t, w in terms)
    guide = e._guide(table, offset)
    charge = _charge(active, terms)
    middle = _middle(weights)
    intercept = max(up(guide[i+k]+guide[j+h], 2)-d-z
                    for (i,j), d in middle.items() for (k,h), z in charge.items())
    raw = intercept + up(weights[4]+weights[6]+weights[7], 56) + sum(w for s, t, w in terms)
    print(active, table, offset, intercept, raw)
    return raw


def _run():
    e._moments()
    for y in range(129):
        assert e._middle(y) >= e._middle(-y)
    costs = [_check(*case) for case in _CASES]
    assert costs == [420436548, 965285002, 339550216, 351261272, 2182299636, 2242950470, 10648811427]
    factor = 1 - Q(47198061, 10**10)
    g = (1 - Q(961, 1000)*Q(costs[0], 10**9)/factor)*(1-Q(4925614, 10**7)-3*Q(1, 2**149))
    assert g >= Q(30144, 100000)
    assert ceil(costs[1]/factor) == 969862566
    print("joint lower", float(g), "extra 6200", ceil(costs[1]/factor))
    prices = {case[2]: x for case, x in zip(_CASES[2:], costs[2:], strict=True)}
    layout = sparse._layout(5)
    bill = Q(sum(n*prices[d] for d, n in layout.items()), 512 * 10**9)
    assert bill == Q(1206700671, 1280000000) and bill / factor < Q(18, 19)
    print("one band", bill, float(bill/factor))


if __name__ == "__main__":
    _run()
