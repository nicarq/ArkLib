import sys
from collections import Counter
from fractions import Fraction as Q
from itertools import combinations_with_replacement
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
import joint
from joint import P, cos_range, e, exp_up, up

assert __debug__
_SCALE = 10**9
_TERMS = (
     (1, 0, -309272, 0),
     (1, 1, 286028, 100423),
     (2, 0, 286028, 139394),
     (2, 1, -416905, 0),
     (2, 2, 244140, 147378),
     (3, 0, -416905, 0),
     (3, 1, 244140, 147804),
     (3, 2, 96455, 142013),
     (4, 0, 244140, 147897),
     (4, 1, 96455, 146340),
     (5, 0, 96455, 147794),
)
_CASES = (
     (30, 11, 0,
     (-755334929, 504054307, 339542484, -412855319, 65686099, -106301272, 78773360, -2718004, 19375310, 0, 0),
     ((0, 80, 18660566), (50, 50, 37597289))),
     (30, 12, 7200,
     (-1935128547, 1094227483, 902869470, -891174947, 142564257, -359402106, 250569350, -41263571, 105755831, -24979010, -22018346),
     ((0, 60, 14705912), (0, 70, 32428313), (50, 50, 74268988))),
     (17, 11, 0,
     (-620115223, 407884930, 281226406, -337744643, 54623002, -93267575, 67413810, -861648, 18479577, 0, 0),
     ((0, 90, 13843103), (0, 100, 5819068), (70, 70, 16282673))),
     (17, 11, 224,
     (-640734759, 420433506, 291117252, -348324515, 56326764, -97350104, 70170357, -487608, 19662721, 0, 0),
     ((0, 90, 18470808), (0, 100, 2600380), (70, 70, 16175763))),
     (17, 11, 5600,
     (-1351905515, 782676237, 625398468, -639518208, 100827211, -249264964, 181050075, -22494708, 67697841, -16300352, -10628856),
     ((0, 90, 37881885), (70, 70, 28471644))),
     (17, 11, 14336,
     (-3577776169, 1582154628, 1582190328, -1237029489, 243583168, -774782867, 536196005, -121407116, 359295080, -185962304, -119801976),
     ((0, 60, 123293159), (0, 70, 2505402), (60, 60, 69718486))),
     (17, 11, 14560,
     (-3651669816, 1606943250, 1610479211, -1241465831, 239934528, -791949593, 545747916, -123276725, 370322904, -196499875, -129324305),
     ((0, 60, 113930551), (0, 70, 21488993), (60, 60, 68938203))),
     (17, 11, 28672,
     (-13257035456, 3835296077, 4962790827, -2382898761, 399731713, -2323973006, 1093843205, -285136341, 1014543714, -494852852, -404230696),
     ((0, 30, 42688867), (0, 40, 509195684), (60, 60, 143929290))),
)


def _rates():
    for i, j, b, a in _TERMS:
        w = i*i + j*j
        for v in range(16*(i+j) + 1):
            lo, hi = cos_range(v, 256)
            if b < 0:
                assert lo >= exp_up(Q(b*v*v, _SCALE))
            else:
                assert _SCALE*(P-max(-lo, hi)) >= P*b*v*v
        if b < 0:
            yield -e._RHO * w * b / _SCALE
        else:
            t = Q(31*w*14336*b, 126*_SCALE)
            assert (3*P + 22*exp_up(-t))*exp_up(Q(14336*a, _SCALE)) <= 25*P**2
            yield Q(a, _SCALE)


def _ceiling():
    step = 32
    rates = list(_rates())
    charges = []
    for (_, _, b, _), rate in zip(_TERMS, rates, strict=True):
        if b < 0:
            decay = P**2 // exp_up(rate*step)
            assert all(row[3][len(charges)] <= 0 for row in _CASES)
        else:
            decay = exp_up(-rate*step)
        x = P
        values = []
        for _ in range(30*14336//step + 1):
            values.append(x if b < 0 else up(55*x + P, 56))
            x = x*decay//P if b < 0 else up(x*decay, P)
        charges.append(values)
    for _, _, _, weights, _ in _CASES:
        signed = [w if b < 0 else abs(w) for w, (_, _, b, _) in zip(weights, _TERMS, strict=True)]
        peak = max(sum(a*x for a, x in zip(signed, row, strict=True))
                   for row in zip(*charges, strict=True))
        error = sum(max(0, -w)*(rate*step)**2/8 for w, rate in zip(signed, rates, strict=True))
        yield up(peak, P) + up(error.numerator, error.denominator)


def _middle(weights):
    values = {}
    cosines = [cos_range(i, 256) for i in range(256)]
    for y, z in combinations_with_replacement(range(129), 2):
        total = 0
        for (i, j, _, _), weight in zip(_TERMS, weights, strict=True):
            total += weight * sum(cosines[(r*y+s*z) % 256][weight < 0]
                                  for r, s in ((i,j), (i,-j), (j,i), (j,-i)))
        key = e._middle(y)+e._middle(z), e._middle(-y)+e._middle(-z)
        assert key[0] >= key[1]
        item = total // (4*P)
        values[key] = min(values.get(key, item), item)
    return values


def _second_band():
    u = Q(100**2, 64*8**2)
    assert 64*u**8*exp_up(8*(1-u)) + exp_up(-2) <= Q(15, 16)*P
    assert 2**(1024+480-4) >= 10000 * 4294967197**46
    assert 100**2 * 14336 <= 11974**2
    assert 136**2 * 128 <= 1540**2
    assert 2*(11974+1540)**2 <= 5600 * 256**2
    assert 2*11974**2 <= 224 * 1912**2
    for y in range(-11974, 11975):
        x = y*256
        digits = []
        for _ in range(8):
            digits.append((x+8)%16-8)
            x = (x+8)//16
        assert x == 0 and digits[:2] == digits[6:] == [0, 0]
        assert 256*abs(digits[4]) <= abs(y)+136
        assert 1912*abs(digits[5]) <= abs(y)
    cells = [0] * (6*512)
    for r in range(30):
        def zero(j):
            k = 1024*r+j
            return 15808 <= k < 29888 or k >= 3908608//128

        if all(zero(j) for j in range(1024)):
            continue
        cells[8*r:8*r+2] = [14336, 224]
        start = 240+8*(10*r+5)
        cells[start:start+8] = [14336]*8
        if not all(zero(j) for j in range(840, 848)):
            cells[start+10:start+14] = [14336, 14336, 5600, 224]
    assert all(cells[j::512].count(0) >= 4 for j in range(512))
    counts = Counter(sum(cells[j::512]) for j in range(512))
    assert counts == {0:290, 224:28, 5600:15, 14336:171, 14560:4, 28672:4}
    return counts


def _run():
    e._moments()
    costs = []
    for (n, table, offset, weights, terms), ceiling in zip(_CASES, _ceiling(), strict=True):
        assert all(0 <= s <= t and w > 0 for s, t, w in terms)
        high = joint._charge(n, terms)
        guide = e._guide(table, offset)
        intercept = max(up(guide[i+k]+guide[j+h], 2)-d-z
                        for (i,j), d in _middle(weights).items() for (k,h), z in high.items())
        cost = intercept + ceiling + sum(w for _, _, w in terms)
        costs.append(cost)
        print(n, table, offset, intercept, ceiling, cost)
    factor = 1 - Q(47198061, 10**10)
    g = (1 - Q(961, 1000)*Q(costs[0], _SCALE)/factor)*(1-Q(4925614, 10**7)-3*Q(1, 2**149))
    prices = {row[2]: x for row, x in zip(_CASES[2:], costs[2:], strict=True)}
    print("G", float(g), "selected", float(costs[1]/factor/_SCALE))
    assert g >= Q(33167, 100000)
    assert costs[0] == 358725208 and costs[1]/factor <= 976065000
    bill = Q(sum(n*prices[d] for d, n in _second_band().items()), 512*_SCALE)
    print("second band", bill, float(bill/factor))
    assert bill/factor <= 1-Q(1, 10000)


if __name__ == "__main__":
    _run()
