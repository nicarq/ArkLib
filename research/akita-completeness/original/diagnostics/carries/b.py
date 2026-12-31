import sys
from fractions import Fraction as Q
from math import ceil
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "l3"))
from certificate import CYL, MASS, P, cos_range, exp_up

assert __debug__
_PASS1 = 1 - Q(15, 10**10)
_PASS2 = 1 - Q(47198061, 10**10)
_SINE = (
    3211, 4391, 0, 1658, 372, 532, 802, 737, 805, 472, 1260, 228, 997, 655, 1349,
    0, 0, 0, 0, 0, 0, 911, 286, 493, 262, 710, 32, 320, 925, 199, 0, 114, 1889,
    427, 725, 603, 1361, 0, 985, 138, 1143, 0, 1179, 296, 749, 13, 1639,
)


def _letters():
    def high(y):
        return ((y+136)//256)**2 if -2184 <= y <= 1911 else 0

    def middle(y):
        return ((y+136)//16 % 16 - 8)**2

    weights = (27788, 20864, 24508, 22060, 23969, 22376, 23824, 22493,
               23770, 22507, 23733, 22480, 23687, 22699, 22828, 23907)
    for y in range(256):
        assert ((y+8) % 16 - 8)**2 * P <= 32 * (P-cos_range(y, 16)[1])
        d = [cos_range(y*r, 256) for r in range(1, 17)] + [(0, 0)]
        correction = sum(w*(d[i+1][0]-d[i][1]) for i, w in enumerate(weights))
        assert 500*P*(middle(y)+middle(-y)) <= 24000*P + correction

    assert len(_SINE) == 47 and min(_SINE) >= 0
    c = [cos_range(i, 4096)[1] for i in range(4096)]
    for y in range(30*31*16 + 1):
        s = sum(b*c[(1024-r*y) % 4096] for r, b in enumerate(_SINE, 16))
        limit = (1400*P-1368*c[64*y % 4096])*256**2 + 10940*P*y*y - 256*y*s
        assert 5000*P*(high(y)+high(-y))*256**2 <= limit


def _high(variance):
    return Q(14, 100) + Q(10940, 10000)*variance/256**2


def _mean():
    inclusion = [sum(c*(Q(k, n) if i < n else int(i in fixed))
                     for n, k, fixed, c in CYL)/MASS for i in range(128)]
    assert sum(inclusion) == 31
    rho = max(62-sum(inclusion[r::4]) for r in range(4))/224
    assert rho < Q(243, 1000)
    first = (32, 24, _high(110*31*16))
    assert Q(2**32, 2**32-99)**128 * 4816 + Q(14336, 2**320) < 4817

    def cell(i):
        if i < 12288:
            return 224*first[i//16 % 3]/_PASS1
        if 15808 <= i < 15808+109*128:
            return 4817
        if 30128 <= i < 30448 or 30464 <= i < 30528:
            return 224
        return 14336 if i < 30536 else 0

    cost = [sum(cell(i) for i in range(k, 30720, 1024)) for k in range(1024)]
    pair = [(cost[k]+cost[k+512])/2 for k in range(512)]
    for b, limit in ((max(pair), 393), (sum(pair)/512, 377)):
        price = ceil(448*_high(rho*b)/_PASS2)
        assert price == limit
        print("mean", ceil(b), price)


def _tail(weight, high, trace, norm):
    a = [max(0, 256*j-136)**2 for j in range(9)]
    raw = max(weight*a[j]+Q(high-weight*j*j, 2*j+1)*(a[j+1]-a[j]) for j in range(8))
    mean = Q(21, 80)*trace
    if raw <= mean:
        return Q(1)
    r = raw/mean
    log = Q(0)
    while r >= 2:
        r /= 2
        log += Q(693148, 10**6)
    log += r-1-(r-1)**2/(2*r)
    return Q(exp_up((trace*log/2 - (raw-mean)*Q(40, 21))/(8*norm)), P)**8


def _joint(h):
    ordinary = 30536 - 109*128 - 384 - 4096
    energy = ordinary*14336 + 109*687165 + 384*224
    operator = Q(7, 4)*818745*ordinary + 2*128*(109*22500+8*40000) + 112*384*224
    total = Q(1, 2**140)
    next_cost = Q(1)
    previous_tail = 0
    for cut in range(59000000, 0, -1000000):
        trace = Q(224, 512)*(energy + cut)
        norm = (operator + 112*cut)/512
        next_cost = min(next_cost, _tail(448, h, trace, norm)/_PASS2)
        tail = min(Q(1), _tail(917504, cut-1000000, 160000000000, 52100000000)/_PASS1)
        assert tail >= previous_tail
        total += (tail-previous_tail)*next_cost
        previous_tail = tail
    assert previous_tail == 1
    return total


if __name__ == "__main__":
    assert 2*exp_up(-Q(693148, 10**6)) <= P
    assert 109*Q(1001, 1000)*(Q(64, 2**161)+Q(1, 2**152))+Q(1, 2**320)+Q(1, 2**180) < Q(1, 2**140)
    assert 917504*64 <= 59000000
    _letters()
    _mean()
    for h, bits in ((2500, 2), (3000, 4), (4000, 7), (5000, 10), (7500, 20), (10000, 30),
                    (12500, 41), (15000, 52), (18816, 69), (22000, 83), (25000, 96), (28672, 113)):
        bound = _joint(h)
        assert bound < Q(1, 2**bits)
        print(h, bits, float(bound))
