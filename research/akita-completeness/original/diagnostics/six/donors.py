import sys
from math import comb, isqrt
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from direct_baseline import P, Q, cos_range, exp_up

assert __debug__


def _period(t):
    ways = sum(comb(128//t, 2*d//t) * comb(2*d, d) * comb(128-2*d, 31-d)
               for d in range(32) if 2*d % t == 0)
    return Q(isqrt(ways)+1, 2**98)


def _off_diagonal():
    weights = [1 if i % 4 == 0 else 2 for i in range(128)]
    pairs = sum(sum(w*weights[(i+s) % 128] for i, w in enumerate(weights))
                * _period(128//(s & -s)) for s in range(1, 128))
    assert sum(weights) == 224 and sum(w*w for w in weights) == 416
    return (2 * 42**2 * pairs / 224**2)**2


def _single():
    p2 = Q(sum(comb(48,d)*comb(2*d,d)*comb(128-2*d,31-d) for d in range(32)), 2**196)
    p4 = Q(sum(comb(48,d)*comb(128-2*d,31-2*d) for d in range(16)), 2**227)
    return 128*(p2*25**2 + (2*p4 + 12*Q(1,2**129))*5000**2)


def _middle(a):
    err = Q(45 if a == 5 else 18, 1000)
    rho = Q(comb(128, 31), 2**98)
    lo, hi = 0, 100000
    while lo + 1 < hi:
        t = (lo+hi)//2
        if rho * Q(t, 100000)**31 <= err:
            lo = t
        else:
            hi = t
    limit = Q(lo,100000)
    assert rho * limit**31 <= err
    c = [Q(max(map(abs,cos_range(a*i,256))),P) for i in range(17)]
    tilt = Q(44 if a == 5 else 35, 10)
    digits = range(-8, 8)
    single = Q(sum(exp_up(tilt*c[abs(v)]) for v in digits),16*P)
    pair = Q(sum(exp_up(tilt*(c[abs(v-w)]+c[abs(v+w)]))
                 for v in digits for w in digits),256*P)
    return single**32 * pair**48 * Q(exp_up(-8*tilt*limit),P)**16


def _check():
    g = [v*v-22+v%2 for v in range(-8,8)]
    assert sum(g[::2]) == sum(g[1::2]) == 0
    assert [sum(v*v for v in g[b::2]) for b in (0,1)] == [8*420, 8*336]
    diagonal = 378 + Q(42,25) + Q(14*378,5000)
    assert diagonal * Q(416,224**2) + Q(1,2) < Q(37,10)
    p = _off_diagonal() + _single() + sum(_middle(a) for a in range(5,49))
    loss = Q(1,2**320) + Q(2**32,2**32-99)**2048 * (109*comb(128,4) + 128*comb(8,4)) * p**4
    print("per cell times 2^46, total times 2^155",float(p*2**46),float(loss*2**155))
    assert loss < Q(1,2**155)


if __name__ == "__main__":
    _check()
