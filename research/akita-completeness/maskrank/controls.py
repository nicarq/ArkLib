from collections import Counter
from fractions import Fraction
from itertools import product
from math import comb

import count


def center_by_recurrence(m):
    n = 1024
    coeff = [1]
    total, weighted = 1, 0
    for j in range(1, n*(m-1)//2+1):
        x, r = divmod(n*j*total-(n+1)*weighted, j)
        assert r == 0 and x > 0
        coeff.append(x)
        total += x
        weighted += j*x
        if j >= m-1:
            k = j-m+1
            total -= coeff[k]
            weighted -= k*coeff[k]
    return coeff[-1]


def atoms():
    for m in (16, 128):
        assert count.peak(m) == center_by_recurrence(m)
    print("Both central coefficients match the logarithmic derivative recurrence.")

    def conv(a, b):
        c = Counter()
        for (x, y), i in a.items():
            for (u, v), j in b.items():
                c[(x+u)%5,(y+v)%5] += i*j
        return c

    def diff(a):
        return conv(a, {(-x,-y): w for (x,y),w in a.items()})

    base = Counter(product(range(3), repeat=2))
    full = Counter({(0,0):1})
    for k in range(8):
        transformed = Counter(((x+k*y+k)%5,(k*x+(k*k+1)*y+1)%5) for x,y in base)
        assert len(transformed) == len(base)
        full = conv(full, transformed)
    bound = diff(diff(diff(base)))[0,0]
    assert max(full.values()) < bound
    assert max(conv(base,base).values()) == diff(base)[0,0]
    assert bound == max(conv(conv(diff(base), diff(base)), conv(diff(base), diff(base))).values())
    singular = Counter({(0,0):9})
    assert max(conv(singular,singular).values()) > diff(base)[0,0]
    shared_pair = Counter(((x-x)%5,(y-y)%5) for x,y in base)
    assert Fraction(max(shared_pair.values()),9) > Fraction(diff(base)[0,0],81)
    print("Eight affine images on F5^2, peak and bound", max(full.values()), bound)
    print("Singular maps and reused inputs both violate the unrestricted comparison.")


def geometry():
    rows = [dict() for _ in range(60)]
    for h,d,t in product(range(512), range(5), range(6)):
        r,j = divmod(30*h+6*d+t,256)
        rows[r][j] = (h,d)
    prior = set()
    for r,row in enumerate(rows):
        assert set(row) == set(range(256))
        for a in range(4):
            kept = set(range(16,256)) - set(range(64*a+14,64*a+53))
            if a == 0:
                assert min(kept) >= 32
            freq = Counter(row[j] for j in kept)
            ok = sorted(5*h+d for (h,d),v in freq.items() if v == 6 and h not in prior)
            assert tuple(ok) == count.slots(a,r)
        prior.update(h for h,_ in row.values())
    assert len(prior) == 512
    print("All 15360 slot addresses and 240 row selections agree with forward enumeration.")


def digits():
    def upper(u):
        return tuple(y for y in range(-9,10) if -2**31 <= u + 128**4*y < 2**31)
    span = sum(128**d for d in range(4))
    for u in (-64*span,-1,0,1,63*span):
        assert len(upper(u)) == 16
    assert upper(-1) != upper(0)
    assert 2**32 - 99*(9*1024*2048) > 2**31
    assert 2**32 - 99*(512*1024*2048) < 0
    print("The top interval moves at zero. The local grid comparison cannot use the same estimate globally.")


def budget():
    two = Fraction(240*9**64, 2**256)
    other = Fraction(1, 2**41)+Fraction(2*(4*24*comb(26,2)+6*comb(8,2))*9**64, 2**256)
    assert two < Fraction(1,2**45) < other
    assert Fraction(6148411462,10**12) + Fraction(1009,1000*2**45) < Fraction(6149,10**6)
    print("The 2^-45 allowance fits the old reserve and the displayed 6149 ppm ceiling.")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions.")
    atoms()
    geometry()
    digits()
    budget()
