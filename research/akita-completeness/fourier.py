"""Exact upper sums for the high-frequency annulus integral. See proof.md."""
from fractions import Fraction as F
from math import comb, factorial, isqrt

Q = 1 << 80
H = 10**6


def cosine_table(d, n, count):
    """Enclose cos(k cos(j pi/d) / n) to absolute error below 10^-9."""
    angles = [(Q, Q), (-Q, -Q)]
    while len(angles) - 1 < d:
        half = [(isqrt(Q*(Q+l)//2), isqrt(Q*(Q+h)//2)+1) for l,h in angles[:-1]]
        angles = half + [(0,0)] + [(-h,-l) for l,h in reversed(half)]
    assert len(angles) == d+1 and all(0 <= h-l <= 100 for l,h in angles)
    assert Q < factorial(28) and n >= 1 and 410 * count**2 * 10**9 < Q
    starting = []
    for l,_ in angles[:d//2+1]:
        x = F(l,n*Q)
        p = sum((-1)**i*x**(2*i)/factorial(2*i) for i in range(14))
        starting.append(int(Q*p))
    assert max(map(abs,starting)) <= Q
    rows = [[Q]*len(starting), starting]
    for _ in range(2,count+1):
        r = [2*x*y//Q - z for x,y,z in zip(starting,rows[-1],rows[-2])]
        assert max(map(abs,r)) <= 2*Q
        rows.append(r)
    return rows


def upper_sum(d, n, left, right):
    """Cover the first angular sector for left/n <= x <= right/n."""
    assert d in (64,128) and 0 < left < right
    table = cosine_table(d,n,(4 if d==64 else 2)*right)

    def m(i,j):
        x,y = table[i], table[j]
        return (x[0]+y[0])*Q + 2*sum(a*b for a,b in zip(x[1:-1],y[-2:0:-1]))

    if d == 128:
        slope = 80
        base = F(9,8) + F(3,16*n*n) + F(1,10**7)
        divisor = 8*d*Q**2
        norm = F(86*2**31,comb(d,31))
        def numerator(i,j):
            return 8*abs(m(i,j)) + m(2*i,2*j)
    else:
        slope = 40
        base = F(489,200) + F(6204,1600*n*n) + F(1,10**6)
        divisor = 200*d*Q**2
        norm = F(43,comb(d,31)*comb(d-31,11))/(F(3,2)**31*F(4,5)**11)
        def numerator(i,j):
            a,b,c,e = (m(k*i,k*j) for k in range(1,5))
            return 600*abs(a)+320*abs(b)+225*b+64*e+240*abs(a+c)

    offset = int(base*H)+1
    total = cells = 0
    prev = []
    for i in range(left,right+1):
        row = [offset + H*numerator(i,j)//divisor+1 for j in range((i+slope)//slope+1)]
        if prev:
            assert len(prev)-1 == (i+slope-1)//slope
            for j in range(1,len(prev)):
                peak = max(prev[j-1],prev[j],row[j-1],row[j])
                assert peak > 0
                total += peak**(d//2)
                cells += 1
        prev = row
    return norm*total/(n*n*H**(d//2)), cells


def high(d, T):
    mesh = [(2,3,2*T)] if d == 128 else [(16,14,32),(3,6,3*T)]
    parts = [upper_sum(d,*block) for block in mesh]
    return sum(p for p,_ in parts), sum(size for _,size in parts)


if __name__ == "__main__":
    import json
    import sys
    if not __debug__:
        raise RuntimeError("Run without Python optimization")
    data = {}
    for d in [128,64]:
        result, cells = high(d,5120)
        data[d] = {"upper":str(result), "cells":cells}
        print(d,cells,float(result),file=sys.stderr)
    print(json.dumps(data,indent=2))
