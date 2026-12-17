"""Integer Newton recurrence for the mean over fixed-size signed supports."""
from fractions import Fraction as F
from math import comb, factorial
import json
import sys


def sign_moments(i,j,n):
    counts = {}
    for k in range(i+1):
        for l in range(j+1):
            square = (i-2*k + 2*j-4*l)**2
            counts[square] = counts.get(square,0)+comb(i,k)*comb(j,l)
    s = [sum(freq*sq**h for sq,freq in counts.items()) for h in range(n+1)]
    assert all(v % (1 << (i+j)) == 0 for v in s)
    return [v >> (i+j) for v in s]


def unnormalized(d,a,b,n):
    """Return number of supports times the radial moments of orders 0 through n."""
    assert 0 <= n < d and 0 <= a and 0 <= b and a+b <= d
    binom = [[comb(k,j)**2 for j in range(k+1)] for k in range(n+1)]
    coeff = {}
    for i in range(a+1):
        for j in range(b+1):
            if i+j:
                m = d*comb(i+j,i)*(-1)**(i+j+1)
                coeff[i,j] = [s*m for s in sign_moments(i,j,n)]
    rows = {(0,0):[1]+[0]*n}
    for u in range(a+1):
        for v in range(b+1):
            if u+v == 0:
                continue
            r = [0]*(n+1)
            for i in range(u+1):
                for j in range(v+1):
                    if not i+j:
                        continue
                    h,w = coeff[i,j], rows[u-i,v-j]
                    for k,bc in enumerate(binom):
                        r[k] += sum(c*h[l]*w[k-l] for l,c in enumerate(bc))
            assert all(x % (u+v) == 0 for x in r)
            row = [x//(u+v) for x in r]
            assert row[0] == comb(d,u)*comb(d-u,v)
            assert all(0 <= x <= row[0]*(u+2*v)**(2*k) for k,x in enumerate(row))
            rows[u,v] = row
    return rows[a,b]


def low(m, R, L, T):
    assert isinstance(L,F) and (len(m)-1)%2 == 0
    out = F(0)
    for k in range(len(m)):
        moment = sum(comb(k,j)**2*R**(2*(k-j))*m[j] for j in range(k+1))
        integ = F(1,2*k+2) - F(3,2)*L/T/(2*k+3) + F(1,2)*(L/T)**3/(2*k+5)
        out += F((-1)**k*moment,4**k*factorial(k)**2*m[0])*L**(2*k+2)*integ
    return out


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without Python optimization")
    data = {}
    for d,b,n in [(128,0,110),(64,11,62)]:
        data[d] = unnormalized(d,31,b,n)
        print(d,n, data[d][0],file=sys.stderr)
    print(json.dumps(data,indent=2))
