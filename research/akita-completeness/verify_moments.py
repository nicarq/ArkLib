"""Shifted generating function computation, independent of moments.py."""
from math import comb
from pathlib import Path
from fractions import Fraction as F
import json


def central_difference(i,j,k):
    # (z+z^-1-2)^i (z²+z^-2-2)^j = z^(-i-2j) (z-1)^(2i) (z²-1)^(2j).
    return sum((-1)**(r+s)*comb(2*i,r)*comb(2*j,s)*(r+2*s-i-2*j)**(2*k)
               for r in range(2*i+1) for s in range(2*j+1)) // (1<<(i+j))


def shifted(d,a,b,n):
    """Use z-derivatives of log products, then add the unused positions back."""
    assert n<d
    B = [[comb(k,l)**2 for l in range(k+1)] for k in range(n+1)]
    D = {}
    for i in range(a+1):
        for j in range(b+1):
            if i+j == 0:
                continue
            cf = (comb(i+j-1,j) if i else 1) * d * (-1)**(i+j-1)
            D[i,j]=[0]*(i+j)+[cf*central_difference(i,j,k) for k in range(i+j,n+1)]
    W={(0,0):[1]+[0]*n}
    out=[0]*(n+1)
    for u in range(a+1):
        for v in range(b+1):
            if u or v:
                row=[0]*(n+1)
                for i in range(1 if u else 0,u+1):
                    for j in range(0 if i else 1,v+1):
                        h,z=D[i,j],W[u-i,v-j]
                        for k in range(u+v,n+1):
                            row[k]+=sum(B[k][l]*h[l]*z[k-l] for l in range(i+j,k-u-v+i+j+1))
                assert all(x%(u or v)==0 for x in row)
                W[u,v]=[x//(u or v) for x in row]
            mult=comb(d-u-v,a-u)*comb(d-a-v,b-v)
            for k,val in enumerate(W[u,v]):
                out[k]+=mult*val
    return out


if __name__=="__main__":
    if not __debug__:
        raise RuntimeError("Run without Python optimization")
    initial=json.loads(Path("results/moments.json").read_text())
    for d,b,n in [(128,0,110),(64,11,62)]:
        answer=shifted(d,31,b,n)
        assert answer==initial[str(d)]
        print(f"d={d}: all {n+1} moments agree with the shifted computation")
