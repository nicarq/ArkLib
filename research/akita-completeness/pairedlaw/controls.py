from collections import Counter
from fractions import Fraction as F
from functools import cache
from itertools import combinations_with_replacement, product
from math import ceil, comb, factorial, prod
from charge import ORDERS, joint_bounds
from positive import (
    decay, expansion, kernel_convolution, signed_groups, spectrum, UNIT, loss,
)
from carried_modes import moment as old_moment
from mask_cross import joint, placement, raw_inputs
from front import K, SPECTRAL


def check_history():
    moved = [j for j in range(512) if placement(j)[0]==1]
    assert len(moved)==384
    gaps = []
    for h,usable in [(1,11),(2,11),(3,11),(4,11),(7,11),(3,3)]:
        norms = tuple(old_moment(i,h,1,p) for i,p in ORDERS)
        for extra,suffix in {placement(j) for j in moved}:
            a,b,d = raw_inputs(usable,h==7,extra,suffix)
            previous = joint(h,usable,extra,suffix)
            assert joint_bounds(a,b,d,norms)==previous
            move = K*SPECTRAL[1]
            updated = joint_bounds(a+move,b-move,d,norms)
            assert updated[0]==previous[0] and updated[1]<previous[1] and updated[2]<previous[2]
            gaps.append(previous[2]-updated[2])
    print("Earlier block 15 relocation, columns, cases, minimum fourth-moment slack",
          len(moved),len(gaps),min(gaps))


@cache
def collisions(n,r):
    bins = Counter({(0,()):1})
    for i in range(128):
        weight = 1 if i%4==0 else 2**r
        nxt = bins.copy()
        for (count,pattern),mass in bins.items():
            for j in range(1,n-count+1):
                for pos in range(j+1):
                    key = count+j,tuple(sorted(pattern+(abs(2*pos-j),)))
                    nxt[key] += mass*comb(count+j,j)*comb(j,pos)*weight**j
        bins = nxt
    return {p:F(v,(2*(32+96*2**r))**n) for (t,p),v in bins.items() if t==n}


def check_collisions():
    for n,r,k in product((2,4),range(1,5),range(1,6)):
        masses = Counter()
        for pattern,v in collisions(n,r).items():
            if k>=4:
                key = (k,)*n if len(pattern)==n else ()
            else:
                key = tuple(min(4,k*y) for y in pattern if y)
            masses[key] += v
        assert signed_groups(n,r,k)==masses
    assert collisions(2,1)[(0,)]==F(416,2*224**2)
    print("Signed collision histograms from 128 individual positions matched all 40 cases.")


def check_powers():
    for n in range(1,5):
        terms = Counter()
        for d in range(1,n+1):
            for exps in combinations_with_replacement(range(1,n+1),d):
                if sum(exps)!=n:
                    continue
                mult = factorial(n)//prod(factorial(e) for e in exps)
                mult //= prod(factorial(x) for x in Counter(exps).values())
                for buckets in product(range(6),repeat=d):
                    entries = tuple(zip(buckets,exps,strict=True))
                    value = mult*prod((64+192*2**e)*spectrum(e)[k] for k,e in entries)
                    if value:
                        terms[tuple(sorted((k,e) for k,e in entries if k))] += value
        assert terms==expansion(n)
    print("Multiplicity and labelled-partition expansions agree through degree four.")


def check_convolutions():
    checks = 0
    for count in range(1,5):
        for coeffs in [(1,)*(2*count),(2,)*count,(4,),(64,),(3,1,2)]:
            distribution = Counter({0:1})
            for c in coeffs:
                nxt = Counter()
                for x,p in distribution.items():
                    for j in range(16):
                        nxt[(x+c*j)%128] += p
                distribution = nxt
            t = F(49,100)*7*2*count
            tab = [ceil(UNIT*decay(t*(1-(1-loss(j))**2)/2,True)) for j in range(128)]
            horizontal = tuple(sum(y*tab[(k+x)%128] for x,y in distribution.items())
                               for k in range(128))
            assert horizontal==kernel_convolution(t,coeffs)
            checks+=len(horizontal)
    print("Cyclic convolution offsets reconstructed from digit counts",checks)


def check_kernel():
    rho = (F(49,200),F(19,100))
    sign = (1,0,-1,0)
    def direct(z):
        return prod(1-r*(1-sign[x%4])/4 for x,r in zip(z,rho,strict=True))
    def expectation(f):
        return sum(prod(1-r/4 if not u else r/8 for u,r in zip(v,rho,strict=True))*f(v)
                   for v in product((-1,0,1),repeat=2))
    universe = list(product(range(4),repeat=2))
    for z in universe:
        assert direct(z)==expectation(lambda v:sign[(z[0]*v[0]+z[1]*v[1])%4])
    for u in universe:
        for v in universe:
            even = (direct((u[0]+v[0],u[1]+v[1]))+direct((u[0]-v[0],u[1]-v[1])))/2
            square = (direct((2*u[0],2*u[1]))+direct((2*v[0],2*v[1]))+2)/4
            assert even<=square
    same = (1+direct((2,0)))/2
    assert same>direct((1,0))**2
    print("Finite kernel, 256 dependent pairs. A duplicate beats the product-of-marginals shortcut.")


if __name__=="__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions.")
    check_kernel()
    check_convolutions()
    check_collisions()
    check_powers()
    check_history()
