from collections import Counter
from fractions import Fraction as F
from functools import cache
from itertools import combinations, combinations_with_replacement, product
from math import ceil, factorial, prod
import sys
from geometry import ROOT, front

sys.path.insert(0,str(ROOT/"partialrank"))
from estimate import prices, complete
from carried_modes import block_loss, decay, spectrum, rate, SITE_WEIGHT, PACKED_WEIGHT, shapes
from mask_cross import root, mixed, M2, M3, M4
from cell_moments import K, D, SPECTRAL, EXCESS, tail, CELL
from front import LOW, OPEN, HIGH, MIDDLE


def split_sites():
    checks=0
    for m in range(1,5):
        for labels in combinations_with_replacement((1,2,3),m):
            t=4*m*SITE_WEIGHT
            base=block_loss(labels,1)/(PACKED_WEIGHT*sum(i*i for i in labels))
            for n in range(1,m+1):
                for sub in combinations(labels,n):
                    for coeffs in shapes(sub):
                        assert rate(t,coeffs)>=base*sum(x*x for x in coeffs)
                        assert sum(x*x for x in coeffs)>=sum(x*x for x in sub)
                        checks+=1
    print("Small-mode costs checked for every nonempty sublist",checks)


@cache
def envelope(labels,count):
    if not labels:
        return F(1)
    return F(1003,1000)*decay(count*block_loss(labels,1),True)


@cache
def moments(n,count):
    weights=(0,448,832,1600,3136)
    bound=F(0)
    for size in range(1,n+1):
        for powers in combinations_with_replacement(range(1,n+1),size):
            if sum(powers)!=n:
                continue
            occurrences=factorial(n)//prod(factorial(i) for i in powers)
            occurrences//=prod(factorial(freq) for freq in Counter(powers).values())
            for labels in product(range(6),repeat=size):
                mass=occurrences*prod(weights[i]*spectrum(i)[k]
                                      for i,k in zip(powers,labels,strict=True))
                if mass:
                    bound+=mass*envelope(tuple(sorted(x for x in labels if x)),count)
    return ceil(bound)


def high(r,zero_count):
    front_energy=224*(8*(LOW+MIDDLE[11]+HIGH)+(6+int(r<448))*OPEN)
    suffix=tail(r)+tail(r+512)
    assert suffix<=2*CELL
    singles=12-int(r<448)-zero_count
    assert singles>=0
    images=SPECTRAL[12]+SPECTRAL[4]+singles*SPECTRAL[1]
    z=K*(8*(front_energy+suffix)+images)
    d=D*(8*224*HIGH+(28-zero_count)*EXCESS)
    return z,d


@cache
def mixed_moments(count,z,d):
    mu=moments(1,count)+d
    second=(root(moments(2,count))+z+d)**2
    fourth=(root(moments(4,count),4)+2*z+d)**4
    return (ceil(mu+mixed(1)),ceil(M2+second+mixed(2)),
            ceil(M4+6*M2*second+4*M3*mu+fourth+mixed(4)))


def charge(zeros,smoothed=True):
    costs=(1934520417,866939792,895619524,858345219,3541087230)
    penalties=Counter()
    for j,i in enumerate(prices["COLUMNS"]):
        r=171*(j-1)%512
        count=8+len(front(r))//2 if smoothed else 8
        values=mixed_moments(count,*high(171*(j-2)%512,zeros))
        cost=2004922673 if j<32 else costs[i]
        penalties[count]+=F(cost*complete(values,i<2),prices["capacity"](i))
    mean=512338400688
    gap=509440000000-mean*F(18,25)
    total=F(181,10**6)
    for count,bill in sorted(penalties.items()):
        contribution=bill*F(1057,1000)*F(200,199)*F(7,2500)/gap
        print("Matched count, variable part per trillion",count,ceil(10**12*contribution))
        total+=contribution
    print("Zero cells deducted, joint L3 bound per trillion and ppm",zeros,ceil(total*10**12),ceil(total*10**6))
    return ceil(total*10**6)


if __name__=="__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions.")
    split_sites()
    for n in (8,10,11):
        print("Matched count, moment bounds",n,*(moments(i,n) for i in (1,2,4)))
    assert charge(0,False)>10000
    general=charge(0)
    sparse=charge(7)
    assert sparse<general<10000
