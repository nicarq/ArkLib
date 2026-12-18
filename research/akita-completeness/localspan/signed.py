from fractions import Fraction as F
from itertools import product
from limits import Q

ALPHABET = range(-4,4)
DISJOINT = 819986333


def negate(xs,carry):
    out=[]
    for a in xs:
        v=carry-a
        carry=(v+4)//8
        assert carry in (0,1)
        out.append(v-8*carry)
    return out,carry


def step(xs,carry):
    if not carry:
        return 0 if xs[0] in (0,2) else None
    for i in (0,2):
        if xs[i]==3 and xs[i+1]<3:
            return i
        if xs[i]==-4 and xs[i+1]>-4:
            return None
    return None


def matching(carry):
    used=set()
    pairs=0
    for xs in product(ALPHABET,repeat=4):
        i=step(xs,carry)
        if i is None:
            continue
        after=list(xs)
        after[i]+=1
        if carry:
            after[i]-=8
            after[i+1]+=1
        ys=tuple(after)
        assert set(ys)<=set(ALPHABET)
        assert xs not in used and ys not in used and xs!=ys
        assert sum((y-x)*8**t for t,(x,y) in enumerate(zip(xs,ys,strict=True)))==8**i
        used.update((xs,ys))
        for c in (0,1):
            left,a=negate(xs,c)
            right,b=negate(ys,c)
            assert a==b and left[i]-right[i]==1
            assert all(left[j]==right[j] for j in range(4) if j!=i)
        pairs+=1
    assert pairs==(798 if carry else 1024)
    assert pairs*(2**32//4096)-99-8**8>=DISJOINT
    return pairs


def windows():
    out=[]
    for u in range(11):
        t=next(a for a in range(5) if (8*u+a)%11<=6)
        group,d=divmod(8*u+t,11)
        assert d+2<=8 and 8**(d+4)<=2**30 and t+3<8
        assert all(divmod(8*u+t+h,11)==(group,d+h) for h in range(4))
        out.append((group,d))
    assert all((8**4-s)%Q for s in (983270775,Q-983270775))
    print("Four-plane windows by slot",out)


def check():
    windows()
    print("Disjoint moves per 4096 digit windows, ordinary and carry",matching(False),matching(True))
    cost=150*F(Q-DISJOINT,Q)**256
    assert cost<F(1,2**71) and cost>F(1,2**72)
    assert F(1009,1000)*cost+F(1,2**119)<F(1,2**70)<F(1,2**30)
    print("Disjoint pairs per word at least",DISJOINT,"both signs and minors below 2^-71")
    print("Revised comparison cost after selection below 2^-70, inside 2^-30")


if __name__=="__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions.")
    check()
