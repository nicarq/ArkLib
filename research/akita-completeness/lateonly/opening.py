from collections import defaultdict
from functools import cache
from itertools import permutations
from orders import PIVOTS

Q=2**32-99
ROOT_I=983270775


def balanced(x):
    out=[]
    for _ in range(11):
        digit=(x+4)%8-4
        out.append(digit)
        x=(x-digit)//8
    assert x==0
    return out


@cache
def column(row,j):
    entries={}
    for g in range(8):
        i,d=divmod(2048*row+8*j+g,11)
        for shift in (0,1,3+i//64):
            sign,t=divmod(i%64+shift,64)
            digit=balanced((-1)**sign*sum(128**s for s in range(5)))[d]
            assert 256*g+t not in entries
            if digit:
                entries[256*g+t]=digit
    return entries


def minor():
    state={0:{0:1}}
    for j in PIVOTS:
        nxt=defaultdict(lambda:defaultdict(int))
        for used,poly in state.items():
            for a in range(5):
                if used>>a&1:
                    continue
                sign=(-1)**((used>>(a+1)).bit_count())
                dest=nxt[used|1<<a]
                for i,x in column(a,j).items():
                    for k,y in poly.items():
                        dest[(i+k)%2048]+=sign*x*y*(1 if i+k<2048 else -1)
        state=nxt
    return state[31]


def coefficient(power):
    total=0
    for pi in permutations(range(5)):
        inv=sum(y<x for i,x in enumerate(pi) for y in pi[i+1:])
        left={0:(-1)**inv}
        for t in range(4):
            nxt=defaultdict(int)
            for i,x in left.items():
                for j,y in column(pi[t],PIVOTS[t]).items():
                    nxt[i+j]+=x*y
            left=nxt
        for j,y in column(pi[-1],PIVOTS[-1]).items():
            total+=sum((-1)**k*left.get(power+2048*k-j,0)*y for k in range(5))
    return total


if __name__=="__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions.")
    assert ROOT_I**2%Q==Q-1
    poly=minor()
    a,b=poly[139],poly[1163]
    assert (a,b)==(coefficient(139),coefficient(1163))==(0,251)
    assert all((a+t*b)%Q for t in (ROOT_I,-ROOT_I))
    assert all(53<=j<58 for j in PIVOTS)
    print("Opening columns",*PIVOTS)
    print("Coefficient pair at degree 139",a,b,"projections",(a+ROOT_I*b)%Q,(a-ROOT_I*b)%Q)
    print("All 120 permutations agree in aggregate with exterior multiplication.")
