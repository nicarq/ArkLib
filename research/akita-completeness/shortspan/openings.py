from collections import Counter
from math import ceil, comb
from fractions import Fraction as F
from pathlib import Path
import sys

ROOT=Path(__file__).resolve().parents[1]
sys.path.insert(0,str(ROOT/"slices"))
from collisions import binary_rank, TRANSFER, Q, MASKS

GROUPS=tuple((4*i+d,) if d in (0,64) else (4*i+d,4*i+68-d)
             for i in range(16) for d in (0,1,2,3,64))
TESTS=sum(comb(32,i)*comb(48,j)*3**j for i in range(5) for j in range(5-i))-1


def layouts():
    assert sorted(i for group in GROUPS for i in group)==list(range(128))
    assert TESTS==37373988 and 24*32**4<Q
    eligible=[Counter() for _ in range(12)]
    for i in range(1024):
        counts=Counter()
        for z in range(11):
            r,j=divmod(16768+11*i+z,256)
            first=3*j*16
            assert first//1024==(first+15)//1024
            counts[r,first//1024]+=1
        for (r,b),count in counts.items():
            eligible[b][i]=max(eligible[b][i],count)
    for b,counts in enumerate(eligible):
        full=[i for i in counts if counts[i]==11]
        assert {i%8 for i in full}==set(range(8))
        assert all(6*j//256 in (1,2,3) and (6*j+5)//256<=3 for j in range(43,170))
        print("block, eligible at six slots, full anchors, first full",b,
              sum(v>=6 for v in counts.values()),len(full),min(full))
    assert min(sum(v>=6 for v in c.values()) for c in eligible)==84
    assert all(16768+11*i>=108*256 and 16768+11*i+10<109*256 for i in range(990,1012))
    assert (15808+128*108+64)==29*1024
    assert all(15*1024<=15808+128*r and 15808+128*(r+1)<=16*1024 for r in range(4))


def risk(h):
    grid=F(1<<32,Q)**2048
    kernel=1+sum(F(1<<(d-1),1<<(h*(d//8))) for d in range(1,129))
    return 2*TESTS*kernel*grid/MASKS


def bounds():
    for h in (5,6,8,11):
        loss=TRANSFER*(12*risk(h)+F(1,2**128)+F(1,2**279))
        print("slots, all openings risk per quintillion",h,ceil(loss*10**18))
        if h>=6:
            assert loss<F(1,10**9)
        else:
            assert loss>F(1,10**9)
    assert 218*(F(1,2**290)+F(1,2**451))<F(1,2**279)


def order(a):
    assert a>0
    k=0
    while a.bit_count()%2==0:
        q=0
        while a:
            i=a.bit_length()-2
            q^=1<<i
            a^=3<<i
        a=q
        k+=1
    return k


def shift(a,d,n):
    t=d%n
    return ((a<<t)|(a>>(n-t)))&((1<<n)-1)


def controls():
    for n,width in ((8,4),(16,2)):
        for d in range(1,1<<n):
            v=order(d)
            for u in range(1,1<<width):
                coeff=0
                for i in range(width):
                    if u>>i&1:
                        coeff^=shift(d,-i,n)
                span=binary_rank([shift(coeff,width*j,n) for j in range(n//width)])
                assert span==(n-v-order(u)+width-1)//width
    assert order(0b101)==2 and order(0b1111)==3
    assert order((1<<128)-1)==127
    print("binary rank checked for every nonzero mask difference and filter at 8/4 and 16/2")
    for depth in (2,3,4):
        size=1<<(3*depth-1)
        tally=Counter()
        for x in range(-size//2,size//2):
            bits=0
            for j in range(depth):
                bits|=(x&1)<<j
                x=(x+4)//8
            tally[bits]+=1
        assert len(tally)==2**depth and len(set(tally.values()))==1
    print("balanced carry parity grids",*[1<<(3*d-1) for d in (2,3,4)])


if __name__=="__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions.")
    layouts()
    bounds()
    controls()
