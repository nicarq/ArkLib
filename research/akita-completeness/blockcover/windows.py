from collections import Counter
from itertools import combinations
from math import ceil,comb

Q=2**32-99
BLOCKS=range(24,29)


def left(b,y):
    return 256*(8*b-124+y)-16768


def images(b,y):
    t=left(b,y)
    return set(range(t//11,(t+255)//11+1))


def whole(b,y):
    t=left(b,y)
    return set(range((t+10)//11,(t+256)//11))


def rowset(b,J):
    return set().union(*(images(b,y) for y in J))


def layouts():
    for k in range(1,5):
        for J in combinations(range(9),k):
            for y in J:
                yield J,y


def budget(J,y):
    I=[rowset(b,J) for b in BLOCKS]
    A=[whole(b,y) for b in BLOCKS]
    k=len(J)
    previous=set()
    for i in (reversed(range(5)) if y==0 else range(5)):
        assert A[i]<=I[i] and not A[i]&previous
        assert all(not A[i]&images(i+24,z) for z in J if z!=y)
        previous.update(I[i])
    overlap=sum(map(len,I))-len(previous)
    a=sum(map(len,A))
    simple=2*a-sum((3*(len(x)+k-1))//16 for x in I)
    double=(64*a-3*(512+2*overlap+10*(k-1))+31)//32
    return (simple if k<4 else max(simple,double)),a,overlap,len(previous)


def check():
    for b in BLOCKS:
        for y in range(9):
            t=left(b,y)
            record=Counter((t+j)//11 for j in range(256))
            assert set(record)==images(b,y)
            assert {j for j,c in record.items() if c==11}==whole(b,y)
            assert len(record)<=25 and 22<=len(whole(b,y))<=23
            assert min(record)>=0 and max(record)<1024
        for r in range(1024):
            x,u=divmod(1024*b+r-15808,128)
            assert x==8*b-124+(r+64)//128
            first=256*(u//16)+128*(u%2)
            assert first//1024==(first+127)//1024
    rows=list(layouts())
    assert len(rows)==sum(k*comb(9,k) for k in range(1,5))==837
    for k,limit in enumerate((202,177,154,153),1):
        data=[budget(J,y) for J,y in rows if len(J)==k]
        low,a,o,w=zip(*data)
        assert min(low)==limit and min(a)>=111 and max(o)<=97
        print("rows",k,"marked sets",len(data),"min complete",min(a),"max overlap",
              max(o),"max union",max(w),"min deficit on failure",min(low))
    touched=set().union(*(rowset(b,range(9)) for b in BLOCKS))
    print("root images read",min(touched),max(touched),len(touched))
    assert touched==set(range(58,1013))
    assert (2**32)**(1024*46)<2*Q**(1024*46)
    assert 2*5*837*1009*2*2**2033 < 1000*2**2048
    assert 2*5*837*1009*2*2**28657 < 1000*2**(14*2048)
    print("one-bit dimension margin, joint exception below 2^-2033")
    print("fourteen-bit margin, joint exception below 2^-28657")


if __name__=="__main__":
    if not __debug__:
        raise RuntimeError("assertions required")
    check()
