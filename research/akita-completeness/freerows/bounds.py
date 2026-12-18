from fractions import Fraction as F
from math import comb
from slots import CUT, D, LATE, location, touched
from geometry import Q, images


def bits(x,C):
    return sum(2 if (8*location(x,j)[1]+k)%11==10 else 3 for j in C for k in range(8))


def projection():
    layouts={tuple(x for x in images(r)[0] if x in LATE) for r in range(512)}
    assert len(layouts)==5
    tests=[("mixed",[LATE],range(16,256),0,6,1,sum(comb(41,i) for i in range(1,7))),
           ("middle",layouts,range(256),8,10,1,len(layouts)),
           ("raw",[LATE],range(32,256),60,43,2,1),
           ("unused",[LATE],range(224,256),0,43,32,1)]
    for label,groups,C,p,s,k,n in tests:
        for group in groups:
            sets=[touched(x,C) for x in group]
            assert sum(map(len,sets))==len(set.union(*sets))
        minimum=min(bits(x,C) for x in LATE)
        margin=256*k*(minimum-24*(p+s-k))-42*32768-(4*n*comb(s,k)).bit_length()
        print(label,"minimum, margin",minimum,margin)
        assert margin>7000
    for a,C in enumerate(CUT):
        sets=[touched(x,C) for x in LATE]
        assert sum(map(len,sets))==len(set.union(*sets))
        assert any(j%2 for j in C&D)
        assert min(bits(x,C) for x in LATE)>=4677
        assert all(bits(x,[j for j in C if location(x,j)[0]==i])<=256
                   for x in LATE for i in touched(x,C))
        assert all(bits(x,[j])>=23 for x in LATE for j in C&D if j%2)
    repeat=min(4677-256*min(10,42//(i+1))-24*(60+i) for i in range(43))
    hidden=min(4677-256*(25//(i+1))-24*(60+i) for i in range(1,43))
    for loss,deficit in [(1,17),(2,35)]:
        bits_left=256*loss*(4677-24*(103-loss))-32768*deficit
        assert 16*comb(43,loss)*2**5000<2**bits_left
    assert repeat==605 and hidden==141
    assert 4677-256*(26//2)-24*61<0
    assert 2*256*(4677-24*101)<=42*32768
    assert 4*43*4*2**5000 < 2**(256*min(23,hidden,repeat))
    print("Margins after sorting, repeats and hidden rows",repeat,hidden)
    print("Global density alone fails. Two losses above ten would consume at least 22 copies.")


def top():
    lo=-4*((8**10-1)//7)
    hi=3*((8**10-1)//7)
    assert hi-lo+1==2**30 and -2**30<lo<=0<=hi<2**30
    for l,top in ((lo,-1),(-1,-1),(0,-2),(hi,-2)):
        assert -2**31<=l+top*2**30 and l+(top+3)*2**30<2**31
        assert l+(top-1)*2**30 < -2**31 and l+(top+4)*2**30>=2**31
    c=F(14143,10000)
    d=F(18478,10000)
    assert c**2>2 and d**2>2+c
    assert (2+d)*(2+c)<16*F(91,100)**2
    for k in range(1,11):
        assert (1+3*F(13,20)**k)/4<=F(91,100)**(k+1)
    assert (1+3*F(13,20)**10)/4>F(13,20)**11
    print("Balanced low range",lo,hi,"common top digits -1,0,1. Contraction 91/100.")


def distances():
    assert comb(128,31).bit_length()==99
    assert 43-26>=17 and 43-21>=17
    def risk(n):
        return F(180*255*sum(comb(128*n,i) for i in range(397)),2**(91*n))
    cost=risk(17)
    assert cost<F(1,2**47) and risk(16)>1
    assert 16**8*F(91,100)**397<F(1,2**22)
    count=6*17*2*256+16*128
    grid=F(2**32,2**32-99*count)
    assert F(251,250)*grid*(1+F(1,2**22))**96 < F(1003,1000)**2
    print("Offset support exception below 2^-47. Sixteen slots fail the same estimate.")
    print("Words, lanes, comparison factor",count,96,"1.003")
    return cost


def terminal(cost):
    assert Q**1000>2**31999
    margins=[]
    for m,e in [(110*2048,511),(98*2048,2558)]:
        for v,p,b in ((1,m//2+e,8),(1,m+e,4),(2,m+e,8)):
            margins.append(((16*v-1)*2048-e-768)*31999//1000-b*p)
    assert min(margins)>28000
    print("Dual margins, scalar and CRT",margins)
    scalar=F(8*2**(5368+8*2048),Q**704)
    full=F(8*2**(7415+7*2048),Q**704)
    weak=F(384*2**(7415+8*2048),Q**(768-23))
    assert max(scalar,full)<F(1,2**772) and weak<F(1,2**32)
    assert F(8*2**(7415+8*2048),Q**704)>1
    assert F(384*2**(7415+8*2048),Q**(768-24))>F(1,2**30)
    common=F(1,2**121)+F(1,2**123)+F(5,2**382)+F(1,2**9999)
    common+=F(4,2**7000)+F(1,2**5000)+F(3,2**28000)
    assert F(1009,1000)*(common+weak+cost)<F(1,2**32)
    print("384 restricted projections of 23 coordinates. Restored exception below 2^-32.")
    print("With eight unpaid rows the 64-coordinate CRT count fails, as does the 24-coordinate union budget.")


if __name__=="__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions.")
    projection()
    top()
    terminal(distances())
